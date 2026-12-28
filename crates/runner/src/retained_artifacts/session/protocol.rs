//! Admission, framing and byte accounting for retained session requests.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub enum AcquisitionError<E> { AlreadyOpen, Owner(E) }

/// The first frame consumes these observations even if decoding or applying
/// it fails. Further requests start with a fresh collection.
pub fn take_initial_writes<T>(pending: &mut T, empty: T) -> (out: T)
    ensures out == *old(pending), *final(pending) == empty,
{
    let mut result = empty;
    core::mem::swap(pending, &mut result);
    result
}

/// The current removal scope stays owned when a second open is rejected.
pub fn acquire_removal<T, E, F>(already_open: bool, acquire: F)
    -> (out: Result<Option<T>, AcquisitionError<E>>)
    where F: FnOnce() -> Result<Option<T>, E>,
    requires !already_open ==> acquire.requires(()),
    ensures if already_open { out == Err::<Option<T>, AcquisitionError<E>>(AcquisitionError::AlreadyOpen) } else {
        exists|original: Result<Option<T>, E>| #[trigger] acquire.ensures((), original)
            && out == match original {
                Ok(scope) => Ok::<Option<T>, AcquisitionError<E>>(scope),
                Err(e) => Err(AcquisitionError::Owner(e)),
            }
    },
{
    if already_open { return Err(AcquisitionError::AlreadyOpen); }
    match acquire() {
        Ok(scope) => Ok(scope),
        Err(error) => Err(AcquisitionError::Owner(error)),
    }
}

/// A missing or unstable guard supplies no evidence. Only the caller
/// rechecking its own writes receives the observations from that guard.
pub fn checked_removal<T,F>(stable:Result<(),String>, observe:bool, plain:T, writes:F)
    -> (out:Result<T,String>)
    where F:FnOnce()->Result<T,String>,
    requires stable.is_ok() && observe ==> writes.requires(()),
    ensures match stable {
        Err(error) => out == Err::<T,String>(error),
        Ok(()) => if observe { writes.ensures((),out) } else { out == Ok(plain) },
    },
{
    stable?;
    if observe { writes() } else { Ok(plain) }
}

pub const MAX_FRAME: u64 = 128 * 1024 * 1024;

pub enum Frame { End, Invalid, Ready }

pub fn frame_state(line: &[u8]) -> (state: Frame)
    ensures
        (state is End) == (line.len() == 0),
        (state is Ready) == (0 < line.len() <= 134217728 && line@[line.len() - 1] == 10u8),
        (state is Invalid) == (line.len() > 0 &&
            (line.len() > 134217728 || line@[line.len() - 1] != 10u8)),
{
    if line.is_empty() { Frame::End }
    else if line.len() as u64 > MAX_FRAME || line[line.len() - 1] != 10 { Frame::Invalid }
    else { Frame::Ready }
}

/// Never request a body before its declared length fits the remaining budget.
pub fn collect_original<F>(length: u64, limit: u64, read: F) -> (out: Result<Vec<u8>, String>)
    where F: FnOnce(u64) -> Result<Vec<u8>, String>,
    requires length <= limit ==> read.requires((length,)),
    ensures if length > limit {
        out is Err && out->Err_0@ == "original exceeds collection bound"@
    } else {
        exists|body: Result<Vec<u8>, String>| #[trigger] read.ensures((length,), body)
            && match body {
                Err(e) => out == Err::<Vec<u8>, String>(e),
                Ok(bytes) => if bytes.len() == length { out == body }
                    else { out is Err && out->Err_0@ == "truncated collection original"@ },
            }
    },
{
    if length > limit { return Err("original exceeds collection bound".to_string()); }
    match read(length) {
        Ok(bytes) if bytes.len() as u64 != length => Err("truncated collection original".to_string()),
        body => body,
    }
}

/// A producer must finish the declared body even if publication already failed.
pub fn finish_publication<T>(remaining: u64, published: Result<T, String>) -> (out: Result<T, String>)
    ensures if remaining == 0 { out == published }
        else { out is Err && out->Err_0@ == "incomplete original content frame"@ },
{
    if remaining != 0 { Err("incomplete original content frame".to_string()) } else { published }
}

pub fn charge_original(remaining: &mut u64, bytes: Vec<u8>) -> (out: Result<Vec<u8>, String>)
    ensures if bytes.len() <= *old(remaining) {
        out == Ok::<Vec<u8>, String>(bytes) && *final(remaining) as int + bytes.len() == *old(remaining)
    } else {
        out is Err && out->Err_0@ == "original exceeds collection bound"@
            && *final(remaining) == *old(remaining)
    },
{
    if bytes.len() as u64 > *remaining { return Err("original exceeds collection bound".to_string()); }
    *remaining -= bytes.len() as u64;
    Ok(bytes)
}

/// A partial write consumes only the reported bytes. Errors consume no budget.
pub fn bounded_write<E, W, F>(remaining: &mut u64, len: usize, write: W, excess: F)
    -> (out: Result<usize, E>)
    where W: FnOnce() -> Result<usize, E>, F: FnOnce() -> E,
    requires len <= *old(remaining) ==> write.requires(()), excess.requires(()),
    ensures
        out is Err ==> *final(remaining) == *old(remaining),
        out is Ok ==> out->Ok_0 <= len
            && *final(remaining) as int + out->Ok_0 == *old(remaining),
        if len > *old(remaining) { out is Err && excess.ensures((), out->Err_0) }
        else {
            exists|r: Result<usize, E>| #[trigger] write.ensures((), r)
                && if r is Ok && r->Ok_0 > len { out is Err && excess.ensures((), out->Err_0) }
                   else { out == r }
        },
{
    if len as u64 > *remaining { return Err(excess()); }
    match write() {
        Err(e) => Err(e),
        Ok(n) => {
            if n > len { return Err(excess()); }
            *remaining -= n as u64;
            Ok(n)
        },
    }
}

pub fn complete_copy<F>(length: u64, copied: u64, remaining: u64, sync: F)
    -> (out: Result<(), String>)
    where F: FnOnce() -> Result<(), String>,
    requires copied == length && remaining == 0 ==> sync.requires(()),
    ensures if copied == length && remaining == 0 { sync.ensures((), out) }
        else { out is Err && out->Err_0@ == "staged source length changed"@ },
{
    if copied != length || remaining != 0 {
        return Err("staged source length changed".to_string());
    }
    sync()
}

/// Managed stages belong to their publication. Only remove an unmanaged
/// path when both device and inode still identify the open file.
pub fn discard_stage<S, I, D>(state: S, managed: bool, inspect: I, remove: D) -> (out: S)
    where I: FnOnce(S) -> (S, Option<((u64, u64), (u64, u64))>), D: FnOnce(S) -> S,
    requires !managed ==> inspect.requires((state,)), forall|s: S| remove.requires((s,)),
    ensures if managed { out == state } else {
        exists|seen: (S, Option<((u64, u64), (u64, u64))>)|
            #[trigger] inspect.ensures((state,), seen) && match seen.1 {
                Some((old, new)) if old == new => remove.ensures((seen.0,), out),
                _ => out == seen.0,
            }
    },
{
    if managed { return state; }
    let seen = inspect(state);
    assert(inspect.ensures((state,), seen));
    match seen.1 {
        Some((old, new)) if old.0 == new.0 && old.1 == new.1 => remove(seen.0),
        _ => seen.0,
    }
}

pub enum DirectoryReply<T> { Rooted(T), Local(bool) }

/// A failed identity read must not install a new directory in the session.
pub fn begin_directory<D, T, B, I>(open: bool, rooted: bool, adopted: bool,
    begin: B, identity: I) -> (out: Result<(D, DirectoryReply<T>), String>)
    where B: FnOnce() -> Result<D, String>, I: FnOnce(&D) -> Result<T, String>,
    requires !open ==> begin.requires(()), forall|d: &D| identity.requires((d,)),
    ensures if open { out is Err && out->Err_0@ == "original directory already open"@ }
        else { exists|created: Result<D, String>| #[trigger] begin.ensures((), created)
            && match created {
                Err(e) => out == Err::<(D, DirectoryReply<T>), String>(e),
                Ok(d) => if rooted {
                    exists|id: Result<T, String>| #[trigger] identity.ensures((&d,), id)
                        && out == match id {
                            Err(e) => Err(e),
                            Ok(value) => Ok((d, DirectoryReply::Rooted(value))),
                        }
                } else { out == Ok::<(D, DirectoryReply<T>), String>((d, DirectoryReply::Local(adopted))) },
            }
        },
{
    if open { return Err("original directory already open".to_string()); }
    let created = begin();
    assert(begin.ensures((), created));
    let directory = match created { Err(e) => return Err(e), Ok(d) => d };
    if !rooted { return Ok((directory, DirectoryReply::Local(adopted))); }
    let id = identity(&directory);
    assert(identity.ensures((&directory,), id));
    match id {
        Err(e) => Err(e),
        Ok(value) => Ok((directory, DirectoryReply::Rooted(value))),
    }
}

pub fn stage_limit(length: u64) -> (limit: u64)
    ensures limit > 0, length > 0 ==> limit == length, length == 0 ==> limit == 1,
{
    if length == 0 { 1 } else { length }
}

pub fn stage_copy<T, F>(allocated: u64, length: u64, copy: F) -> (out: Result<T, String>)
    where F: FnOnce() -> Result<T, String>,
    requires allocated == length ==> copy.requires(()),
    ensures if allocated == length { copy.ensures((), out) }
        else { out is Err && out->Err_0@ == "copy length differs from the staged allocation"@ },
{
    if allocated != length { return Err("copy length differs from the staged allocation".to_string()); }
    copy()
}

/// Only the single, sealed original may be handed to another consumer.
pub fn handoff<'a, R, T, L, P>(records: &'a [R], lookup: L, protect: P)
    -> (out: Result<T, String>)
    where L: FnOnce(&'a R) -> Result<(T, bool), String>, P: FnOnce(&T) -> Result<(), String>,
    requires forall|r: &'a R| lookup.requires((r,)), forall|t: &T| protect.requires((t,)),
    ensures if records.len() != 1 {
        out is Err && out->Err_0@ == "existing unknown output requires its original custodian"@
    } else {
        exists|observed: Result<(T, bool), String>|
            #[trigger] lookup.ensures((&records@[0],), observed) && match observed {
                Err(e) => out == Err::<T, String>(e),
                Ok((item, false)) => out is Err && out->Err_0@ == "output original is not sealed"@,
                Ok((item, true)) => exists|result: Result<(), String>|
                    #[trigger] protect.ensures((&item,), result) && out == match result {
                        Ok(()) => Ok(item), Err(e) => Err(e),
                    },
            }
    },
{
    if records.len() != 1 {
        return Err("existing unknown output requires its original custodian".to_string());
    }
    let observed = lookup(&records[0]);
    assert(lookup.ensures((&records@[0],), observed));
    let item = match observed {
        Err(e) => return Err(e),
        Ok((_, false)) => return Err("output original is not sealed".to_string()),
        Ok((item, true)) => item,
    };
    let result = protect(&item);
    assert(protect.ensures((&item,), result));
    match result { Ok(()) => Ok(item), Err(e) => Err(e) }
}

pub fn collection_read<T, R>(limit: u64, text: bool, read: R) -> (out: Result<T, String>)
    where R: FnOnce(u64) -> Result<T, String>,
    requires limit <= 67108864 ==> read.requires((limit,)),
    ensures if limit <= 67108864 { read.ensures((limit,), out) }
        else { out is Err && out->Err_0@ == if text { "collection text limit exceeds 64 MiB"@ }
            else { "collection file limit exceeds 64 MiB"@ } },
{
    if limit <= 64 * 1024 * 1024 { read(limit) }
    else if text { Err("collection text limit exceeds 64 MiB".to_string()) }
    else { Err("collection file limit exceeds 64 MiB".to_string()) }
}

pub fn verify_launch<F>(actual: &String, expected: &String, validate: F) -> (out: Result<(), String>)
    where F: FnOnce() -> Result<(), String>,
    requires actual@ == expected@ ==> validate.requires(()),
    ensures if actual@ == expected@ { validate.ensures((), out) }
        else { out is Err && out->Err_0@ == "process original digest changed"@ },
{
    if *actual != *expected { Err("process original digest changed".to_string()) }
    else { validate() }
}

pub fn validate_checkout<F>(matches: bool, validate: F) -> (out: Result<(), String>)
    where F: FnOnce() -> Result<(), String>,
    requires matches ==> validate.requires(()),
    ensures if matches { validate.ensures((), out) }
        else { out is Err && out->Err_0@ == "preparation request does not address the session checkout"@ },
{
    if matches { validate() }
    else { Err("preparation request does not address the session checkout".to_string()) }
}

pub fn optional_effect<T, F>(owner: Option<T>, apply: F) -> (out: Result<(), String>)
    where F: FnOnce(T) -> Result<(), String>,
    requires forall|t: T| apply.requires((t,)),
    ensures match owner {
        None => out == Ok::<(), String>(()),
        Some(t) => apply.ensures((t,), out),
    },
{
    match owner { None => Ok(()), Some(t) => apply(t) }
}

pub fn read_original<T, A, B>(artifacts: Option<T>, retained: A, prepared: B)
    -> (out: Result<Vec<u8>, String>)
    where A: FnOnce(T) -> Result<Vec<u8>, String>, B: FnOnce() -> Result<Vec<u8>, String>,
    requires forall|t: T| retained.requires((t,)), prepared.requires(()),
    ensures match artifacts {
        None => prepared.ensures((), out),
        Some(a) => retained.ensures((a,), out),
    },
{
    match artifacts { None => prepared(), Some(a) => retained(a) }
}

/// Report slot errors before considering a baseline sweep.
pub fn maintenance<T, F>(slots: Result<T, String>, expire: bool, sweep: F)
    -> (out: Result<T, String>)
    where F: FnOnce(T) -> Result<T, String>,
    requires forall|t: T| sweep.requires((t,)),
    ensures match slots {
        Err(_) => out == slots,
        Ok(summary) => if expire { sweep.ensures((summary,), out) } else { out == slots },
    },
{
    match slots {
        Ok(summary) if expire => sweep(summary),
        result => result,
    }
}

/// An invalid header must never start the body exchange.
pub fn original_length<F>(line: &[u8], decode: F) -> (out: Result<u64, String>)
    where F: FnOnce() -> Result<u64, String>,
    requires decode.requires(()),
    ensures if 0 < line.len() <= 134217728 && line@[line.len() - 1] == 10u8 {
        decode.ensures((), out)
    } else { out is Err && out->Err_0@ == "invalid original reader header"@ },
{
    match frame_state(line) {
        Frame::Ready => decode(),
        _ => Err("invalid original reader header".to_string()),
    }
}

/// EOF returns no reply. A bad frame ends the session, while a bad operation
/// in a complete frame produces an error reply and leaves the session reusable.
pub fn operation_frame<O, T, D, A>(line: &[u8], decode: D, apply: A)
    -> (out: Result<Option<Result<T, String>>, String>)
    where D: FnOnce() -> Result<O, String>, A: FnOnce(O) -> Result<T, String>,
    requires decode.requires(()), forall|op: O| apply.requires((op,)),
    ensures if line.len() == 0 { out == Ok::<Option<Result<T, String>>, String>(None) }
        else if line.len() > 134217728 || line@[line.len() - 1] != 10u8 {
            out is Err && out->Err_0@ == "invalid retained operation frame"@
        } else {
            out is Ok && out->Ok_0 is Some
                && exists|decoded: Result<O, String>| #[trigger] decode.ensures((), decoded)
                    && match decoded {
                        Err(e) => out->Ok_0.unwrap() == Err::<T, String>(e),
                        Ok(op) => apply.ensures((op,), out->Ok_0.unwrap()),
                    }
        },
{
    match frame_state(line) {
        Frame::End => return Ok(None),
        Frame::Invalid => return Err("invalid retained operation frame".to_string()),
        Frame::Ready => (),
    }
    let decoded = decode();
    assert(decode.ensures((), decoded));
    Ok(Some(match decoded { Ok(op) => apply(op), Err(e) => Err(e) }))
}

pub fn session_exit(result: Result<(), String>) -> (out: (u8, String))
    ensures match result {
        Ok(()) => out.0 == 0 && out.1@.len() == 0,
        Err(error) => out.0 == 2 && out.1@ == error@.push('\n'),
    },
{
    match result {
        Ok(()) => (0, String::new()),
        Err(mut error) => { error.push('\n'); (2, error) },
    }
}
}
