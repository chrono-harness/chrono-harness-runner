//! Admission, framing and byte accounting for retained session requests.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub enum AcquisitionError<E> { AlreadyOpen, Owner(E) }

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
}
