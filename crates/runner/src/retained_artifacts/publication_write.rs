//! Bounded writes through an existing publication capability.
#![allow(unexpected_cfgs)]
#[path = "publication_accounting.rs"]
pub(crate) mod accounting;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

verus! {

pub(crate) fn checked_length(stable: Result<(),String>, bytes: u64, limit: u64)
    -> (out: Result<(),String>)
    ensures match stable {
        Err(e) => out == Err::<(),String>(e),
        Ok(()) => if bytes > limit {
            out is Err && out->Err_0@ == "output byte capacity exceeded before writing"@
        } else { out is Ok },
    },
{
    stable?;
    if bytes > limit { return Err("output byte capacity exceeded before writing".to_string()); }
    Ok(())
}

pub(crate) fn charge<F>(written: u64, length: u64, nodes: usize, max_nodes: usize,
    limit: u64, lease: F) -> (out: Result<(u64,usize),String>)
    where F: FnOnce() -> Result<(),String>,
    requires written + length <= u64::MAX ==> lease.requires(()),
    ensures if written + length > u64::MAX {
        out is Err && out->Err_0@ == "output byte overflow"@
    } else {
        exists|status: Result<(),String>| #[trigger] lease.ensures((),status) && match status {
            Err(e) => out == Err::<(u64,usize),String>(e),
            Ok(()) => if written + length > limit {
                out is Err && out->Err_0@ == "output byte capacity exceeded before writing"@
            } else if nodes >= max_nodes {
                out is Err && out->Err_0@ == "output node capacity exceeded before writing"@
            } else {
                out is Ok && out->Ok_0.0 == written + length && out->Ok_0.1 == nodes + 1
            },
        }
    },
{
    let Some(total) = written.checked_add(length) else {
        return Err("output byte overflow".to_string());
    };
    let stable = lease();
    assert(lease.ensures((),stable));
    checked_length(stable, total, limit)?;
    if nodes >= max_nodes { return Err("output node capacity exceeded before writing".to_string()); }
    Ok((total,nodes + 1))
}

pub(crate) fn inside(tree: bool, owner: &[u8], path: &[u8]) -> (ok: bool)
    ensures ok == (path@ == owner@ || (tree && path.len() > owner.len()
        && path@.take(owner.len() as int) == owner@ && path@[owner.len() as int] == b'/')),
{
    if path.len() < owner.len() { return false; }
    if path.len() > owner.len() && (!tree || path[owner.len()] != b'/') { return false; }
    let mut i = 0;
    while i < owner.len()
        invariant i <= owner.len() <= path.len(),
            path@.take(i as int) == owner@.take(i as int),
        decreases owner.len() - i,
    {
        if path[i] != owner[i] {
            assert(path@.take(owner.len() as int)[i as int] != owner@[i as int]);
            return false;
        }
        assert(path@.take(i + 1) =~= owner@.take(i + 1));
        i += 1;
    }
    assert(owner@.take(i as int) =~= owner@);
    if i == path.len() { assert(path@.take(i as int) =~= path@); }
    true
}

pub(crate) fn destination<T,I,W>(tree: bool, owner: &str, path: &str, identity: I, commit: W)
    -> (out: Result<T,String>)
    where I: FnOnce() -> Result<bool,String>, W: FnOnce() -> Result<T,String>,
    requires identity.requires(()), identity.ensures((),Ok::<bool,String>(true)) ==> commit.requires(()),
    ensures ({
        let name = owner.spec_bytes();
        let target = path.spec_bytes();
        if target == name || (tree && target.len() > name.len()
            && target.take(name.len() as int) == name && target[name.len() as int] == b'/') {
            exists|id:Result<bool,String>| #[trigger] identity.ensures((),id) && match id {
                Err(e) => out == Err::<T,String>(e),
                Ok(false) => out is Err && out->Err_0@ == "publication output identity changed"@,
                Ok(true) => commit.ensures((),out),
            }
        } else { out is Err && out->Err_0@ == "write outside exact output"@ }
    }),
{
    if !inside(tree,owner.as_bytes(),path.as_bytes()) {
        return Err("write outside exact output".to_string());
    }
    let same = identity();
    assert(identity.ensures((),same));
    if !same? { return Err("publication output identity changed".to_string()); }
    commit()
}

pub(crate) fn authorize<T,S,C>(budget: Result<(u64,usize),String>, stable: S, resolve: C)
    -> (out: Result<T,String>)
    where S: FnOnce() -> Result<bool,String>, C: FnOnce((u64,usize)) -> Result<T,String>,
    requires budget is Ok ==> stable.requires(()),
        budget is Ok && stable.ensures((),Ok::<bool,String>(true)) ==> resolve.requires((budget->Ok_0,)),
    ensures match budget {
        Err(e) => out == Err::<T,String>(e),
        Ok(next) => exists|ready: Result<bool,String>| #[trigger] stable.ensures((),ready)
            && match ready {
                Err(e) => out == Err::<T,String>(e),
                Ok(false) => out is Err && out->Err_0@ == "output is not materialized"@,
                Ok(true) => resolve.ensures((next,),out),
            },
    },
{
    let next = budget?;
    let ready = stable();
    assert(stable.ensures((),ready));
    if !ready? { return Err("output is not materialized".to_string()); }
    resolve(next)
}

pub(crate) fn regular<F>(file: bool, link: bool, reserve: F) -> (out: Result<(),String>)
    where F: FnOnce() -> Result<(),String>,
    requires file ==> reserve.requires(()),
    ensures if file { reserve.ensures((),out) } else {
        out is Err && out->Err_0@ == if link { "hard-link input must be a physical regular file"@ }
            else { "fixture input must be a regular file"@ }
    },
{
    if !file {
        return Err(if link { "hard-link input must be a physical regular file" }
                   else { "fixture input must be a regular file" }.to_string());
    }
    reserve()
}

pub(crate) fn exact_copy<R>(copied: Result<u64,String>, length: u64, read_extra: R)
    -> (out: Result<(),String>)
    where R: FnOnce() -> Result<usize,String>,
    requires copied == Ok::<u64,String>(length) ==> read_extra.requires(()),
    ensures match copied {
        Err(e) => out == Err::<(),String>(e),
        Ok(n) => if n != length {
            out is Err && out->Err_0@ == "fixture input length changed during bounded copy"@
        } else {
            exists|tail:Result<usize,String>| #[trigger] read_extra.ensures((),tail) && match tail {
                Err(e) => out == Err::<(),String>(e),
                Ok(k) => if k == 0 { out is Ok } else {
                    out is Err && out->Err_0@ == "fixture input length changed during bounded copy"@
                },
            }
        },
    },
{
    if copied? != length {
        return Err("fixture input length changed during bounded copy".to_string());
    }
    let tail = read_extra();
    assert(read_extra.ensures((),tail));
    if tail? != 0 { return Err("fixture input length changed during bounded copy".to_string()); }
    Ok(())
}

pub(crate) fn sync_after<E,F>(written: Result<(),E>, sync: F) -> (out: Result<(),E>)
    where F: FnOnce() -> Result<(),E>,
    requires written is Ok ==> sync.requires(()),
    ensures match written { Err(e) => out == Err::<(),E>(e), Ok(()) => sync.ensures((),out) },
{
    written?;
    sync()
}

pub(crate) fn ensure_directory<F>(probe: Result<bool,(bool,String)>, create: F)
    -> (out: Result<(),String>)
    where F: FnOnce() -> Result<(),String>,
    requires probe is Err && probe->Err_0.0 ==> create.requires(()),
    ensures match probe {
        Ok(true) => out is Ok,
        Ok(false) => out is Err && out->Err_0@ == "fixture directory identity/type changed"@,
        Err((missing,e)) => if missing { create.ensures((),out) } else { out == Err::<(),String>(e) },
    },
{
    match probe {
        Ok(true) => Ok(()),
        Ok(false) => Err("fixture directory identity/type changed".to_string()),
        Err((true,_)) => create(),
        Err((false,e)) => Err(e),
    }
}

/// The producer may hand off one declared original, identified by the report path.
/// A missing path or a declaration with the wrong cardinality cannot transfer custody.
pub(crate) fn report_input<'a,T,P,L>(claims:&'a [T], path:P, listed:L, report:Option<&str>)
    -> (out:Result<(),String>)
    where P:FnOnce(&'a T) -> &'a str, L:FnOnce(&'a str) -> bool,
    requires claims.len() == 1 ==> path.requires((&claims@[0],)),
        forall|s:&'a str| claims.len() == 1 && #[trigger] path.ensures((&claims@[0],),s)
            ==> listed.requires((s,)),
    ensures if claims.len() != 1 { out is Err } else {
        exists|s:&'a str, found:bool| #[trigger] path.ensures((&claims@[0],),s)
            && #[trigger] listed.ensures((s,),found)
            && (out.is_ok() == (found && report is Some && report->Some_0@ == s@))
    },
    out is Err ==> out->Err_0@ == "input producer handoff differs from its exact original"@,
{
    if claims.len() == 1 {
        let name = path(&claims[0]);
        assert(path.ensures((&claims[0],),name));
        let found = listed(name);
        assert(listed.ensures((name,),found));
        if found && matches!(report,Some(p) if p == name) { return Ok(()); }
    }
    Err("input producer handoff differs from its exact original".to_string())
}

pub(crate) fn reservation_limit(request:Option<u64>, maximum:u64) -> (out:Result<u64,String>)
    ensures ({
        let size = match request { Some(n) => n, None => maximum };
        if 0 < size <= maximum { out == Ok::<u64,String>(size) }
        else { out is Err && out->Err_0@ == "declared output reservation exceeds policy ceiling"@ }
    }),
{
    let size = match request { Some(n) => n, None => maximum };
    if size == 0 || size > maximum {
        return Err("declared output reservation exceeds policy ceiling".to_string());
    }
    Ok(size)
}

pub(crate) fn batch_window(lifetime:Option<u64>) -> (out:Result<(),String>)
    ensures out.is_ok() == lifetime.is_some(),
        out is Err ==> out->Err_0@ == "batch directory requires a finite creation window"@,
{
    if lifetime.is_none() {
        return Err("batch directory requires a finite creation window".to_string());
    }
    Ok(())
}

pub(crate) fn admit_creation_root<F>(bytes:usize, lookup:F, used:usize, capacity:usize)
    -> (out:Result<(),String>)
    where F:FnOnce() -> bool,
    requires 0 < bytes <= 256 ==> lookup.requires(()),
    ensures if 0 < bytes <= 256 {
        exists|present:bool| #[trigger] lookup.ensures((),present)
            && out.is_ok() == (!present && used < capacity)
    } else { out is Err },
    out is Err ==> out->Err_0@ == "historical/current role identity collision or capacity"@,
{
    if bytes == 0 || bytes > 256 || lookup() || used >= capacity {
        return Err("historical/current role identity collision or capacity".to_string());
    }
    Ok(())
}

/// These bounds count UTF-8 bytes. Only caller prefixes reject all-whitespace names.
pub(crate) fn creation_prefix<'a>(prefix:&'a str, blank:bool) -> (out:Result<&'a str,String>)
    ensures if blank || prefix.len() > 210 {
        out is Err && out->Err_0@ == "invalid bounded creation consumer prefix"@
    } else { out == Ok::<&str,String>(prefix) },
{
    if blank || prefix.len() > 210 {
        return Err("invalid bounded creation consumer prefix".to_string());
    }
    Ok(prefix)
}

pub(crate) fn owner_reference<'a>(name:&'a str) -> (out:Result<&'a str,String>)
    ensures if name.len() == 0 || name.len() > 256 {
        out is Err && out->Err_0@ == "invalid original owner reference"@
    } else { out == Ok::<&str,String>(name) },
{
    if name.len() == 0 || name.len() > 256 {
        return Err("invalid original owner reference".to_string());
    }
    Ok(name)
}

pub(crate) fn creation_consumer(prefix:Option<&str>, id:&str) -> (out:Option<String>)
    ensures match prefix {
        None => out is None,
        Some(p) => out is Some && out->Some_0@ == p@ + ":"@ + id@,
    },
{
    let Some(prefix) = prefix else { return None; };
    let mut name = prefix.to_string();
    name.push_str(":");
    name.push_str(id);
    Some(name)
}

/// A generated name contains a literal colon, so it cannot be all whitespace.
/// Check the actual UTF-8 bytes consumed by accounting before either ledger write.
pub(crate) fn save_creation<T,F>(name:Option<&str>, persist:F) -> (out:Result<T,String>)
    where F:FnOnce() -> Result<T,String>,
    requires (name is None || name->Some_0.len() <= 247) ==> persist.requires(()),
    ensures if name is Some && name->Some_0.len() > 247 {
        out is Err && out->Err_0@ == "invalid retention consumer identity"@
    } else { persist.ensures((),out) },
{
    if let Some(name) = name {
        accounting::role_name(name, false)?;
    }
    persist()
}

/// Persist intent before acquiring a lease. Return that same lease only after
/// its identity has been durably attached by the second save.
pub(crate) fn acquire_creation<T,A,B>(intent:Result<(),String>, acquire:A, bind:B)
    -> (out:Result<T,String>)
    where A:FnOnce() -> Result<Option<T>,String>, B:FnOnce(&T) -> Result<(),String>,
    requires intent is Ok ==> acquire.requires(()),
        forall|t:T| intent is Ok && #[trigger] acquire.ensures((),Ok::<Option<T>,String>(Some(t)))
            ==> bind.requires((&t,)),
    ensures match intent {
        Err(e) => out == Err::<T,String>(e),
        Ok(()) => exists|r:Result<Option<T>,String>| #[trigger] acquire.ensures((),r) && match r {
            Err(e) => out == Err::<T,String>(e),
            Ok(None) => out is Err && out->Err_0@ == "output publication busy"@,
            Ok(Some(t)) => exists|status:Result<(),String>| #[trigger] bind.ensures((&t,),status)
                && match status {
                    Err(e) => out == Err::<T,String>(e),
                    Ok(()) => out == Ok::<T,String>(t),
                },
        },
    },
{
    intent?;
    let acquired = acquire();
    assert(acquire.ensures((),acquired));
    let Some(lease) = acquired? else { return Err("output publication busy".to_string()); };
    held(Ok(lease),bind)
}

pub(crate) fn creation_roles(role:Option<&str>, reference:Option<&str>) -> (roles:Vec<String>)
    ensures roles.len() == (if role is Some { 1int } else { 0int })
                         + (if reference is Some { 1int } else { 0int }),
        role is Some ==> roles@[0]@ == role->Some_0@,
        reference is Some ==> roles@.last()@ == reference->Some_0@,
{
    let mut roles = Vec::new();
    if let Some(name) = role { roles.push(name.to_string()); }
    if let Some(name) = reference { roles.push(name.to_string()); }
    roles
}

/// An existing destination must belong to the exact previously bound inode.
pub(crate) fn creation_destination<I>(bound:bool, same:I) -> (out:Result<(),String>)
    where I:FnOnce() -> Result<bool,String>,
    requires bound ==> same.requires(()),
    ensures if bound {
        exists|r:Result<bool,String>| #[trigger] same.ensures((),r) && match r {
            Err(e) => out == Err::<(),String>(e),
            Ok(true) => out is Ok,
            Ok(false) => out is Err && out->Err_0@ ==
                "creation destination identity changed; preserve replacement"@,
        }
    } else { out is Err && out->Err_0@ ==
        "creation destination identity changed; preserve replacement"@ },
{
    if bound {
        let r = same();
        assert(same.ensures((),r));
        if r? { return Ok(()); }
    }
    Err("creation destination identity changed; preserve replacement".to_string())
}

/// Preserve the first admission error without serializing an ineligible outcome.
pub(crate) fn reservation_metadata<S>(state:&[u8], path:&[u8], serialize:S)
    -> (out:Result<(),String>)
    where S:FnOnce() -> Result<usize,String>,
    requires path.len() <= 4096 && path@ != state@
        && !(path.len() > state.len() && path@.take(state.len() as int) == state@
            && path@[state.len() as int] == b'/') ==> serialize.requires(()),
    ensures if path@ == state@ || (path.len() > state.len()
        && path@.take(state.len() as int) == state@ && path@[state.len() as int] == b'/') {
        out is Err && out->Err_0@ == "retention metadata is never a producer output"@
    } else if path.len() > 4096 {
        out is Err && out->Err_0@ == "output identity/outcome metadata bound"@
    } else {
        exists|size:Result<usize,String>| #[trigger] serialize.ensures((),size) && match size {
            Err(e) => out == Err::<(),String>(e),
            Ok(n) => if n > 16384 {
                out is Err && out->Err_0@ == "output identity/outcome metadata bound"@
            } else { out is Ok },
        }
    },
{
    if inside(true,state,path) {
        return Err("retention metadata is never a producer output".to_string());
    }
    if path.len() <= 4096 {
        let n = serialize();
        assert(serialize.ensures((),n));
        if n? <= 16384 { return Ok(()); }
    }
    Err("output identity/outcome metadata bound".to_string())
}

/// Neither direction may cross an existing output boundary. A common byte
/// prefix without a slash is not an ancestor.
pub(crate) fn reservation_conflict(known:&[u8], requested:&[u8]) -> (conflict:bool)
    ensures conflict == (known@ == requested@
        || (known.len() < requested.len() && requested@.take(known.len() as int) == known@
            && requested@[known.len() as int] == b'/')
        || (requested.len() < known.len() && known@.take(requested.len() as int) == requested@
            && known@[requested.len() as int] == b'/')),
{
    inside(true,known,requested) || inside(true,requested,known)
}

/// Only a positive length representable by the filesystem reaches allocation.
/// Zero still passes through the payload writer, which may validate an empty stream.
pub(crate) fn reserve_extent<F>(length:u64, allocate:F) -> (out:Result<(),String>)
    where F:FnOnce(i64) -> Result<(),String>,
    requires 0 < length <= i64::MAX ==> allocate.requires((length as i64,)),
    ensures if length == 0 { out is Ok }
        else if length > i64::MAX {
            out is Err && out->Err_0@ == "original length exceeds filesystem offset range"@
        } else { allocate.ensures((length as i64,),out) },
{
    if length == 0 { return Ok(()); }
    if length > i64::MAX as u64 {
        return Err("original length exceeds filesystem offset range".to_string());
    }
    allocate(length as i64)
}

/// A prepared snapshot is already bound to the destination. Never replay its writer.
pub(crate) fn fill_original<F,R,W>(file:F, prepared:bool, reserve:R, write:W)
    -> (out:Result<(),String>)
    where R:FnOnce(&F) -> Result<(),String>, W:FnOnce(F) -> Result<(),String>,
    requires !prepared ==> reserve.requires((&file,)),
        !prepared && reserve.ensures((&file,), Ok::<(),String>(())) ==> write.requires((file,)),
    ensures if prepared { out is Ok } else {
        exists|r:Result<(),String>| #[trigger] reserve.ensures((&file,),r)
            && match r { Err(e) => out == Err::<(),String>(e), Ok(()) => write.ensures((file,),out) }
    },
{
    if prepared { return Ok(()); }
    let r = reserve(&file);
    assert(reserve.ensures((&file,),r));
    r?;
    write(file)
}

/// Compare the bytes actually read. A bounded file copy must also establish EOF.
/// Framed streams and snapshots hash their entire input and have no extra read.
pub(crate) fn original_content<T>(actual:&str, count:u64, expected:&str, length:u64, tail:T)
    -> (out:Result<(),String>)
    where T:FnOnce() -> Result<usize,String>,
    requires actual@ == expected@ && count == length ==> tail.requires(()),
    ensures if actual@ != expected@ || count != length {
        out is Err && out->Err_0@ == "original input changed during bounded publication"@
    } else {
        exists|r:Result<usize,String>| #[trigger] tail.ensures((),r) && match r {
            Err(e) => out == Err::<(),String>(e),
            Ok(bytes) => if bytes == 0 { out is Ok }
                else { out is Err && out->Err_0@ == "original input changed during bounded publication"@ },
        }
    },
{
    if actual == expected && count == length {
        let extra = tail();
        assert(tail.ensures((),extra));
        if extra? == 0 { return Ok(()); }
    }
    Err("original input changed during bounded publication".to_string())
}

/// Only known unsupported clone operations may fall back to a bounded copy.
/// ENOTSUP and EOPNOTSUPP can be aliases on the selected platform.
pub(crate) fn copy_instead(errno:Option<i32>, unsupported:[i32;5], linux:bool, invalid:i32)
    -> (copy:bool)
    ensures copy == (errno is Some && (unsupported@.contains(errno->Some_0)
        || (linux && errno->Some_0 == invalid))),
{
    let Some(code) = errno else { return false; };
    proof {
        assert(unsupported@ =~= seq![unsupported[0], unsupported[1], unsupported[2],
            unsupported[3], unsupported[4]]);
    }
    code == unsupported[0] || code == unsupported[1] || code == unsupported[2]
        || code == unsupported[3] || code == unsupported[4] || (linux && code == invalid)
}

pub(crate) fn snapshot_content<H>(size:u64, length:u64, digest:&str, hash:H)
    -> (out:Result<(),String>)
    where H:FnOnce() -> Result<(String,u64),String>,
    requires size == length ==> hash.requires(()),
    ensures if size != length {
        out is Err && out->Err_0@ == "original input changed during bounded publication"@
    } else {
        exists|r:Result<(String,u64),String>| #[trigger] hash.ensures((),r) && match r {
            Err(e) => out == Err::<(),String>(e),
            Ok(pair) => if pair.0@ == digest@ && pair.1 == length { out is Ok }
                else { out is Err && out->Err_0@ == "original input changed during bounded publication"@ },
        }
    },
{
    if size != length {
        return Err("original input changed during bounded publication".to_string());
    }
    let observed = hash();
    assert(hash.ensures((),observed));
    let (actual,count) = observed?;
    original_content(&actual,count,digest,length,|| -> (n:Result<usize,String>)
        ensures n == Ok::<usize,String>(0), { Ok(0) })
}

/// Only enrolled originals have an identity that can protect a new reader.
pub(crate) fn protect_reuse<P>(checked:Result<Option<String>,String>, prefix:Option<&str>, protect:P)
    -> (out:Result<(),String>)
    where P:FnOnce(String) -> Result<(),String>,
    requires forall|name:String| checked is Ok && checked->Ok_0 is Some && prefix is Some
        && name@ == prefix->Some_0@ + ":"@ + checked->Ok_0->Some_0@
        ==> #[trigger] protect.requires((name,)),
    ensures match checked {
        Err(e) => out == Err::<(),String>(e),
        Ok(None) => out is Ok,
        Ok(Some(id)) => match prefix {
            None => out is Ok,
            Some(p) => exists|name:String| #[trigger] protect.ensures((name,),out)
                && name@ == p@ + ":"@ + id@,
        },
    },
{
    let Some(id) = checked? else { return Ok(()); };
    let Some(name) = creation_consumer(prefix,&id) else { return Ok(()); };
    protect(name)
}

/// Do not report completion after a failed write or sync, even for a snapshot.
pub(crate) fn finish_original<S,C>(written:Result<(),String>, sync:S, complete:C)
    -> (out:Result<(),String>)
    where S:FnOnce() -> Result<(),String>, C:FnOnce() -> Result<(),String>,
    requires written is Ok ==> sync.requires(()),
        written is Ok && sync.ensures((),Ok::<(),String>(())) ==> complete.requires(()),
    ensures match written {
        Err(e) => out == Err::<(),String>(e),
        Ok(()) => exists|s:Result<(),String>| #[trigger] sync.ensures((),s) && match s {
            Err(e) => out == Err::<(),String>(e),
            Ok(()) => complete.ensures((),out),
        },
    },
{
    sync_after(written,sync)?;
    complete()
}

pub(crate) fn reuse_original(actual:&str, count:u64, expected:&str, length:u64)
    -> (out:Result<(),String>)
    ensures out.is_ok() == (actual@ == expected@ && count == length),
        out is Err ==> out->Err_0@ == "addressed original bytes mismatch"@,
{
    if actual != expected || count != length {
        return Err("addressed original bytes mismatch".to_string());
    }
    Ok(())
}

/// Keep a pending report rooted until the fixed-slot owner settles it.
pub(crate) fn report_consumer(succeeded:bool) -> (prefix:&'static str)
    ensures prefix@ == if succeeded { "publication-recheck"@ } else { "report-recheck"@ },
{
    if succeeded { "publication-recheck" } else { "report-recheck" }
}

pub(crate) fn original_source(file:bool, size:u64, length:u64) -> (out:Result<(),String>)
    ensures out.is_ok() == (file && size == length),
        out is Err ==> out->Err_0@ == "original input must be regular and match declared length"@,
{
    if !file || size != length {
        return Err("original input must be regular and match declared length".to_string());
    }
    Ok(())
}

pub(crate) fn creation_parent(actual:&str, expected:&str) -> (out:Result<(),String>)
    ensures out.is_ok() == (actual@ == expected@),
        out is Err ==> out->Err_0@ == "creation parent identity changed; preserve output"@,
{
    if actual != expected {
        return Err("creation parent identity changed; preserve output".to_string());
    }
    Ok(())
}

/// Absence is the only filesystem result that permits the fallback.
/// Permission and other I/O failures must keep the intent in place.
pub(crate) fn at_destination<M,P,A>(observation:Result<Option<M>,String>, present:P, absent:A)
    -> (out:Result<(),String>)
    where P:FnOnce(M) -> Result<(),String>, A:FnOnce() -> Result<(),String>,
    requires observation is Ok && observation->Ok_0 is Some
            ==> present.requires((observation->Ok_0->Some_0,)),
        observation == Ok::<Option<M>,String>(None) ==> absent.requires(()),
    ensures match observation {
        Ok(Some(meta)) => present.ensures((meta,),out),
        Ok(None) => absent.ensures((),out),
        Err(e) => out == Err::<(),String>(e),
    },
{
    match observation? {
        Some(meta) => present(meta),
        None => absent(),
    }
}

/// Keep all three ledger fields intact on any recovery failure.
pub(crate) fn finish_creation<T,C,F>(checked:Result<(),String>, value:&mut T,
    phase:&mut String, intent:&mut Option<C>, interrupted:F) -> (out:Result<(),String>)
    where F:FnOnce(&T) -> T,
    requires checked is Ok ==> interrupted.requires((&*old(value),)),
    ensures out == checked,
        if checked is Ok {
            interrupted.ensures((&*old(value),),*final(value)) && final(phase)@ == "sealing"@
                && *final(intent) is None
        } else {
            *final(value) == *old(value) && *final(phase) == *old(phase)
                && *final(intent) == *old(intent)
        },
{
    checked?;
    let next = interrupted(value);
    accounting::begin(value,phase,Some(next));
    *intent = None;
    Ok(())
}

/// Both resumption and ordinary recovery accept only an empty slot of the
/// intended type. Reading a directory can fail and must precede identity I/O.
pub(crate) fn empty_stage<D>(tree:bool, dir:bool, file:bool, size:u64, read:D)
    -> (out:Result<bool,String>)
    where D:FnOnce() -> Result<bool,String>,
    requires tree && dir ==> read.requires(()),
    ensures if tree && dir { read.ensures((),out) }
        else { out == Ok::<bool,String>(!tree && file && size == 0) },
{
    if tree && dir { read() } else { Ok(!tree && file && size == 0) }
}

pub(crate) fn creation_stage<I>(empty:Result<bool,String>, bound:bool, same:I)
    -> (out:Result<(),String>)
    where I:FnOnce() -> Result<bool,String>,
    requires empty == Ok::<bool,String>(true) && bound ==> same.requires(()),
    ensures match empty {
        Err(e) => out == Err::<(),String>(e),
        Ok(false) => out is Err && out->Err_0@ ==
            "creation staging identity/content changed; preserve original"@,
        Ok(true) => if bound {
            exists|r:Result<bool,String>| #[trigger] same.ensures((),r) && match r {
                Err(e) => out == Err::<(),String>(e),
                Ok(true) => out is Ok,
                Ok(false) => out is Err && out->Err_0@ ==
                    "creation staging identity/content changed; preserve original"@,
            }
        } else { out is Ok },
    },
{
    if empty? {
        if !bound { return Ok(()); }
        let r = same();
        assert(same.ensures((),r));
        if r? { return Ok(()); }
    }
    Err("creation staging identity/content changed; preserve original".to_string())
}

/// A lookup may report absence. A resumption always needs one exact ID.
pub(crate) fn recovery_id(ids:&[String], resume:bool) -> (out:Result<&String,String>)
    ensures if ids.len() == 1 { out == Ok::<&String,String>(&ids@[0]) }
        else { out is Err && out->Err_0@ == if resume {
            "creation recovery requires exactly one original"@
        } else { "expected one rooted original"@ } },
{
    if ids.len() == 1 { return Ok(&ids[0]); }
    Err(if resume { "creation recovery requires exactly one original" }
        else { "expected one rooted original" }.to_string())
}

/// Only the original domain can resume its own unfinished directory.
pub(crate) fn resumable_directory(tree:bool, intent:bool, phase:&str) -> (out:Result<(),String>)
    ensures out.is_ok() == (tree && intent &&
        (phase@ == "reserving"@ || phase@ == "creating"@)),
        out is Err ==> out->Err_0@ == "original is not an interrupted directory creation"@,
{
    if !tree || !intent || (phase != "reserving" && phase != "creating") {
        return Err("original is not an interrupted directory creation".to_string());
    }
    Ok(())
}

/// Reject a path separator before consulting the clock or allocating a sequence number.
pub(crate) fn address_parts(prefix:&[u8], suffix:&[u8]) -> (out:Result<(),String>)
    ensures out.is_ok() == (!prefix@.contains(b'/') && !suffix@.contains(b'/')),
        out is Err ==> out->Err_0@ == "output address prefix/suffix"@,
{
    if prefix.contains(&b'/') || suffix.contains(&b'/') {
        return Err("output address prefix/suffix".to_string());
    }
    Ok(())
}

pub(crate) fn creation_roots(producer:&str, path:&str) -> (roots:Vec<String>)
    ensures if producer@ == "lifecycle-original"@ {
        roots.len() == 1 && roots@[0]@ == "recovery:"@ + path@
    } else { roots.len() == 0 },
{
    let mut roots = Vec::new();
    if producer == "lifecycle-original" {
        let mut role = "recovery:".to_string();
        role.push_str(path);
        roots.push(role);
    }
    roots
}

pub(crate) fn adopted<T,O,A,L>(publication: Option<T>, bounded: A, legacy: L)
    -> (out: Result<O,String>)
    where A: FnOnce(T) -> Result<O,String>, L: FnOnce() -> Result<O,String>,
    requires publication is Some ==> bounded.requires((publication->Some_0,)),
        publication is None ==> legacy.requires(()),
    ensures match publication {
        Some(p) => bounded.ensures((p,),out),
        None => legacy.ensures((),out),
    },
{
    match publication { Some(p) => bounded(p), None => legacy() }
}

/// A rejected metadata record must never truncate the recovery slot.
pub(crate) fn write_metadata<W>(bytes:u64, limit:u64, replace:W)
    -> (out: Result<(),String>)
    where W: FnOnce() -> Result<(),String>,
    requires bytes <= limit ==> replace.requires(()),
    ensures if bytes > limit {
        out is Err && out->Err_0@ == "retention metadata bound; preserve outputs"@
    } else { replace.ensures((),out) },
{
    if bytes > limit {
        return Err("retention metadata bound; preserve outputs".to_string());
    }
    replace()
}

/// A probe error never authorizes creation unless it reports a missing slot.
pub(crate) fn replacement_slot<E,F>(probe:Result<(bool,bool),(bool,E)>, changed:F)
    -> (out: Result<(),E>)
    where F: FnOnce() -> E,
    requires probe is Ok && (!probe->Ok_0.0 || probe->Ok_0.1) ==> changed.requires(()),
    ensures match probe {
        Ok((file,link)) => if file && !link { out is Ok }
            else { out is Err && changed.ensures((),out->Err_0) },
        Err((missing,e)) => if missing { out is Ok } else { out == Err::<(),E>(e) },
    },
{
    match probe {
        Ok((file,link)) => if file && !link { Ok(()) } else { Err(changed()) },
        Err((true,_)) => Ok(()),
        Err((false,e)) => Err(e),
    }
}

/// Open only the admitted destination. Failed writes cannot reach sync.
pub(crate) fn write_reserved<P,F,E,O,W,S>(path: Result<P,E>, open: O, write: W, sync: S)
    -> (out: Result<(),E>)
    where O: FnOnce(P) -> Result<F,E>, W: FnOnce(F) -> Result<F,E>,
        S: FnOnce(F) -> Result<(),E>,
    requires path is Ok ==> open.requires((path->Ok_0,)),
        forall|file:F| path is Ok && #[trigger] open.ensures((path->Ok_0,),Ok::<F,E>(file))
            ==> write.requires((file,)),
        forall|file:F, data:F| path is Ok && #[trigger] open.ensures((path->Ok_0,),Ok::<F,E>(file))
            && #[trigger] write.ensures((file,),Ok::<F,E>(data)) ==> sync.requires((data,)),
    ensures match path {
        Err(e) => out == Err::<(),E>(e),
        Ok(p) => exists|opened:Result<F,E>| #[trigger] open.ensures((p,),opened)
            && match opened {
                Err(e) => out == Err::<(),E>(e),
                Ok(file) => exists|written:Result<F,E>| #[trigger] write.ensures((file,),written)
                    && match written {
                        Err(e) => out == Err::<(),E>(e),
                        Ok(data) => sync.ensures((data,),out),
                    },
            },
    },
{
    let p = path?;
    let opened = open(p);
    assert(open.ensures((p,),opened));
    let file = opened?;
    let written = write(file);
    assert(write.ensures((file,),written));
    sync(written?)
}

/// Keep the capability alive through both transfers, including failed accounting.
pub(crate) fn handoff<P,R,A,D,N>(publication: P, remembered: Result<(),String>, account: A, release: D, notify: N)
    -> (out: Result<(),String>)
    where A: FnOnce(&P) -> Result<(u64,usize),String>, D: FnOnce(P) -> R, N: FnOnce(R),
    requires remembered is Ok ==> account.requires((&publication,)),
        forall|stats:(u64,usize)| remembered is Ok &&
            #[trigger] account.ensures((&publication,),Ok::<(u64,usize),String>(stats))
            ==> release.requires((publication,)),
        forall|root:R| #[trigger] release.ensures((publication,),root) ==> notify.requires((root,)),
    ensures match remembered {
        Err(e) => out == Err::<(),String>(e),
        Ok(()) => exists|record:Result<(u64,usize),String>|
            #[trigger] account.ensures((&publication,),record) && match record {
                Err(e) => out == Err::<(),String>(e),
                Ok(_) => out is Ok && exists|root:R| #[trigger] release.ensures((publication,),root)
                    && notify.ensures((root,),()),
            },
    },
{
    remembered?;
    let record = account(&publication);
    assert(account.ensures((&publication,),record));
    record?;
    let root = release(publication);
    assert(release.ensures((publication,),root));
    notify(root);
    Ok(())
}

pub(crate) fn keep_seconds(ordinary: u64, diagnostic: bool, minimum: u64) -> (keep: u64)
    ensures keep == if diagnostic && minimum > ordinary { minimum } else { ordinary },
{
    if diagnostic { ordinary.max(minimum) } else { ordinary }
}

pub(crate) fn deadline(elapsed_millis: u128, limit_millis: u64) -> (exhausted: bool)
    ensures exhausted == (elapsed_millis >= limit_millis),
{
    elapsed_millis >= limit_millis as u128
}

pub enum Finish<'a> {
    Ordinary, Diagnostic, Sealed, Release(&'a str),
}

pub(crate) fn completion<'a>(mode: Finish<'a>, ordinary: u64, diagnostic: u64)
    -> (out: (u64,Option<&'a str>,bool))
    ensures match mode {
        Finish::Ordinary => out == (ordinary,None::<&str>,false),
        Finish::Diagnostic => out == (if ordinary < diagnostic { diagnostic } else { ordinary },None::<&str>,false),
        Finish::Sealed => out == (ordinary,None::<&str>,true),
        Finish::Release(name) => out == (ordinary,Some(name),false),
    },
{
    let keep = keep_seconds(ordinary, matches!(mode, Finish::Diagnostic), diagnostic);
    match mode {
        Finish::Release(name) => (keep,Some(name),false),
        Finish::Sealed => (keep,None,true),
        _ => (keep,None,false),
    }
}

pub(crate) fn transfer<T,M,F>(stable: Result<(),String>, snapshot: M, protect: F)
    -> (out: Result<T,String>)
    where M: FnOnce() -> T, F: FnOnce(&T) -> Result<(),String>,
    requires stable is Ok ==> snapshot.requires(()),
        forall|item:T| #[trigger] snapshot.ensures((),item) ==> protect.requires((&item,)),
    ensures match stable {
        Err(e) => out == Err::<T,String>(e),
        Ok(()) => exists|item:T, result:Result<(),String>|
            #[trigger] snapshot.ensures((),item) && #[trigger] protect.ensures((&item,),result)
            && match result {
                Err(e) => out == Err::<T,String>(e),
                Ok(()) => out == Ok::<T,String>(item),
            },
    },
{
    stable?;
    let item = snapshot();
    assert(snapshot.ensures((),item));
    let result = protect(&item);
    assert(protect.ensures((&item,),result));
    result?;
    Ok(item)
}

pub(crate) fn create_after_parent<P,R,C>(parent: Result<(),String>, reserve: R, create: C)
    -> (out: Result<(),String>)
    where R: FnOnce() -> Result<P,String>, C: FnOnce(P) -> Result<(),String>,
    requires parent is Ok ==> reserve.requires(()),
        forall|p:P| create.requires((p,)),
    ensures match parent {
        Err(e) => out == Err::<(),String>(e),
        Ok(()) => exists|p:Result<P,String>| #[trigger] reserve.ensures((),p) && match p {
            Err(e) => out == Err::<(),String>(e),
            Ok(path) => create.ensures((path,),out),
        },
    },
{
    parent?;
    let path = reserve();
    assert(reserve.ensures((),path));
    create(path?)
}
/// Keep the acquired value alive until the dependent operation finishes. In
/// particular, a successful empty lease still requires the inventory recheck.
pub(crate) fn held<T,F>(acquired: Result<T,String>, effect: F) -> (out: Result<T,String>)
    where F: FnOnce(&T) -> Result<(),String>,
    requires acquired is Ok ==> effect.requires((&acquired->Ok_0,)),
    ensures match acquired {
        Err(e) => out == Err::<T,String>(e),
        Ok(value) => exists|status:Result<(),String>| #[trigger] effect.ensures((&value,),status)
            && match status {
                Err(e) => out == Err::<T,String>(e),
                Ok(()) => out == Ok::<T,String>(value),
            },
    },
{
    let value = acquired?;
    let status = effect(&value);
    assert(effect.ensures((&value,),status));
    status?;
    Ok(value)
}

pub(crate) fn claim_slot<T,L,A,G>(path: Result<(),String>, adopt: A, lock: G)
    -> (out: Result<Option<L>,String>)
    where A: FnOnce() -> Result<Option<T>,String>, G: FnOnce(T) -> Result<L,String>,
    requires path is Ok ==> adopt.requires(()),
        forall|t:T| path is Ok && #[trigger] adopt.ensures((),Ok::<Option<T>,String>(Some(t)))
            ==> lock.requires((t,)),
    ensures match path {
        Err(e) => out == Err::<Option<L>,String>(e),
        Ok(()) => exists|inventory:Result<Option<T>,String>| #[trigger] adopt.ensures((),inventory)
            && match inventory {
                Err(e) => out == Err::<Option<L>,String>(e),
                Ok(None) => out == Ok::<Option<L>,String>(None),
                Ok(Some(t)) => exists|lease:Result<L,String>| #[trigger] lock.ensures((t,),lease)
                    && match lease {
                        Err(e) => out == Err::<Option<L>,String>(e),
                        Ok(l) => out == Ok::<Option<L>,String>(Some(l)),
                    },
            },
    },
{
    path?;
    let inventory = adopt();
    assert(adopt.ensures((),inventory));
    let Some(t) = inventory? else { return Ok(None); };
    let lease = lock(t);
    assert(lock.ensures((t,),lease));
    Ok(Some(lease?))
}

pub(crate) enum ReportRoot { Current, Delivery, Diagnostic, Publication }

pub(crate) fn report_root(kind: ReportRoot, id: &str) -> (name: String)
    ensures name@ == (match kind {
        ReportRoot::Current => "current-report:"@,
        ReportRoot::Delivery => "native-delivery:"@,
        ReportRoot::Diagnostic => "consumer:report-recheck:"@,
        ReportRoot::Publication => "consumer:publication-recheck:"@,
    }) + id@,
{
    let mut name = match kind {
        ReportRoot::Current => "current-report:",
        ReportRoot::Delivery => "native-delivery:",
        ReportRoot::Diagnostic => "consumer:report-recheck:",
        ReportRoot::Publication => "consumer:publication-recheck:",
    }.to_string();
    name.push_str(id);
    name
}

pub(crate) fn slot_role<H>(slot: &[u8], hash: H) -> (role: String)
    where H: FnOnce(&[u8]) -> String,
    requires hash.requires((slot,)),
    ensures exists|digest:String| #[trigger] hash.ensures((slot,),digest)
        && role@ == "current-report:"@ + digest@,
{
    let digest = hash(slot);
    assert(hash.ensures((slot,),digest));
    report_root(ReportRoot::Current,&digest)
}

/// Extend the slot before publishing, without replacing the prior generation.
/// Only the optional delivery root points to the new original alone.
pub(crate) fn stage_report<E,D>(edges: Result<(),String>, original: &str, pending: Option<&str>,
    extend: E, deliver: D) -> (out: Result<(),String>)
    where E: FnOnce(&str) -> Result<(),String>, D: FnOnce(String,&str) -> Result<(),String>,
    requires edges is Ok ==> extend.requires((original,)),
        forall|role:String| edges is Ok && extend.ensures((original,),Ok::<(),String>(()))
            && pending is Some && role@ == "native-delivery:"@ + pending->Some_0@
            ==> deliver.requires((role,original)),
    ensures match edges {
        Err(e) => out == Err::<(),String>(e),
        Ok(()) => exists|next:Result<(),String>| #[trigger] extend.ensures((original,),next)
            && match next {
                Err(e) => out == Err::<(),String>(e),
                Ok(()) => match pending {
                    None => out is Ok,
                    Some(id) => exists|role:String| role@ == "native-delivery:"@ + id@
                        && #[trigger] deliver.ensures((role,original),out),
                },
            },
    },
{
    edges?;
    let next = extend(original);
    assert(extend.ensures((original,),next));
    next?;
    if let Some(id) = pending {
        return deliver(report_root(ReportRoot::Delivery,id),original);
    }
    Ok(())
}

/// Only an original in a terminal or sealing phase can surrender a diagnostic
/// recheck. An unrelated row must still surrender its publication recheck.
pub(crate) fn settle_row<K,R,P>(path: &str, original: &str, phase: &str, rooted: bool,
    succeeded: bool, keep: K, release: R, finish: P) -> (out: Result<(),String>)
    where K: FnOnce() -> Result<(),String>, R: FnOnce() -> Result<(),String>,
          P: FnOnce() -> Result<(),String>,
    requires ({
        let hit = path@ == original@ && (phase@ == "released"@ || phase@ == "sealing"@) && rooted;
        &&& hit && !succeeded ==> keep.requires(())
        &&& hit && (succeeded || keep.ensures((),Ok::<(),String>(()))) ==> release.requires(())
        &&& !hit || ((succeeded || keep.ensures((),Ok::<(),String>(())))
            && release.ensures((),Ok::<(),String>(()))) ==> finish.requires(())
    }),
    ensures if path@ == original@ && (phase@ == "released"@ || phase@ == "sealing"@) && rooted {
        ||| !succeeded && out is Err && keep.ensures((),out)
        ||| (succeeded || keep.ensures((),Ok::<(),String>(())))
            && ((out is Err && release.ensures((),out))
                || (release.ensures((),Ok::<(),String>(())) && finish.ensures((),out)))
    } else { finish.ensures((),out) },
{
    if path == original && (phase == "released" || phase == "sealing") && rooted {
        if !succeeded { keep()?; }
        release()?;
    }
    finish()
}

pub(crate) fn delivery_identity<F>(artifact: u64, valid: F) -> (out: Result<(),String>)
    where F: FnOnce() -> bool,
    requires artifact != 0 ==> valid.requires(()),
    ensures if artifact == 0 { out is Err } else { valid.ensures((),out.is_ok()) },
        out is Err ==> out->Err_0@ == "native artifact delivery identity missing"@,
{
    if artifact == 0 || !valid() {
        return Err("native artifact delivery identity missing".to_string());
    }
    Ok(())
}

pub(crate) fn checked_report<T,F>(actual: &str, expected: &str, decode: F)
    -> (out: Result<T,String>)
    where F: FnOnce() -> Result<T,String>,
    requires actual@ == expected@ ==> decode.requires(()),
    ensures if actual@ != expected@ {
        out is Err && out->Err_0@ == "native delivery report digest differs"@
    } else { decode.ensures((),out) },
{
    if actual != expected { return Err("native delivery report digest differs".to_string()); }
    decode()
}

pub(crate) fn delivery_role(nested: Option<&str>, direct: Option<&str>) -> (out: Result<String,String>)
    ensures match nested {
        Some(id) => out is Ok && out->Ok_0@ == "native-delivery:"@ + id@,
        None => match direct {
            Some(id) => out is Ok && out->Ok_0@ == "native-delivery:"@ + id@,
            None => out is Err && out->Err_0@ == "native delivery request identity"@,
        },
    },
{
    let id = match nested {
        Some(id) => id,
        None => match direct {
            Some(id) => id,
            None => return Err("native delivery request identity".to_string()),
        },
    };
    Ok(report_root(ReportRoot::Delivery,id))
}

pub(crate) fn delivery_member<'a,T>(members: Option<&[String]>, output: Option<(&'a T,&str)>)
    -> (out: Result<&'a T,String>)
    ensures match output {
        None => out is Err && out->Err_0@ == "native delivery output not enrolled"@,
        Some((row,id)) => if members matches Some(xs) && xs.len() == 1 && xs@[0]@ == id@ {
            out == Ok::<&T,String>(row)
        } else { out is Err && out->Err_0@ == "native delivery root differs or already released"@ },
    },
{
    let Some((row,id)) = output else { return Err("native delivery output not enrolled".to_string()); };
    if accounting::sole_member(members,id).is_err() {
        return Err("native delivery root differs or already released".to_string());
    }
    Ok(row)
}
}

#[cfg(not(verus_keep_ghost))]
use super::{
    Consumer, Inventory, Lease, OriginalIdentity, Publication, Value, decode, identity, json,
    no_symlink_parents, read_guard, sha256,
};
#[cfg(not(verus_keep_ghost))]
use std::{
    fs,
    io::{Read, Write},
    path::{Path, PathBuf},
    time::Instant,
};

#[cfg(not(verus_keep_ghost))]
impl Publication {
    // verus-boundary 9c8ae5f032636a1d5ed734bd474003db0ca5322b0d17baaf92a7a989364c6822 OS path resolution, live lease and Cell access for charge, authorize and destination. Canonicalization and identity observations are trusted.
    pub(crate) fn write_destination(&self, path: &Path, length: u64) -> Result<PathBuf, String> {
        let next = charge(
            self.written.get(),
            length,
            self.written_nodes.get(),
            self.inventory.policy.max_manifest_nodes,
            self.byte_limit(),
            || self.lease.stable(),
        );
        authorize(
            next,
            || {
                self.inventory
                    .stable(&self.lease)
                    .map(|()| !self.identity.borrow().is_empty())
            },
            |(total, nodes)| {
                let physical = fs::canonicalize(path.parent().ok_or("write parent")?)
                    .map_err(|e| e.to_string())?
                    .join(path.file_name().ok_or("write name")?);
                let relative = physical
                    .strip_prefix(&self.inventory.root)
                    .map_err(|_| "write outside adopted output")?
                    .to_str()
                    .ok_or("write path UTF8")?;
                destination(
                    self.tree,
                    &self.path,
                    relative,
                    || {
                        identity(&self.inventory.root.join(&self.path))
                            .map(|id| id == *self.identity.borrow())
                    },
                    || {
                        self.written.set(total);
                        self.written_nodes.set(nodes);
                        no_symlink_parents(&self.inventory.root, relative)
                    },
                )
            },
        )
    }
    /// Reserve bounded bytes before the process engine writes its output.
    // verus-boundary 8bd032a19a1f32fb7407c69234ab4ec8081666c0efafcc7a01622037fa12e59f Process engine adapter discards the admitted OS path from write_destination.
    pub fn reserve_external_file(&self, path: &Path, limit: u64) -> Result<(), String> {
        self.write_destination(path, limit).map(|_| ())
    }
    // verus-boundary 73bc760973432e4b154511d8a8f6b9f104fa841198af3dc9395836428000b354 Converts symlink_metadata and invokes filesystem calls. ensure_directory and create_after_parent gate recursion, reservation and creation.
    pub fn create_directory(&self, path: &Path) -> Result<(), String> {
        let probe = fs::symlink_metadata(path)
            .map(|m| m.is_dir())
            .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string()));
        ensure_directory(probe, || {
            create_after_parent(
                self.create_directory(path.parent().ok_or("fixture directory parent")?),
                || self.write_destination(path, 0),
                |path| fs::create_dir(path).map_err(|e| e.to_string()),
            )
        })
    }
    // verus-boundary 9b0b0c42c4afc9c9927a7f3e46764879adb0771f9f68da0552c4ec317e08ad31 Connects create_new, write_all and sync_all to write_reserved on a native handle.
    pub fn write_file(&self, path: &Path, bytes: &[u8]) -> Result<(), String> {
        write_reserved(
            self.write_destination(path, bytes.len() as u64),
            |p| {
                fs::OpenOptions::new()
                    .write(true)
                    .create_new(true)
                    .open(p)
                    .map_err(|e| e.to_string())
            },
            |mut file| {
                file.write_all(bytes)
                    .map(|()| file)
                    .map_err(|e| e.to_string())
            },
            |file| file.sync_all().map_err(|e| e.to_string()),
        )
    }
    // verus-boundary 8602bc02777c10b994c8127288cf93094f31280fef581cfcc7f75e7225fb0990 Bind the admitted destination, shared platform open, write and file sync to write_reserved.
    pub fn replace_file(&self, path: &Path, bytes: &[u8]) -> Result<(), String> {
        write_reserved(
            self.write_destination(path, bytes.len() as u64),
            |p| super::open_replacement(&p).map_err(|e| e.to_string()),
            |mut file| {
                file.write_all(bytes)
                    .map(|()| file)
                    .map_err(|e| e.to_string())
            },
            |file| file.sync_all().map_err(|e| e.to_string()),
        )
    }
    // verus-boundary 1c9b347c5b56eac6ebdbdf612fc778dfa420c6e5a9526437995edb8b709e33c6 Native source metadata, bounded stream and permission callbacks for regular, write_reserved, exact_copy and sync_after.
    pub fn copy_file(&self, input: &Path, destination: &Path) -> Result<(), String> {
        let mut input = fs::File::open(input).map_err(|e| e.to_string())?;
        let metadata = input.metadata().map_err(|e| e.to_string())?;
        let length = metadata.len();
        regular(metadata.is_file(), false, || {
            write_reserved(
                self.write_destination(destination, length),
                |p| {
                    fs::OpenOptions::new()
                        .write(true)
                        .create_new(true)
                        .open(p)
                        .map_err(|e| e.to_string())
                },
                |mut file| {
                    let copied = std::io::copy(&mut (&mut input).take(length), &mut file)
                        .map_err(|e| e.to_string());
                    exact_copy(copied, length, || {
                        input.read(&mut [0]).map_err(|e| e.to_string())
                    })
                    .map(|()| file)
                },
                |file| {
                    sync_after(
                        file.set_permissions(metadata.permissions())
                            .map_err(|e| e.to_string()),
                        || file.sync_all().map_err(|e| e.to_string()),
                    )
                },
            )
        })
    }
    /// Charge the directory entry and logical length before creating the link.
    // verus-boundary 78060a0c88cf066b348408af7dae0eb517ccd9ac668011e113eae5ce53d31864 Passes physical metadata to regular and the reserved OS destination to hard_link.
    pub fn hard_link_file(&self, input: &Path, destination: &Path) -> Result<(), String> {
        let metadata = fs::symlink_metadata(input).map_err(|e| e.to_string())?;
        regular(metadata.is_file(), true, || {
            let path = self.write_destination(destination, metadata.len())?;
            fs::hard_link(input, path).map_err(|e| e.to_string())
        })
    }
    /// An adopted producer checks this reservation before writing new output bytes.
    // verus-boundary 0bad63c3831423a08e8f7d6074a1d1b0f99754b61b88860cd775cd3c5bb3505c Reads the byte ceiling from the live publication capability.
    pub fn byte_limit(&self) -> u64 {
        self.byte_limit
    }
    // verus-boundary 6c388903fa4f0a4f5b972420b742625fbb3ca7079ac1c443d567735895593e3c Supplies the native lease result and ceiling to checked_length.
    pub fn check_length(&self, bytes: u64) -> Result<(), String> {
        checked_length(self.lease.stable(), bytes, self.byte_limit())
    }
    // verus-boundary d1b5bf0a50a2f9703b439311d3fbccc39dfc7375d4eaf2e398493a32bcd3f91d Borrows the inventory-assigned identifier from the native publication.
    pub fn id(&self) -> &str {
        &self.id
    }
    /// Transfer an explicitly named consumer before the producer capability ends.
    // verus-boundary d0d32dd9067e8c32ce16f05e7c3950d000ddd1b7f31bfec6ae996ae38fb6261e Provides the live lease, RefCell snapshot and inventory callback to transfer.
    pub fn protect_consumer(&self, consumer: &str) -> Result<OriginalIdentity, String> {
        let snapshot = || OriginalIdentity {
            id: self.id.clone(),
            path: self.path.clone(),
            identity: self.identity.borrow().clone(),
        };
        transfer(self.lease.stable(), snapshot, |item| {
            self.inventory
                .protect_consumer(consumer, std::slice::from_ref(item))
        })
    }
    /// A live producer accepts the caller's exact originals as dependencies.
    /// Its real capability protects the destination without a durable root
    /// that would otherwise survive an interrupted producer indefinitely.
    // verus-boundary 4cee1f16330f6c515ba1253cb8a1ab5ec201c715432aa7ea2dee373dce9fb1fe Binds transfer to the caller's native consumer and the live inventory destination.
    pub fn accept_consumer(&self, consumer: &Consumer) -> Result<(), String> {
        transfer(
            self.lease.stable(),
            || (),
            |_| {
                self.inventory
                    .transfer_consumer_to(consumer, &self.path, Some(self))
            },
        )
    }
    /// Keep producer status distinct from storage status; no synthetic success on interruption.
    // verus-boundary 6a70a1909e2fec95142a07e90941331f614247939416e593bf0848b66d3231ab Ordinary terminal API forwards the native JSON outcome to completion via complete_mode.
    pub fn complete(self, outcome: Value) -> Result<(), String> {
        self.complete_mode(outcome, Finish::Ordinary, || {})
    }
    /// Record the terminal outcome and its diagnostic expiry in the same publication.
    // verus-boundary ded9f8d8ffda0026382a9e311d0b6668ec72033d157d3b17e60a7aa718be28ec Diagnostic API passes its JSON outcome and Diagnostic tag to complete_mode.
    pub fn complete_diagnostic(self, outcome: Value) -> Result<(), String> {
        self.complete_mode(outcome, Finish::Diagnostic, || {})
    }
    /// Finish the caller's exact publication before a synchronous domain handoff.
    /// Persist each bounded sealing round under the original capability; do not
    /// poll maintenance, drop protection, or start a replacement publication.
    // verus-boundary c64d11b0ab9ade3550d8f4cde359e9d37d9f008dbad19a17fcdcaf086bec14ef Synchronous API passes the Sealed tag and native outcome to complete_mode.
    pub fn complete_sealed(self, outcome: Value) -> Result<(), String> {
        self.complete_mode(outcome, Finish::Sealed, || {})
    }
    /// Deterministic round exhaustion for the dedicated regression consumer.
    #[cfg(feature = "retention-test")]
    #[doc(hidden)]
    // verus-boundary 358b2dcb177579146feb686b3d4afcf62eba86a70ffb318a032e1d0c1e04ff6d Test feature injects the caller's round clock into real completion accounting.
    pub fn complete_sealed_with_round_budget(
        self,
        outcome: Value,
        mut exhausted: impl FnMut(usize) -> bool,
    ) -> Result<(), String> {
        let keep = self.inventory.keep_seconds(&self.initial.producer);
        self.complete_rounds(
            outcome,
            keep,
            None,
            true,
            || {},
            |_, steps| exhausted(steps),
        )
    }
    /// A joined producer can release its own publication consumer after the
    /// actual caller has taken custody. Unsettled or interrupted publication
    /// uses complete and preserves the repair handoff.
    // verus-boundary 82be7e28b563eec8f0ea0f4e0b4ad61731f3db4cef3b1922f9112d57c2885e0e Binds the caller's consumer name to the Release tag for complete_mode.
    pub fn complete_releasing_consumer(self, outcome: Value, consumer: &str) -> Result<(), String> {
        self.complete_mode(outcome, Finish::Release(consumer), || {})
    }
    /// Deterministic observation at the content-IO boundary for the dedicated
    /// regression consumer; it does not change the publication method.
    #[cfg(feature = "retention-test")]
    #[doc(hidden)]
    // verus-boundary bbd0998e0e66fa84c1fd9c067e968e17c89f446e44be41f726f7c4020f235fe3 Test feature supplies an I/O observer to ordinary completion.
    pub fn complete_observed(self, outcome: Value, observe: impl FnOnce()) -> Result<(), String> {
        self.complete_mode(outcome, Finish::Ordinary, observe)
    }
    // verus-boundary bb687b8872ca771060d297227aa77834053c11cb15d85317d9b6d63388d3faa1 Supplies inventory limits and a native monotonic clock to completion and deadline.
    fn complete_mode(
        self,
        outcome: Value,
        mode: Finish<'_>,
        observe: impl FnOnce(),
    ) -> Result<(), String> {
        let millis = self.inventory.policy.max_millis_per_round;
        let ordinary = self.inventory.keep_seconds(&self.initial.producer);
        let (keep, consumer, seal_all) = completion(
            mode,
            ordinary,
            self.inventory.policy.diagnostic_keep_seconds,
        );
        self.complete_rounds(outcome, keep, consumer, seal_all, observe, |began, _| {
            deadline(began.elapsed().as_millis(), millis)
        })
    }
    // verus-boundary 4432956560347eccb922385adbdd9d2239af10c5f2bf6d87d93d4862197cff4c Inventory, capability drop and maintenance signal callbacks for handoff. account_rounds remains a separate native operation.
    fn complete_rounds(
        self,
        outcome: Value,
        keep: u64,
        consumer: Option<&str>,
        seal_all: bool,
        observe: impl FnOnce(),
        exhausted: impl FnMut(Instant, usize) -> bool,
    ) -> Result<(), String> {
        // Returning a completed original hands its capability to any enclosing
        // caller before the producer closes. A nested caller may have no durable
        // root left after success, while its parent still needs its exact result.
        let remembered = self
            .inventory
            .remember_capability(&self.lease, super::Member::Output(&self.id));
        handoff(
            self,
            remembered,
            |publication| {
                publication.account_rounds(
                    Some((outcome, keep)),
                    consumer,
                    seal_all,
                    observe,
                    exhausted,
                )
            },
            |publication| {
                let root = publication.inventory.root.clone();
                drop(publication);
                root
            },
            |root| crate::maintenance_signal::announce_adopted(&root, "retention-complete"),
        )
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 4a30eb0e87e0449d681a1a0e56e5513aa8d019edc7f9bb2cc53f4ecd48ede054 Supplies publication copy and legacy OS copy callbacks to adopted.
pub fn copy_adopted(
    publication: Option<&Publication>,
    input: &Path,
    output: &Path,
) -> Result<(), String> {
    adopted(
        publication,
        |p| p.copy_file(input, output),
        || {
            fs::copy(input, output)
                .map(|_| ())
                .map_err(|e| e.to_string())
        },
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary afdc0ed3522affdb9f89a1f3ffb59734473715bf1875f9c684a81678105ee4f9 Supplies publication write and legacy OS write callbacks to adopted.
pub fn write_adopted(
    publication: Option<&Publication>,
    output: &Path,
    bytes: &[u8],
) -> Result<(), String> {
    adopted(
        publication,
        |p| p.write_file(output, bytes),
        || fs::write(output, bytes).map_err(|e| e.to_string()),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 00a28bf3476165803e8581ccb770053eaf355552ccfb7e8517757b5c6528e08d Supplies publication directory and legacy filesystem callbacks to adopted.
pub fn directory_adopted(publication: Option<&Publication>, output: &Path) -> Result<(), String> {
    adopted(
        publication,
        |p| p.create_directory(output),
        || fs::create_dir_all(output).map_err(|e| e.to_string()),
    )
}

/// Commit the dependency edges and extend the fixed slot before publishing.
/// Keep the publisher capability through the caller's pointer replacement.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 08cf758b4488727f89e6405fc853d7829f9e5f3e749cef1449b4bd665f7d46c2 Passes the slot capability and the inventory recheck to held; capability lifetime depends on the native lease.
pub fn reference_report(
    root: &Path,
    slot: &str,
    original: &str,
    originals: &[String],
    pending_native: Option<&str>,
) -> Result<Option<Lease>, String> {
    held(report_slot(root, slot), |_| {
        reference_report_held(root, slot, original, originals, pending_native)
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 81bf5d8a6f11019dffbf67543d039ad47b054b46d931703a201465f6c7a560a4 Supplies relative-path validation, inventory opening and the slot gate to claim_slot.
pub(crate) fn report_slot(root: &Path, slot: &str) -> Result<Option<Lease>, String> {
    claim_slot(
        crate::relative_path(slot),
        || Inventory::adopted(root),
        |inventory| inventory.address_gate("slot", slot),
    )
}

/// The caller holds report_slot through intent creation, publication and settlement.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 92e5a6969d9ee612b3892bc0dac949e77eabecce30c79961e93c2b7021e792c4 Binds adopted and stage_report to dependency insertion, slot extension and single-path delivery in the inventory.
pub(crate) fn reference_report_held(
    root: &Path,
    slot: &str,
    original: &str,
    originals: &[String],
    pending_native: Option<&str>,
) -> Result<(), String> {
    adopted(
        Inventory::adopted(root)?,
        |inventory| {
            stage_report(
                inventory.dependencies_paths(original, originals),
                original,
                pending_native,
                |path| inventory.extend_reference_path(&current_report_role(slot), path),
                |role, path| inventory.reference_paths(&role, &[path.into()]),
            )
        },
        || Ok(()),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ef6fa4cdf72cb70c237427fcb4c3eecc2edad59e9a8cce1bda7d8cbc887ac390 Supplies the native SHA-256 implementation for the slot bytes in slot_role.
pub fn current_report_role(slot: &str) -> String {
    slot_role(slot.as_bytes(), sha256)
}

/// Only after the pointer is durable may the old slot membership be replaced.
#[cfg(not(verus_keep_ghost))]
// verus-boundary d309ba89333ece9fd2c33d2ed0ee3dc84d1b5f5ac00947a80eb3ccb1f0bc6607 Connects inventory and gate lifetime to adopted, sync_after and check_rows; settle_row governs retention and release on each observation.
pub fn settle_report(root: &Path, slot: &str, original: &str) -> Result<(), String> {
    use super::manifest::seal_policy::check_rows;
    adopted(
        Inventory::adopted(root)?,
        |inventory| {
            sync_after(
                inventory.reference_paths(&current_report_role(slot), &[original.into()]),
                || {
                    let gate = inventory.addressed_gate(
                        &[],
                        &[original.into()],
                        &[],
                        None,
                        false,
                        true,
                    )?;
                    let ledger = inventory.load(&gate)?;
                    // Rechecking a row can take the same gate again.
                    drop(gate);
                    check_rows(&ledger.outputs, (), |(), output| {
                        let diagnostic = report_root(ReportRoot::Diagnostic, &output.id);
                        settle_row(
                            &output.path,
                            original,
                            &output.phase,
                            ledger.roots.contains_key(&diagnostic),
                            output.outcome["exit_code"] == 0,
                            || inventory.retain_diagnostic_path(&output.path),
                            || inventory.reference(&diagnostic, &[]),
                            || {
                                inventory.reference(
                                    &report_root(ReportRoot::Publication, &output.id),
                                    &[],
                                )
                            },
                        )
                    })
                },
            )
        },
        || Ok(()),
    )
}

#[cfg(not(verus_keep_ghost))]
impl Inventory {
    // verus-boundary 3ae450e4f2f9a11d585730e5aac9e5924188f6746e5d9f392dfd259393639f1c Binds file, JSON and ledger I/O to delivery_identity, checked_report, delivery_role, first_match, delivery_member, summary_excess and held.
    pub fn acknowledge_delivery(
        &self,
        path: &str,
        digest: &str,
        artifact_id: u64,
        artifact_digest: &str,
    ) -> Result<Value, String> {
        use super::manifest::seal_policy::{first_match, summary_excess};
        delivery_identity(artifact_id, || crate::wire::is_digest(artifact_digest))?;
        let _original = read_guard(&self.root, path)?;
        let raw = fs::read(no_symlink_parents(&self.root, path)?).map_err(|e| e.to_string())?;
        let report: Value = checked_report(&sha256(&raw), digest, || decode(&raw))?;
        let role = delivery_role(
            report["request"]["request_id"].as_str(),
            report["request_id"].as_str(),
        )?;
        let gate = self.addressed_gate(&[], &[path.into()], &[role.clone()], None, false, true)?;
        let mut ledger = self.load(&gate)?;
        let output = first_match(&ledger.outputs, |o| o.path == path).map(|i| &ledger.outputs[i]);
        let member = delivery_member(
            ledger.roots.get(&role).map(Vec::as_slice),
            output.map(|o| (o, o.id.as_str())),
        )?;
        let receipt = json!({
            "schema": "chrono-native-delivery/v1", "report": path, "report_sha256": digest,
            "artifact_id": artifact_id, "artifact_digest": artifact_digest,
            "original_outcome": member.outcome, "effects": "delivery-root-release-only",
            "completion": "not-established"
        });
        held(Ok(receipt), |acknowledgement| {
            ledger.roots.remove(&role);
            ledger.summaries.push(acknowledgement.clone());
            let excess = summary_excess(ledger.summaries.len(), self.policy.max_summaries);
            ledger.summaries.drain(..excess);
            self.save(&ledger, &gate)
        })
    }
}
