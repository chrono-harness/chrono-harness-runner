//! Admission and handoff of a retained original's read capability.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

pub(crate) fn if_enrolled<T,L,F>(row:Option<T>, read:F) -> (out:Result<Option<L>,String>)
    where F:FnOnce(T) -> Result<Option<L>,String>,
    requires row is Some ==> read.requires((row->Some_0,)),
    ensures match row {
        None => out == Ok::<Option<L>,String>(None),
        Some(r) => read.ensures((r,),out),
    },
{
    match row { Some(r) => read(r), None => Ok(None) }
}

pub(crate) fn read_time<C>(phase:&str, clock:C) -> (out:Result<u64,String>)
    where C:FnOnce() -> Result<u64,String>,
    requires phase@ != "disposing"@ ==> clock.requires(()),
    ensures if phase@ == "disposing"@ {
        out is Err && out->Err_0@ == "original evidence unavailable: disposal has started"@
    } else { clock.ensures((),out) },
{
    if phase == "disposing" {
        return Err("original evidence unavailable: disposal has started".to_string());
    }
    clock()
}

pub open spec fn expired(window:Option<(Option<u64>,u64)>, at:u64) -> bool {
    window is Some && window->Some_0.0 is Some
        && window->Some_0.0->Some_0 <= at && window->Some_0.1 <= at
}

/// Only an existing consumer can recover after expiry. A missing birth or a
/// clock earlier than birth must still pass ordinary admission.
pub(crate) fn read_route<'a,G,L,R,A>(gate:G, consumer:Option<&'a str>,
    window:Option<(Option<u64>,u64)>, at:u64, recover:R, ordinary:A) -> (out:Result<L,String>)
    where R:FnOnce(G,&'a str) -> Result<L,String>, A:FnOnce(G,u64) -> Result<L,String>,
    requires consumer is Some && expired(window,at) ==> recover.requires((gate,consumer->Some_0)),
        consumer is None || !expired(window,at) ==> ordinary.requires((gate,at)),
    ensures if consumer is Some && expired(window,at) {
        recover.ensures((gate,consumer->Some_0),out)
    } else { ordinary.ensures((gate,at),out) },
{
    if let (Some(owner),Some((Some(created),deadline))) = (consumer,window) {
        if created <= at && deadline <= at { return recover(gate,owner); }
    }
    ordinary(gate,at)
}

#[verifier::prophetic]
pub open spec fn handed_off<G,L,V,R>(gate:G, lease:L, validate:V, remember:R,
    out:Result<L,String>) -> bool
    where V:FnOnce(G) -> Result<(),String>, R:FnOnce(&L) -> Result<(),String>,
{
    (out is Err && validate.ensures((gate,),Err(out->Err_0)))
    || (validate.ensures((gate,),Ok(())) &&
        match out {
            Err(e) => remember.ensures((&lease,),Err(e)),
            Ok(l) => l == lease && remember.ensures((&lease,),Ok(())),
        })
}

/// The gate is consumed by validation. Forward the lease only after it returns.
pub(crate) fn guarded_lease<G,L,Q,V,R>(gate:G, admitted:Result<(),String>, busy:&str,
    acquire:Q, validate:V, remember:R) -> (out:Result<L,String>)
    where Q:FnOnce() -> Result<Option<L>,String>, V:FnOnce(G) -> Result<(),String>,
        R:FnOnce(&L) -> Result<(),String>,
    requires admitted is Ok ==> acquire.requires(()),
        admitted is Ok ==> validate.requires((gate,)),
        admitted is Ok ==> forall|l:&L| remember.requires((l,)),
    ensures match admitted {
        Err(e) => out == Err::<L,String>(e),
        Ok(()) => exists|seen:Result<Option<L>,String>| #[trigger] acquire.ensures((),seen)
            && match seen {
                Err(e) => out == Err::<L,String>(e),
                Ok(None) => out is Err && out->Err_0@ == busy@,
                Ok(Some(lease)) => handed_off(gate,lease,validate,remember,out),
            },
    },
{
    admitted?;
    let seen = acquire();
    assert(acquire.ensures((),seen));
    let Some(lease) = seen? else { return Err(busy.to_string()); };
    let checked = validate(gate);
    assert(validate.ensures((gate,),checked));
    checked?;
    let saved = remember(&lease);
    assert(remember.ensures((&lease,),saved));
    saved?;
    Ok(lease)
}

pub(crate) fn member_phase(phase:&str) -> (out:Result<bool,String>)
    ensures if phase@ == "disposing"@ {
        out is Err && out->Err_0@ == "collected original disposal has started"@
    } else { out == Ok::<bool,String>(phase@ == "sealing"@ || phase@ == "released"@) },
{
    if phase == "disposing" { return Err("collected original disposal has started".to_string()); }
    Ok(phase == "sealing" || phase == "released")
}

pub(crate) fn completed<T,F>(ready:Result<bool,String>, collect:F) -> (out:Result<Option<T>,String>)
    where F:FnOnce() -> Result<T,String>,
    requires ready == Ok::<bool,String>(true) ==> collect.requires(()),
    ensures match ready {
        Err(e) => out == Err::<Option<T>,String>(e),
        Ok(false) => out == Ok::<Option<T>,String>(None),
        Ok(true) => match out {
            Err(e) => collect.ensures((),Err(e)),
            Ok(v) => v is Some && collect.ensures((),Ok(v->Some_0)),
        },
    },
{
    if !ready? { return Ok(None); }
    Ok(Some(collect()?))
}

pub(crate) fn tree_identity(actual:&str, expected:&str) -> (out:Result<(),String>)
    ensures out.is_ok() == (actual@ == expected@),
        out is Err ==> out->Err_0@ == "collected tree identity changed"@,
{
    if actual != expected { return Err("collected tree identity changed".to_string()); }
    Ok(())
}

pub(crate) fn check_member<T,F,V>(directory:bool, sealed:bool, lookup:F, validate:V)
    -> (out:Result<(),String>)
    where F:FnOnce() -> Option<T>, V:FnOnce(T) -> Result<(),String>,
    requires !directory && sealed ==> lookup.requires(()),
        !directory && sealed ==> forall|t:T| validate.requires((t,)),
    ensures if directory { out is Err && out->Err_0@ == "collected original must be a regular file"@ }
        else if !sealed { out is Ok }
        else { exists|row:Option<T>| #[trigger] lookup.ensures((),row) && match row {
            None => out is Err && out->Err_0@ == "collected original missing from sealed tree"@,
            Some(t) => validate.ensures((t,),out),
        } },
{
    if directory { return Err("collected original must be a regular file".to_string()); }
    if !sealed { return Ok(()); }
    let row = lookup();
    assert(lookup.ensures((),row));
    let Some(t) = row else { return Err("collected original missing from sealed tree".to_string()); };
    validate(t)
}

/// A completed read or newly created scope is usable only after its final check.
pub(crate) fn confirmed<T,V>(result:Result<T,String>, verify:V) -> (out:Result<T,String>)
    where V:FnOnce(&T) -> Result<(),String>,
    requires result is Ok ==> verify.requires((&result->Ok_0,)),
    ensures match result {
        Err(e) => out == Err::<T,String>(e),
        Ok(t) => match out {
            Err(e) => verify.ensures((&t,),Err(e)),
            Ok(v) => v == t && verify.ensures((&t,),Ok(())),
        },
    },
{
    let value = result?;
    let status = verify(&value);
    assert(verify.ensures((&value,),status));
    status?;
    Ok(value)
}

pub(crate) fn active_scope(same:bool, strong:usize) -> (keep:bool)
    ensures keep == (!same && strong > 0),
{
    !same && strong != 0
}

/// A report owns durable dependencies, while an ordinary reader keeps the
/// descriptor itself. A publication never depends on itself.
pub(crate) fn forward_scope<'a,D,H>(same_root:bool, retain_inputs:bool, produced:bool,
    publication:Option<&'a str>, id:&str, depend:D, hold:H) -> (out:Result<(),String>)
    where D:FnOnce(&'a str) -> Result<(),String>, H:FnOnce() -> Result<(),String>,
    requires same_root && (retain_inputs || produced) && publication is Some
            && publication->Some_0@ != id@ ==> depend.requires((publication->Some_0,)),
        same_root && (retain_inputs || produced) && publication is None ==> hold.requires(()),
    ensures if !same_root || !(retain_inputs || produced) { out is Ok }
        else { match publication {
            Some(p) => if p@ == id@ { out is Ok } else { depend.ensures((p,),out) },
            None => hold.ensures((),out),
        } },
{
    if !same_root || (!retain_inputs && !produced) { return Ok(()); }
    match publication {
        Some(parent) if parent != id => depend(parent),
        Some(_) => Ok(()),
        None => hold(),
    }
}

pub(crate) fn reserve_capability<T,D,I>(present:bool, used:usize, maximum:usize,
    duplicate:D, insert:I) -> (out:Result<(),String>)
    where D:FnOnce() -> Result<T,String>, I:FnOnce(T),
    requires !present && used < maximum ==> duplicate.requires(()),
        !present && used < maximum ==> forall|v:T| insert.requires((v,)),
    ensures if present { out is Ok }
        else if used >= maximum { out is Err
            && out->Err_0@ == "caller input capability capacity; preserve originals"@ }
        else { exists|seen:Result<T,String>| #[trigger] duplicate.ensures((),seen)
            && match seen {
                Err(e) => out == Err::<(),String>(e),
                Ok(value) => out is Ok && insert.ensures((value,),()),
            }
        },
{
    if present { return Ok(()); }
    if used >= maximum {
        return Err("caller input capability capacity; preserve originals".to_string());
    }
    let result = duplicate();
    assert(duplicate.ensures((),result));
    insert(result?);
    Ok(())
}

}
