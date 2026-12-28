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

/// Only reports have a parent capability. Outputs-only callers must still pin it.
pub enum ScopeOwner<P> { Reader, Report(P), Outputs(P) }

#[verifier::prophetic]
pub open spec fn pinned<P,S,H>(parent:P, scope:S, pin:H, result:Result<S,String>) -> bool
    where H: FnOnce(P,&S) -> Result<(),String>,
{
    match result {
        Err(e) => pin.ensures((parent,&scope),Err(e)),
        Ok(value) => value == scope && pin.ensures((parent,&scope),Ok(())),
    }
}

/// Register the resolved root exactly once. An unpinned report must never escape.
pub(crate) fn enter_scope<R,P:Copy,S,F,H>(root:Result<R,String>, owner:ScopeOwner<P>,
    register:F, pin:H) -> (out:Result<S,String>)
    where F: FnOnce(R,bool,Option<P>) -> S, H: FnOnce(P,&S) -> Result<(),String>,
    requires root is Ok ==> match owner {
        ScopeOwner::Reader => register.requires((root->Ok_0,true,None)),
        ScopeOwner::Report(p) => register.requires((root->Ok_0,true,Some(p)))
            && forall|s:&S| pin.requires((p,s)),
        ScopeOwner::Outputs(p) => register.requires((root->Ok_0,false,Some(p)))
            && forall|s:&S| pin.requires((p,s)),
    },
    ensures match root {
        Err(e) => out == Err::<S,String>(e),
        Ok(r) => match owner {
            ScopeOwner::Reader => out is Ok && register.ensures((r,true,None),out->Ok_0),
            ScopeOwner::Report(p) => exists|s:S| #[trigger] register.ensures((r,true,Some(p)),s)
                && pinned(p,s,pin,out),
            ScopeOwner::Outputs(p) => exists|s:S| #[trigger] register.ensures((r,false,Some(p)),s)
                && pinned(p,s,pin,out),
        },
    },
{
    let resolved = root?;
    let (inputs, parent) = match owner {
        ScopeOwner::Reader => return Ok(register(resolved,true,None)),
        ScopeOwner::Report(p) => (true,p),
        ScopeOwner::Outputs(p) => (false,p),
    };
    let scope = register(resolved,inputs,Some(parent));
    assert(register.ensures((resolved,inputs,Some(parent)),scope));
    let status = pin(parent,&scope);
    assert(pin.ensures((parent,&scope),status));
    status?;
    Ok(scope)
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

/// Keep the identity attached to the operation that supplied it.
#[derive(Clone, Copy)]
pub enum Member<'a> { Input(&'a str), Output(&'a str) }

pub(crate) fn handoff_input<'a,F>(id:Option<&'a str>, remember:F) -> (out:Result<(),String>)
    where F:FnOnce(Member<'a>) -> Result<(),String>,
    requires id is Some ==> remember.requires((Member::Input(id->Some_0),)),
    ensures match id {
        None => out is Err && out->Err_0@ == "consumer handoff input capability has no original"@,
        Some(name) => remember.ensures((Member::Input(name),),out),
    },
{
    match id {
        None => Err("consumer handoff input capability has no original".to_string()),
        Some(name) => remember(Member::Input(name)),
    }
}

pub open spec fn member_id<'a>(member:Member<'a>) -> &'a str {
    match member { Member::Input(id) => id, Member::Output(id) => id }
}

pub(crate) fn forward_member<'a,'b,D,H>(same_root:bool, retain_inputs:bool, member:Member<'b>,
    publication:Option<&'a str>, depend:D, hold:H) -> (out:Result<(),String>)
    where D:FnOnce(&'a str,&'b str) -> Result<(),String>, H:FnOnce() -> Result<(),String>,
    requires same_root && (retain_inputs || member is Output) && publication is Some
            && publication->Some_0@ != member_id(member)@
            ==> depend.requires((publication->Some_0,member_id(member))),
        same_root && (retain_inputs || member is Output) && publication is None ==> hold.requires(()),
    ensures if !same_root || (!retain_inputs && member is Input) { out is Ok }
        else { match publication {
            Some(p) => if p@ == member_id(member)@ { out is Ok }
                else { depend.ensures((p,member_id(member)),out) },
            None => hold.ensures((),out),
        } },
{
    let (id,produced) = match member {
        Member::Input(id) => (id,false),
        Member::Output(id) => (id,true),
    };
    forward_scope(same_root,retain_inputs,produced,publication,id,
        |parent:&'a str| -> (r:Result<(),String>)
            requires depend.requires((parent,id)),
            ensures depend.ensures((parent,id),r),
        { depend(parent,id) },hold)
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

/// Compare the complete address. Only the simultaneous recheck also compares
/// the creation instant (including its absence) and deadline.
pub struct Address<'a> {
    pub path: &'a str,
    pub physical: &'a str,
    pub lease: &'a str,
    pub lease_id: &'a str,
    pub window: Option<(Option<u64>,u64)>,
}

pub open spec fn same_address(a:Address, b:Address) -> bool {
    a.path@ == b.path@ && a.physical@ == b.physical@
        && a.lease@ == b.lease@ && a.lease_id@ == b.lease_id@
}

pub(crate) fn matches_address(a:&Address, b:&Address, recheck:bool) -> (ok:bool)
    ensures ok == (same_address(*a,*b) && (!recheck || a.window == b.window)),
{
    if a.path != b.path || a.physical != b.physical
        || a.lease != b.lease || a.lease_id != b.lease_id { return false; }
    if !recheck { return true; }
    match (a.window,b.window) {
        (None,None) => true,
        (Some((x,t)),Some((y,u))) => t == u && match (x,y) {
            (None,None) => true,
            (Some(left),Some(right)) => left == right,
            _ => false,
        },
        _ => false,
    }
}

pub(crate) fn recovery_output<T>(actual:&str, expected:&str, output:Option<T>)
    -> (out:Result<T,String>)
    ensures if actual@ != expected@ {
        out is Err && out->Err_0@ == "retention policy migration required; original record preserved"@
    } else { match output {
        None => out is Err && out->Err_0@ == "existing consumer original unavailable"@,
        Some(value) => out == Ok::<T,String>(value),
    } },
{
    if actual != expected {
        return Err("retention policy migration required; original record preserved".to_string());
    }
    match output {
        None => Err("existing consumer original unavailable".to_string()),
        Some(value) => Ok(value),
    }
}

pub(crate) fn recovery_identity(actual:&str, expected:&str) -> (out:Result<(),String>)
    ensures out.is_ok() == (actual@ == expected@),
        out is Err ==> out->Err_0@ == "existing consumer original identity changed"@,
{
    if actual != expected { return Err("existing consumer original identity changed".to_string()); }
    Ok(())
}

pub(crate) fn sealed_output(phase:&str, sealed:bool) -> (out:Result<(),String>)
    ensures out.is_ok() == (phase@ == "released"@ && sealed),
        out is Err ==> out->Err_0@ == "existing consumer original is not a sealed released output"@,
{
    if phase != "released" || !sealed {
        return Err("existing consumer original is not a sealed released output".to_string());
    }
    Ok(())
}

/// Each discovery step records one successor toward the original. A terminal
/// entry for any other ID is incomplete. Stop before looking beyond the bound.
#[verifier::prophetic]
pub open spec fn chain<'a,F>(ids:Seq<&'a str>, member:&str, next:F) -> bool
    where F:Fn(&'a str) -> Option<Option<&'a str>>,
{
    ids.len() > 0 && ids[0]@ == member@
        && forall|i:int| 0 <= i < ids.len()-1 ==>
            #[trigger] next.ensures((ids[i],),Some(Some(ids[i+1])))
}

pub(crate) fn recovery_path<'a,F>(member:&'a str, original:&str, maximum:usize, next:F)
    -> (out:Result<Vec<&'a str>,String>)
    where F:Fn(&'a str) -> Option<Option<&'a str>>,
    requires forall|id:&'a str| next.requires((id,)),
    ensures match out {
        Ok(ids) => ids.len() <= maximum && chain(ids@,member,next)
            && ids@.last()@ == original@ && next.ensures((ids@.last(),),Some(None)),
        Err(e) => exists|ids:Seq<&'a str>| #[trigger] chain(ids,member,next)
            && if ids.len() == maximum + 1 {
                e@ == "existing consumer path exceeds related retention graph capacity"@
            } else {
                ids.len() <= maximum && e@ == "existing consumer reference path is incomplete"@
                && (next.ensures((ids.last(),),None)
                    || (next.ensures((ids.last(),),Some(None)) && ids.last()@ != original@))
            },
    },
{
    let mut ids = Vec::new();
    let mut current = member;
    loop
        invariant ids.len() <= maximum, chain(ids@.push(current),member,next),
            forall|id:&'a str| next.requires((id,)),
        decreases maximum - ids.len(),
    {
        if ids.len() == maximum {
            return Err("existing consumer path exceeds related retention graph capacity".to_string());
        }
        ids.push(current);
        let hop = next(current);
        assert(next.ensures((ids@.last(),),hop));
        match hop {
            Some(Some(child)) => {
                assert forall|j:int| 0 <= j < ids.len() implies
                    #[trigger] next.ensures((ids@.push(child)[j],),Some(Some(ids@.push(child)[j+1]))) by {
                    if j < ids.len()-1 { assert(next.ensures((ids@[j],),Some(Some(ids@[j+1])))); }
                }
                current = child;
            },
            Some(None) if current == original => return Ok(ids),
            _ => return Err("existing consumer reference path is incomplete".to_string()),
        }
    }
}

/// The first row must name the consumer. Interior rows must confirm both
/// directions of the path. Discovery alone cannot authorize the original.
pub(crate) fn recheck_row(phase:&str, sealed:bool, reciprocal:bool,
    incoming:Option<bool>, outgoing:Option<bool>, id:&str, original:&str,
    actual:&Address, expected:&Address)
    -> (out:Result<(),String>)
    ensures if phase@ != "released"@ || !sealed {
        out is Err && out->Err_0@ == "existing consumer original is not a sealed released output"@
    } else if incoming is None && !reciprocal {
        out is Err && out->Err_0@ == "existing consumer membership is not reciprocal"@
    } else if incoming == Some(false) || outgoing == Some(false) {
        out is Err && out->Err_0@ == "existing consumer reference path changed"@
    } else if id@ == original@ && !(same_address(*actual,*expected) && actual.window == expected.window) {
        out is Err && out->Err_0@ == "existing consumer original address or lifetime changed"@
    } else { out is Ok },
{
    sealed_output(phase,sealed)?;
    if incoming.is_none() && !reciprocal { return Err("existing consumer membership is not reciprocal".to_string()); }
    if matches!(incoming,Some(false)) || matches!(outgoing,Some(false)) { return Err("existing consumer reference path changed".to_string()); }
    if id == original && !matches_address(actual,expected,true) {
        return Err("existing consumer original address or lifetime changed".to_string());
    }
    Ok(())
}

pub open spec fn neighbors<'a>(ids:Seq<&'a str>, i:int) -> (Option<&'a str>,&'a str,Option<&'a str>) {
    (if i == 0 { None } else { Some(ids[i-1]) }, ids[i],
        if i+1 < ids.len() { Some(ids[i+1]) } else { None })
}

/// Re-read every row in path order while all the metadata guards are held.
/// A failure at i is returned with a successful prefix [0,i).
pub(crate) fn recheck_path<'a,F>(still_member:bool, ids:&[&'a str], read:F)
    -> (out:Result<(),String>)
    where F:Fn(Option<&'a str>,&'a str,Option<&'a str>) -> Result<(),String>,
    requires forall|i:int| 0 <= i < ids.len() ==> read.requires(#[trigger] neighbors(ids@,i)),
    ensures if !still_member {
        out is Err && out->Err_0@ == "existing consumer membership changed"@
    } else { match out {
        Ok(()) => forall|i:int| 0 <= i < ids.len() ==> read.ensures(#[trigger] neighbors(ids@,i),Ok(())),
        Err(e) => exists|i:int| 0 <= i < ids.len() && read.ensures(#[trigger] neighbors(ids@,i),Err(e))
            && forall|j:int| 0 <= j < i ==> read.ensures(#[trigger] neighbors(ids@,j),Ok(())),
    } },
{
    if !still_member { return Err("existing consumer membership changed".to_string()); }
    let mut i = 0;
    while i < ids.len()
        invariant still_member, i <= ids.len(),
            forall|j:int| 0 <= j < ids.len() ==> read.requires(#[trigger] neighbors(ids@,j)),
            forall|j:int| 0 <= j < i ==> read.ensures(#[trigger] neighbors(ids@,j),Ok(())),
        decreases ids.len()-i,
    {
        let previous = if i == 0 { None } else { Some(ids[i-1]) };
        let child = if i+1 < ids.len() { Some(ids[i+1]) } else { None };
        assert(read.requires(neighbors(ids@,i as int)));
        let status = read(previous,ids[i],child);
        assert(read.ensures(neighbors(ids@,i as int),status));
        status?;
        i += 1;
    }
    Ok(())
}

/// A skipped stale incoming edge retires one pending key without visiting it.
/// Only a reciprocal edge expands the frontier. A direct owner finishes
/// without exploring or charging unrelated parents.
pub enum Visit<S,L> {
    Skip(S),
    Expand(S,usize),
    Member(L),
}

#[verifier::prophetic]
pub open spec fn advanced<S,L,F>(prior:S, count:nat, width:nat,
    state:S, seen:nat, pending:nat, limit:usize, visit:F) -> bool
    where F:Fn(S) -> Result<Visit<S,L>,String>,
{
    width > 0 && ((count == seen && pending+1 == width
        && visit.ensures((prior,),Ok(Visit::Skip(state))))
        || (count+1 == seen && seen+pending <= limit
            && visit.ensures((prior,),Ok(Visit::Expand(state,pending as usize)))))
}

#[verifier::prophetic]
pub open spec fn searched<S,L,F>(initial:S, state:S, seen:nat, pending:nat,
    limit:usize, visit:F, steps:nat) -> bool
    where F:Fn(S) -> Result<Visit<S,L>,String>,
    decreases steps,
{
    if steps == 0 { initial == state && seen == 0 && pending == 1 }
    else {
        exists|prior:S, count:nat, width:nat|
            #[trigger] advanced::<S,L,F>(prior,count,width,state,seen,pending,limit,visit)
            && searched::<S,L,F>(initial,prior,count,width,limit,visit,(steps-1) as nat)
    }
}

/// Count the newly accepted row, previously accepted rows and distinct parents.
/// Subtraction keeps this check total even for a malformed width.
pub(crate) fn graph_room(seen:usize, width:usize, limit:usize) -> (room:bool)
    ensures room == (seen + 1 + width <= limit),
{
    seen < limit && width < limit - seen
}

/// The adapter removes one key and reports the pending map's cardinality
/// after expansion. A stale candidate cannot use up an accepted vertex.
pub(crate) fn search<S,L,F>(initial:S, limit:usize, visit:F) -> (out:Result<L,String>)
    where F:Fn(S) -> Result<Visit<S,L>,String>,
    requires forall|s:S| visit.requires((s,)),
    ensures exists|s:S,n:nat,w:nat,k:nat|
        #[trigger] searched::<S,L,F>(initial,s,n,w,limit,visit,k) && n <= limit
        && if w == 0 {
            out is Err && out->Err_0@ == "original is not protected by the existing retention consumer"@
        } else { match out {
            Ok(lease) => visit.ensures((s,),Ok(Visit::Member(lease))),
            Err(e) => visit.ensures((s,),Err(e)) || (
                e@ == "existing consumer read exceeds related retention graph capacity"@
                && exists|after:S,width:usize|
                    #[trigger] visit.ensures((s,),Ok(Visit::Expand(after,width))) && n+1+width > limit),
        } },
{
    let mut state = initial;
    let mut seen = 0usize;
    let mut pending = 1usize;
    let ghost mut steps:nat = 0;
    while pending > 0
        invariant seen <= limit, forall|s:S| visit.requires((s,)),
            searched::<S,L,F>(initial,state,seen as nat,pending as nat,limit,visit,steps),
        decreases limit - seen, pending,
    {
        let result = visit(state);
        assert(visit.ensures((state,),result));
        match result? {
            Visit::Member(lease) => return Ok(lease),
            Visit::Skip(after) => {
                assert(visit.ensures((state,),Ok(Visit::Skip(after))));
                assert(advanced::<S,L,F>(state,seen as nat,pending as nat,after,
                    seen as nat,(pending-1) as nat,limit,visit));
                assert(searched::<S,L,F>(initial,after,seen as nat,(pending-1) as nat,
                    limit,visit,steps+1)) by { reveal_with_fuel(searched,2); }
                state = after;
                pending -= 1;
            },
            Visit::Expand(after,width) => {
                assert(visit.ensures((state,),Ok(Visit::Expand(after,width))));
                if !graph_room(seen,width,limit) {
                    return Err("existing consumer read exceeds related retention graph capacity".to_string());
                }
                assert(advanced::<S,L,F>(state,seen as nat,pending as nat,after,
                    (seen+1) as nat,width as nat,limit,visit));
                assert(searched::<S,L,F>(initial,after,(seen+1) as nat,width as nat,
                    limit,visit,steps+1)) by { reveal_with_fuel(searched,2); }
                state = after;
                seen += 1;
                pending = width;
            },
        }
        proof { steps = steps+1; }
    }
    Err("original is not protected by the existing retention consumer".to_string())
}

pub(crate) fn preferred<T>(direct:Option<T>, first:Option<T>) -> (out:Option<T>)
    ensures out == if direct is Some { direct } else { first },
{
    match direct { Some(id) => Some(id), None => first }
}

/// Interrupted removals can leave stale incoming edges. Do not validate,
/// traverse or publish those rows. A root with no children is the seed.
pub(crate) fn discover<S,L,F>(state:S, has_children:bool, matched:bool,
    phase:&str, sealed:bool, follow:F) -> (out:Result<Visit<S,L>,String>)
    where F:FnOnce(S) -> Result<Visit<S,L>,String>,
    requires (!has_children || matched) && phase@ == "released"@ && sealed
        ==> follow.requires((state,)),
    ensures if has_children && !matched { out == Ok::<Visit<S,L>,String>(Visit::Skip(state)) }
        else if phase@ != "released"@ || !sealed {
            out is Err && out->Err_0@ == "existing consumer original is not a sealed released output"@
        } else { follow.ensures((state,),out) },
{
    if has_children && !matched { return Ok(Visit::Skip(state)); }
    sealed_output(phase,sealed)?;
    follow(state)
}

pub(crate) fn original_lease<L,F>(current:Option<L>, id:&str, original:&str,
    actual:&Address, expected:&Address, acquire:F) -> (out:Result<Option<L>,String>)
    where F:FnOnce() -> Result<L,String>,
    requires id@ == original@ && same_address(*actual,*expected) ==> acquire.requires(()),
    ensures if id@ != original@ { out == Ok::<Option<L>,String>(current) }
        else if !same_address(*actual,*expected) {
            out is Err && out->Err_0@ == "existing consumer original address changed"@
        } else { match out {
            Err(e) => acquire.ensures((),Err(e)),
            Ok(l) => l is Some && acquire.ensures((),Ok(l->Some_0)),
        } },
{
    if id != original { return Ok(current); }
    if !matches_address(actual,expected,false) {
        return Err("existing consumer original address changed".to_string());
    }
    Ok(Some(acquire()?))
}

pub(crate) fn owner_or_parents<S,L,A,V>(state:S, member:bool, reciprocal:bool,
    expand:A, validate:V) -> (out:Result<Visit<S,L>,String>)
    where A:FnOnce(S) -> (S,usize), V:FnOnce(S) -> Result<L,String>,
    requires !member ==> expand.requires((state,)),
        member && reciprocal ==> validate.requires((state,)),
    ensures if !member {
        exists|s:S,w:usize| #[trigger] expand.ensures((state,),(s,w))
            && out == Ok::<Visit<S,L>,String>(Visit::Expand(s,w))
    } else if !reciprocal {
        out is Err && out->Err_0@ == "existing consumer membership is not reciprocal"@
    } else { match out {
        Err(e) => validate.ensures((state,),Err(e)),
        Ok(step) => step is Member && validate.ensures((state,),Ok(step->Member_0)),
    } },
{
    if !member {
        let added = expand(state);
        assert(expand.ensures((state,),added));
        return Ok(Visit::Expand(added.0,added.1));
    }
    if !reciprocal {
        return Err("existing consumer membership is not reciprocal".to_string());
    }
    Ok(Visit::Member(validate(state)?))
}

/// Preserve path, owner and lease errors in that order. Only the original
/// descriptor can be returned, after both exclusions have been rechecked.
pub(crate) fn finish_recovery<L,O,C>(path:Result<(),String>, owner:O,
    lease:Option<L>, check:C) -> (out:Result<L,String>)
    where O:FnOnce() -> Result<(),String>, C:FnOnce(&L) -> Result<(),String>,
    requires path is Ok ==> owner.requires(()),
        path is Ok && lease is Some ==> check.requires((&lease->Some_0,)),
    ensures match path {
        Err(e) => out == Err::<L,String>(e),
        Ok(()) => (out is Err && owner.ensures((),Err(out->Err_0)))
            || (owner.ensures((),Ok(())) && match lease {
                None => out is Err && out->Err_0@ == "existing consumer read lacks original capability"@,
                Some(l) => match out {
                    Err(e) => check.ensures((&l,),Err(e)),
                    Ok(v) => v == l && check.ensures((&l,),Ok(())),
                },
            }),
    },
{
    path?;
    let held = owner();
    assert(owner.ensures((),held));
    held?;
    let Some(l) = lease else {
        return Err("existing consumer read lacks original capability".to_string());
    };
    confirmed(Ok(l),check)
}

}

// The role, records and metadata locks belong to partition. Keep their native
// adapters here alongside the decisions checked by both read-access roots.
#[cfg(not(verus_keep_ghost))]
use super::super::{
    Inventory, Lease, Output, Path, identity, manifest, no_symlink_parents, now, sha256,
};
#[cfg(not(verus_keep_ghost))]
use super::{DirectoryLease, declarations};
#[cfg(not(verus_keep_ghost))]
use std::collections::{BTreeMap, BTreeSet};

#[cfg(not(verus_keep_ghost))]
struct ReadFrontier<'a> {
    pending: BTreeMap<String, BTreeSet<String>>,
    successors: BTreeMap<String, Option<String>>,
    capability: Option<Lease>,
    observe: &'a mut dyn FnMut(&str),
}

#[cfg(not(verus_keep_ghost))]
impl Output {
    // verus-boundary c1aeae4d6e0e0e95bac39f30bb6384503a70046660e7e8b55f89aab745e6a9f2 Borrow path, identity, lease fields and lifetime from the native inventory record for matches_address.
    fn recovery_address(&self) -> Address<'_> {
        Address {
            path: &self.path,
            physical: &self.identity,
            lease: &self.lease,
            lease_id: &self.lease_id,
            window: self.lifetime.as_ref().map(|w| (w.created_at, w.deadline)),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Inventory {
    /// The role lease excludes owner changes. Discovery holds only one metadata
    /// descriptor at a time and never adds a consumer or renews a deadline.
    // verus-boundary 229da9c904845f1893b7d565a41ca14f393f0c33f20eb05a42f00f049c99518e Supply BTree projections, role and object locks, identity IO and the observer to search, discover, original_lease, owner_or_parents and finish_recovery.
    fn partition_consumer_read(
        &self,
        consumer: &str,
        original: &Output,
        observe: &mut dyn FnMut(&str),
    ) -> Result<Lease, String> {
        use declarations::{has_id, require_object};

        let directory = self.role_directory(consumer)?;
        require_object(self.read_role(consumer)?, || {
            "existing retention consumer unavailable".into()
        })?;
        let owner = require_object(
            DirectoryLease::acquire_local(&directory, false, None)?,
            || "retention consumer metadata is busy".into(),
        )?;
        let role = require_object(self.read_role(consumer)?, || {
            "existing retention consumer disappeared".into()
        })?;
        let initial = ReadFrontier {
            pending: BTreeMap::from([(original.id.clone(), BTreeSet::new())]),
            successors: BTreeMap::new(),
            capability: None,
            observe,
        };
        search(initial, self.policy.max_related_outputs, |mut frontier| {
            // Exactly one key leaves pending. Only unseen parents can enter it.
            let id = preferred(
                frontier.pending.keys().find(|id| has_id(&role.ids, id)),
                frontier.pending.keys().next(),
            )
            .unwrap()
            .clone();
            let children = frontier.pending.remove(&id).unwrap();
            let directory = self.object_directory(&id)?;
            let guard = require_object(
                DirectoryLease::acquire_local(&directory, false, None)?,
                || format!("retention output metadata is busy: {id}"),
            )?;
            let record = self.read_object(&id, &directory)?;
            let output = recovery_output(
                &record.policy_sha256,
                &sha256(&self.policy_bytes),
                record.output.as_ref(),
            )?;
            let successor = children
                .iter()
                .find(|child| has_id(&output.references, child))
                .cloned();
            discover(
                frontier,
                !children.is_empty(),
                successor.is_some(),
                &output.phase,
                output.manifest.sealed,
                |mut frontier| {
                    frontier.capability = original_lease(
                        frontier.capability,
                        &id,
                        &original.id,
                        &output.recovery_address(),
                        &original.recovery_address(),
                        || {
                            crate::relative_path(&output.lease)?;
                            let lease = Lease::acquire(
                                &no_symlink_parents(&self.directory, &output.lease)?,
                                Some(&output.lease_id),
                                false,
                                false,
                                None,
                            )?;
                            confirmed(
                                require_object(lease, || "original evidence disposal busy".into()),
                                |_| {
                                    recovery_identity(
                                        &identity(&no_symlink_parents(&self.root, &output.path)?)?,
                                        &output.identity,
                                    )
                                },
                            )
                        },
                    )?;
                    self.stable(&guard)?;
                    frontier.successors.insert(id.clone(), successor);
                    drop(guard);
                    (frontier.observe)(&id);
                    owner_or_parents(
                        frontier,
                        has_id(&role.ids, &id),
                        record.roles.contains(consumer),
                        |mut state| {
                            let visited = &state.successors;
                            record
                                .incoming
                                .iter()
                                .filter(|parent| !visited.contains_key(*parent))
                                .for_each(|parent| {
                                    state
                                        .pending
                                        .entry(parent.clone())
                                        .or_default()
                                        .insert(id.clone());
                                });
                            let width = state.pending.len();
                            (state, width)
                        },
                        |found| {
                            finish_recovery(
                                self.verify_consumer_read_path(
                                    consumer,
                                    original,
                                    &id,
                                    &found.successors,
                                ),
                                || self.stable(&owner),
                                found.capability,
                                |lease| self.stable(lease),
                            )
                        },
                    )
                },
            )
        })
    }

    /// Only simultaneous exclusion can turn the discovery observations into
    /// a path. Take distinct locks in key order without waiting, then read in
    /// path order. The owner and original-byte leases are still held.
    // verus-boundary e0dbdb93f07212b6ec37ec0afff9e25a593b9cb97152e902210d22417c460bda Supply successor lookups, sorted distinct native locks, row snapshots and physical identity to recovery_path, check_rows, recheck_path and recheck_row.
    fn verify_consumer_read_path(
        &self,
        consumer: &str,
        original: &Output,
        member: &str,
        successors: &BTreeMap<String, Option<String>>,
    ) -> Result<(), String> {
        use declarations::{check_rows, has_id, require_object};
        let path = recovery_path(
            member,
            &original.id,
            self.policy.max_related_outputs,
            |id| successors.get(id).map(Option::as_deref),
        )?;
        let locks: Vec<_> = path
            .iter()
            .copied()
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let guards = check_rows(&locks, Vec::new(), |mut guards, id| {
            let lease = DirectoryLease::acquire_local(&self.object_directory(id)?, false, None)?;
            guards.push(require_object(lease, || {
                format!("retention output metadata is busy: {id}")
            })?);
            Ok(guards)
        })?;
        let role = require_object(self.read_role(consumer)?, || {
            "existing retention consumer disappeared".into()
        })?;
        let policy = sha256(&self.policy_bytes);
        recheck_path(has_id(&role.ids, member), &path, |previous, id, child| {
            let record = self.read_object(id, &self.object_directory(id)?)?;
            let output = recovery_output(&record.policy_sha256, &policy, record.output.as_ref())?;
            recheck_row(
                &output.phase,
                output.manifest.sealed,
                record.roles.contains(consumer),
                previous.map(|parent| record.incoming.contains(parent)),
                child.map(|next| has_id(&output.references, next)),
                id,
                &original.id,
                &output.recovery_address(),
                &original.recovery_address(),
            )
        })?;
        recovery_identity(
            &identity(&no_symlink_parents(&self.root, &original.path)?)?,
            &original.identity,
        )?;
        check_rows(&guards, (), |(), guard| self.stable(guard))
    }
}

/// A registered reader protects an enrolled original. Unknown legacy evidence retains old semantics.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 81388222952df69b8491308a689c376e2019f284eed9b630ac54b9e64f191a63 Forward a native path without an owner to read_guard_for for ordinary admission.
pub fn read_guard(root: &Path, path: &str) -> Result<Option<Lease>, String> {
    read_guard_for(root, path, None, &mut |_| {})
}

/// An existing domain owner may finish transferring its already protected,
/// sealed originals after a missed deadline. This never admits a new consumer
/// or adds the old original to an invocation's report dependencies.
#[cfg(not(verus_keep_ghost))]
// verus-boundary ac7d0c688c1aaa8406310a2eb77a478fa1115701c894043195254ca6f0761049 Pass the existing owner and native path to read_guard_for without an observer.
pub fn consumer_read_guard(
    root: &Path,
    path: &str,
    consumer: &str,
) -> Result<Option<Lease>, String> {
    read_guard_for(root, path, Some(consumer), &mut |_| {})
}

#[cfg(feature = "retention-test")]
#[doc(hidden)]
#[cfg(not(verus_keep_ghost))]
// verus-boundary 5aef953777847bbe450f722f4d4f3910488cb9b2556d1e9644f3ad423047babd Attach the native test observer at the same consumer entry used by read_guard_for.
pub fn consumer_read_observed(
    root: &Path,
    path: &str,
    consumer: &str,
    mut observe: impl FnMut(&str),
) -> Result<Option<Lease>, String> {
    read_guard_for(root, path, Some(consumer), &mut observe)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 70fa511efe3b1645e72e70e52ec17ba2f2a3952b00dcae3281ba605d0d6b7aa0 Supply inventory, gate, clock and lease IO to reference_output, if_enrolled, read_time and read_route.
fn read_guard_for(
    root: &Path,
    path: &str,
    consumer: Option<&str>,
    observe: &mut dyn FnMut(&str),
) -> Result<Option<Lease>, String> {
    if_enrolled(Inventory::adopted(root)?, |inventory| {
        let gate = inventory.member_gate(&[], &[path.into()])?;
        let ledger = inventory.load(&gate)?;
        let found =
            manifest::seal_policy::reference_output(&ledger.outputs, path.as_bytes(), |o| {
                (o.path.as_bytes(), o.tree)
            });
        if_enrolled(found, |o| {
            let observed = read_time(&o.phase, now)?;
            read_route(
                gate,
                consumer,
                o.lifetime.as_ref().map(|w| (w.created_at, w.deadline)),
                observed,
                |gate, owner| {
                    drop(gate);
                    inventory.partition_consumer_read(owner, o, observe)
                },
                |gate, at| inventory.acquire_reader(gate, o, at, "original evidence disposal busy"),
            )
            .map(Some)
        })
    })
}
