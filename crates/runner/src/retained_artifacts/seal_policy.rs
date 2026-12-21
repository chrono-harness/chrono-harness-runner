//! Decisions before admitting an entry into a sealed tree.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use super::SealError;
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};

verus! {

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Serialize, Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct Entry {
    pub path: String,
    pub identity: String,
    pub stamp: String,
    pub bytes: u64,
    pub directory: bool,
    #[cfg_attr(not(verus_keep_ghost), serde(default))]
    pub allocated_bytes: Option<u64>,
}
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Serialize, Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct Cursor {
    pub entry: Entry,
    pub offset: usize,
    pub children: Option<Vec<String>>,
}
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Default, Serialize, Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct Manifest {
    pub entries: Vec<Entry>,
    pub pending: Vec<Cursor>,
    pub sealed: bool,
    pub bytes: u64,
}


/// A creation window is closed at its deadline. Clock rollback does not admit
/// a reader before the recorded birth either.
pub fn within_creation_window(created_at: u64, deadline: u64, observed: u64) -> (admitted: bool)
    ensures admitted == (created_at <= observed && observed < deadline),
{
    created_at <= observed && observed < deadline
}

/// Completion and diagnostic requests never extend eligibility beyond birth's deadline.
pub fn bounded_expiry(requested: u64, deadline: u64) -> (expires: u64)
    ensures expires <= deadline, expires <= requested,
        expires == if requested < deadline { requested } else { deadline },
{
    if requested < deadline { requested } else { deadline }
}

/// A missing birth is allowed for terminal accounting only.
#[derive(Clone, PartialEq, Eq)]
#[cfg_attr(not(verus_keep_ghost), derive(Serialize, Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct Lifetime {
    #[cfg_attr(not(verus_keep_ghost), serde(default, skip_serializing_if = "Option::is_none"))]
    pub created_at: Option<u64>,
    pub deadline: u64,
}

pub(crate) fn cap_expiry(requested: u64, window: Option<Lifetime>) -> (expires: u64)
    ensures expires == match window {
        None => requested,
        Some(w) => if requested < w.deadline { requested } else { w.deadline },
    },
{
    match window {
        None => requested,
        Some(w) => bounded_expiry(requested, w.deadline),
    }
}

pub open spec fn eligible(window: Option<Lifetime>, observed: u64) -> bool {
    match window {
        None => true,
        Some(w) => w.created_at is Some && w.created_at->Some_0 <= observed && observed < w.deadline,
    }
}

pub(crate) fn admit_window(window: Option<Lifetime>, observed: u64) -> (out: Result<(), ()>)
    ensures out.is_ok() == eligible(window, observed),
{
    if let Some(w) = window {
        let Some(birth) = w.created_at else { return Err(()); };
        if !within_creation_window(birth, w.deadline, observed) { return Err(()); }
    }
    Ok(())
}

/// A policy migration reads the previous binding before it fills a missing window.
pub(crate) fn valid_window(window: Option<Lifetime>, phase: &str, expires: u64,
    required: bool, batch: bool, tree: bool) -> (valid: bool)
    ensures valid == match window {
        None => !required && !batch,
        Some(w) => w.deadline > 0 && expires <= w.deadline && (!batch || tree)
            && match w.created_at {
                None => phase@ == "disposing"@ || phase@ == "sealing"@,
                Some(birth) => birth < w.deadline || (birth == w.deadline
                    && (phase@ == "released"@ || phase@ == "disposing"@)),
            },
    },
{
    let Some(w) = window else { return !required && !batch; };
    if w.deadline == 0 || expires > w.deadline || (batch && !tree) { return false; }
    match w.created_at {
        None => phase == "disposing" || phase == "sealing",
        Some(birth) => w.deadline > birth
            || (w.deadline == birth && (phase == "released" || phase == "disposing")),
    }
}

pub(crate) fn metadata_expiry(birth: u64, keep: u64, window: Option<u64>) -> (expiry: u64)
    ensures ({
        let period = match window { Some(w) if w < keep => w, _ => keep };
        expiry == if birth + period > u64::MAX { u64::MAX as int } else { birth + period }
    }),
{
    let requested = birth.saturating_add(keep);
    match window {
        None => requested,
        Some(w) => bounded_expiry(requested, birth.saturating_add(w)),
    }
}

/// A retired directory's stored deadline can only be shortened.
pub(crate) fn directory_deadline<B>(stored: u64, observed: u64, window: Option<u64>, birth: B)
    -> (out: Result<u64, String>)
    where B: FnOnce() -> Result<Option<u64>, String>,
    requires stored > observed && window is Some ==> birth.requires(()),
    ensures if stored <= observed || window is None { out == Ok::<u64,String>(stored) }
        else {
            exists|read: Result<Option<u64>,String>| #[trigger] birth.ensures((),read)
                && match read {
                    Err(e) => out == Err::<u64,String>(e),
                    Ok(None) => out == Ok::<u64,String>(stored),
                    Ok(Some(t)) => out is Ok && out->Ok_0 == if t + window->Some_0 < stored {
                        t + window->Some_0
                    } else { stored as int },
                }
        },
        out is Ok ==> out->Ok_0 <= stored,
{
    if stored <= observed { return Ok(stored); }
    let Some(period) = window else { return Ok(stored); };
    let value = birth();
    assert(birth.ensures((),value));
    match value? {
        Some(t) => Ok(bounded_expiry(stored, t.saturating_add(period))),
        None => Ok(stored),
    }
}

/// The clock and both identity reads refer to the same resolved original.
#[verifier::prophetic]
pub open spec fn confirmed<P,I,B,A,C,N>(path: P, expected: Seq<char>, seconds: u64,
    identify: I, birth: B, recheck: A, clock: C, new: N, out: Result<Lifetime,String>) -> bool
    where I: FnOnce(&P) -> Result<String,String>, B: FnOnce(&P) -> Result<u64,String>,
          A: FnOnce(&P) -> Result<String,String>, C: FnOnce() -> Result<u64,String>,
          N: FnOnce(u64,u64) -> Result<Lifetime,String>,
{
    exists|first:Result<String,String>| #[trigger] identify.ensures((&path,),first)
        && match first {
            Err(e) => out == Err::<Lifetime,String>(e),
            Ok(id) => if id@ != expected {
                out is Err && out->Err_0@ == "original identity changed before creation-window migration"@
            } else {
                exists|read:Result<u64,String>| #[trigger] birth.ensures((&path,),read)
                    && match read {
                        Err(e) => out == Err::<Lifetime,String>(e),
                        Ok(t) => exists|second:Result<String,String>| #[trigger] recheck.ensures((&path,),second)
                            && match second {
                                Err(e) => out == Err::<Lifetime,String>(e),
                                Ok(last) => if last@ != expected {
                                    out is Err && out->Err_0@ == "original identity changed while reading birth evidence"@
                                } else {
                                    exists|now:Result<u64,String>| #[trigger] clock.ensures((),now)
                                        && match now {
                                            Err(e) => out == Err::<Lifetime,String>(e),
                                            Ok(seen) => if t > seen {
                                                out is Err && out->Err_0@ == "original birth time is in the future; preserve before migration"@
                                            } else { new.ensures((t,seconds),out) },
                                        }
                                },
                            },
                    }
            },
        }
}

fn from_original<P,I,B,A,C,N>(path: &P, expected: &str, seconds: u64,
    identify: I, birth: B, recheck: A, clock: C, new: N) -> (out: Result<Lifetime,String>)
    where I: FnOnce(&P) -> Result<String,String>, B: FnOnce(&P) -> Result<u64,String>,
          A: FnOnce(&P) -> Result<String,String>, C: FnOnce() -> Result<u64,String>,
          N: FnOnce(u64,u64) -> Result<Lifetime,String>,
    requires identify.requires((path,)), birth.requires((path,)), recheck.requires((path,)), clock.requires(()),
        forall|t:u64| new.requires((t,seconds)),
    ensures confirmed(*path,expected@,seconds,identify,birth,recheck,clock,new,out),
{
    let first = identify(path);
    assert(identify.ensures((path,),first));
    if first?.as_str() != expected {
        return Err("original identity changed before creation-window migration".to_string());
    }
    let read = birth(path);
    assert(birth.ensures((path,),read));
    let t = read?;
    let second = recheck(path);
    assert(recheck.ensures((path,),second));
    if second?.as_str() != expected {
        return Err("original identity changed while reading birth evidence".to_string());
    }
    let now = clock();
    assert(clock.ensures((),now));
    if t > now? {
        return Err("original birth time is in the future; preserve before migration".to_string());
    }
    new(t, seconds)
}

pub(crate) fn migrate<P,R,M,I,B,A,C,N>(existing: Option<Lifetime>, window: Option<u64>,
    phase: &str, expires: u64, expected: &str, resolve: R, missing: M,
    identify: I, birth: B, recheck: A, clock: C, new: N) -> (out: Result<Option<Lifetime>,String>)
    where R: FnOnce() -> Result<P,String>, M: FnOnce(&P) -> bool,
          I: FnOnce(&P) -> Result<String,String>, B: FnOnce(&P) -> Result<u64,String>,
          A: FnOnce(&P) -> Result<String,String>, C: FnOnce() -> Result<u64,String>,
          N: FnOnce(u64,u64) -> Result<Lifetime,String>,
    requires existing is None && window is Some ==> (
        resolve.requires(()) && clock.requires(())
        && (forall|p:&P| identify.requires((p,))) && (forall|p:&P| birth.requires((p,)))
        && (forall|p:&P| recheck.requires((p,)))
        && (forall|t:u64| new.requires((t,window->Some_0)))
        && (phase@ == "disposing"@ || phase@ == "sealing"@ ==> (forall|p:&P| missing.requires((p,))))),
    ensures if existing is Some || window is None {
        out == Ok::<Option<Lifetime>,String>(existing)
    } else {
        exists|resolved:Result<P,String>| #[trigger] resolve.ensures((),resolved)
            && match resolved {
                Err(e) => out == Err::<Option<Lifetime>,String>(e),
                Ok(path) => {
                    let terminal = phase@ == "disposing"@ || phase@ == "sealing"@;
                    (terminal && missing.ensures((&path,),true) &&
                    if expires == 0 {
                        out is Err && out->Err_0@ == "terminal original has no finite expiry; preserve before migration"@
                    } else {
                        out == Ok::<Option<Lifetime>,String>(Some(Lifetime { created_at:None, deadline:expires }))
                    }) || ((!terminal || missing.ensures((&path,),false)) &&
                    exists|v:Result<Lifetime,String>| #[trigger] confirmed(path,expected@,window->Some_0,
                        identify,birth,recheck,clock,new,v) && out == match v {
                            Ok(w) => Ok(Some(w)), Err(e) => Err(e),
                        })
                },
            }
    },
{
    let Some(seconds) = window else { return Ok(existing); };
    if existing.is_some() { return Ok(existing); }
    let resolved = resolve();
    assert(resolve.ensures((),resolved));
    let path = resolved?;
    if phase == "disposing" || phase == "sealing" {
        let absent = missing(&path);
        assert(missing.ensures((&path,),absent));
        if absent {
            if expires == 0 {
                return Err("terminal original has no finite expiry; preserve before migration".to_string());
            }
            return Ok(Some(Lifetime { created_at: None, deadline: expires }));
        }
    }
    let result = from_original(&path, expected, seconds, identify, birth, recheck, clock, new);
    Ok(Some(result?))
}

/// Lookup returns None only for an absent original. A present original may
/// legitimately have no deadline under the previous policy.
pub enum Denial { Missing, Closed(usize) }

#[verifier::prophetic]
pub open spec fn accepted<F>(id: String, at: u64, lookup: F) -> bool
    where F: Fn(&String) -> Option<Option<Lifetime>>,
{
    exists|w:Option<Lifetime>| #[trigger] lookup.ensures((&id,),Some(w)) && eligible(w,at)
}

pub(crate) fn admit_ids<F>(ids: &[String], at: u64, lookup: F) -> (out: Result<(),Denial>)
    where F: Fn(&String) -> Option<Option<Lifetime>>,
    requires forall|id:&String| lookup.requires((id,)),
    ensures match out {
        Ok(()) => forall|i:int| 0 <= i < ids.len() ==> accepted(#[trigger] ids@[i],at,lookup),
        Err(reason) => exists|i:int| 0 <= i < ids.len()
            && (forall|j:int| 0 <= j < i ==> accepted(#[trigger] ids@[j],at,lookup))
            && match reason {
                Denial::Missing => lookup.ensures((&(#[trigger] ids@[i]),),None),
                Denial::Closed(index) => index == i && exists|w:Option<Lifetime>|
                    #[trigger] lookup.ensures((&ids@[i],),Some(w)) && !eligible(w,at),
            },
    },
{
    let mut i = 0;
    while i < ids.len()
        invariant i <= ids.len(), forall|id:&String| lookup.requires((id,)),
            forall|j:int| 0 <= j < i ==> accepted(#[trigger] ids@[j],at,lookup),
        decreases ids.len() - i,
    {
        let row = lookup(&ids[i]);
        assert(lookup.ensures((&ids@[i as int],),row));
        let Some(window) = row else { return Err(Denial::Missing); };
        if admit_window(window, at).is_err() { return Err(Denial::Closed(i)); }
        assert(accepted(ids@[i as int],at,lookup));
        i += 1;
    }
    Ok(())
}

pub fn entry_bytes(directory: bool, file: bool, symlink: bool, len: u64) -> (size: Option<u64>)
    ensures
        size.is_some() == (directory || file || symlink),
        size.is_some() ==> size.unwrap() == if directory { 0u64 } else { len },
{
    if directory { Some(0) } else if file || symlink { Some(len) } else { None }
}

pub enum Child { Skip, Full, Observe }

pub fn directory_slot(names: usize, limit: usize) -> (fits: bool)
    ensures fits == (names < limit),
{
    names < limit
}

/// Commit the byte total and cursor together only when the sum fits.
pub fn account_child(total: &mut u64, offset: &mut usize, next: usize, bytes: u64)
    -> (result: Result<(), String>)
    ensures
        if *old(total) as int + bytes <= u64::MAX {
            result is Ok && *final(total) == *old(total) as int + bytes && *final(offset) == next
        } else {
            result is Err && result->Err_0@ == "tree byte overflow"@
                && *final(total) == *old(total) && *final(offset) == *old(offset)
        },
{
    match total.checked_add(bytes) {
        Some(sum) => {
            *total = sum;
            *offset = next;
            Ok(())
        },
        None => Err("tree byte overflow".to_string()),
    }
}

pub fn child(name: &str, entries: usize, limit: usize) -> (action: Child)
    ensures
        (action is Skip) == (name@ == "."@ || name@ == ".."@),
        (action is Full) == (name@ != "."@ && name@ != ".."@ && entries >= limit),
        (action is Observe) == (name@ != "."@ && name@ != ".."@ && entries < limit),
{
    if name == "." || name == ".." { Child::Skip }
    else if entries >= limit { Child::Full }
    else { Child::Observe }
}


/// Keep the observed entry on the cursor stack as well as in the ordered manifest.
fn duplicate(entry: &Entry) -> (copy: Entry)
    ensures copy == *entry,
{
    Entry {
        path: entry.path.clone(), identity: entry.identity.clone(), stamp: entry.stamp.clone(),
        bytes: entry.bytes, directory: entry.directory, allocated_bytes: entry.allocated_bytes,
    }
}

pub open spec fn pushed(pending: Seq<Cursor>, entry: Entry) -> Seq<Cursor> {
    if entry.directory {
        pending.push(Cursor {entry, offset:0, children:None})
    } else { pending }
}

fn record(entries: &mut Vec<Entry>, pending: &mut Vec<Cursor>, entry: Entry)
    ensures final(entries)@ == old(entries)@.push(entry),
        final(pending)@ == pushed(old(pending)@,entry),
{
    if entry.directory {
        pending.push(Cursor { entry:duplicate(&entry), offset:0, children:None });
    }
    entries.push(entry);
}

pub(crate) fn validate_observed(entry:&Entry, current:Result<Entry,String>, batch:bool)
    -> (out:Result<(),String>)
    ensures match current {
        Err(e) => out == Err::<(),String>(e),
        Ok(now) => {
            let id = vstd::utf8::encode_utf8(entry.identity@);
            let stamp = vstd::utf8::encode_utf8(entry.stamp@);
            let seen = vstd::utf8::encode_utf8(now.stamp@);
            &&& out.is_ok() == (id == vstd::utf8::encode_utf8(now.identity@) && (entry.directory
                || stamp == seen || (batch && super::regular_file(id) && super::same_data(stamp,seen))))
            &&& out is Err ==> out->Err_0@ == "sealed descendant identity/content changed; preserve replacement"@
        },
    },
{
    let observed = current?;
    if !super::sealed_member_matches(entry.identity.as_str().as_bytes(),observed.identity.as_str().as_bytes(),
        entry.directory,entry.stamp.as_str().as_bytes(),observed.stamp.as_str().as_bytes(),batch) {
        return Err("sealed descendant identity/content changed; preserve replacement".to_string());
    }
    Ok(())
}

pub(crate) fn allocation(blocks:u64) -> (out:Option<u64>)
    ensures if blocks * 512 > u64::MAX { out is None }
        else { out == Some((blocks * 512) as u64) },
{
    blocks.checked_mul(512)
}

pub(crate) fn observed_bytes(directory:bool,file:bool,link:bool,length:u64) -> (out:Result<u64,String>)
    ensures if directory { out == Ok::<u64,String>(0) }
        else if file || link { out == Ok::<u64,String>(length) }
        else { out is Err && out->Err_0@ == "special tree entry; preserve original"@ },
{
    match entry_bytes(directory,file,link,length) {
        Some(bytes) => Ok(bytes),
        None => Err("special tree entry; preserve original".to_string()),
    }
}

/// Names returned in order by this directory handle.
#[verifier::prophetic]
pub open spec fn enumerated<S,T,N,D>(start:S, end:S, names:Seq<String>, next:N, decode:D) -> bool
    where N: Fn(S) -> (S,Option<T>), D: Fn(T) -> Result<String,String>,
    decreases names.len(),
{
    if names.len() == 0 { start == end }
    else {
        exists|previous:S, item:T| #[trigger] next.ensures((previous,),(end,Some(item)))
            && decode.ensures((item,),Ok(names.last()))
            && enumerated(start,previous,names.drop_last(),next,decode)
    }
}

/// Check the slot before decoding a directory item, even an unreadable one.
pub(crate) fn snapshot<S,T,N,D>(start:S, limit:usize, next:N, decode:D)
    -> (out:Result<Vec<String>,SealError>)
    where N: Fn(S) -> (S,Option<T>), D: Fn(T) -> Result<String,String>,
    requires forall|s:S| next.requires((s,)), forall|item:T| decode.requires((item,)),
    ensures match out {
        Ok(names) => names.len() <= limit && exists|before:S, end:S|
            #[trigger] next.ensures((before,),(end,None))
            && enumerated(start,before,names@,next,decode),
        Err(e) => exists|before:S, end:S, names:Seq<String>, item:T|
            #[trigger] next.ensures((before,),(end,Some(item)))
            && #[trigger] enumerated(start,before,names,next,decode)
            && if names.len() == limit { e is DirectoryCapacity }
                else { names.len() < limit && e is Observation && decode.ensures((item,),Err(e->Observation_0)) },
    },
{
    let mut state = start;
    let mut names = Vec::new();
    loop
        invariant names.len() <= limit, enumerated(start,state,names@,next,decode),
            forall|s:S| next.requires((s,)), forall|item:T| decode.requires((item,)),
        decreases limit - names.len(),
    {
        let read = next(state);
        assert(next.ensures((state,),read));
        let Some(item) = read.1 else { return Ok(names); };
        if !directory_slot(names.len(),limit) { return Err(SealError::DirectoryCapacity); }
        let decoded = decode(item);
        assert(decode.ensures((item,),decoded));
        match decoded {
            Err(e) => return Err(SealError::Observation(e)),
            Ok(name) => {
                let ghost previous = names@;
                names.push(name);
                assert(enumerated(start,read.0,names@,next,decode)) by {
                    reveal_with_fuel(enumerated,2);
                    assert(names@.drop_last() =~= previous);
                    assert(next.ensures((state,),(read.0,Some(item))));
                    assert(decode.ensures((item,),Ok(names@.last())));
                }
            }
        }
        state = read.0;
    }
}

pub open spec fn unchanged(entry: Entry, current: Entry) -> bool {
    entry.identity@ == current.identity@ && entry.stamp@ == current.stamp@
}

#[verifier::prophetic]
pub open spec fn prepared<F>(before:Cursor, current:Result<Entry,String>, limit:usize,
    load:F, after:Cursor, result:Result<(),SealError>) -> bool
    where F: FnOnce(&String,usize) -> Result<Vec<String>,SealError>,
{
    &&& before.entry == after.entry && before.offset == after.offset
    &&& result.is_err() ==> after == before
    &&& match current {
        Err(e) => result == Err::<(),SealError>(SealError::Observation(e)),
        Ok(now) => if !unchanged(before.entry,now) {
            result is Err && result->Err_0 is Observation
                && result->Err_0->Observation_0@ == "tree changed while sealing identities; preserve original"@
        } else if before.children is Some {
            result is Ok && after == before
        } else {
            match result {
                Err(e) => load.ensures((&before.entry.path,limit),Err(e)),
                Ok(()) => after.children is Some
                    && load.ensures((&before.entry.path,limit),Ok(after.children->Some_0)),
            }
        },
    }
}

pub(crate) fn prepare<F>(cursor: &mut Cursor, current:Result<Entry,String>, limit:usize, load:F)
    -> (result:Result<(),SealError>)
    where F: FnOnce(&String,usize) -> Result<Vec<String>,SealError>,
    requires current is Ok && unchanged(old(cursor).entry,current->Ok_0) && old(cursor).children is None
        ==> load.requires((&old(cursor).entry.path,limit)),
    ensures prepared(*old(cursor),current,limit,load,*final(cursor),result),
{
    let now = match current { Ok(e) => e, Err(e) => return Err(SealError::Observation(e)) };
    if now.identity.as_str() != cursor.entry.identity.as_str()
        || now.stamp.as_str() != cursor.entry.stamp.as_str() {
        return Err(SealError::Observation("tree changed while sealing identities; preserve original".to_string()));
    }
    if cursor.children.is_none() {
        cursor.children = Some(load(&cursor.entry.path,limit)?);
    }
    Ok(())
}

pub enum Visit { End, Skip, Add(Entry) }

pub open spec fn has_name(cursor:Cursor) -> bool {
    cursor.children is Some && cursor.offset < cursor.children->Some_0.len()
}

#[verifier::prophetic]
pub open spec fn visited<F>(before:Cursor, total:u64, count:usize, limit:usize, inspect:F,
    after:Cursor, bytes:u64, out:Result<Visit,SealError>) -> bool
    where F: FnOnce(&String,&String) -> Result<Entry,String>,
{
    &&& after.entry == before.entry && after.children == before.children
    &&& out is Err ==> (after == before && bytes == total)
    &&& if !has_name(before) {
        out == Ok::<Visit,SealError>(Visit::End) && after == before && bytes == total
    } else {
        let name = before.children->Some_0@[before.offset as int];
        if name@ == "."@ || name@ == ".."@ {
            out == Ok::<Visit,SealError>(Visit::Skip) && after.offset == before.offset + 1 && bytes == total
        } else if count >= limit {
            out == Err::<Visit,SealError>(SealError::TreeCapacity)
        } else {
            exists|value:Result<Entry,String>| #[trigger] inspect.ensures((&before.entry.path,&name),value)
                && match value {
                    Err(e) => out == Err::<Visit,SealError>(SealError::Observation(e)),
                    Ok(entry) => if total + entry.bytes > u64::MAX {
                        out is Err && out->Err_0 is Observation
                            && out->Err_0->Observation_0@ == "tree byte overflow"@
                    } else {
                        out == Ok::<Visit,SealError>(Visit::Add(entry))
                            && bytes == total + entry.bytes && after.offset == before.offset + 1
                    },
                }
        }
    }
}

pub(crate) fn visit<F>(cursor:&mut Cursor, total:&mut u64, count:usize, limit:usize, inspect:F)
    -> (out:Result<Visit,SealError>)
    where F: FnOnce(&String,&String) -> Result<Entry,String>,
    requires forall|p:&String, n:&String| inspect.requires((p,n)),
    ensures visited(*old(cursor),*old(total),count,limit,inspect,*final(cursor),*final(total),out),
{
    let Some(names) = &cursor.children else { return Ok(Visit::End); };
    if cursor.offset >= names.len() { return Ok(Visit::End); }
    let name = &names[cursor.offset];
    let next = cursor.offset + 1;
    match child(name.as_str(),count,limit) {
        Child::Skip => {
            cursor.offset = next;
            Ok(Visit::Skip)
        }
        Child::Full => Err(SealError::TreeCapacity),
        Child::Observe => {
            let read = inspect(&cursor.entry.path,name);
            assert(inspect.ensures((&cursor.entry.path,name),read));
            let entry = match read {
                Ok(entry) => entry,
                Err(e) => return Err(SealError::Observation(e)),
            };
            match account_child(total,&mut cursor.offset,next,entry.bytes) {
                Ok(()) => Ok(Visit::Add(entry)),
                Err(e) => Err(SealError::Observation(e)),
            }
        }
    }
}

pub open spec fn recorded(before: Manifest, after: Manifest, entry:Entry) -> bool {
    &&& after.entries@ == before.entries@.push(entry)
    &&& after.pending@ == pushed(before.pending@,entry)
    &&& after.sealed == !entry.directory
    &&& after.bytes == entry.bytes
}

/// A committed snapshot survives failure to inspect the selected child.
pub open spec fn applied(before:Manifest, after:Manifest, cursor:Cursor,
    selected:Result<Visit,SealError>, out:Result<(),SealError>) -> bool {
    let rest = before.pending@.drop_last();
    match selected {
        Err(e) => out == Err::<(),SealError>(e) && !after.sealed
            && after.entries == before.entries && after.pending@ == rest.push(cursor),
        Ok(Visit::End) => out is Ok && after.pending@ == rest
            && after.entries == before.entries && after.sealed == (rest.len() == 0),
        Ok(Visit::Skip) => out is Ok && after.pending@ == rest.push(cursor)
            && after.entries == before.entries && !after.sealed,
        Ok(Visit::Add(entry)) => out is Ok && !after.sealed
            && after.entries@ == before.entries@.push(entry)
            && after.pending@ == pushed(rest.push(cursor),entry),
    }
}

#[verifier::prophetic]
pub open spec fn continued<L,F>(before: Manifest, after: Manifest, current: Result<Entry,String>,
    limit: usize, load: L, inspect: F, out: Result<(),SealError>) -> bool
    where L: FnOnce(&String,usize) -> Result<Vec<String>,SealError>,
          F: FnOnce(&String,&String) -> Result<Entry,String>,
{
    let top = before.pending@.last();
    exists|ready:Cursor,status:Result<(),SealError>|
        #[trigger] prepared(top,current,limit,load,ready,status)
        && match status {
            Err(e) => out == Err::<(),SealError>(e) && after.pending@ == before.pending@
                && after.entries == before.entries && after.bytes == before.bytes && !after.sealed,
            Ok(()) => exists|last:Cursor, selected:Result<Visit,SealError>|
                #[trigger] visited(ready,before.bytes,before.entries.len(),limit,inspect,last,after.bytes,selected)
                && applied(before,after,last,selected,out),
        }
}

/// Use one observation and at most one child per step. No IO after sealing.
pub(crate) fn advance<O,L,F>(manifest:&mut Manifest, path:&str, limit:usize,
    observe:O, load:L, inspect:F) -> (out:Result<(),SealError>)
    where O: FnOnce(&str) -> Result<Entry,String>,
          L: FnOnce(&String,usize) -> Result<Vec<String>,SealError>,
          F: FnOnce(&String,&String) -> Result<Entry,String>,
    requires !old(manifest).sealed ==> (forall|p:&str| observe.requires((p,))),
        !old(manifest).sealed ==> (forall|p:&String| load.requires((p,limit))),
        !old(manifest).sealed ==> (forall|p:&String, n:&String| inspect.requires((p,n))),
    ensures ({
        let before = *old(manifest);
        let after = *final(manifest);
        if before.sealed { out is Ok && after == before }
        else if before.entries.len() == 0 {
            exists|root:Result<Entry,String>| #[trigger] observe.ensures((path,),root) && match root {
                Err(e) => after == before && out == Err::<(),SealError>(SealError::Observation(e)),
                Ok(entry) => out is Ok && recorded(before,after,entry),
            }
        } else if before.pending.len() == 0 {
            out is Ok && after.sealed && after.entries == before.entries
                && after.pending == before.pending && after.bytes == before.bytes
        } else {
            exists|dir:&str, current:Result<Entry,String>|
                #[trigger] observe.ensures((dir,),current) && dir@ == before.pending@.last().entry.path@
                && continued(before,after,current,limit,load,inspect,out)
        }
    }),
{
    if manifest.sealed { return Ok(()); }
    if manifest.entries.is_empty() {
        let root = observe(path);
        assert(observe.ensures((path,),root));
        let entry = match root {
            Ok(entry) => entry,
            Err(e) => return Err(SealError::Observation(e)),
        };
        manifest.bytes = entry.bytes;
        manifest.sealed = !entry.directory;
        record(&mut manifest.entries,&mut manifest.pending,entry);
        return Ok(());
    }
    if manifest.pending.is_empty() {
        manifest.sealed = true;
        return Ok(());
    }
    let mut cursor = manifest.pending.pop().unwrap();
    let dir = cursor.entry.path.as_str();
    let current = observe(dir);
    assert(observe.ensures((dir,),current));
    let status = prepare(&mut cursor,current,limit,load);
    if let Err(e) = status {
        manifest.pending.push(cursor);
        assert(manifest.pending@ =~= old(manifest).pending@);
        return Err(e);
    }
    let ghost ready = cursor;
    let selected = visit(&mut cursor,&mut manifest.bytes,manifest.entries.len(),limit,inspect);
    let ghost last = cursor;
    let result = match selected {
        Err(e) => { manifest.pending.push(cursor); Err(e) }
        Ok(Visit::End) => { manifest.sealed = manifest.pending.is_empty(); Ok(()) }
        Ok(Visit::Skip) => { manifest.pending.push(cursor); Ok(()) }
        Ok(Visit::Add(entry)) => {
            manifest.pending.push(cursor);
            record(&mut manifest.entries,&mut manifest.pending,entry);
            Ok(())
        }
    };
    assert(prepared(old(manifest).pending@.last(),current,limit,load,ready,status));
    assert(visited(ready,old(manifest).bytes,old(manifest).entries.len(),limit,inspect,last,manifest.bytes,selected));
    assert(applied(*old(manifest),*manifest,last,selected,result));
    assert(continued(*old(manifest),*manifest,current,limit,load,inspect,result));
    result
}
}

#[cfg(not(verus_keep_ghost))]
use crate::artifact_disposal::{entry_path, identity};
#[cfg(not(verus_keep_ghost))]
use std::{fs, path::Path};

#[cfg(not(verus_keep_ghost))]
use super::super::{Inventory, Ledger, Output, no_symlink_parents, now};
#[cfg(not(verus_keep_ghost))]
use std::time::UNIX_EPOCH;

#[cfg(not(verus_keep_ghost))]
// verus-boundary e913c400e62f4ca6adfda8137f998387c669f27b16e92b46bb06cc92ccd5ef86 Formats the original diagnostic for the ID refused by admit_window.
fn closed(id: &str) -> String {
    format!(
        "output creation deadline closed: {id}; transfer valuable bytes and consumers before expiry"
    )
}

#[cfg(not(verus_keep_ghost))]
impl Output {
    // verus-boundary 7753918fdc2a722c4c1a04d9d416acd8814d041061da786f46fe6a1421f0faee Passes the stored lifetime to the verified expiry cap.
    pub(in super::super) fn bound_expiry(&self, requested: u64) -> u64 {
        cap_expiry(requested, self.lifetime.clone())
    }

    // verus-boundary ec1faf51f91ab0f42cc1d2735e2ab26429de286ef9252de23517ef9473b208f4 Attaches the output identifier to a verified admission error.
    pub(in super::super) fn admit(&self, observed: u64) -> Result<(), String> {
        admit_window(self.lifetime.clone(), observed).map_err(|()| closed(&self.id))
    }
}

#[cfg(not(verus_keep_ghost))]
impl Inventory {
    // verus-boundary 0d2d7d43864dab40b049da435a3d3a2c1b7253748274b027342babba84aba631 Supplies one clock reading and exact ledger lookups. Renders the first rejection from admit_ids.
    pub(in super::super) fn admit(&self, ledger: &Ledger, ids: &[String]) -> Result<(), String> {
        admit_ids(ids, now()?, |id| {
            ledger
                .outputs
                .iter()
                .find(|output| output.id == *id)
                .map(|o| o.lifetime.clone())
        })
        .map_err(|reason| match reason {
            Denial::Missing => "required original unavailable".to_string(),
            Denial::Closed(i) => closed(&ids[i]),
        })
    }

    // verus-boundary c05f137aed306a2bfb15699ae725a15178718dc52362d27a1f31a5ef3c788e05 Supplies OS path, identity, birth and clock observations to migrate. Lifetime::new uses the checked deadline_from.
    pub(in super::super) fn lifetime_for_existing(
        &self,
        output: &Output,
        window: Option<u64>,
    ) -> Result<Option<Lifetime>, String> {
        migrate(
            output.lifetime.clone(),
            window,
            &output.phase,
            output.expires,
            &output.identity,
            || no_symlink_parents(&self.root, &output.path),
            |path| matches!(fs::symlink_metadata(path), Err(e) if e.kind() == std::io::ErrorKind::NotFound),
            |path| identity(path),
            |path| {
                let time = fs::symlink_metadata(path)
                    .map_err(|e| e.to_string())?
                    .created()
                    .map_err(|e| {
                        format!("original birth time unavailable; preserve before migration: {e}")
                    })?;
                Ok(time
                    .duration_since(UNIX_EPOCH)
                    .map_err(|e| e.to_string())?
                    .as_secs())
            },
            |path| identity(path),
            now,
            Lifetime::new,
        )
    }

    // verus-boundary 1288ed595e4fd3e3013fc6af48ca1360569300a04d937abea1dc786f42c65a92 Reads wall time and configured retention periods for metadata_expiry.
    pub(in super::super) fn metadata_creation_expiry(&self) -> Result<u64, String> {
        Ok(metadata_expiry(
            now()?,
            self.policy.metadata_keep_seconds,
            self.policy.max_lifetime_seconds,
        ))
    }

    // verus-boundary a8bf185c103e69aec40d9c8fa2d10fbff7d23ec7f7d2f78f5e00624448ac86da Converts the OS birth timestamp to Unix seconds. Only an unsupported timestamp supplies no observation.
    pub(in super::super) fn metadata_directory_deadline(
        &self,
        directory: &Path,
        stored: u64,
        observed: u64,
    ) -> Result<u64, String> {
        directory_deadline(stored, observed, self.policy.max_lifetime_seconds, || {
            let metadata = fs::symlink_metadata(directory).map_err(|e| e.to_string())?;
            match metadata.created() {
                Ok(time) => Ok(Some(
                    time.duration_since(UNIX_EPOCH)
                        .map_err(|e| e.to_string())?
                        .as_secs(),
                )),
                Err(e) if e.kind() == std::io::ErrorKind::Unsupported => Ok(None),
                Err(e) => Err(e.to_string()),
            }
        })
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 69f0d3ac0edbd39630237bd9a547673e0de48ad593c5c9c9d996d5ca64e3135e Serializes Unix metadata fields into the existing on-disk timestamp format.
fn stamp(m: &fs::Metadata) -> String {
    use std::os::unix::fs::MetadataExt;
    format!(
        "{}:{}:{}:{}:{}",
        m.len(),
        m.mtime(),
        m.mtime_nsec(),
        m.ctime(),
        m.ctime_nsec()
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 94d2db420fc281b67f4cba64b52a2b59faab13447c8daa91035dd52d2aef4e35 Supplies OS metadata and physical identity to observed_bytes and allocation. File type and timestamps are external observations.
pub(crate) fn observe(root: &Path, path: &str) -> Result<Entry, String> {
    let physical = entry_path(root, path)?;
    let m = fs::symlink_metadata(&physical).map_err(|e| e.to_string())?;
    let bytes = observed_bytes(m.is_dir(), m.is_file(), m.file_type().is_symlink(), m.len())?;
    Ok(Entry {
        path: path.into(),
        identity: identity(&physical)?,
        stamp: stamp(&m),
        bytes,
        directory: m.is_dir(),
        allocated_bytes: {
            use std::os::unix::fs::MetadataExt;
            allocation(m.blocks())
        },
    })
}

#[cfg(not(verus_keep_ghost))]
impl Manifest {
    /// Observe the live directory, snapshot it once and consume at most one name.
    // verus-boundary f1d5959e38c4dea0ae71c1fa4fffa4e9b88b7f53685b5cc7e4252d8275b054cc Passes native entry lookup, ReadDir and name decoding to advance and snapshot. Cursor transitions, capacity and errors are verified there.
    pub fn step(&mut self, root: &Path, path: &str, limit: usize) -> Result<(), SealError> {
        advance(
            self,
            path,
            limit,
            |name| observe(root, name),
            |directory, cap| {
                let physical = entry_path(root, directory).map_err(SealError::Observation)?;
                let items =
                    fs::read_dir(physical).map_err(|e| SealError::Observation(e.to_string()))?;
                snapshot(
                    items,
                    cap,
                    |mut items| {
                        let item = items.next();
                        (items, item)
                    },
                    |item| {
                        item.map_err(|e| e.to_string())?
                            .file_name()
                            .into_string()
                            .map_err(|_| "tree path UTF8".to_owned())
                    },
                )
            },
            |parent, name| observe(root, &format!("{parent}/{name}")),
        )
    }

    // verus-boundary 0f49cbded308fdf6a57b631565b7dbcfd3b7c0323411dddd686a7088f1eae2b6 Binds the native root to validate_for_disposal without batch semantics.
    pub fn validate(entry: &Entry, root: &Path) -> Result<(), String> {
        Self::validate_for_disposal(entry, root, false)
    }

    // verus-boundary c3bf8734b6fb4f6dd1233d51de190cde39008e9d76100bf59c500f69a01a62f2 Connects the native entry observation to validate_observed and the sealed member comparison.
    pub fn validate_for_disposal(
        entry: &Entry,
        root: &Path,
        batch_directory: bool,
    ) -> Result<(), String> {
        validate_observed(entry, observe(root, &entry.path), batch_directory)
    }
}
