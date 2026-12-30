//! Decisions before admitting an entry into a sealed tree.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use super::SealError;
#[cfg(verus_keep_ghost)]
use super::{previous_colon, regular_file, same_data, stamp_data_end};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};

verus! {

impl SealError {
    pub(crate) fn into_message(self) -> (message: String)
        ensures message@ == match self {
            Self::DirectoryCapacity => "directory identity capacity; preserve original"@,
            Self::TreeCapacity => "tree identity manifest capacity; preserve original"@,
            Self::Observation(error) => error@,
        },
    {
        match self {
            Self::DirectoryCapacity => "directory identity capacity; preserve original".to_owned(),
            Self::TreeCapacity => "tree identity manifest capacity; preserve original".to_owned(),
            Self::Observation(error) => error,
        }
    }

    pub(crate) fn permits_overflow(&self, tree: bool) -> (permitted: bool)
        ensures permitted == (tree && matches!(self, Self::DirectoryCapacity | Self::TreeCapacity)),
    {
        tree && matches!(self, Self::DirectoryCapacity | Self::TreeCapacity)
    }
}

/// Return true only after the capacity fallback has been persisted.
pub(crate) fn persist_seal<S, F, G>(step: Result<(), SealError>, tree: bool,
    state: S, save: F, dispose: G) -> (out: Result<bool, String>)
    where F: FnOnce(S) -> Result<(), String>, G: FnOnce(S) -> Result<(), String>,
    requires save.requires((state,)), dispose.requires((state,)),
    ensures match step {
        Ok(()) => match out {
            Ok(stop) => !stop && save.ensures((state,), Ok::<(), String>(())),
            Err(e) => save.ensures((state,), Err::<(), String>(e)),
        },
        Err(error) => if tree && matches!(error, SealError::DirectoryCapacity | SealError::TreeCapacity) {
            match out {
                Ok(stop) => stop && dispose.ensures((state,), Ok::<(), String>(())),
                Err(e) => dispose.ensures((state,), Err::<(), String>(e)),
            }
        } else {
            out is Err && out->Err_0@ == match error {
                SealError::DirectoryCapacity => "directory identity capacity; preserve original"@,
                SealError::TreeCapacity => "tree identity manifest capacity; preserve original"@,
                SealError::Observation(e) => e@,
            }
        },
    },
{
    match step {
        Ok(()) => { save(state)?; Ok(false) },
        Err(error) => {
            if !error.permits_overflow(tree) { return Err(error.into_message()); }
            dispose(state)?;
            Ok(true)
        },
    }
}

fn last_colon(stamp: &[u8], end: usize) -> (found: Option<usize>)
    requires end <= stamp.len(),
    ensures match found {
        Some(i) => i < end && i as int == previous_colon(stamp@, end as int),
        None => previous_colon(stamp@, end as int) == -1,
    },
{
    let mut i = end;
    while i > 0
        invariant i <= end <= stamp.len(),
            previous_colon(stamp@, i as int) == previous_colon(stamp@, end as int),
        decreases i,
    {
        if stamp[i - 1] == 58 { return Some(i - 1); }
        i -= 1;
    }
    None
}

fn data_end(stamp: &[u8]) -> (found: Option<usize>)
    ensures match found {
        Some(i) => i < stamp.len() && i as int == stamp_data_end(stamp@),
        None => stamp_data_end(stamp@) == -1,
    },
{
    match last_colon(stamp, stamp.len()) {
        Some(last) => last_colon(stamp, last),
        None => None,
    }
}

fn same_prefix(left: &[u8], right: &[u8], len: usize) -> (same: bool)
    requires len <= left.len(), len <= right.len(),
    ensures same == (left@.take(len as int) =~= right@.take(len as int)),
{
    let mut i = 0;
    while i < len
        invariant i <= len <= left.len(), len <= right.len(),
            forall|k: int| 0 <= k < i ==> left@[k] == right@[k],
        decreases len - i,
    {
        if left[i] != right[i] {
            assert(left@.take(len as int)[i as int] != right@.take(len as int)[i as int]);
            return false;
        }
        i += 1;
    }
    assert(left@.take(len as int) =~= right@.take(len as int));
    true
}

fn same_bytes(left: &[u8], right: &[u8]) -> (same: bool)
    ensures same == (left@ =~= right@),
{
    if left.len() != right.len() { return false; }
    assert(left@.take(left.len() as int) =~= left@);
    assert(right@.take(left.len() as int) =~= right@);
    same_prefix(left, right, left.len())
}

fn regular_file_identity(identity: &[u8]) -> (file: bool)
    ensures file == regular_file(identity@),
{
    let n = identity.len();
    n >= 5 && identity[n - 5] == 58 && identity[n - 4] == 102
        && identity[n - 3] == 105 && identity[n - 2] == 108 && identity[n - 1] == 101
}

/// Compare the sealed and observed bytes before any member can be unlinked.
pub fn sealed_member_matches(identity: &[u8], observed_identity: &[u8], directory: bool,
    stamp: &[u8], observed_stamp: &[u8], batch_directory: bool) -> (accepted: bool)
    ensures accepted == (identity@ == observed_identity@ && (directory || stamp@ == observed_stamp@
        || (batch_directory && regular_file(identity@) && same_data(stamp@, observed_stamp@)))),
{
    if !same_bytes(identity, observed_identity) { return false; }
    if directory || same_bytes(stamp, observed_stamp) { return true; }
    if !batch_directory || !regular_file_identity(identity) { return false; }
    match (data_end(stamp), data_end(observed_stamp)) {
        (Some(left), Some(right)) => left == right && same_prefix(stamp, observed_stamp, left),
        _ => false,
    }
}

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

/// Mathematical sum of the observations that exist. A missing entry
/// invalidates a complete measurement, but leaves other observations intact.
pub open spec fn observed_allocation(rows: Seq<Entry>, n: int) -> nat
    decreases n,
{
    if n <= 0 || n > rows.len() { 0 }
    else { observed_allocation(rows, n - 1) + match rows[n-1].allocated_bytes {
        Some(bytes) => bytes as nat, None => 0nat,
    } }
}

/// The round can report a partial sum. A declaration needs the whole tree.
pub(crate) fn measured_allocation(m: &Manifest) -> (result: (Option<u64>, bool))
    ensures ({
        let sum = observed_allocation(m.entries@, m.entries.len() as int);
        result.0 == (if sum <= u64::MAX { Some(sum as u64) } else { None })
            && result.1 == (sum <= u64::MAX && m.sealed && forall|j:int| 0 <= j < m.entries.len()
                ==> (#[trigger] m.entries@[j]).allocated_bytes is Some)
    }),
{
    let mut i = 0;
    let mut total = Some(0u64);
    let mut complete = m.sealed;
    while i < m.entries.len()
        invariant
            i <= m.entries.len(),
            total == (if observed_allocation(m.entries@, i as int) <= u64::MAX {
                Some(observed_allocation(m.entries@, i as int) as u64)
            } else { None }),
            complete == (m.sealed && forall|j:int| 0 <= j < i
                ==> (#[trigger] m.entries@[j]).allocated_bytes is Some),
        decreases m.entries.len() - i,
    {
        match m.entries[i].allocated_bytes {
            Some(n) => if let Some(previous) = total { total = previous.checked_add(n); },
            None => complete = false,
        }
        i += 1;
    }
    (total, complete && total.is_some())
}

pub(crate) struct RetainedOutput<'a> {
    pub manifest: &'a Manifest,
    pub phase: &'a str,
    pub length: Option<u64>,
    pub removed: u64,
    pub reserved: u64,
    pub limit: Option<u64>,
}

/// In RETAINED_MEASUREMENT_FIELDS order. None is an unrepresentable sum.
pub(crate) fn retained_measurements(output: Option<RetainedOutput>, retired: usize, max: u64)
    -> (row: [Option<u64>; 8])
    ensures match output {
        None => row == [Some(0), Some(retired as u64), Some(0), Some(0),
                        Some(0), Some(0), Some(0), Some(0)],
        Some(o) => {
            let m = o.manifest;
            let sum = observed_allocation(m.entries@, m.entries.len() as int);
            let unknown = !m.sealed || sum > u64::MAX || exists|i:int| 0 <= i < m.entries.len()
                && (#[trigger] m.entries@[i]).allocated_bytes is None;
            let absent = o.phase@ == "disposing"@ && m.entries.len() == 0;
            let limit = match o.limit { Some(n) => n, None => max };
            row[0] == Some(1) && row[1] == Some(retired as u64)
                && row[2] == (if absent || o.length is None { Some(0u64) } else { o.length })
                && row[3] == (if sum <= u64::MAX { Some(sum as u64) } else { None })
                && row[4] == Some(if unknown { 1u64 } else { 0u64 })
                && row[5] == Some(if m.sealed { 0u64 } else { 1u64 })
                && row[6] == Some(o.reserved)
                && row[7] == Some(if m.bytes > o.removed as int + limit { 1u64 } else { 0u64 })
        },
    },
{
    let Some(o) = output else {
        return [Some(0), Some(retired as u64), Some(0), Some(0), Some(0), Some(0), Some(0), Some(0)];
    };
    let m = o.manifest;
    let (allocated, complete) = measured_allocation(m);
    let logical = match o.length {
        Some(n) if o.phase != "disposing" || !m.entries.is_empty() => n,
        _ => 0,
    };
    let limit = match o.limit { Some(n) => n, None => max };
    [Some(1), Some(retired as u64), Some(logical), allocated,
        Some(if complete { 0 } else { 1 }), Some(if m.sealed { 0 } else { 1 }),
        Some(o.reserved), Some(if m.bytes.saturating_sub(o.removed) > limit { 1 } else { 0 })]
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

/// Keep the longer diagnostic window within the original creation deadline.
pub(crate) fn diagnostic_expiry(
    previous: u64,
    observed: u64,
    keep: u64,
    window: Option<Lifetime>,
) -> (expires: u64)
    ensures ({
        let sum = observed as int + keep as int;
        let extended = if sum <= u64::MAX as int { sum } else { u64::MAX as int };
        let requested = if previous as int >= extended { previous as int } else { extended };
        expires as int == match window {
            Some(w) if (w.deadline as int) < requested => w.deadline as int,
            _ => requested,
        }
    }),
{
    let extended = observed.saturating_add(keep);
    let requested = if previous >= extended { previous } else { extended };
    cap_expiry(requested, window)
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

/// Thread the actual set of IDs or member paths through the checks. An error
/// must come from the first failing row after a successful prefix.
#[verifier::prophetic]
pub open spec fn rows_checked<'a,T,S,F>(rows: &'a [T], initial: S, check: F, states: Seq<S>) -> bool
    where F: Fn(S,&'a T) -> Result<S,String>,
{
    &&& 1 <= states.len() <= rows.len() + 1
    &&& states[0] == initial
    &&& forall|j:int| 0 <= j < states.len()-1 ==>
        check.ensures((states[j],&(#[trigger] rows@[j])),Ok::<S,String>(states[j+1]))
}

pub(crate) fn check_rows<'a,T,S,F>(rows: &'a [T], initial: S, check: F)
    -> (out: Result<S,String>)
    where F: Fn(S,&'a T) -> Result<S,String>,
    requires forall|s:S, row:&'a T| check.requires((s,row)),
    ensures indexed(rows,initial,check,out),
{
    let mut state = initial;
    let ghost mut states = seq![initial];
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(), states.len() == i + 1, states.last() == state,
            rows_checked(rows,initial,check,states),
            forall|s:S, row:&'a T| check.requires((s,row)),
        decreases rows.len() - i,
    {
        let step = check(state,&rows[i]);
        assert(check.ensures((state,&rows@[i as int]),step));
        state = match step {
            Ok(next) => next,
            Err(e) => {
                assert(rows_checked(rows,initial,check,states));
                return Err(e);
            },
        };
        let ghost prior = states;
        proof {
            states = states.push(state);
            assert forall|j:int| 0 <= j < states.len()-1 implies
                #[trigger] check.ensures((states[j],&rows@[j]),Ok::<S,String>(states[j+1])) by {
                if j < i {
                    assert(check.ensures((prior[j],&rows@[j]),Ok::<S,String>(prior[j+1])));
                }
            }
        }
        i += 1;
    }
    assert(rows_checked(rows,initial,check,states));
    Ok(state)
}

/// Only a complete index may be used to resolve references. Forward
/// references are valid, and no consumer is consulted on a failed output.
#[verifier::prophetic]
pub open spec fn indexed<'a,T,S,F>(rows: &'a [T], initial: S, check: F, result: Result<S,String>) -> bool
    where F: Fn(S,&'a T) -> Result<S,String>,
{
    exists|states:Seq<S>| #[trigger] rows_checked(rows,initial,check,states)
        && match result {
            Ok(s) => states.len() == rows.len()+1 && states.last() == s,
            Err(e) => states.len() <= rows.len()
                && check.ensures((states.last(),&rows@[states.len()-1]),Err::<S,String>(e)),
        }
}

#[verifier::prophetic]
pub open spec fn resolved<'a,T,S,D>(row: &'a T, ids: S, dependency: D) -> bool
    where D: Fn(&S,&'a T) -> Result<(),String>,
{
    exists|r:Result<(),String>| #[trigger] dependency.ensures((&ids,row),r) && r is Ok
}

#[verifier::prophetic]
pub open spec fn dependencies_ok<'a,T,S,D>(rows: &'a [T], ids: S, dependency: D, n: int) -> bool
    where D: Fn(&S,&'a T) -> Result<(),String>,
{
    0 <= n <= rows.len() && forall|i:int| 0 <= i < n ==>
        #[trigger] resolved(&rows@[i],ids,dependency)
}

pub(crate) fn check_inventory<'a,T,S,F,D,C>(rows: &'a [T], initial: S, check: F, dependency: D, consumers: C)
    -> (out: Result<(),String>)
    where F: Fn(S,&'a T) -> Result<S,String>,
        D: Fn(&S,&'a T) -> Result<(),String>, C: FnOnce(&S) -> Result<(),String>,
    requires forall|s:S, row:&'a T| check.requires((s,row)),
        forall|s:&S, row:&'a T| indexed(rows,initial,check,Ok::<S,String>(*s))
            ==> #[trigger] dependency.requires((s,row)),
        forall|s:&S| indexed(rows,initial,check,Ok::<S,String>(*s))
            && dependencies_ok(rows,*s,dependency,rows.len() as int)
            ==> #[trigger] consumers.requires((s,)),
    ensures (out is Err && indexed(rows,initial,check,Err::<S,String>(out->Err_0)))
        || exists|ids:S| #[trigger] indexed(rows,initial,check,Ok::<S,String>(ids))
            && ((out is Err && exists|i:int| #[trigger] dependencies_ok(rows,ids,dependency,i)
                && i < rows.len() && dependency.ensures((&ids,&rows@[i]),out))
                || (dependencies_ok(rows,ids,dependency,rows.len() as int)
                    && consumers.ensures((&ids,),out))),
{
    let collected = check_rows(rows,initial,check);
    assert(indexed(rows,initial,check,collected));
    let ids = collected?;
    let mut i = 0;
    while i < rows.len()
        invariant indexed(rows,initial,check,Ok::<S,String>(ids)),
            dependencies_ok(rows,ids,dependency,i as int),
            forall|s:&S, row:&'a T| indexed(rows,initial,check,Ok::<S,String>(*s))
                ==> #[trigger] dependency.requires((s,row)),
        decreases rows.len() - i,
    {
        let observed = dependency(&ids,&rows[i]);
        assert(dependency.ensures((&ids,&rows@[i as int]),observed));
        if let Err(e) = observed {
            assert(dependencies_ok(rows,ids,dependency,i as int));
            return Err(e);
        }
        assert(resolved(&rows@[i as int],ids,dependency));
        assert(dependencies_ok(rows,ids,dependency,i+1));
        i += 1;
    }
    assert(dependencies_ok(rows,ids,dependency,rows.len() as int));
    consumers(&ids)
}

pub(crate) fn checked_partition<L,F>(loaded: Result<L,String>, check: F) -> (out: Result<L,String>)
    where F: FnOnce(&L) -> Result<(),String>,
    requires loaded is Ok ==> check.requires((&loaded->Ok_0,)),
    ensures match loaded {
        Err(e) => out == Err::<L,String>(e),
        Ok(ledger) => match out {
            Ok(admitted) => admitted == ledger && check.ensures((&ledger,),Ok::<(),String>(())),
            Err(e) => check.ensures((&ledger,),Err::<(),String>(e)),
        },
    },
{
    let ledger = loaded?;
    let result = check(&ledger);
    assert(check.ensures((&ledger,),result));
    result?;
    Ok(ledger)
}

/// The adapter supplies a finite BTreeMap values iterator. Track its exact
/// transitions without copying or sorting the consumer lists.
#[verifier::prophetic]
pub open spec fn consumer_step<'a,I,N,C,E>(before: I, after: I, next: N, check: C) -> bool
    where N: Fn(I) -> (I,Option<&'a Vec<String>>), C: Fn(&'a Vec<String>) -> Result<(),E>,
{
    exists|ids:&'a Vec<String>, r:Result<(),E>|
        #[trigger] next.ensures((before,),(after,Some(ids)))
        && #[trigger] check.ensures((ids,),r) && r is Ok
}

#[verifier::prophetic]
pub open spec fn consumer_prefix<'a,I,N,C,E>(states: Seq<I>, first: I, next: N, check: C) -> bool
    where N: Fn(I) -> (I,Option<&'a Vec<String>>), C: Fn(&'a Vec<String>) -> Result<(),E>,
{
    states.len() > 0 && states[0] == first
        && forall|j:int| 0 <= j < states.len()-1 ==>
            #[trigger] consumer_step(states[j],states[j+1],next,check)
}

pub(crate) fn check_consumers<'a,I,N,C,E>(first: I, next: N, check: C,
    #[cfg(verus_keep_ghost)] Ghost(rank): Ghost<spec_fn(I) -> nat>,
) -> (out: Result<(),E>)
    where N: Fn(I) -> (I,Option<&'a Vec<String>>), C: Fn(&'a Vec<String>) -> Result<(),E>,
    requires forall|i:I| next.requires((i,)),
        forall|ids:&'a Vec<String>| check.requires((ids,)),
        forall|i:I, step:(I,Option<&'a Vec<String>>)| #[trigger] next.ensures((i,),step)
            && step.1 is Some ==> rank(step.0) < rank(i),
    ensures exists|states:Seq<I>, step:(I,Option<&'a Vec<String>>)| #[trigger] consumer_prefix(states,first,next,check)
        && #[trigger] next.ensures((states.last(),),step)
        && match step.1 {
            None => out is Ok,
            Some(ids) => out is Err && check.ensures((ids,),out),
        },
{
    let mut source = first;
    let ghost mut states = seq![first];
    loop
        invariant consumer_prefix(states,first,next,check), source == states.last(),
            forall|i:I| next.requires((i,)),
            forall|ids:&'a Vec<String>| check.requires((ids,)),
            forall|i:I, step:(I,Option<&'a Vec<String>>)| #[trigger] next.ensures((i,),step)
                && step.1 is Some ==> rank(step.0) < rank(i),
        decreases rank(source),
    {
        let step = next(source);
        assert(next.ensures((source,),step));
        let (after, item) = step;
        let Some(ids) = item else { return Ok(()); };
        let result = check(ids);
        assert(check.ensures((ids,),result));
        result?;
        assert(consumer_step(source,after,next,check));
        let ghost prior = states;
        proof {
            states = states.push(after);
            assert forall|j:int| 0 <= j < states.len()-1 implies
                #[trigger] consumer_step(states[j],states[j+1],next,check) by {
                if j < prior.len()-1 {
                    assert(consumer_step(prior[j],prior[j+1],next,check));
                }
            }
        }
        source = after;
    }
}

/// A row contributes its ID only after all of its evidence has passed.
pub(crate) fn index_output<S,P,H,C,M,D>(ids:S, path:&str, lease:&str, relative:P,
    header:H, creation:C, members:M, cursors:D) -> (out:Result<S,String>)
    where P:Fn(&str) -> Result<(),String>, H:FnOnce(S) -> Result<S,String>,
        C:FnOnce() -> Result<(),String>, M:FnOnce() -> Result<(),String>,
        D:FnOnce() -> Result<(),String>,
    requires relative.requires((path,)), relative.requires((lease,)),
        header.requires((ids,)), creation.requires(()), members.requires(()), cursors.requires(()),
    ensures exists|p:Result<(),String>| #[trigger] relative.ensures((path,),p) && match p {
        Err(e) => out == Err::<S,String>(e),
        Ok(()) => exists|l:Result<(),String>| #[trigger] relative.ensures((lease,),l) && match l {
            Err(e) => out == Err::<S,String>(e),
            Ok(()) => exists|h:Result<S,String>| #[trigger] header.ensures((ids,),h) && match h {
                Err(e) => out == Err::<S,String>(e),
                Ok(next) => exists|c:Result<(),String>| #[trigger] creation.ensures((),c) && match c {
                    Err(e) => out == Err::<S,String>(e),
                    Ok(()) => exists|m:Result<(),String>| #[trigger] members.ensures((),m) && match m {
                        Err(e) => out == Err::<S,String>(e),
                        Ok(()) => exists|d:Result<(),String>| #[trigger] cursors.ensures((),d)
                            && match d {
                                Err(e) => out == Err::<S,String>(e),
                                Ok(()) => out == Ok::<S,String>(next),
                            },
                    },
                },
            },
        },
    },
{
    let p = relative(path);
    assert(relative.ensures((path,),p));
    p?;
    let l = relative(lease);
    assert(relative.ensures((lease,),l));
    l?;
    let h = header(ids);
    assert(header.ensures((ids,),h));
    let next = h?;
    let c = creation();
    assert(creation.ensures((),c));
    c?;
    let m = members();
    assert(members.ensures((),m));
    m?;
    let d = cursors();
    assert(cursors.ensures((),d));
    d?;
    Ok(next)
}

pub(crate) fn checked_member<P,F>(base:&[u8], tree:bool, path:&str, relative:P, insert:F)
    -> (out:Result<(),String>)
    where P:FnOnce(&str) -> Result<(),String>, F:FnOnce() -> bool,
    requires relative.requires((path,)), insert.requires(()),
    ensures exists|p:Result<(),String>| #[trigger] relative.ensures((path,),p) && match p {
        Err(e) => out == Err::<(),String>(e),
        Ok(()) => {
            let bytes = vstd::utf8::encode_utf8(path@);
            &&& (out is Err ==> out->Err_0@ == "invalid sealed descendant manifest; preserve originals"@)
            &&& if bytes.len() > 4096 { out is Err } else {
                exists|unique:bool| #[trigger] insert.ensures((),unique)
                    && (out.is_ok() == (unique && (bytes == base@ || (tree && descendant(bytes,base@)))))
            }
        },
    },
{
    let p = relative(path);
    assert(relative.ensures((path,),p));
    p?;
    manifest_path(base,tree,path.as_bytes(),insert)
}

/// A previous policy may still be filling in missing lifetimes.
pub(crate) fn require_window<F>(capped: bool, missing: bool, current: F) -> (required: bool)
    where F: FnOnce() -> bool,
    requires capped && missing ==> current.requires(()),
    ensures if capped && missing { current.ensures((),required) } else { !required },
{
    capped && missing && current()
}

pub(crate) fn check_header<W,S,P>(fresh: bool, window: W, shape: S, scope: P)
    -> (out: Result<(),String>)
    where W: FnOnce() -> bool, S: FnOnce() -> bool, P: FnOnce() -> bool,
    requires fresh ==> window.requires(()),
        fresh && window.ensures((),true) ==> shape.requires(()),
        fresh && window.ensures((),true) && shape.ensures((),true) ==> scope.requires(()),
    ensures if out is Ok {
        fresh && window.ensures((),true) && shape.ensures((),true) && scope.ensures((),true)
    } else {
        out->Err_0@ == "invalid retained output inventory; preserve originals"@
            && (!fresh || window.ensures((),false) || (window.ensures((),true)
                && (shape.ensures((),false) || (shape.ensures((),true) && scope.ensures((),false)))))
    },
{
    if !fresh || !window() || !shape() || !scope() {
        return Err("invalid retained output inventory; preserve originals".to_string());
    }
    Ok(())
}

pub(crate) fn check_creation<F>(phase: &str, staged: Option<&str>, expected: F)
    -> (out: Result<(),String>)
    where F: FnOnce() -> String,
    requires staged is Some ==> expected.requires(()),
    ensures match staged {
        None => out is Ok,
        Some(name) => exists|target:String| #[trigger] expected.ensures((),target)
            && (out.is_ok() == (name@ == target@ && (phase@ == "reserving"@ || phase@ == "creating"@))),
    },
    out is Err ==> out->Err_0@ == "invalid output creation intent; preserve originals"@,
{
    let Some(name) = staged else { return Ok(()); };
    let target = expected();
    assert(expected.ensures((),target));
    creation_intent(phase,name,target.as_str())
}

pub enum References {
    Output { retained: bool, retiring: bool },
    Consumer { limit: usize },
}

/// Only retained frontier members and a retiring report may have outward
/// edges to originals outside this partial load. Root references never may.
pub(crate) fn check_references<F>(from: References, ids: &[String], contains: F)
    -> (out: Result<(),String>)
    where F: Fn(&String) -> bool,
    requires (match from {
        References::Output {retained,retiring} => !retained && !retiring,
        References::Consumer {limit} => ids.len() <= limit,
    }) ==> (forall|id:&String| contains.requires((id,))),
    ensures
        if (from is Output && (from->Output_retained || from->Output_retiring)) { out is Ok }
        else if from is Consumer && ids.len() > from->Consumer_limit { out is Err }
        else {
            if out is Ok {
                forall|j:int| 0 <= j < ids.len() ==> contains.ensures((&(#[trigger] ids@[j]),),true)
            } else {
                exists|i:int| 0 <= i < ids.len() && contains.ensures((&(#[trigger] ids@[i]),),false)
                    && (forall|j:int| 0 <= j < i ==> contains.ensures((&(#[trigger] ids@[j]),),true))
            }
        },
        out is Err ==> out->Err_0@ == if from is Output { "missing retained output dependency"@ }
            else { "missing current consumer output reference"@ },
{
    let message = match from {
        References::Output {retained,retiring} => {
            if retained || retiring { return Ok(()); }
            "missing retained output dependency"
        },
        References::Consumer {limit} => {
            if ids.len() > limit { return Err("missing current consumer output reference".to_string()); }
            "missing current consumer output reference"
        },
    };
    let mut i = 0;
    while i < ids.len()
        invariant i <= ids.len(),
            from is Output ==> !from->Output_retained && !from->Output_retiring,
            from is Consumer ==> ids.len() <= from->Consumer_limit,
            forall|id:&String| contains.requires((id,)),
            forall|j:int| 0 <= j < i ==> contains.ensures((&(#[trigger] ids@[j]),),true),
            message@ == if from is Output { "missing retained output dependency"@ }
                else { "missing current consumer output reference"@ },
        decreases ids.len() - i,
    {
        let ok = contains(&ids[i]);
        assert(contains.ensures((&ids@[i as int],),ok));
        if !ok {
            return Err(message.to_string());
        }
        i += 1;
    }
    Ok(())
}

pub open spec fn prefix(name: Seq<u8>, base: Seq<u8>) -> bool {
    base.len() <= name.len() && name.take(base.len() as int) == base
}

pub open spec fn descendant(name: Seq<u8>, base: Seq<u8>) -> bool {
    prefix(name,base) && name.len() > base.len() && name[base.len() as int] == b'/'
}

fn begins(name: &[u8], base: &[u8]) -> (ok: bool)
    ensures ok == prefix(name@, base@),
{
    if name.len() < base.len() { return false; }
    assert(base@.take(base.len() as int) =~= base@);
    same_prefix(name, base, base.len())
}

pub(crate) fn below(name: &[u8], base: &[u8]) -> (ok: bool)
    ensures ok == descendant(name@, base@),
{
    name.len() > base.len() && name[base.len()] == b'/' && begins(name, base)
}

pub open spec fn address_byte(b:u8) -> bool {
    48 <= b <= 57 || 65 <= b <= 90 || 97 <= b <= 122 || b == 45
}

pub(crate) fn output_address(id:&[u8]) -> (out:Result<(),String>)
    ensures out.is_ok() == (id.len() <= 128 && prefix(id@, seq![b'o',b'u',b't',b'p',b'u',b't',b'-'])
        && forall|j:int| 0 <= j < id.len() ==> address_byte(#[trigger] id@[j])),
        out is Err ==> out->Err_0@ == "invalid retained output address"@,
{
    if !begins(id, &[b'o',b'u',b't',b'p',b'u',b't',b'-']) || id.len() > 128 {
        return Err("invalid retained output address".to_string());
    }
    let mut i = 0;
    while i < id.len()
        invariant i <= id.len(), forall|j:int| 0 <= j < i ==> address_byte(#[trigger] id@[j]),
        decreases id.len()-i,
    {
        let b = id[i];
        if !((48 <= b && b <= 57) || (65 <= b && b <= 90)
            || (97 <= b && b <= 122) || b == b'-') {
            assert(!address_byte(id@[i as int]));
            return Err("invalid retained output address".to_string());
        }
        i += 1;
    }
    Ok(())
}

pub(crate) fn role_address(len:usize) -> (out:Result<(),String>)
    ensures out.is_ok() == (0 < len <= 256),
        out is Err ==> out->Err_0@ == "invalid retention role"@,
{
    if consumer_name(len).is_err() { return Err("invalid retention role".to_string()); }
    Ok(())
}

pub(crate) fn opened_record<F>(opened:Result<F,(bool,String)>) -> (out:Result<Option<F>,String>)
    ensures match opened {
        Ok(file) => out == Ok::<Option<F>,String>(Some(file)),
        Err((missing,error)) => if missing { out == Ok::<Option<F>,String>(None) }
            else { out == Err::<Option<F>,String>(error) },
    },
{
    match opened {
        Ok(file) => Ok(Some(file)),
        Err((true,_)) => Ok(None),
        Err((false,error)) => Err(error),
    }
}

pub(crate) fn physical_record<L>(regular:bool, linked:L) -> (out:Result<(),String>)
    where L:FnOnce() -> Result<bool,String>,
    requires regular ==> linked.requires(()),
    ensures if !regular { out is Err && out->Err_0@ == "retention declaration must be a physical regular file"@ }
        else { exists|seen:Result<bool,String>| #[trigger] linked.ensures((),seen) &&
            match seen {
                Err(e) => out == Err::<(),String>(e),
                Ok(false) => out is Ok,
                Ok(true) => out is Err && out->Err_0@ == "retention declaration must be a physical regular file"@,
            }
        },
{
    if !regular || linked()? {
        return Err("retention declaration must be a physical regular file".to_string());
    }
    Ok(())
}

/// The stat length is only a capacity hint. Enforce the limit again on actual bytes.
pub(crate) fn read_declaration<R>(hint:u64, limit:u64, read:R) -> (out:Result<Vec<u8>,String>)
    where R:FnOnce(u64) -> Result<Vec<u8>,String>,
    requires limit < u64::MAX, hint <= limit ==> read.requires(((limit+1) as u64,)),
    ensures if hint > limit { out is Err && out->Err_0@ == "retention declaration byte bound"@ }
        else { exists|seen:Result<Vec<u8>,String>| #[trigger] read.ensures(((limit+1) as u64,),seen)
            && if seen is Ok && seen->Ok_0.len() > limit {
                out is Err && out->Err_0@ == "retention declaration byte bound"@
            } else { out == seen }
        },
        out is Ok ==> out->Ok_0.len() <= limit,
{
    if hint > limit { return Err("retention declaration byte bound".to_string()); }
    let seen = read(limit+1);
    assert(read.ensures(((limit+1) as u64,),seen));
    if let Ok(raw) = &seen {
        if raw.len() as u64 > limit { return Err("retention declaration byte bound".to_string()); }
    }
    seen
}

pub(crate) fn charge_before<T,F>(charge:Result<(),String>, consume:F) -> (out:Result<T,String>)
    where F:FnOnce() -> Result<T,String>,
    requires charge is Ok ==> consume.requires(()),
    ensures match charge {
        Err(e) => out == Err::<T,String>(e),
        Ok(()) => consume.ensures((),out),
    },
{
    charge?;
    consume()
}

pub open spec fn unchanged_record(previous:Option<&[u8]>, bytes:&[u8]) -> bool {
    previous is Some && previous->Some_0@ == bytes@
}

/// Return true only after the changed bytes have been charged and written.
pub(crate) fn persist_declaration<C,W>(previous:Option<&[u8]>, bytes:&[u8], limit:u64,
    charge:C, write:W) -> (out:Result<bool,String>)
    where C:FnOnce(u64) -> Result<(),String>, W:FnOnce() -> Result<(),String>,
    requires !unchanged_record(previous,bytes) && bytes.len() <= limit ==>
        charge.requires((bytes.len() as u64,)) && write.requires(()),
    ensures if unchanged_record(previous,bytes) { out == Ok::<bool,String>(false) }
        else if bytes.len() > limit { out is Err && out->Err_0@ == "retention declaration byte bound"@ }
        else { exists|paid:Result<(),String>| #[trigger] charge.ensures((bytes.len() as u64,),paid)
            && match paid {
                Err(e) => out == Err::<bool,String>(e),
                Ok(()) => exists|result:Result<(),String>| #[trigger] write.ensures((),result)
                    && match result {
                        Err(e) => out == Err::<bool,String>(e),
                        Ok(()) => out == Ok::<bool,String>(true),
                    },
            }
        },
{
    if let Some(old) = previous {
        if old.len() == bytes.len() && begins(old,bytes) {
            assert(old@ =~= bytes@);
            return Ok(false);
        }
        assert(!unchanged_record(previous,bytes)) by {
            if old@ == bytes@ { assert(old@.take(bytes.len() as int) =~= bytes@); }
        }
    }
    if bytes.len() as u64 > limit { return Err("retention declaration byte bound".to_string()); }
    let paid = charge(bytes.len() as u64);
    assert(charge.ensures((bytes.len() as u64,),paid));
    paid?;
    let result = write();
    assert(write.ensures((),result));
    result?;
    Ok(true)
}

pub(crate) fn save_written<F>(written:Result<bool,String>, save:F) -> (out:Result<(),String>)
    where F:FnOnce(),
    requires written == Ok::<bool,String>(true) ==> save.requires(()),
    ensures match written {
        Err(e) => out == Err::<(),String>(e),
        Ok(changed) => out is Ok && (changed ==> save.ensures((),())),
    },
{
    if written? { save(); }
    Ok(())
}

pub open spec fn same_optional_text(left:Option<&str>, right:Option<&str>) -> bool {
    match (left,right) {
        (None,None) => true,
        (Some(a),Some(b)) => a@ == b@,
        _ => false,
    }
}

pub(crate) fn attachment_matches(left:Option<&str>, right:Option<&str>) -> (ok:bool)
    ensures ok == same_optional_text(left,right),
{
    match (left,right) {
        (None,None) => true,
        (Some(a),Some(b)) => a == b,
        _ => false,
    }
}

pub(crate) fn object_header(schema:&str, actual:&str, expected:&str)
    -> (out:Result<(),&'static str>)
    ensures if schema@ != "chrono-retained-output/v2"@ { out is Err && out->Err_0@ == "schema"@ }
        else if actual@ != expected@ { out is Err && out->Err_0@ == "id"@ }
        else { out is Ok },
{
    if schema != "chrono-retained-output/v2" { return Err("schema"); }
    if actual != expected { return Err("id"); }
    Ok(())
}

/// Compare the actual, opened directory before the optional volume attachment.
pub(crate) fn declaration_location(expected:&str, actual:&str, bound:Option<&str>, current:Option<&str>)
    -> (out:Result<(),&'static str>)
    ensures if expected@ != actual@ { out is Err && out->Err_0@ == "directory_identity"@ }
        else if !same_optional_text(bound,current) { out is Err && out->Err_0@ == "volume_attachment"@ }
        else { out is Ok },
{
    if expected != actual { return Err("directory_identity"); }
    if !attachment_matches(bound,current) { return Err("volume_attachment"); }
    Ok(())
}

pub(crate) fn object_fields(output:Option<(&str,&str)>, id:&str, path:&str,
    incoming:usize, roles:usize, summaries:usize, related_limit:usize, summary_limit:usize)
    -> (out:Result<(),&'static str>)
    ensures if output is Some && output->Some_0.0@ != id@ {
            out is Err && out->Err_0@ == "output.id"@
        } else if output is Some && output->Some_0.1@ != path@ {
            out is Err && out->Err_0@ == "output.path"@
        } else if incoming > related_limit {
            out is Err && out->Err_0@ == "incoming exceeds max_related_outputs"@
        } else if roles > related_limit {
            out is Err && out->Err_0@ == "roles exceeds max_related_outputs"@
        } else if summaries > summary_limit {
            out is Err && out->Err_0@ == "summaries exceeds max_summaries"@
        } else { out is Ok },
{
    if let Some((name,stored)) = output {
        if name != id { return Err("output.id"); }
        if stored != path { return Err("output.path"); }
    }
    if incoming > related_limit { return Err("incoming exceeds max_related_outputs"); }
    if roles > related_limit { return Err("roles exceeds max_related_outputs"); }
    if summaries > summary_limit { return Err("summaries exceeds max_summaries"); }
    Ok(())
}

pub(crate) fn role_fields<F>(directory:bool, schema:&str, stored:&str, role:&str,
    ids:usize, summaries:usize, related_limit:usize, summary_limit:usize, observation:F)
    -> (out:Result<(),&'static str>)
    where F:FnOnce() -> bool,
    requires directory && schema@ == "chrono-retained-role/v2"@ && stored@ == role@
        && ids <= related_limit && summaries <= summary_limit ==> observation.requires(()),
    ensures if !directory { out is Err && out->Err_0@ == "role_directory"@ }
        else if schema@ != "chrono-retained-role/v2"@ { out is Err && out->Err_0@ == "schema"@ }
        else if stored@ != role@ { out is Err && out->Err_0@ == "role"@ }
        else if ids > related_limit { out is Err && out->Err_0@ == "ids exceeds max_related_outputs"@ }
        else if summaries > summary_limit { out is Err && out->Err_0@ == "summaries exceeds max_summaries"@ }
        else { observation.ensures((),out.is_ok()) && (out is Err ==> out->Err_0@ == "observation"@) },
{
    if !directory { return Err("role_directory"); }
    if schema != "chrono-retained-role/v2" { return Err("schema"); }
    if stored != role { return Err("role"); }
    if ids > related_limit { return Err("ids exceeds max_related_outputs"); }
    if summaries > summary_limit { return Err("summaries exceeds max_summaries"); }
    if !observation() { return Err("observation"); }
    Ok(())
}

pub(crate) fn optional_check<T,F>(value:Option<T>, validate:F) -> (out:bool)
    where F:FnOnce(T) -> bool,
    requires value is Some ==> validate.requires((value->Some_0,)),
    ensures match value {
        None => out,
        Some(v) => validate.ensures((v,),out),
    },
{
    match value { None => true, Some(v) => validate(v) }
}

pub(crate) fn maintain_member<F>(retained:bool, selected:F) -> (ok:bool)
    where F:FnOnce() -> bool,
    requires retained ==> selected.requires(()),
    ensures if !retained { ok } else { selected.ensures((),ok) },
{
    !retained || selected()
}

pub(crate) fn text_is(actual:Option<&str>, id:&str) -> (ok:bool)
    ensures ok == (actual is Some && actual->Some_0@ == id@),
{
    match actual { None => false, Some(name) => name == id }
}

pub(crate) fn with_open_record<F,T,R>(opened:Result<Option<F>,String>, read:R)
    -> (out:Result<Option<T>,String>)
    where R:FnOnce(F) -> Result<T,String>,
    requires opened is Ok && opened->Ok_0 is Some ==> read.requires((opened->Ok_0->Some_0,)),
    ensures match opened {
        Err(e) => out == Err::<Option<T>,String>(e),
        Ok(None) => out == Ok::<Option<T>,String>(None),
        Ok(Some(f)) => match out {
            Err(e) => read.ensures((f,),Err(e)),
            Ok(v) => v is Some && read.ensures((f,),Ok(v->Some_0)),
        },
    },
{
    let Some(file) = opened? else { return Ok(None); };
    Ok(Some(read(file)?))
}

pub(crate) fn interrupted_report<F>(tree:bool, sealed:bool, phase:&str,
    publication:Option<&str>, completion:Option<&str>, retired:usize, incoming:usize,
    roles:usize, receipt:F) -> (ok:bool)
    where F:FnOnce() -> bool,
    requires receipt.requires(()),
    ensures if !tree && sealed && phase@ == "sealing"@
        && publication is Some && publication->Some_0@ == "interrupted"@
        && completion is Some && completion->Some_0@ == "not-established"@
        && retired == 0 && incoming == 0 && roles == 0 { receipt.ensures((),ok) }
        else { !ok },
{
    !tree && sealed && phase == "sealing"
        && text_is(publication,"interrupted")
        && text_is(completion,"not-established")
        && retired == 0 && incoming == 0 && roles == 0 && receipt()
}

pub(crate) fn release_matches(schema:Option<&str>, id:Option<&str>, path:Option<&str>,
    physical:Option<&str>, expected:&str, address:&str, identity:&str) -> (ok:bool)
    ensures ok == (schema is Some && schema->Some_0@ == "chrono-preserved-original-release/v1"@
        && id is Some && id->Some_0@ == expected@ && path is Some && path->Some_0@ == address@
        && physical is Some && physical->Some_0@ == identity@),
{
    text_is(schema,"chrono-preserved-original-release/v1")
        && text_is(id,expected) && text_is(path,address)
        && text_is(physical,identity)
}

pub(crate) fn require_object<T,F>(record:Option<T>, missing:F) -> (out:Result<T,String>)
    where F:FnOnce() -> String,
    requires record is None ==> missing.requires(()),
    ensures match record {
        Some(r) => out == Ok::<T,String>(r),
        None => out is Err && missing.ensures((),out->Err_0),
    },
{
    match record { Some(r) => Ok(r), None => Err(missing()) }
}

pub(crate) fn current_member(ids:&[String], current:Option<&str>) -> (member:bool)
    ensures member == (current is Some && includes(ids@,current->Some_0@)),
{
    match current { Some(id) => has_id(ids,id), None => false }
}

pub open spec fn matching_prefix(path: Seq<u8>, items: Seq<String>) -> bool {
    exists|j:int| 0 <= j < items.len()
        && prefix(path, vstd::utf8::encode_utf8(#[trigger] items[j]@))
}

pub open spec fn in_scope(path: Seq<u8>, scopes: Option<&Vec<String>>) -> bool {
    match scopes {
        None => false,
        Some(items) => matching_prefix(path, items@),
    }
}

pub(crate) fn producer_scope(path: &[u8], scopes: Option<&Vec<String>>) -> (ok: bool)
    ensures ok == in_scope(path@, scopes),
{
    match scopes {
        None => false,
        Some(items) => any_prefix(path, items),
    }
}

fn any_prefix(path: &[u8], items: &Vec<String>) -> (ok: bool)
    ensures ok == matching_prefix(path@, items@),
{
    let mut i = 0;
    while i < items.len()
        invariant i <= items.len(),
            forall|j:int| 0 <= j < i ==> !(#[trigger] prefix(path@, vstd::utf8::encode_utf8(items@[j]@))),
        decreases items.len() - i,
    {
        if begins(path, items[i].as_str().as_bytes()) {
            assert(prefix(path@, vstd::utf8::encode_utf8(items@[i as int]@)));
            assert(exists|j:int| 0 <= j < items.len()
                && prefix(path@, vstd::utf8::encode_utf8(#[trigger] items@[j]@)));
            return true;
        }
        i += 1;
    }
    false
}

pub(crate) fn permitted_limit(path: &[u8], scopes: Option<&Vec<String>>, max: u64)
    -> (limit: Option<u64>)
    ensures limit == if in_scope(path@,scopes) { Some(max) } else { None },
{
    if producer_scope(path, scopes) { Some(max) } else { None }
}

pub(crate) fn inventory_shape(phase: &str, path_len: usize, limit: Option<u64>,
    max_bytes: u64, stack: usize, refs: usize, max_refs: usize, nodes: usize, max_nodes: usize)
    -> (valid: bool)
    ensures valid == (path_len <= 4096 && (limit is None || 0 < limit->Some_0 <= max_bytes)
        && stack <= 129 && refs <= max_refs && nodes <= max_nodes
        && (phase@ == "reserving"@ || phase@ == "creating"@ || phase@ == "publishing"@
            || phase@ == "sealing"@ || phase@ == "released"@ || phase@ == "disposing"@)),
{
    if path_len > 4096 || stack > 129 || refs > max_refs || nodes > max_nodes { return false; }
    if let Some(n) = limit {
        if n == 0 || n > max_bytes { return false; }
    }
    phase == "reserving" || phase == "creating" || phase == "publishing"
        || phase == "sealing" || phase == "released" || phase == "disposing"
}

pub(crate) fn creation_intent(phase: &str, staged: &str, expected: &str)
    -> (out: Result<(),String>)
    ensures out.is_ok() == (staged@ == expected@ && (phase@ == "reserving"@ || phase@ == "creating"@)),
        out is Err ==> out->Err_0@ == "invalid output creation intent; preserve originals"@,
{
    if staged != expected || (phase != "reserving" && phase != "creating") {
        return Err("invalid output creation intent; preserve originals".to_string());
    }
    Ok(())
}

pub(crate) fn manifest_path<F>(base: &[u8], tree: bool, path: &[u8], insert: F)
    -> (out: Result<(),String>)
    where F: FnOnce() -> bool,
    requires path.len() <= 4096 ==> insert.requires(()),
    ensures if path.len() > 4096 { out is Err } else {
            exists|unique:bool| #[trigger] insert.ensures((),unique)
                && (out.is_ok() == (unique && (path@ == base@ || (tree && descendant(path@,base@)))))
        },
        out is Err ==> out->Err_0@ == "invalid sealed descendant manifest; preserve originals"@,
{
    if path.len() <= 4096 {
        let unique = insert();
        assert(insert.ensures((),unique));
        if unique && (same_bytes(path,base) || (tree && below(path,base))) { return Ok(()); }
    }
    Err("invalid sealed descendant manifest; preserve originals".to_string())
}

pub(crate) fn cursor_identity(base: &str, tree: bool, path: &str, identity: &str, entry: Option<&Entry>)
    -> (out: Result<(),String>)
    ensures if path@ != base@ && !(tree && descendant(vstd::utf8::encode_utf8(path@),vstd::utf8::encode_utf8(base@))) {
        out is Err && out->Err_0@ == "disposal cursor outside exact output identity"@
    } else if entry is Some && (entry->Some_0.path@ != path@ || entry->Some_0.identity@ != identity@) {
        out is Err && out->Err_0@ == "overflow cursor original identity differs"@
    } else { out is Ok },
{
    if path != base && !(tree && below(path.as_bytes(),base.as_bytes())) {
        return Err("disposal cursor outside exact output identity".to_string());
    }
    if let Some(e) = entry {
        if e.path.as_str() != path || e.identity.as_str() != identity {
            return Err("overflow cursor original identity differs".to_string());
        }
    }
    Ok(())
}

/// Return the first exact match without copying the inventory.
#[verifier::prophetic]
pub open spec fn selected<'a,T,F>(rows: &'a [T], path: Seq<char>, project: F,
    result: Option<&'a T>, trace: Seq<&'a str>) -> bool
    where F: Fn(&'a T) -> &'a str,
{
    &&& trace.len() <= rows.len()
    &&& forall|i:int| 0 <= i < trace.len() ==> #[trigger] project.ensures((&rows@[i],),trace[i])
    &&& match result {
        None => trace.len() == rows.len() && forall|i:int| 0 <= i < trace.len()
            ==> (#[trigger] trace[i])@ != path,
        Some(row) => trace.len() > 0 && trace.last()@ == path
            && *row == rows@[trace.len()-1]
            && forall|i:int| 0 <= i < trace.len()-1 ==> (#[trigger] trace[i])@ != path,
    }
}

pub(crate) fn locate<'a,T,F>(rows: &'a [T], path: &str, project: F) -> (result: Option<&'a T>)
    where F: Fn(&'a T) -> &'a str,
    requires forall|row:&'a T| project.requires((row,)),
    ensures exists|trace:Seq<&'a str>| selected(rows,path@,project,result,trace),
{
    let ghost mut trace: Seq<&'a str> = Seq::empty();
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(), trace.len() == i,
            forall|row:&'a T| project.requires((row,)),
            forall|j:int| 0 <= j < i ==> #[trigger] project.ensures((&rows@[j],),trace[j]),
            forall|j:int| 0 <= j < i ==> (#[trigger] trace[j])@ != path@,
        decreases rows.len() - i,
    {
        let name = project(&rows[i]);
        proof { trace = trace.push(name); }
        if name == path {
            assert(selected(rows,path@,project,Some(&rows[i as int]),trace));
            return Some(&rows[i]);
        }
        i += 1;
    }
    assert(selected(rows,path@,project,None,trace));
    None
}

/// Path and ID lookups skip disposing records, even when the key matches.
#[verifier::prophetic]
pub open spec fn active_match<'a,T,F>(row:&'a T, key:&str, fields:F, hit:bool) -> bool
    where F: Fn(&'a T) -> (&'a str,&'a str),
{
    exists|pair:(&'a str,&'a str)| #[trigger] fields.ensures((row,),pair)
        && (hit == (pair.0@ == key@ && pair.1@ != "disposing"@))
}

pub(crate) fn active_index<'a,T,F>(rows:&'a [T], key:&str, fields:F) -> (pos:Option<usize>)
    where F: Fn(&'a T) -> (&'a str,&'a str),
    requires forall|row:&'a T| fields.requires((row,)),
    ensures match pos {
        Some(i) => i < rows.len() && active_match(&rows@[i as int],key,fields,true)
            && forall|j:int| 0 <= j < i ==> #[trigger] active_match(&rows@[j],key,fields,false),
        None => forall|j:int| 0 <= j < rows.len() ==> #[trigger] active_match(&rows@[j],key,fields,false),
    },
{
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(), forall|row:&'a T| fields.requires((row,)),
            forall|j:int| 0 <= j < i ==> #[trigger] active_match(&rows@[j],key,fields,false),
        decreases rows.len() - i,
    {
        let pair = fields(&rows[i]);
        assert(fields.ensures((&rows@[i as int],),pair));
        if pair.0 == key && pair.1 != "disposing" {
            assert(active_match(&rows@[i as int],key,fields,true));
            return Some(i);
        }
        assert(active_match(&rows@[i as int],key,fields,false));
        i += 1;
    }
    None
}

pub open spec fn includes(ids:Seq<String>, id:Seq<char>) -> bool {
    exists|i:int| 0 <= i < ids.len() && (#[trigger] ids[i])@ == id
}

pub(crate) fn has_id(ids:&[String], id:&str) -> (present:bool)
    ensures present == includes(ids@,id@),
{
    let mut i = 0;
    while i < ids.len()
        invariant i <= ids.len(), forall|j:int| 0 <= j < i ==> (#[trigger] ids@[j])@ != id@,
        decreases ids.len() - i,
    {
        if ids[i].as_str() == id {
            assert(includes(ids@,id@));
            return true;
        }
        i += 1;
    }
    false
}

/// Preserve order and duplicates. Admission only applies to newly added IDs.
pub(crate) fn additions(ids:&[String], previous:&[String]) -> (added:Vec<String>)
    ensures added@ == ids@.filter_map(|id:String| if includes(previous@,id@) { None } else { Some(id) }),
{
    let mut out = Vec::new();
    let mut i = 0;
    while i < ids.len()
        invariant i <= ids.len(),
            out@ == ids@.take(i as int).filter_map(|id:String| if includes(previous@,id@) { None } else { Some(id) }),
        decreases ids.len() - i,
    {
        proof { ids@.lemma_filter_map_take_succ(|id:String| if includes(previous@,id@) { None } else { Some(id) },i as int); }
        if !has_id(previous,ids[i].as_str()) { out.push(ids[i].clone()); }
        i += 1;
    }
    assert(ids@.take(ids.len() as int) =~= ids@);
    out
}

pub(crate) fn consumer_name(len:usize) -> (out:Result<(),String>)
    ensures out.is_ok() == (0 < len <= 256),
        out is Err ==> out->Err_0@ == "invalid retention consumer role"@,
{
    if len == 0 || len > 256 { return Err("invalid retention consumer role".to_string()); }
    Ok(())
}

pub(crate) fn consumer_capacity(size:usize, distinct:usize, max:usize) -> (out:Result<(),String>)
    ensures out.is_ok() == (0 < size <= max && distinct == size),
        out is Err ==> out->Err_0@ == "consumer originals empty, duplicated or over capacity"@,
{
    if size == 0 || size > max || distinct != size {
        return Err("consumer originals empty, duplicated or over capacity".to_string());
    }
    Ok(())
}

pub(crate) fn original_bounds(path:usize, id:usize, identity:usize) -> (out:Result<(),String>)
    ensures out.is_ok() == (path <= 4096 && 0 < id <= 256 && identity <= 256),
        out is Err ==> out->Err_0@ == "invalid bounded consumer original identity"@,
{
    if path > 4096 || id == 0 || id > 256 || identity > 256 {
        return Err("invalid bounded consumer original identity".to_string());
    }
    Ok(())
}

pub(crate) fn root_capacity(count:usize, present:bool, roots:usize, max:usize) -> (out:Result<(),String>)
    ensures out.is_ok() == (count <= max && (count == 0 || present || roots < max)),
        out is Err ==> out->Err_0@ == "retention reference capacity"@,
{
    if count > max || (count > 0 && !present && roots >= max) {
        return Err("retention reference capacity".to_string());
    }
    Ok(())
}

pub(crate) fn require_targets<F,E>(ids:&[String], available:F, missing:E) -> (out:Result<(),String>)
    where F:Fn(&String) -> bool, E:FnOnce(&String) -> String,
    requires forall|id:&String| available.requires((id,)),
        forall|id:&String| missing.requires((id,)),
    ensures if out is Ok {
        forall|i:int| 0 <= i < ids.len() ==> available.ensures((&(#[trigger] ids@[i]),),true)
    } else {
        exists|i:int| 0 <= i < ids.len() && available.ensures((&(#[trigger] ids@[i]),),false)
            && missing.ensures((&ids@[i],),out->Err_0)
            && (forall|j:int| 0 <= j < i ==> available.ensures((&(#[trigger] ids@[j]),),true))
    },
{
    let mut i = 0;
    while i < ids.len()
        invariant i <= ids.len(), forall|id:&String| available.requires((id,)),
            forall|id:&String| missing.requires((id,)),
            forall|j:int| 0 <= j < i ==> available.ensures((&(#[trigger] ids@[j]),),true),
        decreases ids.len() - i,
    {
        let found = available(&ids[i]);
        assert(available.ensures((&ids@[i as int],),found));
        if !found { return Err(missing(&ids[i])); }
        i += 1;
    }
    Ok(())
}

pub(crate) fn change_root<S,R,I>(state:S, ids:&[String], remove:R, install:I)
    where R:FnOnce(S), I:FnOnce(S),
    requires ids.len() == 0 ==> remove.requires((state,)),
        ids.len() > 0 ==> install.requires((state,)),
    ensures if ids.len() == 0 { remove.ensures((state,),()) } else { install.ensures((state,),()) },
{
    if ids.is_empty() { remove(state); } else { install(state); }
}

pub(crate) fn replace_edges(same:bool, count:usize, max:usize) -> (out:Result<(),String>)
    ensures if !same {
        out is Err && out->Err_0@ == "report dependencies changed concurrently; originals preserved"@
    } else if count > max {
        out is Err && out->Err_0@ == "report dependency capacity; originals preserved"@
    } else { out is Ok },
{
    if !same {
        return Err("report dependencies changed concurrently; originals preserved".to_string());
    }
    if count > max { return Err("report dependency capacity; originals preserved".to_string()); }
    Ok(())
}

pub(crate) fn append_edge<F>(ids:&mut Vec<String>, target:&str, max:usize, sort:F) -> (out:Result<(),String>)
    where F:FnOnce(Vec<String>) -> Vec<String>,
    requires forall|list:Vec<String>| sort.requires((list,)),
    ensures if includes(old(ids)@,target@) { out is Ok && final(ids)@ == old(ids)@ }
        else if old(ids).len() >= max {
            out is Err && out->Err_0@ == "caller handoff dependency capacity"@ && final(ids)@ == old(ids)@
        } else { out is Ok && exists|list:Vec<String>| #[trigger] sort.ensures((list,),*final(ids))
            && list.len() == old(ids).len()+1 && list@.take(old(ids).len() as int) == old(ids)@
            && list@.last()@ == target@ },
{
    if has_id(ids,target) { return Ok(()); }
    if ids.len() >= max { return Err("caller handoff dependency capacity".to_string()); }
    ids.push(target.to_string());
    let mut list = Vec::new();
    core::mem::swap(&mut list,ids);
    assert(list@.take(old(ids).len() as int) =~= old(ids)@);
    let sorted = sort(list);
    assert(sort.ensures((list,),sorted));
    *ids = sorted;
    Ok(())
}

pub(crate) fn dependency_capacity(size:usize, max:usize) -> (out:Result<(),String>)
    ensures out.is_ok() == (size <= max),
        out is Err ==> out->Err_0@ == "unavailable output dependency"@,
{
    if size > max { return Err("unavailable output dependency".to_string()); }
    Ok(())
}

pub(crate) fn admit_edges<F>(added:Vec<String>, source:&str, admit:F) -> (out:Result<(),String>)
    where F:FnOnce(&[String]) -> Result<(),String>,
    requires added.len() > 0 ==> (forall|list:&[String]| admit.requires((list,))),
    ensures if added.len() == 0 { out is Ok } else {
        exists|list:&[String]| #[trigger] admit.ensures((list,),out)
            && list.len() == added.len()+1 && list@.take(added.len() as int) == added@
            && list@.last()@ == source@
    },
{
    if added.is_empty() { return Ok(()); }
    let mut list = added;
    list.push(source.to_string());
    assert(list@.take(added.len() as int) =~= added@);
    let all = list.as_slice();
    let result = admit(all);
    assert(admit.ensures((all,),result));
    result
}

pub(crate) fn consumer_binding(path:&str, identity:&str, phase:&str, expected_path:&str, expected_id:&str)
    -> (out:Result<(),String>)
    ensures out.is_ok() == (path@ == expected_path@ && identity@ == expected_id@
        && (phase@ == "publishing"@ || phase@ == "sealing"@ || phase@ == "released"@)),
        out is Err ==> out->Err_0@ == "required consumer original binding/phase changed"@,
{
    if path != expected_path || identity != expected_id
        || !(phase == "publishing" || phase == "sealing" || phase == "released") {
        return Err("required consumer original binding/phase changed".to_string());
    }
    Ok(())
}

pub(crate) fn original_lease<L,A,Q,O>(exclusive:bool, expected:&str, admit:A, acquire:Q, observe:O)
    -> (out:Result<L,String>)
    where A:FnOnce() -> Result<(),String>, Q:FnOnce() -> Result<Option<L>,String>,
        O:FnOnce() -> Result<String,String>,
    requires !exclusive ==> admit.requires(()),
        (exclusive || (exists|r:Result<(),String>| #[trigger] admit.ensures((),r) && r is Ok))
            ==> acquire.requires(()),
        (exclusive || (exists|r:Result<(),String>| #[trigger] admit.ensures((),r) && r is Ok))
            && (exists|l:L| #[trigger] acquire.ensures((),Ok::<Option<L>,String>(Some(l))))
            ==> observe.requires(()),
    ensures (!exclusive && out is Err && admit.ensures((),Err::<(),String>(out->Err_0)))
        || ((exclusive || (exists|r:Result<(),String>| #[trigger] admit.ensures((),r) && r is Ok))
            && exists|locked:Result<Option<L>,String>| #[trigger] acquire.ensures((),locked)
                && match locked {
                    Err(e) => out == Err::<L,String>(e),
                    Ok(None) => out is Err && out->Err_0@ == "required consumer original has live producer/readers"@,
                    Ok(Some(lease)) => exists|seen:Result<String,String>| #[trigger] observe.ensures((),seen)
                        && match seen {
                            Err(e) => out == Err::<L,String>(e),
                            Ok(id) => if id@ == expected@ { out == Ok::<L,String>(lease) }
                                else { out is Err && out->Err_0@ == "required consumer original identity changed"@ },
                        },
                }),
{
    if !exclusive {
        let pass = admit();
        assert(admit.ensures((),pass));
        pass?;
    }
    let locked = acquire();
    assert(acquire.ensures((),locked));
    let Some(lease) = locked? else {
        return Err("required consumer original has live producer/readers".to_string());
    };
    let seen = observe();
    assert(observe.ensures((),seen));
    if seen?.as_str() != expected {
        return Err("required consumer original identity changed".to_string());
    }
    Ok(lease)
}

pub(crate) fn protect_known<T,F>(row:Option<T>, protect:F) -> (out:Result<(),String>)
    where F:FnOnce(T) -> Result<(),String>,
    requires row is Some ==> protect.requires((row->Some_0,)),
    ensures match row { None => out is Ok, Some(o) => protect.ensures((o,),out) },
{
    match row { None => Ok(()), Some(o) => protect(o) }
}

pub(crate) fn existing_root(previous:Option<&Vec<String>>, ids:&[String]) -> (out:Result<(),String>)
    ensures out.is_ok() == (previous is None || (previous->Some_0.len() == ids.len()
        && forall|j:int| 0 <= j < ids.len() ==> previous->Some_0@[j]@ == (#[trigger] ids@[j])@)),
        out is Err ==> out->Err_0@ == "consumer root differs; release its original declaration first"@,
{
    let Some(prior) = previous else { return Ok(()); };
    if prior.len() == ids.len() {
        let mut i = 0;
        while i < ids.len()
            invariant previous == Some(prior), prior.len() == ids.len(), i <= ids.len(),
                forall|j:int| 0 <= j < i ==> prior@[j]@ == (#[trigger] ids@[j])@,
            decreases ids.len() - i,
        {
            if prior[i].as_str() != ids[i].as_str() {
                return Err("consumer root differs; release its original declaration first".to_string());
            }
            i += 1;
        }
        return Ok(());
    }
    Err("consumer root differs; release its original declaration first".to_string())
}

pub(crate) fn add_member(ids:&mut Vec<String>, id:String)
    ensures final(ids)@ == if includes(old(ids)@,id@) { old(ids)@ } else { old(ids)@.push(id) },
{
    if !has_id(ids,id.as_str()) { ids.push(id); }
}

pub(crate) fn extend_root<S,A,C>(state:S, id:Option<String>, present:bool, roots:usize, max:usize,
    admit:A, commit:C) -> (out:Result<(),String>)
    where A:FnOnce(&S,&String) -> Result<(),String>, C:FnOnce(S,String) -> Result<(),String>,
    requires id is Some ==> admit.requires((&state,&id->Some_0)),
        id is Some && (present || roots < max) ==> commit.requires((state,id->Some_0)),
    ensures match id {
        None => out is Ok,
        Some(key) => exists|r:Result<(),String>| #[trigger] admit.ensures((&state,&key),r)
            && match r {
                Err(e) => out == Err::<(),String>(e),
                Ok(()) => if !present && roots >= max {
                    out is Err && out->Err_0@ == "retention consumer capacity"@
                } else { commit.ensures((state,key),out) },
            },
    },
{
    let Some(key) = id else { return Ok(()); };
    let r = admit(&state,&key);
    assert(admit.ensures((&state,&key),r));
    r?;
    if !present && roots >= max { return Err("retention consumer capacity".to_string()); }
    commit(state,key)
}

/// Install every new path first. A failed prefix cannot start pruning.
/// Only a successful removal pass may reach the final capability check.
pub(crate) fn reconcile<P,S,A,O,R,V>(paths:&[P], start:S, install:A, obsolete:O, retire:R, stable:V)
    -> (out:Result<(),String>)
    where A:Fn(S,&P) -> Result<S,String>, O:FnOnce(&S) -> Vec<String>,
          R:Fn(S,&String) -> Result<S,String>, V:FnOnce() -> Result<(),String>,
    requires forall|s:S,p:&P| install.requires((s,p)),
        forall|s:&S| indexed(paths,start,install,Ok::<S,String>(*s)) ==> #[trigger] obsolete.requires((s,)),
        forall|s:S,p:&String| retire.requires((s,p)),
        stable.requires(()),
    ensures (out is Err && indexed(paths,start,install,Err::<S,String>(out->Err_0)))
        || exists|ready:S, remove:Vec<String>, selected:&[String], final_state:Result<S,String>|
            #[trigger] indexed(paths,start,install,Ok::<S,String>(ready))
            && #[trigger] obsolete.ensures((&ready,),remove)
            && selected@ == remove@ && #[trigger] indexed(selected,ready,retire,final_state)
            && match final_state {
                Err(e) => out == Err::<(),String>(e),
                Ok(_) => stable.ensures((),out),
            },
{
    let ready = check_rows(paths,start,install)?;
    let remove = obsolete(&ready);
    assert(obsolete.ensures((&ready,),remove));
    let selected = remove.as_slice();
    let result = check_rows(selected,ready,retire);
    assert(indexed(selected,ready,retire,result));
    result?;
    stable()
}

pub(crate) fn report_source<T>(row:Option<(T,&str)>) -> (out:Result<Option<T>,String>)
    ensures match row {
        None => out == Ok::<Option<T>,String>(None),
        Some((item,phase)) => if phase@ == "disposing"@ {
            out is Err && out->Err_0@ == "report disposal has started"@
        } else { out == Ok::<Option<T>,String>(Some(item)) },
    },
{
    match row {
        None => Ok(None),
        Some((item,phase)) => {
            if phase == "disposing" { return Err("report disposal has started".to_string()); }
            Ok(Some(item))
        },
    }
}

pub(crate) fn select_original<S,F>(state:S, original:&[u8], path:&[u8], tree:bool, phase:&str, insert:F)
    -> (out:Result<S,String>)
    where F:FnOnce(S) -> S,
    requires (original@ == path@ || (tree && descendant(original@,path@))) && phase@ != "disposing"@
        ==> insert.requires((state,)),
    ensures if original@ != path@ && !(tree && descendant(original@,path@)) {
        out == Ok::<S,String>(state)
    } else if phase@ == "disposing"@ {
        out is Err && out->Err_0@ == "report original disposal has started"@
    } else { out is Ok && insert.ensures((state,),out->Ok_0) },
{
    if !same_bytes(original,path) && !(tree && below(original,path)) { return Ok(state); }
    if phase == "disposing" { return Err("report original disposal has started".to_string()); }
    Ok(insert(state))
}

pub(crate) fn handoff_request(schema:&str, purpose:&str) -> (out:Result<(),String>)
    ensures out.is_ok() == (schema@ == "chrono-retention-consumer/v1"@ && purpose@.len() > 0),
        out is Err ==> out->Err_0@ == "invalid caller original handoff"@,
{
    if schema != "chrono-retention-consumer/v1" || purpose.is_empty() {
        return Err("invalid caller original handoff".to_string());
    }
    Ok(())
}

pub(crate) fn exact_handoff(previous:Option<&Vec<String>>, ids:&[String]) -> (out:Result<(),String>)
    ensures out.is_ok() == (previous is Some && previous->Some_0.len() == ids.len()
        && forall|j:int| 0 <= j < ids.len() ==> previous->Some_0@[j]@ == (#[trigger] ids@[j])@),
        out is Err ==> out->Err_0@ == "caller original handoff root differs"@,
{
    if previous.is_none() || existing_root(previous,ids).is_err() {
        return Err("caller original handoff root differs".to_string());
    }
    Ok(())
}

pub struct Binding<'a> {
    pub id:&'a str,
    pub identity:&'a str,
    pub lease:&'a str,
    pub lease_id:&'a str,
}

pub open spec fn same_binding(a:Binding,b:Binding) -> bool {
    a.id@ == b.id@ && a.identity@ == b.identity@ && a.lease@ == b.lease@ && a.lease_id@ == b.lease_id@
}

pub(crate) fn published_destination<F>(target:Binding, active:Binding, observe:F) -> (out:Result<bool,String>)
    where F:FnOnce() -> Result<String,String>,
    requires same_binding(target,active) ==> observe.requires(()),
    ensures if same_binding(target,active) {
        exists|seen:Result<String,String>| #[trigger] observe.ensures((),seen)
            && match seen {
                Err(e) => out == Err::<bool,String>(e),
                Ok(id) => if id@ == target.identity@ { out == Ok::<bool,String>(true) }
                    else { out is Err && out->Err_0@ == "caller handoff publication binding changed"@ },
            }
    } else { out is Err && out->Err_0@ == "caller handoff publication binding changed"@ },
{
    if target.id == active.id && target.identity == active.identity
        && target.lease == active.lease && target.lease_id == active.lease_id {
        let current = observe();
        assert(observe.ensures((),current));
        if current?.as_str() == target.identity { return Ok(true); }
    }
    Err("caller handoff publication binding changed".to_string())
}

pub(crate) fn protected_destination<T,P,R>(live:Option<T>, publication:P, rooted:R)
    -> (out:Result<bool,String>)
    where P:FnOnce(T) -> Result<bool,String>, R:FnOnce() -> bool,
    requires live is Some ==> publication.requires((live->Some_0,)),
        live is None ==> rooted.requires(()),
    ensures match live {
        Some(p) => publication.ensures((p,),out),
        None => out is Ok && rooted.ensures((),out->Ok_0),
    },
{
    match live { Some(p) => publication(p), None => Ok(rooted()) }
}

/// A matching consumer stops the ordered walk. Exhaustion means unprotected.
pub(crate) fn continue_search(ids:&[String], target:&str) -> (step:Result<(),()>)
    ensures step.is_err() == includes(ids@,target@),
{
    if has_id(ids,target) { Err(()) } else { Ok(()) }
}

pub(crate) fn require_destination(originals:&[String], target:&str, protected:bool)
    -> (out:Result<(),String>)
    ensures out.is_ok() == (protected && !includes(originals@,target@)),
        out is Err ==> out->Err_0@ == "caller handoff requires a distinct protected destination"@,
{
    if has_id(originals,target) || !protected {
        return Err("caller handoff requires a distinct protected destination".to_string());
    }
    Ok(())
}

pub(crate) fn finish_handoff<'a,T,L,S,R>(count:usize, capacity:usize, leases:&'a [T], save:S, remember:R)
    -> (out:Result<(),String>)
    where S:FnOnce() -> Result<L,String>, R:Fn(L,&'a T) -> Result<L,String>,
    requires count <= capacity ==> save.requires(()),
        forall|l:L,row:&'a T| remember.requires((l,row)),
    ensures if count > capacity {
        out is Err && out->Err_0@ == "caller handoff dependency capacity"@
    } else {
        (out is Err && save.ensures((),Err::<L,String>(out->Err_0)))
        || exists|saved:L, done:Result<L,String>| #[trigger] save.ensures((),Ok::<L,String>(saved))
            && #[trigger] indexed(leases,saved,remember,done)
            && match done { Ok(_) => out is Ok, Err(e) => out == Err::<(),String>(e) }
    },
{
    if count > capacity { return Err("caller handoff dependency capacity".to_string()); }
    let result = save();
    assert(save.ensures((),result));
    let saved = result?;
    let done = check_rows(leases,saved,remember);
    assert(indexed(leases,saved,remember,done));
    done?;
    Ok(())
}

pub(crate) fn release_evidence<F>(declaration:bool, receipt:F) -> (out:Result<(),String>)
    where F: FnOnce() -> bool,
    requires declaration ==> receipt.requires(()),
    ensures !declaration ==> out is Err,
        declaration ==> receipt.ensures((),out.is_ok()),
        out is Err ==> out->Err_0@ == "consumer release evidence digest invalid"@,
{
    if !declaration || !receipt() { return Err("consumer release evidence digest invalid".to_string()); }
    Ok(())
}

pub(crate) fn release_root(previous:Option<&Vec<String>>, ids:&[String]) -> (out:Result<bool,String>)
    ensures out.is_ok() == (previous is None || (previous->Some_0.len() == ids.len()
        && forall|j:int| 0 <= j < ids.len() ==> previous->Some_0@[j]@ == (#[trigger] ids@[j])@)),
        out is Ok ==> out->Ok_0 == previous.is_some(),
        out is Err ==> out->Err_0@ == "consumer release root differs from exact declaration"@,
{
    if previous.is_none() { return Ok(false); }
    if existing_root(previous,ids).is_err() {
        return Err("consumer release root differs from exact declaration".to_string());
    }
    Ok(true)
}

pub(crate) fn release_or_replay<S,T,F,R>(fresh:bool, state:S, release:F, replay:R)
    -> (out:Result<T,String>)
    where F:FnOnce(S) -> Result<T,String>, R:FnOnce(S) -> Result<T,String>,
    requires fresh ==> release.requires((state,)), !fresh ==> replay.requires((state,)),
    ensures if fresh { release.ensures((state,),out) } else { replay.ensures((state,),out) },
{
    if fresh { release(state) } else { replay(state) }
}

pub(crate) fn summary_excess(n:usize, max:usize) -> (drop_count:usize)
    ensures drop_count <= n, drop_count == if n > max { n - max } else { 0int },
{
    if n > max { n - max } else { 0 }
}

pub struct Receipt<'a> {
    pub schema: Option<&'a str>,
    pub consumer: Option<&'a str>,
    pub declaration: Option<&'a str>,
    pub receipt: Option<&'a str>,
}

pub open spec fn exact_receipt(fields:Receipt, consumer:&str, declaration:&str, receipt:&str) -> bool {
    fields.schema is Some && fields.schema->Some_0@ == "chrono-retention-consumer-release/v1"@
    && fields.consumer is Some && fields.consumer->Some_0@ == consumer@
    && fields.declaration is Some && fields.declaration->Some_0@ == declaration@
    && fields.receipt is Some && fields.receipt->Some_0@ == receipt@
}

#[verifier::prophetic]
pub open spec fn summary_match<'a,T,F>(row:&'a T, project:F, consumer:&str, declaration:&str, receipt:&str, found:bool) -> bool
    where F: Fn(&'a T) -> Receipt<'a>,
{
    exists|fields:Receipt<'a>| #[trigger] project.ensures((row,),fields)
        && exact_receipt(fields,consumer,declaration,receipt) == found
}

pub(crate) fn first_receipt<'a,T,F>(rows:&'a [T], project:F, consumer:&str, declaration:&str, receipt:&str)
    -> (out:Result<&'a T,String>)
    where F: Fn(&'a T) -> Receipt<'a>,
    requires forall|row:&'a T| project.requires((row,)),
    ensures match out {
        Ok(row) => exists|i:int| 0 <= i < rows.len() && row == &rows@[i]
            && #[trigger] summary_match(&rows@[i],project,consumer,declaration,receipt,true)
            && forall|j:int| 0 <= j < i ==> #[trigger] summary_match(&rows@[j],project,consumer,declaration,receipt,false),
        Err(e) => e@ == "consumer protection/release receipt unavailable"@
            && forall|j:int| 0 <= j < rows.len() ==> #[trigger] summary_match(&rows@[j],project,consumer,declaration,receipt,false),
    },
{
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(), forall|row:&'a T| project.requires((row,)),
            forall|j:int| 0 <= j < i ==> #[trigger] summary_match(&rows@[j],project,consumer,declaration,receipt,false),
        decreases rows.len() - i,
    {
        let fields = project(&rows[i]);
        assert(project.ensures((&rows@[i as int],),fields));
        if let (Some(s),Some(c),Some(d),Some(r)) =
            (fields.schema,fields.consumer,fields.declaration,fields.receipt) {
            if s == "chrono-retention-consumer-release/v1" && c == consumer && d == declaration && r == receipt {
                assert(summary_match(&rows@[i as int],project,consumer,declaration,receipt,true));
                return Ok(&rows[i]);
            }
        }
        assert(summary_match(&rows@[i as int],project,consumer,declaration,receipt,false));
        i += 1;
    }
    Err("consumer protection/release receipt unavailable".to_string())
}

#[verifier::prophetic]
pub open spec fn path_hit<'a,T,F>(item:&'a T, path:&[u8], project:F, hit:bool) -> bool
    where F:Fn(&'a T) -> (&'a [u8],bool),
{
    exists|pair:(&'a [u8],bool)| #[trigger] project.ensures((item,),pair)
        && hit == (path@ == pair.0@ || (pair.1 && descendant(path@,pair.0@)))
}

/// Both reads must choose the first exact address or enclosing tree.
pub(crate) fn reference_output<'a,T,F>(rows:&'a [T], path:&[u8], project:F) -> (out:Option<&'a T>)
    where F:Fn(&'a T) -> (&'a [u8],bool),
    requires forall|row:&'a T| project.requires((row,)),
    ensures match out {
        Some(row) => exists|i:int| 0 <= i < rows.len() && row == &rows@[i]
            && #[trigger] path_hit(&rows@[i],path,project,true)
            && forall|j:int| 0 <= j < i ==> #[trigger] path_hit(&rows@[j],path,project,false),
        None => forall|j:int| 0 <= j < rows.len() ==> #[trigger] path_hit(&rows@[j],path,project,false),
    },
{
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(), forall|row:&'a T| project.requires((row,)),
            forall|j:int| 0 <= j < i ==> #[trigger] path_hit(&rows@[j],path,project,false),
        decreases rows.len() - i,
    {
        let pair = project(&rows[i]);
        assert(project.ensures((&rows@[i as int],),pair));
        if same_bytes(path,pair.0) || (pair.1 && below(path,pair.0)) {
            assert(path_hit(&rows@[i as int],path,project,true));
            return Some(&rows[i]);
        }
        assert(path_hit(&rows@[i as int],path,project,false));
        i += 1;
    }
    None
}

pub(crate) fn role_request(len:usize) -> (out:Result<(),String>)
    ensures out.is_ok() == (0 < len <= 256),
        out is Err ==> out->Err_0@ == "retention consumer capacity/identity"@,
{
    if consumer_name(len).is_err() { return Err("retention consumer capacity/identity".to_string()); }
    Ok(())
}

pub(crate) fn membership_known(ids:&[String], id:&str, attached:bool) -> (known:bool)
    ensures known == (includes(ids@,id@) || attached),
{
    attached || has_id(ids,id)
}

/// Shrink never installs a new ID, even when the address now resolves.
pub(crate) fn requested_member<T,F>(row:Option<(T,&str,bool)>, prune:bool, admit:F)
    -> (out:Result<Option<T>,String>)
    where F:FnOnce(&T) -> Result<(),String>,
    requires row is Some && row->Some_0.1@ != "disposing"@ && !row->Some_0.2 && !prune
        ==> admit.requires((&row->Some_0.0,)),
    ensures match row {
        None => out == Ok::<Option<T>,String>(None),
        Some((item,phase,known)) => if phase@ == "disposing"@ {
            out is Err && out->Err_0@ == "referenced original disposal has started"@
        } else if known { out == Ok::<Option<T>,String>(Some(item)) }
        else if prune { out == Ok::<Option<T>,String>(None) }
        else { (out is Err && admit.ensures((&item,),Err(out->Err_0)))
            || (out == Ok::<Option<T>,String>(Some(item)) && admit.ensures((&item,),Ok(()))) },
    },
{
    let Some((item,phase,known)) = row else { return Ok(None); };
    if phase == "disposing" { return Err("referenced original disposal has started".to_string()); }
    if !known {
        if prune { return Ok(None); }
        let result = admit(&item);
        assert(admit.ensures((&item,),result));
        result?;
    }
    Ok(Some(item))
}

pub(crate) fn check_address<F>(expected:Option<&str>, actual:Option<&str>, save:F)
    -> (out:Result<(),String>)
    where F:FnOnce(&str) -> Result<(),String>,
    requires forall|id:&str| save.requires((id,)),
    ensures match (expected,actual) {
        (None,None) => out is Ok,
        (Some(a),Some(b)) if a@ == b@ => save.ensures((a,),out),
        _ => out is Err && out->Err_0@ == "referenced original address changed; originals preserved"@,
    },
{
    match (expected,actual) {
        (None,None) => Ok(()),
        (Some(a),Some(b)) if a == b => save(a),
        _ => Err("referenced original address changed; originals preserved".to_string()),
    }
}

pub(crate) fn membership_update<F>(needed:bool, update:F) -> (out:Result<(),String>)
    where F:FnOnce() -> Result<(),String>,
    requires needed ==> update.requires(()),
    ensures if needed { update.ensures((),out) } else { out is Ok },
{
    if needed { update() } else { Ok(()) }
}

pub(crate) fn membership_plan<S,F,V>(size:usize, limit:usize, observation:Option<bool>,
    state:S, apply:F, stable:V) -> (out:Result<(),String>)
    where F:FnOnce(S) -> Result<(),String>, V:FnOnce() -> Result<(),String>,
    requires size <= limit && observation is None ==> apply.requires((state,)),
        size <= limit && observation == Some(true) ==> stable.requires(()),
    ensures if size > limit {
        out is Err && out->Err_0@ == "related retention graph capacity; originals preserved"@
    } else { match observation {
        Some(true) => stable.ensures((),out),
        Some(false) => out is Err && out->Err_0@ == "observation membership requires its domain transition"@,
        None => apply.ensures((state,),out),
    } },
{
    if size > limit { return Err("related retention graph capacity; originals preserved".to_string()); }
    match observation {
        Some(true) => stable(),
        Some(false) => Err("observation membership requires its domain transition".to_string()),
        None => apply(state),
    }
}

pub(crate) fn membership_edit<S,F,R>(state:S, keep:Option<&str>, install:F, remove:R)
    -> (out:Result<S,String>)
    where F:FnOnce(S,&str) -> Result<S,String>, R:FnOnce(S) -> S,
    requires keep is Some ==> install.requires((state,keep->Some_0)),
        keep is None ==> remove.requires((state,)),
    ensures match keep {
        Some(id) => install.ensures((state,id),out),
        None => out is Ok && remove.ensures((state,),out->Ok_0),
    },
{
    match keep {
        Some(id) => install(state,id),
        None => Ok(remove(state)),
    }
}

pub(crate) fn remember_request<S,F>(state:S, prune:bool, insert:F) -> (out:S)
    where F:FnOnce(S) -> S,
    requires !prune ==> insert.requires((state,)),
    ensures if prune { out == state } else { insert.ensures((state,),out) },
{
    if prune { state } else { insert(state) }
}

pub(crate) fn release_request<F>(valid:bool, absolute:bool, canonical:F) -> (out:Result<(),String>)
    where F:FnOnce() -> Result<bool,String>,
    requires valid && absolute ==> canonical.requires(()),
    ensures out is Ok ==> valid && absolute && canonical.ensures((),Ok(true)),
        out is Err ==> (valid && absolute && canonical.ensures((),Err(out->Err_0)))
            || (out->Err_0@ == "preserved release requires exact roots, external original and explicit current consumer release"@
                && (!valid || !absolute || canonical.ensures((),Ok(false)))),
{
    if valid && absolute {
        let result = canonical();
        assert(canonical.ensures((),result));
        if result? { return Ok(()); }
    }
    Err("preserved release requires exact roots, external original and explicit current consumer release".to_string())
}

pub(crate) fn physical_original(file:bool, symlink:bool, size:u64, length:u64) -> (out:Result<(),String>)
    ensures out.is_ok() == (file && !symlink && size == length),
        out is Err ==> out->Err_0@ == "preserved release requires a physical file with the declared length"@,
{
    if !file || symlink || size != length {
        return Err("preserved release requires a physical file with the declared length".to_string());
    }
    Ok(())
}

pub(crate) fn preserved_bytes<R,I,M>(expected:&str, opened:&str, digest:&str, length:u64,
    read:R, identity:I, unchanged:M) -> (out:Result<(),String>)
    where R:FnOnce() -> Result<(String,u64),String>, I:FnOnce() -> Result<String,String>,
        M:FnOnce() -> Result<bool,String>,
    requires expected@ == opened@ ==> read.requires(()),
        identity.requires(()), unchanged.requires(()),
    ensures if expected@ != opened@ {
        out is Err && out->Err_0@ == "preserved original bytes or identity changed"@
    } else {
        exists|bytes:Result<(String,u64),String>| #[trigger] read.ensures((),bytes)
        && match bytes {
            Err(e) => out == Err::<(),String>(e),
            Ok((hash,n)) => if hash@ != digest@ || n != length {
                out is Err && out->Err_0@ == "preserved original bytes or identity changed"@
            } else {
                exists|id:Result<String,String>| #[trigger] identity.ensures((),id) && match id {
                    Err(e) => out == Err::<(),String>(e),
                    Ok(seen) => if seen@ != expected@ {
                        out is Err && out->Err_0@ == "preserved original bytes or identity changed"@
                    } else {
                        exists|stamp:Result<bool,String>| #[trigger] unchanged.ensures((),stamp) && match stamp {
                            Err(e) => out == Err::<(),String>(e),
                            Ok(true) => out is Ok,
                            Ok(false) => out is Err && out->Err_0@ == "preserved original bytes or identity changed"@,
                        }
                    },
                }
            },
        }
    },
{
    if expected == opened {
        let result = read();
        assert(read.ensures((),result));
        let (hash,n) = result?;
        if hash.as_str() == digest && n == length {
            let id = identity();
            assert(identity.ensures((),id));
            if id?.as_str() == expected {
                let stamp = unchanged();
                assert(unchanged.ensures((),stamp));
                if stamp? { return Ok(()); }
            }
        }
    }
    Err("preserved original bytes or identity changed".to_string())
}

pub(crate) fn archive_location(roles:&[String], role:&str, path:&str, original:&str, report:&str,
    under_host:bool, parent_of_host:bool) -> (out:Result<(),String>)
    ensures out.is_ok() == (roles.len() == 1 && roles@[0]@ == role@ && (path@ == original@ || path@ == report@)
        && !under_host && !parent_of_host),
        out is Err ==> out->Err_0@ == "archived report requires its exact slot, role and independent mirror"@,
{
    if roles.len() != 1 || roles[0].as_str() != role || (path != original && path != report)
        || under_host || parent_of_host {
        return Err("archived report requires its exact slot, role and independent mirror".to_string());
    }
    Ok(())
}

pub(crate) fn archive_migration<F>(archived:bool, lifetime:bool, bounded:bool, phase:&str,
    expiry:u64, clock:F) -> (out:Result<bool,String>)
    where F:FnOnce() -> Result<u64,String>,
    requires archived && !lifetime && !bounded && phase@ == "released"@ ==> clock.requires(()),
    ensures if archived && !lifetime && !bounded && phase@ == "released"@ {
        exists|time:Result<u64,String>| #[trigger] clock.ensures((),time)
            && match time { Err(e) => out == Err::<bool,String>(e), Ok(t) => out == Ok::<bool,String>(expiry <= t) }
    } else { out == Ok::<bool,String>(false) },
{
    if archived && !lifetime && !bounded && phase == "released" {
        let observed = clock();
        assert(clock.ensures((),observed));
        return Ok(expiry <= observed?);
    }
    Ok(false)
}

pub(crate) fn archived_generation(producer:&str, roots:&[String], id:&str, deadline:Option<u64>,
    now:u64, path:&str, declared:&str, identity:&str, expected:&str, binding:bool) -> (out:Result<(),String>)
    ensures out.is_ok() == (producer@ == "check-original"@ && roots.len() == 1 && roots@[0]@ == id@
        && deadline is Some && deadline->Some_0 <= now && path@ == declared@ && identity@ == expected@ && binding),
        out is Err ==> out->Err_0@ == "archived slot requires one exact expired report generation"@,
{
    if producer == "check-original" && roots.len() == 1 && roots[0].as_str() == id
        && matches!(deadline,Some(t) if t <= now) && path == declared && identity == expected && binding {
        return Ok(());
    }
    Err("archived slot requires one exact expired report generation".to_string())
}

pub(crate) fn current_pointer<I,D>(file:bool, expected:&str, digest:&str, length:u64, identity:I, read:D)
    -> (out:Result<(),String>)
    where I:FnOnce() -> Result<String,String>, D:FnOnce() -> Result<(String,u64),String>,
    requires file ==> identity.requires(()), file ==> read.requires(()),
    ensures if !file {
        out is Err && out->Err_0@ == "current check pointer changed; preserve the published generation"@
    } else {
        exists|seen:Result<String,String>| #[trigger] identity.ensures((),seen)
            && match seen {
                Err(e) => out == Err::<(),String>(e),
                Ok(id) => if id@ != expected@ {
                    out is Err && out->Err_0@ == "current check pointer changed; preserve the published generation"@
                } else {
                    exists|data:Result<(String,u64),String>| #[trigger] read.ensures((),data) && match data {
                        Err(e) => out == Err::<(),String>(e),
                        Ok((hash,n)) => if hash@ == digest@ && n == length { out is Ok }
                            else { out is Err && out->Err_0@ == "current check pointer changed; preserve the published generation"@ },
                    }
                },
            }
    },
{
    if file {
        let seen = identity();
        assert(identity.ensures((),seen));
        if seen?.as_str() == expected {
            let data = read();
            assert(read.ensures((),data));
            let (hash,n) = data?;
            if hash.as_str() == digest && n == length { return Ok(()); }
        }
    }
    Err("current check pointer changed; preserve the published generation".to_string())
}

pub(crate) fn pointer_copy(identity:&str, published:&str) -> (out:Result<(),String>)
    ensures out.is_ok() == (identity@ != published@),
        out is Err ==> out->Err_0@ == "archived check pointer must be an independent file"@,
{
    if identity == published { return Err("archived check pointer must be an independent file".to_string()); }
    Ok(())
}

/// A full slot and its original share the local report read budget. References
/// keep their separate wire limit, irrespective of the report size.
pub(crate) fn archive_slot_limit(inline:bool, budget:u64, length:u64) -> (limit:Result<u64,String>)
    ensures if !inline { limit == Ok::<u64,String>(65536) }
        else if 2 * length <= budget {
            limit is Ok && limit->Ok_0 == length
        } else { limit is Err && limit->Err_0@ == "full check exceeds the shared handoff budget"@ },
{
    if !inline { return Ok(65536); }
    if length > budget / 2 { return Err("full check exceeds the shared handoff budget".to_string()); }
    Ok(length)
}

/// Only the original terminal outcome can accompany the exact inline bytes.
pub(crate) fn inline_slot(raw:&[u8], slot:&[u8], exit:u64, status:Option<&str>,
    transport:bool, response:bool) -> (out:Result<(),String>)
    ensures out.is_ok() == (raw@ == slot@ && if transport {
        exit == 2 && !response
    } else {
        response && status is Some && (
            (exit == 0 && (status->Some_0@ == "passed"@ || status->Some_0@ == "not-required"@))
            || (exit == 1 && (status->Some_0@ == "failed"@ || status->Some_0@ == "blocked"@)))
    }),
        out is Err ==> out->Err_0@ == "full check slot or original outcome changed"@,
{
    let terminal = if transport { exit == 2 && !response }
        else { response && match status {
            Some(s) => (exit == 0 && (s == "passed" || s == "not-required"))
                || (exit == 1 && (s == "failed" || s == "blocked")),
            None => false,
        } };
    if !terminal || !same_bytes(raw,slot) {
        return Err("full check slot or original outcome changed".to_string());
    }
    Ok(())
}

pub(crate) fn handoff_generation(ids:&[String]) -> (out:Result<&str,String>)
    ensures out.is_ok() == (ids.len() == 1),
        out is Ok ==> out->Ok_0@ == ids@[0]@,
        out is Err ==> out->Err_0@ == "expected one current check generation"@,
{
    if ids.len() != 1 { return Err("expected one current check generation".to_string()); }
    Ok(ids[0].as_str())
}

pub(crate) fn handoff_member(entry:&Entry, slot:&str, fresh:bool) -> (out:Result<(),String>)
    ensures out.is_ok() == (fresh && entry.path@ != slot@
        && (entry.directory || regular_file(vstd::utf8::encode_utf8(entry.identity@)))),
        out is Err ==> out->Err_0@ == "invalid check handoff member"@,
{
    if !fresh || entry.path.as_str() == slot
        || (!entry.directory && !regular_file_identity(entry.identity.as_str().as_bytes())) {
        return Err("invalid check handoff member".to_string());
    }
    Ok(())
}

pub(crate) fn pointer_reference(schema:&str, required:&str, path:&str, original:&str, hash:&str, digest:&str)
    -> (out:Result<(),String>)
    ensures out.is_ok() == (schema@ == required@ && path@ == original@ && hash@ == digest@),
        out is Err ==> out->Err_0@ == "archived pointer belongs to another report"@,
{
    if schema != required || path != original || hash != digest {
        return Err("archived pointer belongs to another report".to_string());
    }
    Ok(())
}

pub(crate) fn local_publication(hash:&str, digest:&str, schema:bool, retained:bool,
    scoped:bool, same_host:bool, same_request:bool) -> (out:Result<(),String>)
    ensures out.is_ok() == (hash@ == digest@ && schema && retained && !scoped && same_host && same_request),
        out is Err ==> out->Err_0@ == "archived report has a different local publication or unresolved obligations"@,
{
    if hash != digest || !schema || !retained || scoped || !same_host || !same_request {
        return Err("archived report has a different local publication or unresolved obligations".to_string());
    }
    Ok(())
}

pub(crate) fn sealed_input<E>(phase:&str, sealed:bool, count:usize, failure:E) -> (out:Result<(),String>)
    where E:FnOnce() -> String,
    requires failure.requires(()),
    ensures out.is_ok() == (phase@ == "released"@ && sealed && count > 0),
        out is Err ==> failure.ensures((),out->Err_0),
{
    if phase != "released" || !sealed || count == 0 { return Err(failure()); }
    Ok(())
}

pub open spec fn copy_matches(entry:&Entry, source:&Entry, copy:&Entry, slot:&str, regular:bool, replica:bool) -> bool {
    source.identity@ == entry.identity@ && source.stamp@ == entry.stamp@
    && source.identity@ != copy.identity@ && source.directory == copy.directory
    && (source.directory || (regular && replica)) && source.bytes == copy.bytes && entry.path@ != slot@
}

/// A rejected observation must never insert a path in the set of covered inputs.
pub(crate) fn archived_entry<I,E>(entry:&Entry, source:&Entry, copy:&Entry, slot:&str,
    regular:bool, replica:bool, insert:I, failure:E) -> (out:Result<(),String>)
    where I:FnOnce() -> bool, E:FnOnce() -> String,
    requires copy_matches(entry,source,copy,slot,regular,replica) ==> insert.requires(()),
        failure.requires(()),
    ensures out is Ok ==> copy_matches(entry,source,copy,slot,regular,replica) && insert.ensures((),true),
        out is Err ==> (!copy_matches(entry,source,copy,slot,regular,replica) || insert.ensures((),false))
            && failure.ensures((),out->Err_0),
{
    if source.identity.as_str() != entry.identity.as_str() || source.stamp.as_str() != entry.stamp.as_str()
        || source.identity.as_str() == copy.identity.as_str() || source.directory != copy.directory
        || (!source.directory && (!regular || !replica)) || source.bytes != copy.bytes
        || entry.path.as_str() == slot || !insert() {
        return Err(failure());
    }
    Ok(())
}

pub(crate) fn independent_archive(disjoint:bool) -> (out:Result<(),String>)
    ensures out.is_ok() == disjoint,
        out is Err ==> out->Err_0@ == "archive contains a hard link to an original report member"@,
{
    if !disjoint { return Err("archive contains a hard link to an original report member".to_string()); }
    Ok(())
}

pub(crate) fn archived_content<S,C,E>(source:(String,u64), copy:(String,u64),
    source_stamp:&str, copy_stamp:&str, observe_source:S, observe_copy:C, changed:E) -> (out:Result<(),String>)
    where S:FnOnce() -> Result<String,String>, C:FnOnce() -> Result<String,String>, E:FnOnce() -> String,
    requires source.0@ == copy.0@ && source.1 == copy.1 ==> observe_source.requires(()),
        observe_copy.requires(()), changed.requires(()),
    ensures if source.0@ != copy.0@ || source.1 != copy.1 {
        out is Err && changed.ensures((),out->Err_0)
    } else {
        exists|s:Result<String,String>| #[trigger] observe_source.ensures((),s)
        && match s {
            Err(e) => out == Err::<(),String>(e),
            Ok(stamp) => if stamp@ != source_stamp@ {
                out is Err && changed.ensures((),out->Err_0)
            } else {
                exists|c:Result<String,String>| #[trigger] observe_copy.ensures((),c)
                && match c {
                    Err(e) => out == Err::<(),String>(e),
                    Ok(seen) => if seen@ == copy_stamp@ { out is Ok }
                        else { out is Err && changed.ensures((),out->Err_0) },
                }
            },
        }
    },
{
    if source.0.as_str() == copy.0.as_str() && source.1 == copy.1 {
        let s = observe_source();
        assert(observe_source.ensures((),s));
        if s?.as_str() == source_stamp {
            let c = observe_copy();
            assert(observe_copy.ensures((),c));
            if c?.as_str() == copy_stamp { return Ok(()); }
        }
    }
    Err(changed())
}

/// Receipt equality is supplied by the JSON owner; the first match ends the scan.
pub(crate) fn first_match<'a,T,F>(rows:&'a [T], matches:F) -> (out:Option<usize>)
    where F:Fn(&'a T) -> bool,
    requires forall|r:&'a T| matches.requires((r,)),
    ensures match out {
        Some(i) => i < rows.len() && matches.ensures((&rows@[i as int],),true)
            && forall|j:int| 0 <= j < i ==> matches.ensures((&(#[trigger] rows@[j]),),false),
        None => forall|j:int| 0 <= j < rows.len() ==> matches.ensures((&(#[trigger] rows@[j]),),false),
    },
{
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(), forall|r:&'a T| matches.requires((r,)),
            forall|j:int| 0 <= j < i ==> matches.ensures((&(#[trigger] rows@[j]),),false),
        decreases rows.len()-i,
    {
        let yes = matches(&rows[i]);
        assert(matches.ensures((&rows@[i as int],),yes));
        if yes { return Some(i); }
        i += 1;
    }
    None
}

pub(crate) fn survivor_location<F>(inside:bool, observe:F) -> (out:Result<String,String>)
    where F:FnOnce() -> Result<(String,bool),String>,
    requires !inside ==> observe.requires(()),
    ensures if inside { out is Err && out->Err_0@ == "preserved original must survive outside the retired host"@ }
    else {
        exists|seen:Result<(String,bool),String>| #[trigger] observe.ensures((),seen)
            && match seen {
                Err(e) => out == Err::<String,String>(e),
                Ok((id,true)) => out == Ok::<String,String>(id),
                Ok((_,false)) => out is Err && out->Err_0@ == "preserved original must have an independent physical identity; hard links are not a transfer"@,
            }
    },
{
    if inside { return Err("preserved original must survive outside the retired host".to_string()); }
    let seen = observe();
    assert(observe.ensures((),seen));
    let (id,independent) = seen?;
    if !independent {
        return Err("preserved original must have an independent physical identity; hard links are not a transfer".to_string());
    }
    Ok(id)
}

pub(crate) fn survivor_binding<F>(tree:bool, source:&str, declared:&str, survivor:&str, observe:F)
    -> (out:Result<(),String>)
    where F:FnOnce() -> Result<String,String>,
    requires (tree || source@ == declared@) && source@ != survivor@ ==> observe.requires(()),
    ensures if (!tree && source@ != declared@) || source@ == survivor@ {
        out is Err && out->Err_0@ == "preserved release original identity changed"@
    } else {
        exists|seen:Result<String,String>| #[trigger] observe.ensures((),seen)
            && match seen {
                Err(e) => out == Err::<(),String>(e),
                Ok(id) => if id@ == survivor@ { out is Ok }
                    else { out is Err && out->Err_0@ == "preserved release original identity changed"@ },
            }
    },
{
    if (tree || source == declared) && source != survivor {
        let seen = observe();
        assert(observe.ensures((),seen));
        if seen?.as_str() == survivor { return Ok(()); }
    }
    Err("preserved release original identity changed".to_string())
}

pub(crate) fn preserved_path<'a>(tree:bool, original:&'a str, report:&'a str) -> (path:&'a str)
    ensures path == if tree { report } else { original },
{
    if tree { report } else { original }
}

pub(crate) fn require_archive_slot(tree:bool, archived:bool) -> (out:Result<(),String>)
    ensures out.is_ok() == (!tree || archived),
        out is Err ==> out->Err_0@ == "preserved report directory requires its archived slot"@,
{
    if tree && !archived { return Err("preserved report directory requires its archived slot".to_string()); }
    Ok(())
}

pub(crate) fn current_roots(exact:bool) -> (out:Result<(),String>)
    ensures out.is_ok() == exact,
        out is Err ==> out->Err_0@ == "preserved release roots differ from the current original consumers"@,
{
    if !exact { return Err("preserved release roots differ from the current original consumers".to_string()); }
    Ok(())
}

pub(crate) fn ordinary_release(producer:&str, current:bool) -> (out:Result<(),String>)
    ensures out.is_ok() == (producer@ != "check-original"@ || !current),
        out is Err ==> out->Err_0@ == "current check report requires its archived slot and sealed inputs"@,
{
    if producer == "check-original" && current {
        return Err("current check report requires its archived slot and sealed inputs".to_string());
    }
    Ok(())
}

pub(crate) fn run_pointer<F>(slot_id:&str, copy_id:&str, covered:F) -> (out:Result<(),String>)
    where F:FnOnce() -> Result<bool,String>,
    requires slot_id@ != copy_id@ ==> covered.requires(()),
    ensures if slot_id@ == copy_id@ {
        out is Err && out->Err_0@ == "archived report must include the sealed run and an independent copy of its slot"@
    } else {
        exists|seen:Result<bool,String>| #[trigger] covered.ensures((),seen) && match seen {
            Err(e) => out == Err::<(),String>(e),
            Ok(true) => out is Ok,
            Ok(false) => out is Err && out->Err_0@ == "archived report must include the sealed run and an independent copy of its slot"@,
        }
    },
{
    if slot_id != copy_id {
        let seen = covered();
        assert(covered.ensures((),seen));
        if seen? { return Ok(()); }
    }
    Err("archived report must include the sealed run and an independent copy of its slot".to_string())
}

/// A missing inline slot is recoverable only after this generation was
/// validated and its intent was persisted. Never replace a conflicting intent.
pub(crate) fn inline_intent(inline:bool, missing:bool, same:Option<bool>) -> (save:Result<bool,String>)
    ensures if !inline { save == Ok::<bool,String>(false) }
        else if same == Some(true) { save == Ok::<bool,String>(false) }
        else if same is None && !missing { save == Ok::<bool,String>(true) }
        else { save is Err && save->Err_0@ == "missing or changed full check retirement generation"@ },
{
    if !inline || matches!(same, Some(true)) { return Ok(false); }
    if same.is_none() && !missing { return Ok(true); }
    Err("missing or changed full check retirement generation".to_string())
}

/// Only absence allows interrupted retirement to continue past metadata failure.
pub(crate) fn retire_pointer<F>(metadata:Result<bool,(bool,String)>, retire:F) -> (out:Result<(),String>)
    where F:FnOnce(bool) -> Result<(),String>,
    requires metadata is Ok ==> retire.requires((metadata->Ok_0,)),
    ensures match metadata {
        Ok(file) => retire.ensures((file,),out),
        Err((missing,e)) => if missing { out is Ok } else { out == Err::<(),String>(e) },
    },
{
    match metadata {
        Ok(file) => retire(file),
        Err((true,_)) => Ok(()),
        Err((false,e)) => Err(e),
    }
}

pub(crate) fn guard_slot<T,L,F>(slot:Option<T>, acquire:F) -> (out:Result<Option<(T,L)>,String>)
    where F:FnOnce(&T) -> Result<L,String>,
    requires slot is Some ==> acquire.requires((&slot->Some_0,)),
    ensures match slot {
        None => out == Ok::<Option<(T,L)>,String>(None),
        Some(s) => exists|lease:Result<L,String>| #[trigger] acquire.ensures((&s,),lease)
            && match lease { Err(e) => out == Err::<Option<(T,L)>,String>(e),
                Ok(l) => out == Ok::<Option<(T,L)>,String>(Some((s,l))) },
    },
{
    let Some(s) = slot else { return Ok(None); };
    let lease = acquire(&s);
    assert(acquire.ensures((&s,),lease));
    Ok(Some((s,lease?)))
}

pub(crate) fn archived_or_local<T,A,L>(archived:bool, archive:A, local:L) -> (out:Result<T,String>)
    where A:FnOnce() -> Result<T,String>, L:FnOnce() -> Result<T,String>,
    requires archived ==> archive.requires(()), !archived ==> local.requires(()),
    ensures if archived { archive.ensures((),out) } else { local.ensures((),out) },
{
    if archived { archive() } else { local() }
}

pub(crate) fn sealed_file(path:&str, original:&str, hash:Option<&str>, digest:&str,
    bytes:Option<u64>, length:u64) -> (valid:bool)
    ensures valid == (path@ == original@ && hash is Some && hash->Some_0@ == digest@
        && bytes == Some(length)),
{
    path == original && matches!(hash,Some(h) if h == digest) && matches!(bytes,Some(n) if n == length)
}

pub(crate) fn archive_payload<F>(entry:&Entry, compare:F) -> (out:Result<(),String>)
    where F:FnOnce() -> Result<(),String>,
    requires !entry.directory ==> compare.requires(()),
    ensures if entry.directory { out is Ok } else { compare.ensures((),out) },
{
    membership_update(!entry.directory,compare)
}

pub(crate) fn preserved_release<S,F,R>(found:Option<usize>, state:S, release:F, replay:R)
    -> (out:Result<(),String>)
    where F:FnOnce(S) -> Result<(),String>, R:FnOnce(S) -> Result<(),String>,
    requires found is None ==> release.requires((state,)), found is Some ==> replay.requires((state,)),
    ensures if found is None { release.ensures((state,),out) } else { replay.ensures((state,),out) },
{
    release_or_replay(found.is_none(),state,release,replay)
}

pub(crate) fn reuse<T,A,I>(row: Option<(&T,&str,&str)>, admit: A, identity: I)
    -> (out: Result<(),String>)
    where A: FnOnce(&T) -> Result<(),String>, I: FnOnce() -> Result<String,String>,
    requires row is Some ==> admit.requires((row->Some_0.0,)),
        row is Some && row->Some_0.1@ != "disposing"@ && admit.ensures((row->Some_0.0,),Ok(()))
            ==> identity.requires(()),
    ensures match row {
        None => out is Ok,
        Some((record,phase,expected)) => exists|r:Result<(),String>| #[trigger] admit.ensures((record,),r)
            && match r {
                Err(e) => out == Err::<(),String>(e),
                Ok(()) => if phase@ == "disposing"@ {
                    out is Err && out->Err_0@ == "retained original unavailable, disposing or replaced"@
                } else {
                    exists|actual:Result<String,String>| #[trigger] identity.ensures((),actual)
                        && match actual {
                            Err(e) => out == Err::<(),String>(e),
                            Ok(id) => out.is_ok() == (id@ == expected@)
                                && (out is Err ==> out->Err_0@ == "retained original unavailable, disposing or replaced"@),
                        }
                },
            },
    },
{
    let Some((record,phase,expected)) = row else { return Ok(()); };
    let r = admit(record);
    assert(admit.ensures((record,),r));
    r?;
    if phase != "disposing" {
        let seen = identity();
        assert(identity.ensures((),seen));
        if seen?.as_str() == expected { return Ok(()); }
    }
    Err("retained original unavailable, disposing or replaced".to_string())
}

pub struct PublishedFile<'a> {
    pub tree: bool,
    pub phase: &'a str,
    pub digest: Option<&'a str>,
    pub length: Option<u64>,
    pub identity: &'a str,
}

pub open spec fn file_matches(file: PublishedFile, digest: &str, length: u64) -> bool {
    !file.tree && file.phase@ == "released"@ && file.digest is Some
        && file.digest->Some_0@ == digest@ && file.length == Some(length)
}

pub(crate) fn published_file<I>(row: Option<PublishedFile>, digest: &str, length: u64, identity: I)
    -> (out: Result<bool,String>)
    where I: FnOnce() -> Result<String,String>,
    requires row is Some && file_matches(row->Some_0,digest,length) ==> identity.requires(()),
    ensures if row is Some && file_matches(row->Some_0,digest,length) {
        exists|seen:Result<String,String>| #[trigger] identity.ensures((),seen)
            && match seen {
                Err(e) => out == Err::<bool,String>(e),
                Ok(id) => out == Ok::<bool,String>(id@ == row->Some_0.identity@),
            }
    } else { out == Ok::<bool,String>(false) },
{
    let Some(file) = row else { return Ok(false); };
    let Some(recorded) = file.digest else { return Ok(false); };
    if file.tree || file.phase != "released" || recorded != digest || file.length != Some(length) {
        return Ok(false);
    }
    let seen = identity();
    assert(identity.ensures((),seen));
    Ok(seen?.as_str() == file.identity)
}

pub struct PublishedTree<'a,T> {
    pub record: &'a T,
    pub tree: bool,
    pub producer: &'a str,
    pub phase: &'a str,
    pub sealed: bool,
    pub identity: &'a str,
}

pub open spec fn published_by<T>(row: PublishedTree<T>, producer: &str) -> bool {
    row.tree && row.producer@ == producer@ && row.phase@ == "released"@ && row.sealed
}

/// Only an admitted, still-identical publication can supply member evidence.
pub(crate) fn published_tree<'a,T,A,I,F>(row: Option<PublishedTree<'a,T>>, producer: &str,
    admit: A, identity: I, inspect: F) -> (out: Result<bool,String>)
    where A: FnOnce(&'a T) -> Result<(),String>, I: FnOnce() -> Result<String,String>,
        F: FnOnce(&'a T) -> Result<bool,String>,
    requires row is Some && published_by(row->Some_0,producer) ==> (
        admit.requires((row->Some_0.record,)) && identity.requires(())
        && inspect.requires((row->Some_0.record,))),
    ensures if row is Some && published_by(row->Some_0,producer) {
        let tree = row->Some_0;
        exists|access:Result<(),String>| #[trigger] admit.ensures((tree.record,),access)
            && match access {
                Err(e) => out == Err::<bool,String>(e),
                Ok(()) => exists|seen:Result<String,String>| #[trigger] identity.ensures((),seen)
                    && match seen {
                        Err(e) => out == Err::<bool,String>(e),
                        Ok(id) => if id@ != tree.identity@ {
                            out is Err && out->Err_0@ == "published tree identity changed; preserve originals"@
                        } else { inspect.ensures((tree.record,),out) },
                    },
            }
    } else { out == Ok::<bool,String>(false) },
{
    let Some(tree) = row else { return Ok(false); };
    if !tree.tree || tree.producer != producer || tree.phase != "released" || !tree.sealed {
        return Ok(false);
    }
    let access = admit(tree.record);
    assert(admit.ensures((tree.record,),access));
    access?;
    let seen = identity();
    assert(identity.ensures((),seen));
    if seen?.as_str() != tree.identity {
        return Err("published tree identity changed; preserve originals".to_string());
    }
    inspect(tree.record)
}

/// Recheck the sealed inode after reading, even when the digest differs.
pub(crate) fn published_member<B,R,A>(row: Option<&Entry>, digest: &str, length: u64,
    before: B, read: R, after: A) -> (out: Result<bool,String>)
    where B: FnOnce(&Entry) -> Result<(),String>, A: FnOnce(&Entry) -> Result<(),String>,
        R: FnOnce() -> Result<(String,u64),String>,
    requires row is Some && !row->Some_0.directory && row->Some_0.bytes == length ==> (
        before.requires((row->Some_0,)) && read.requires(()) && after.requires((row->Some_0,))),
    ensures if row is None || row->Some_0.directory || row->Some_0.bytes != length {
        out == Ok::<bool,String>(false)
    } else {
        let entry = row->Some_0;
        exists|first:Result<(),String>| #[trigger] before.ensures((entry,),first)
            && match first {
                Err(e) => out == Err::<bool,String>(e),
                Ok(()) => exists|data:Result<(String,u64),String>| #[trigger] read.ensures((),data)
                    && match data {
                        Err(e) => out == Err::<bool,String>(e),
                        Ok((hash,n)) => exists|last:Result<(),String>| #[trigger] after.ensures((entry,),last)
                            && match last {
                                Err(e) => out == Err::<bool,String>(e),
                                Ok(()) => out == Ok::<bool,String>(hash@ == digest@ && n == length),
                            },
                    },
            }
    },
{
    let Some(entry) = row else { return Ok(false); };
    if entry.directory || entry.bytes != length { return Ok(false); }
    let first = before(entry);
    assert(before.ensures((entry,),first));
    first?;
    let data = read();
    assert(read.ensures((),data));
    let (hash,n) = data?;
    let last = after(entry);
    assert(after.ensures((entry,),last));
    last?;
    Ok(hash.as_str() == digest && n == length)
}

pub(crate) fn member_path(tree: &[u8], member: &[u8]) -> (out: Result<(),String>)
    ensures out.is_ok() == descendant(member@,tree@),
        out is Err ==> out->Err_0@ == "original member is outside its declared tree"@,
{
    if !below(member,tree) { return Err("original member is outside its declared tree".to_string()); }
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
                || stamp == seen || (batch && regular_file(id) && same_data(stamp,seen))))
            &&& out is Err ==> out->Err_0@ == "sealed descendant identity/content changed; preserve replacement"@
        },
    },
{
    let observed = current?;
    if !sealed_member_matches(entry.identity.as_str().as_bytes(),observed.identity.as_str().as_bytes(),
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
    // verus-boundary 72ec52d66c27f5e1ee3b6ace3d2d4e8f7bb730d61302574d961f6499a68e556e Holds the member gate and supplies the stored identity, admission and OS observation to reuse.
    pub(in super::super) fn validate_original_reuse(
        &self,
        path: &str,
    ) -> Result<Option<String>, String> {
        let gate = self.member_gate(&[], &[path.into()])?;
        let ledger = self.load(&gate)?;
        let row = locate(&ledger.outputs, path, |o| o.path.as_str());
        reuse(
            row.map(|o| (o, o.phase.as_str(), o.identity.as_str())),
            |o| o.admit(now()?),
            || identity(&no_symlink_parents(&self.root, path)?),
        )?;
        self.stable(&gate)?;
        Ok(row.map(|o| o.id.clone()))
    }

    // verus-boundary 0c83707118a225af275832744ba2573eb725ee14c6a033d1eac9420042017275 Loads the addressed ledger and projects paths to the verified first-match search.
    pub fn enrolled(&self, path: &str) -> Result<bool, String> {
        let gate = self.member_gate(&[], &[path.into()])?;
        let ledger = self.load(&gate)?;
        self.stable(&gate)?;
        Ok(locate(&ledger.outputs, path, |o| o.path.as_str()).is_some())
    }

    /// The caller keeps its read capability through the ensuing handoff.
    // verus-boundary c2c5ad4cbef3e2fdec16d2a6b847c3c9923b38683d7909e2f4b6cfa86d05c3c5 Binds the addressed output and live inode read to published_file under the member gate.
    pub fn published_original(
        &self,
        path: &str,
        digest: &str,
        length: u64,
    ) -> Result<bool, String> {
        let gate = self.member_gate(&[], &[path.into()])?;
        let ledger = self.load(&gate)?;
        let file = locate(&ledger.outputs, path, |o| o.path.as_str()).map(|o| PublishedFile {
            tree: o.tree,
            phase: &o.phase,
            digest: o.sha256.as_deref(),
            length: o.length,
            identity: &o.identity,
        });
        let published = published_file(file, digest, length, || {
            identity(&no_symlink_parents(&self.root, path)?)
        })?;
        self.stable(&gate)?;
        Ok(published)
    }

    /// The caller holds read_guard(tree) through any ensuing handoff.
    // verus-boundary 0ff23de66d72368cc2a49e49d64f50fe9beb6c8160f26204f4cd599269d86078 Binds the addressed ledger and native validation and file reads to published_tree and published_member.
    pub fn published_tree_member(
        &self,
        producer: &str,
        tree: &str,
        member: &str,
        digest: &str,
        length: u64,
    ) -> Result<bool, String> {
        crate::relative_path(tree)?;
        crate::relative_path(member)?;
        member_path(tree.as_bytes(), member.as_bytes())?;
        let gate = self.member_gate(&[], &[tree.into()])?;
        let ledger = self.load(&gate)?;
        let row = locate(&ledger.outputs, tree, |o| o.path.as_str()).map(|o| PublishedTree {
            record: o,
            tree: o.tree,
            producer: &o.producer,
            phase: &o.phase,
            sealed: o.manifest.sealed,
            identity: &o.identity,
        });
        let published = published_tree(
            row,
            producer,
            |o| o.admit(now()?),
            || identity(&no_symlink_parents(&self.root, tree)?),
            |o| {
                let entry = locate(&o.manifest.entries, member, |e| e.path.as_str());
                published_member(
                    entry,
                    digest,
                    length,
                    |e| Manifest::validate(e, &self.root),
                    || crate::file_identity(&no_symlink_parents(&self.root, member)?),
                    |e| Manifest::validate(e, &self.root),
                )
            },
        )?;
        self.stable(&gate)?;
        Ok(published)
    }

    // verus-boundary fb2b1b05050e181bec26c5ced446df4d806385552343704d1614f6ab51ff5009 Borrows the registered producer scopes for the verified byte prefix search.
    pub fn accepts(&self, producer: &str, path: &str) -> bool {
        producer_scope(path.as_bytes(), self.policy.producers.get(producer))
    }

    // verus-boundary f7b75157fa8f967c912fde95729c4c57261d7195e74df7e575ca7a24c88257ca Supplies the registered producer scopes and the configured maximum to permitted_limit.
    pub(crate) fn output_limit(&self, producer: &str, path: &str) -> Option<u64> {
        permitted_limit(
            path.as_bytes(),
            self.policy.producers.get(producer),
            self.policy.max_output_bytes,
        )
    }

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
