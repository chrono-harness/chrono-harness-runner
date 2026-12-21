//! Keep the same publication capability and manifest cursor across bounded rounds.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

pub(crate) fn step_limit(nodes: usize) -> (limit: usize)
    ensures limit == if nodes * 4 > usize::MAX { usize::MAX as int } else { nodes * 4 },
{
    nodes.saturating_mul(4)
}

pub(crate) fn allow_step(seal_all: bool, steps: usize, exhausted: bool) -> (go: bool)
    ensures go == (!exhausted || (seal_all && steps == 0)),
{
    !exhausted || (seal_all && steps == 0)
}

pub(crate) struct Scan<S> {
    pub state: S,
    pub used: usize,
    pub sealed: bool,
    pub error: Option<String>,
}

/// Each completed step consumed the previous cursor and a time observation.
/// Only the last step may have sealed or failed.
#[verifier::prophetic]
pub(crate) open spec fn walked<S,C,F>(start: S, end: S, count: nat, all: bool,
    clock: C, step: F, sealed: bool, error: Option<String>) -> bool
    where C: Fn(S,usize) -> (S,bool), F: Fn(S) -> (S,bool,Option<String>),
    decreases count,
{
    if count == 0 {
        start == end && !sealed && error is None
    } else {
        exists|prev:S, read:(S,bool)|
            #[trigger] clock.ensures((prev, (count - 1) as usize),read)
            && (!read.1 || (all && count == 1))
            && step.ensures((read.0,),(end,sealed,error))
            && walked(start,prev,(count - 1) as nat,all,clock,step,false,None)
    }
}

pub(crate) fn scan<S,C,F>(start: S, sealed: bool, used: usize, limit: usize,
    all: bool, clock: C, step: F) -> (out: Scan<S>)
    where C: Fn(S,usize) -> (S,bool), F: Fn(S) -> (S,bool,Option<String>),
    requires forall|s:S, i:usize| clock.requires((s,i)), forall|s:S| step.requires((s,)),
    ensures
        used <= out.used,
        if sealed || used >= limit {
            out.state == start && out.used == used && out.sealed == sealed && out.error is None
        } else {
            &&& out.used <= limit
            &&& all ==> out.used > used
            &&& if out.sealed || out.error is Some || out.used == limit {
                walked(start,out.state,(out.used-used) as nat,all,clock,step,out.sealed,out.error)
            } else {
                exists|before:S| #[trigger] clock.ensures((before,(out.used-used) as usize),(out.state,true))
                    && walked(start,before,(out.used-used) as nat,all,clock,step,false,None)
            }
        },
{
    if sealed || used >= limit { return Scan { state:start, used, sealed, error:None }; }
    let mut state = start;
    let mut n = used;
    loop
        invariant !sealed, used <= n < limit,
            forall|s:S, i:usize| clock.requires((s,i)), forall|s:S| step.requires((s,)),
            walked(start,state,(n-used) as nat,all,clock,step,false,None),
        decreases limit - n,
    {
        let read = clock(state,n-used);
        assert(clock.ensures((state,(n-used) as usize),read));
        if !allow_step(all,n-used,read.1) {
            return Scan { state:read.0, used:n, sealed:false, error:None };
        }
        let next = step(read.0);
        assert(step.ensures((read.0,),next));
        n += 1;
        assert(walked(start,next.0,(n-used) as nat,all,clock,step,next.1,next.2)) by {
            reveal_with_fuel(walked,2);
            assert(clock.ensures((state, (n-used-1) as usize),read));
            assert(walked(start,state,(n-used-1) as nat,all,clock,step,false,None));
            assert(step.ensures((read.0,),(next.0,next.1,next.2)));
        }
        if next.1 || next.2.is_some() || n == limit {
            return Scan { state:next.0, used:n, sealed:next.1, error:next.2 };
        }
        state = next.0;
    }
}

pub(crate) struct Checkpoint {
    pub used: usize,
    pub sealed: bool,
    pub measured: (u64,usize),
}

/// Only a successful checkpoint can authorize another round.
pub(crate) fn drive<S,F>(start: S, limit: usize, all: bool, round: F)
    -> (out: Result<(u64,usize),String>)
    where F: Fn(S,usize) -> (S,Result<Checkpoint,String>),
    requires forall|s:S, n:usize| n <= limit ==> round.requires((s,n)),
    ensures exists|s:S, n:usize, next:(S,Result<Checkpoint,String>)|
        #[trigger] round.ensures((s,n),next)
        && n <= limit && (n > 0 ==> all && n < limit)
        && (n == 0 ==> s == start)
        && match next.1 {
            Err(e) => out == Err::<(u64,usize),String>(e),
            Ok(c) => if c.sealed || !all {
                out == Ok::<(u64,usize),String>(c.measured)
            } else {
                (c.used <= n || c.used >= limit)
                && out is Err && out->Err_0@ ==
                    "publication sealing incomplete; preserve original and resume same attempt"@
            },
        },
{
    let mut state = start;
    let mut used = 0usize;
    loop
        invariant used <= limit, used > 0 ==> all && used < limit,
            used == 0 ==> state == start,
            forall|s:S, n:usize| n <= limit ==> round.requires((s,n)),
        decreases limit - used,
    {
        let next = round(state,used);
        assert(round.ensures((state,used),next));
        let checkpoint = next.1?;
        if checkpoint.sealed || !all { return Ok(checkpoint.measured); }
        if checkpoint.used <= used || checkpoint.used >= limit {
            return Err("publication sealing incomplete; preserve original and resume same attempt".to_string());
        }
        used = checkpoint.used;
        state = next.0;
    }
}

pub(crate) fn check_metadata(length: usize) -> (out: Result<(),String>)
    ensures if length <= 16384 { out is Ok } else {
        out is Err && out->Err_0@ == "output outcome metadata bound"@
    },
{
    if length > 16384 { return Err("output outcome metadata bound".to_string()); }
    Ok(())
}

pub(crate) fn file_bytes<F>(matches: bool, tree: bool, digest: F)
    -> (out: Result<Option<(String,u64)>,String>)
    where F: FnOnce() -> Result<(String,u64),String>,
    requires matches && !tree ==> digest.requires(()),
    ensures if !matches {
        out is Err && out->Err_0@ == "publication output identity changed"@
    } else if tree { out == Ok::<Option<(String,u64)>,String>(None) }
    else {
        exists|value:Result<(String,u64),String>| #[trigger] digest.ensures((),value)
            && match value {
                Ok(v) => out == Ok::<Option<(String,u64)>,String>(Some(v)),
                Err(e) => out == Err::<Option<(String,u64)>,String>(e),
            }
    },
{
    if !matches { return Err("publication output identity changed".to_string()); }
    if tree { return Ok(None); }
    let value = digest();
    assert(digest.ensures((),value));
    Ok(Some(value?))
}

pub(crate) fn new_cursor(retention: Option<u64>, sealed: bool, bytes: u64, limit: u64)
    -> (reset: bool)
    ensures reset == (retention is None && sealed && bytes <= limit),
{
    retention.is_none() && sealed && bytes <= limit
}

pub(crate) fn expires<F>(retention: Option<u64>, clock: F) -> (out: Result<Option<u64>,String>)
    where F: FnOnce() -> Result<u64,String>,
    requires retention is Some ==> clock.requires(()),
    ensures match retention {
        None => out == Ok::<Option<u64>,String>(None),
        Some(keep) => exists|reading:Result<u64,String>| #[trigger] clock.ensures((),reading)
            && match reading {
                Err(e) => out == Err::<Option<u64>,String>(e),
                Ok(now) => out == Ok::<Option<u64>,String>(Some(if now + keep > u64::MAX {
                    u64::MAX
                } else { (now + keep) as u64 })),
            },
    },
{
    let Some(keep) = retention else { return Ok(None); };
    let reading = clock();
    assert(clock.ensures((),reading));
    Ok(Some(reading?.saturating_add(keep)))
}

pub(crate) struct Binding<'a> {
    pub path: &'a str,
    pub identity: &'a str,
    pub lease: &'a str,
    pub lease_id: &'a str,
    pub lifetime: Option<(Option<u64>,u64)>,
}

pub(crate) fn binding(expected: Binding, current: Binding, phase: &str) -> (out: Result<(),String>)
    ensures out.is_ok() == (current.path@ == expected.path@ && current.identity@ == expected.identity@
        && current.lease@ == expected.lease@ && current.lease_id@ == expected.lease_id@
        && current.lifetime == expected.lifetime && phase@ != "disposing"@),
        out is Err ==> out->Err_0@ == "publication binding changed while sealing; preserve originals"@,
{
    if current.path != expected.path || current.identity != expected.identity
        || current.lease != expected.lease || current.lease_id != expected.lease_id
        || current.lifetime != expected.lifetime || phase == "disposing" {
        return Err("publication binding changed while sealing; preserve originals".to_string());
    }
    Ok(())
}

pub(crate) fn sole_member(ids: Option<&[String]>, id: &str) -> (out: Result<(),String>)
    ensures out.is_ok() == (ids matches Some(xs) && xs.len() == 1 && xs@[0]@ == id@),
        out is Err ==> out->Err_0@ == "producer consumer root differs"@,
{
    if let Some(xs) = ids {
        if xs.len() == 1 && xs[0].as_str() == id { return Ok(()); }
    }
    Err("producer consumer root differs".to_string())
}

/// A failed save takes precedence over the error being preserved.
pub(crate) fn saved(result: Result<(),String>, error: Option<String>, consumer: bool,
    bytes: u64, limit: u64) -> (out: Result<(),String>)
    ensures match result {
        Err(e) => out == Err::<(),String>(e),
        Ok(()) => match error {
            Some(e) => out == Err::<(),String>(e),
            None => if bytes <= limit { out is Ok }
                else { out is Err && out->Err_0@ == if consumer {
                    "output byte capacity exceeded; consumer original preserved"@
                } else {
                    "output byte capacity exceeded; original accounted and preserved until released"@
                } },
        },
    },
{
    result?;
    if let Some(e) = error { return Err(e); }
    if bytes > limit {
        return Err(if consumer { "output byte capacity exceeded; consumer original preserved" }
            else { "output byte capacity exceeded; original accounted and preserved until released" }.to_string());
    }
    Ok(())
}

pub(crate) fn persist<L,R,S>(ledger: L, role: Option<&str>, ok: bool, bytes: u64, limit: u64,
    release: R, save: S) -> (out: Result<(),String>)
    where R: FnOnce(L,&str) -> Result<L,String>, S: FnOnce(L) -> Result<(),String>,
    requires role is Some && ok && bytes <= limit ==> release.requires((ledger,role->Some_0)),
        forall|l:L| save.requires((l,)),
    ensures if role is Some && ok && bytes <= limit {
        exists|result:Result<L,String>| #[trigger] release.ensures((ledger,role->Some_0),result)
            && match result {
                Err(e) => out == Err::<(),String>(e),
                Ok(updated) => save.ensures((updated,),out),
            }
    } else { save.ensures((ledger,),out) },
{
    if let Some(name) = role {
        if ok && bytes <= limit {
            let result = release(ledger,name);
            assert(release.ensures((ledger,name),result));
            return save(result?);
        }
    }
    save(ledger)
}

/// Snapshot the two graph-owned fields after binding validation, just before replacement.
pub(crate) fn merge<T,U>(checked: Result<(),String>, references: T, observed: U)
    -> (out: Result<(T,U),String>)
    ensures match checked {
        Err(e) => out == Err::<(T,U),String>(e),
        Ok(()) => out == Ok::<(T,U),String>((references,observed)),
    },
{
    checked?;
    Ok((references,observed))
}

pub(crate) fn metadata(remaining: Option<u64>, bytes: u64) -> (out: Result<Option<u64>,String>)
    ensures match remaining {
        None => out == Ok::<Option<u64>,String>(None),
        Some(n) => if bytes <= n { out == Ok::<Option<u64>,String>(Some((n-bytes) as u64)) }
            else { out is Err && out->Err_0@ == "round metadata byte capacity; resume next ordinary entry"@ },
    },
{
    let Some(n) = remaining else { return Ok(None); };
    match n.checked_sub(bytes) {
        Some(left) => Ok(Some(left)),
        None => Err("round metadata byte capacity; resume next ordinary entry".to_string()),
    }
}

pub(crate) fn room(remaining: Option<u64>, max_state: u64) -> (ok: bool)
    ensures ok == match remaining { None => true, Some(n) => n >= 2 * max_state },
{
    match remaining { None => true, Some(n) => n / 2 >= max_state }
}

pub(crate) fn role_name<'a>(name: &'a str, blank: bool) -> (out: Result<&'a str,String>)
    ensures if blank || name.len() > 247 {
        out is Err && out->Err_0@ == "invalid retention consumer identity"@
    } else { out == Ok::<&str,String>(name) },
{
    if blank || name.len() > 247 { return Err("invalid retention consumer identity".to_string()); }
    Ok(name)
}

pub(crate) fn deadline_from(birth: u64, seconds: u64) -> (out: Result<u64,String>)
    ensures if birth + seconds > u64::MAX {
        out is Err && out->Err_0@ == "output deadline overflow"@
    } else { out == Ok::<u64,String>((birth + seconds) as u64) },
{
    match birth.checked_add(seconds) {
        Some(deadline) => Ok(deadline),
        None => Err("output deadline overflow".to_string()),
    }
}

pub(crate) fn resumable(owner: &str, requested: &str, tree: bool, creating: bool,
    phase: &str, incomplete: bool) -> (out: Result<(),String>)
    ensures out.is_ok() == (owner@ == requested@ && tree && !creating &&
            (phase@ == "publishing"@ || (phase@ == "sealing"@ && incomplete))),
        out is Err ==> out->Err_0@ == "directory publication is completed, disposing or not qualified for resumption"@,
{
    if owner != requested || !tree || creating ||
        !(phase == "publishing" || (phase == "sealing" && incomplete)) {
        return Err("directory publication is completed, disposing or not qualified for resumption".to_string());
    }
    Ok(())
}

pub(crate) fn repair_directory<I,R>(directory: bool, identity: I, repair: R)
    -> (out: Result<(),String>)
    where I: FnOnce() -> Result<bool,String>, R: FnOnce() -> Result<(),String>,
    requires directory ==> identity.requires(()),
        directory && identity.ensures((),Ok::<bool,String>(true)) ==> repair.requires(()),
    ensures if !directory {
        out is Err && out->Err_0@ == "unfinished directory identity changed; preserve originals"@
    } else {
        exists|same:Result<bool,String>| #[trigger] identity.ensures((),same) && match same {
            Err(e) => out == Err::<(),String>(e),
            Ok(false) => out is Err && out->Err_0@ == "unfinished directory identity changed; preserve originals"@,
            Ok(true) => repair.ensures((),out),
        }
    },
{
    if directory {
        let same = identity();
        assert(identity.ensures((),same));
        if same? { return repair(); }
    }
    Err("unfinished directory identity changed; preserve originals".to_string())
}

pub(crate) fn begin<T>(value: &mut T, phase: &mut String, completion: Option<T>)
    ensures match completion {
        Some(next) => *final(value) == next && final(phase)@ == "sealing"@,
        None => *final(value) == *old(value) && *final(phase) == *old(phase),
    },
{
    if let Some(next) = completion {
        *value = next;
        *phase = "sealing".to_string();
    }
}

pub(crate) fn project<M,F>(phase: &mut String, reserved: &mut u64, manifest: &mut M,
    bytes: u64, release: bool, reset: bool, fresh: F)
    where F: FnOnce() -> M,
    requires reset ==> fresh.requires(()),
    ensures *final(reserved) == if release { bytes } else { *old(reserved) },
        if reset { final(phase)@ == "publishing"@ && fresh.ensures((),*final(manifest)) }
        else {
            *final(manifest) == *old(manifest)
            && if release { final(phase)@ == "released"@ } else { *final(phase) == *old(phase) }
        },
{
    if release {
        *reserved = bytes;
        *phase = "released".to_string();
    }
    if reset {
        *manifest = fresh();
        *phase = "publishing".to_string();
    }
}

pub(crate) fn assign_file(digest: &mut Option<String>, length: &mut Option<u64>,
    observed: Option<(String,u64)>)
    ensures match observed {
        Some((hash,size)) => *final(digest) == Some(hash) && *final(length) == Some(size),
        None => *final(digest) == *old(digest) && *final(length) == *old(length),
    },
{
    if let Some((hash,size)) = observed {
        *digest = Some(hash);
        *length = Some(size);
    }
}
}

#[cfg(not(verus_keep_ghost))]
use super::super::{
    Inventory, Lifetime, MAX_STATE, Manifest, Output, Publication, Value, accounting_releases,
    identity, no_symlink_parents, now,
};
#[cfg(not(verus_keep_ghost))]
use std::time::Instant;

#[cfg(not(verus_keep_ghost))]
impl Lifetime {
    // verus-boundary cfe056ca623e97b5d3dd5b3a35d64dcd34afcb026d9e8899bcf09368c1c4a072 Constructs the serialized lifetime from deadline_from and the observed birth.
    pub(in super::super) fn new(created_at: u64, seconds: u64) -> Result<Self, String> {
        deadline_from(created_at, seconds).map(|deadline| Self {
            created_at: Some(created_at),
            deadline,
        })
    }
}

#[cfg(not(verus_keep_ghost))]
impl Inventory {
    // verus-boundary c4578458685edf17156befbe0cdea25c045c17bfa0353b5c00492d3cd546e285 Reads and updates the inventory Cell using the checked metadata debit.
    pub(in super::super) fn charge_metadata(&self, bytes: u64) -> Result<(), String> {
        let left = metadata(self.round_metadata.get(), bytes)?;
        self.round_metadata.set(left);
        Ok(())
    }

    // verus-boundary 62036cf94bd75dbba51468a8afd791687068bd80b2548dfcc05d9255c0c239e9 Passes the remaining Cell value and the registered maximum to room.
    pub(in super::super) fn metadata_room(&self) -> bool {
        room(self.round_metadata.get(), MAX_STATE)
    }

    // verus-boundary 7fabe6c54698c21ffc365bde02c81746bf7cf16e988ac205c94899d8983e172f Supplies Unicode whitespace classification and formats the role accepted by role_name.
    pub(in super::super) fn consumer_role(&self, consumer: &str) -> Result<String, String> {
        role_name(consumer, consumer.trim().is_empty()).map(|name| format!("consumer:{name}"))
    }
}

#[cfg(not(verus_keep_ghost))]
impl Output {
    // verus-boundary 176c66f00fce16b87bcb8b3dc4117ddbc9b8bb784c69b5668d98ea90f6279530 Borrows serialized output fields for the checked binding comparison.
    fn binding(&self) -> Binding<'_> {
        Binding {
            path: &self.path,
            identity: &self.identity,
            lease: &self.lease,
            lease_id: &self.lease_id,
            lifetime: self.lifetime.as_ref().map(|l| (l.created_at, l.deadline)),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Publication {
    /// Completion and recovery share the cursor. Recovery never supplies a new outcome.
    // verus-boundary 349809409d074cd602ec05aec0a66f20ee0dff2abec07ef96d4881f4a4c60e41 Connects JSON, lease, native manifest step and clock callbacks to scan and drive. Actual file observations and the single step are external.
    pub(in super::super) fn account_rounds(
        &self,
        completion: Option<(Value, u64)>,
        consumer: Option<&str>,
        seal_all: bool,
        observe: impl FnOnce(),
        mut exhausted: impl FnMut(Instant, usize) -> bool,
    ) -> Result<(u64, usize), String> {
        let (outcome, retention) = completion.unzip();
        check_metadata(
            serde_json::to_vec(&outcome)
                .map_err(|e| e.to_string())?
                .len(),
        )?;
        self.lease.stable()?;
        let mut owned = self.initial.as_ref().clone();
        owned.identity = self.identity.borrow().clone();
        observe();
        let path = no_symlink_parents(&self.inventory.root, &owned.path)?;
        let bytes = file_bytes(identity(&path)? == owned.identity, owned.tree, || {
            crate::file_identity(&path)
        })?;
        assign_file(&mut owned.sha256, &mut owned.length, bytes);
        owned.creation = None;
        begin(&mut owned.outcome, &mut owned.phase, outcome);
        let nodes = self.inventory.policy.max_manifest_nodes;
        let limit = step_limit(nodes);
        drive(
            (&mut owned, &mut exhausted),
            limit,
            seal_all,
            |(o, clock), used| {
                let began = Instant::now();
                let sealed = o.manifest.sealed;
                let round = scan(
                    (o, clock),
                    sealed,
                    used,
                    limit,
                    seal_all,
                    |(o, clock), steps| {
                        let elapsed = clock(began, steps);
                        ((o, clock), elapsed)
                    },
                    |(o, clock)| {
                        let error = o
                            .manifest
                            .step(&self.inventory.root, &o.path, nodes)
                            .err()
                            .map(|e| e.into_message());
                        let sealed = o.manifest.sealed;
                        ((o, clock), sealed, error)
                    },
                );
                let (o, clock) = round.state;
                let checkpoint = Checkpoint {
                    used: round.used,
                    sealed: round.sealed,
                    measured: (o.manifest.bytes, o.manifest.entries.len()),
                };
                let result = self.save_checkpoint(o, retention, consumer, round.error, &checkpoint);
                ((o, clock), result.map(|()| checkpoint))
            },
        )
    }

    // verus-boundary ba890ce8844d48afd902772cb67664160fac0ac346251c3476dcc8b44289571f Connects addressed inventory, clock and lease access to project, binding, merge, persist and saved. The atomicity of the store remains external.
    fn save_checkpoint(
        &self,
        owned: &mut Output,
        retention: Option<u64>,
        consumer: Option<&str>,
        error: Option<String>,
        checkpoint: &Checkpoint,
    ) -> Result<(), String> {
        let bytes = checkpoint.measured.0;
        let release = accounting_releases(retention.is_some(), checkpoint.sealed);
        let reset = new_cursor(retention, checkpoint.sealed, bytes, self.byte_limit());
        project(
            &mut owned.phase,
            &mut owned.reserved_bytes,
            &mut owned.manifest,
            bytes,
            release,
            reset,
            Manifest::default,
        );
        owned.expires = expires(retention, now)?
            .map_or(owned.expires, |requested| owned.bound_expiry(requested));

        self.lease.stable()?;
        let role = consumer
            .map(|c| self.inventory.consumer_role(c))
            .transpose()?;
        let gate = self.inventory.addressed_gate_scope(
            std::slice::from_ref(&self.id),
            &[],
            role.as_slice(),
            None,
            false,
            true,
            true,
        )?;
        let mut ledger = self.inventory.load(&gate)?;
        let current = ledger
            .outputs
            .iter_mut()
            .find(|o| o.id == self.id)
            .ok_or("publication disappeared while sealing")?;
        // Graph owners may change these two fields during content IO.
        let checked = binding(owned.binding(), current.binding(), &current.phase);
        let (references, observed) = merge(checked, &current.references, &current.observed_return)?;
        owned.references = references.clone();
        owned.observed_return = observed.clone();
        *current = owned.clone().into();
        let result = persist(
            ledger,
            role.as_deref(),
            error.is_none(),
            bytes,
            self.byte_limit(),
            |mut ledger, name| {
                sole_member(ledger.roots.get(name).map(Vec::as_slice), &self.id)?;
                self.inventory.reference_locked(&mut ledger, name, &[])?;
                Ok(ledger)
            },
            |ledger| self.inventory.save(&ledger, &gate),
        );
        saved(result, error, role.is_some(), bytes, self.byte_limit())
    }
}
