//! Explicit producer output lifetimes. No directory discovery or inferred consumers.
//! Uses the lifecycle kernel capability owner for publication, use and disposal exclusion.
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::{identifiers, units};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// Only the unsupported volume flag on the exact Data mount warrants a probe.
pub fn probe_boot_data(errno: Option<i32>, einval: i32, data_mount: bool) -> (probe: bool)
    ensures probe == (errno == Some(einval) && data_mount),
{
    match errno {
        Some(code) => code == einval && data_mount,
        None => false,
    }
}

pub fn same_boot_data_device(pinned: Option<u64>, data: Option<u64>) -> (same: bool)
    ensures same == (pinned.is_some() && pinned == data),
{
    match (pinned, data) {
        (Some(dir), Some(root)) => dir == root,
        _ => false,
    }
}

/// Sealed recovery accounting alone never establishes domain completion.
pub fn accounting_releases(completing: bool, sealed: bool) -> (released: bool)
    ensures released == (completing && sealed),
{
    completing && sealed
}

fn return_bound(bytes: usize) -> (out: Result<(), String>)
    ensures if bytes <= 16384 { out is Ok } else {
        out is Err && out->Err_0@ == "producer return observation byte bound"@
    },
{
    if bytes > 16384 { return Err("producer return observation byte bound".to_string()); }
    Ok(())
}

/// Presence, not the contents of the first return, excludes a second observation.
fn record_return<T>(slot: &mut Option<T>, value: T) -> (out: Result<(), String>)
    ensures match *old(slot) {
        Some(_) => *final(slot) == *old(slot) && out is Err
            && out->Err_0@ == "original producer return already observed"@,
        None => *final(slot) == Some(value) && out is Ok,
    },
{
    if slot.is_some() { return Err("original producer return already observed".to_string()); }
    *slot = Some(value);
    Ok(())
}

/// A missing on-disk declaration is the only case that can use the caller's
/// fallback. An unreadable or oversized on-disk policy remains an error.
pub(crate) fn policy_source<F, Read>(opened: Result<Option<F>, String>, fallback: Option<&[u8]>, read: Read)
    -> (out: Result<Option<(Vec<u8>, bool)>, String>)
    where Read: FnOnce(F) -> Result<Vec<u8>, String>,
    requires opened is Ok && opened->Ok_0 is Some ==> read.requires((opened->Ok_0->Some_0,)),
    ensures match opened {
        Err(error) => out == Err::<Option<(Vec<u8>, bool)>, String>(error),
        Ok(None) => match fallback {
            None => out == Ok::<_, String>(None),
            Some(bytes) => out is Ok && out->Ok_0 is Some
                && !out->Ok_0->Some_0.1 && out->Ok_0->Some_0.0@ == bytes@,
        },
        Ok(Some(file)) => exists|bytes: Result<Vec<u8>, String>| #[trigger] read.ensures((file,), bytes)
            && match bytes {
                Err(error) => out == Err::<Option<(Vec<u8>, bool)>, String>(error),
                Ok(raw) => if raw.len() > 1048576 {
                    out is Err && out->Err_0@ == "retention policy byte bound"@
                } else { out == Ok::<_, String>(Some((raw, true))) },
            },
    },
{
    match opened? {
        Some(file) => {
            let ghost original = file;
            let observed = read(file);
            assert(read.ensures((original,), observed));
            let bytes = observed?;
            if bytes.len() > 1024 * 1024 {
                return Err("retention policy byte bound".to_owned());
            }
            Ok(Some((bytes, true)))
        },
        None => match fallback {
            Some(bytes) => {
                let mut raw = Vec::with_capacity(bytes.len());
                raw.extend_from_slice(bytes);
                Ok(Some((raw, false)))
            },
            None => Ok(None),
        },
    }
}

/// The native policy decoder supplies exactly the registered finite bounds.
pub(crate) struct PolicyBounds<'a> {
    pub schema: &'a str,
    pub lifetime: Option<u64>,
    pub related: usize,
    pub summaries: usize,
    pub nodes: usize,
    pub bytes: u64,
    pub millis: u64,
    pub output: u64,
    pub manifest: usize,
    pub metadata: u64,
}

pub(crate) fn admit_policy_bounds(bounds: PolicyBounds, metadata_min: u64) -> (out: Result<(), String>)
    ensures if bounds.schema@ == "chrono-output-retention/v2"@ && bounds.lifetime != Some(0u64)
        && 0 < bounds.related <= 4096 && 0 < bounds.summaries <= 4096
        && 0 < bounds.nodes <= 4096 && bounds.bytes > 0 && 0 < bounds.millis <= 60000
        && bounds.output > 0 && 0 < bounds.manifest <= 65536 && bounds.metadata >= metadata_min
    { out == Ok::<(), String>(()) } else {
        out is Err && out->Err_0@ == "invalid finite output retention policy"@
    },
{
    if bounds.schema != "chrono-output-retention/v2" || bounds.lifetime == Some(0)
        || bounds.related == 0 || bounds.related > 4096 || bounds.summaries == 0 || bounds.summaries > 4096
        || bounds.nodes == 0 || bounds.nodes > 4096 || bounds.bytes == 0 || bounds.millis == 0 || bounds.millis > 60000
        || bounds.output == 0 || bounds.manifest == 0 || bounds.manifest > 65536 || bounds.metadata < metadata_min
    {
        return Err("invalid finite output retention policy".to_owned());
    }
    Ok(())
}

pub(crate) fn admit_terminal_limits(registered: bool, keep: u64, count: u64, bytes: u64, manifest: usize)
    -> (out: Result<(), String>)
    ensures if registered && keep > 0 && 0 < count <= manifest as u64 && bytes > 0 {
        out == Ok::<(), String>(())
    } else { out is Err && out->Err_0@ == "invalid producer terminal retention limits"@ },
{
    if !registered || keep == 0 || count == 0 || bytes == 0 || count > manifest as u64 {
        return Err("invalid producer terminal retention limits".to_owned());
    }
    Ok(())
}

pub(crate) fn admit_scope_list(count: usize) -> (out: Result<(), String>)
    ensures if count == 0 { out is Err && out->Err_0@ == "producer has no output scopes"@ }
        else { out == Ok::<(), String>(()) },
{
    if count == 0 { Err("producer has no output scopes".to_owned()) } else { Ok(()) }
}

pub(crate) fn admit_policy_scope(scope: &[u8], metadata_state: &[u8], relative: Result<(), String>)
    -> (out: Result<(), String>)
    ensures match relative {
        Err(error) => out == Err::<(), String>(error),
        Ok(()) => if (units::byte_prefix(scope@, vstd::utf8::encode_utf8(".chrono-harness/state/"@))
            || (units::byte_prefix(scope@, vstd::utf8::encode_utf8(".chrono-harness/bin/"@))
                && scope@ != vstd::utf8::encode_utf8(".chrono-harness/bin/"@)))
            && scope@.len() > 0 && scope@.last() == 47u8 && !units::byte_prefix(scope@, metadata_state@) {
            out == Ok::<(), String>(())
        } else { out is Err && out->Err_0@ == "retention scope must be explicit state output or bin subdirectory, outside retention metadata"@ },
    },
{
    relative?;
    let bin = ".chrono-harness/bin/".as_bytes();
    let managed_bin = units::literal_prefix(scope, bin) && !identifiers::equal_bytes(scope, bin);
    if (!units::literal_prefix(scope, ".chrono-harness/state/".as_bytes()) && !managed_bin)
        || scope.len() == 0 || scope[scope.len() - 1] != b'/' || units::literal_prefix(scope, metadata_state)
    {
        return Err("retention scope must be explicit state output or bin subdirectory, outside retention metadata".to_owned());
    }
    Ok(())
}

pub(crate) fn open_policy<T, Install>(source: Result<Option<(Vec<u8>, bool)>, String>, install: Install)
    -> (out: Result<Option<T>, String>)
    where Install: FnOnce(Vec<u8>, bool) -> Result<T, String>,
    requires source is Ok && source->Ok_0 is Some ==> install.requires((source->Ok_0->Some_0.0, source->Ok_0->Some_0.1)),
    ensures match source {
        Err(error) => out == Err::<Option<T>, String>(error),
        Ok(None) => out == Ok::<_, String>(None),
        Ok(Some((bytes, disk))) => match out {
            Err(error) => install.ensures((bytes, disk), Err::<T, String>(error)),
            Ok(Some(inventory)) => install.ensures((bytes, disk), Ok::<T, String>(inventory)),
            Ok(None) => false,
        },
    },
{
    match source? {
        Some((bytes, disk)) => {
            let ghost original = bytes;
            let result = install(bytes, disk);
            assert(install.ensures((original, disk), result));
            Ok(Some(result?))
        },
        None => Ok(None),
    }
}

pub(crate) fn require_policy<T>(opened: Result<Option<T>, String>) -> (out: Result<T, String>)
    ensures match opened {
        Err(error) => out == Err::<T, String>(error),
        Ok(Some(inventory)) => out == Ok::<T, String>(inventory),
        Ok(None) => out is Err && out->Err_0@ == "standalone retention policy unavailable"@,
    },
{
    match opened? {
        Some(inventory) => Ok(inventory),
        None => Err("standalone retention policy unavailable".to_owned()),
    }
}

pub(crate) fn inventory_attachment<V, Legacy, Install>(attachment: Result<V, String>, legacy: Legacy, install: Install)
    -> (out: Result<V, String>)
    where Legacy: FnOnce() -> bool, Install: FnOnce() -> Result<(), String>,
    requires attachment is Ok ==> legacy.requires(()),
        attachment is Ok && legacy.ensures((), false) ==> install.requires(()),
    ensures match attachment {
        Err(error) => out == Err::<V, String>(error),
        Ok(value) => exists|old: bool| #[trigger] legacy.ensures((), old) && if old {
            out is Err && out->Err_0@ == "aggregate output retention requires explicit owner cutover; originals preserved"@
        } else { match out {
            Ok(actual) => actual == value && install.ensures((), Ok::<(), String>(())),
            Err(error) => install.ensures((), Err::<(), String>(error)),
        } },
    },
{
    let value = attachment?;
    let old = legacy();
    assert(legacy.ensures((), old));
    if old {
        return Err("aggregate output retention requires explicit owner cutover; originals preserved".to_owned());
    }
    install()?;
    Ok(value)
}

pub(crate) open spec fn diagnostic_phase(phase: &str) -> bool {
    phase@ == "publishing"@ || phase@ == "released"@ || phase@ == "sealing"@
}

/// Do not touch even the path of an unfinished or disposing original.
pub(crate) fn diagnostic_identity<Read>(phase: &str, expected: &str, read: Read) -> (out: Result<(), String>)
    where Read: FnOnce() -> Result<String, String>,
    requires diagnostic_phase(phase) ==> read.requires(()),
    ensures if !diagnostic_phase(phase) {
        out is Err && out->Err_0@ == "diagnostic original is unfinished, disposing or replaced"@
    } else { exists|observed: Result<String, String>| #[trigger] read.ensures((), observed) && match observed {
        Err(error) => out == Err::<(), String>(error),
        Ok(actual) => if actual@ == expected@ { out == Ok::<(), String>(()) } else {
            out is Err && out->Err_0@ == "diagnostic original is unfinished, disposing or replaced"@
        },
    } },
{
    if !(phase == "publishing" || phase == "released" || phase == "sealing") {
        return Err("diagnostic original is unfinished, disposing or replaced".to_owned());
    }
    let observed = read();
    assert(read.ensures((), observed));
    if observed?.as_str() != expected {
        return Err("diagnostic original is unfinished, disposing or replaced".to_owned());
    }
    Ok(())
}

pub(crate) struct AcquisitionBinding<'a> {
    pub id: &'a str,
    pub members: &'a [String],
    pub stored_path: &'a str,
    pub request_path: &'a str,
    pub tree: bool,
    pub producer: &'a str,
    pub phase: &'a str,
    pub sealed: bool,
    pub stored_digest: Option<&'a str>,
    pub receipt_digest: &'a str,
    pub outcome_kind: Option<&'a str>,
    pub outcome_digest: Option<&'a str>,
    pub identity: &'a str,
}

pub(crate) open spec fn exact_acquisition(binding: &AcquisitionBinding) -> bool {
    binding.members@.len() == 1 && binding.members@[0]@ == binding.id@
    && binding.stored_path@ == binding.request_path@ && !binding.tree
    && binding.producer@ == "check-original"@ && binding.phase@ == "released"@ && binding.sealed
    && binding.stored_digest is Some && binding.stored_digest->Some_0@ == binding.receipt_digest@
    && binding.outcome_kind is Some && binding.outcome_kind->Some_0@ == "addressed-original"@
    && binding.outcome_digest is Some && binding.outcome_digest->Some_0@ == binding.receipt_digest@
}

fn acquisition_text(actual: Option<&str>, expected: &str) -> (same: bool)
    ensures same == (actual is Some && actual->Some_0@ == expected@),
{
    match actual { Some(value) => value == expected, None => false }
}

pub(crate) fn admit_local_acquisition<Read>(binding: &AcquisitionBinding, identity: Read) -> (out: Result<(), String>)
    where Read: FnOnce() -> Result<String, String>,
    requires exact_acquisition(binding) ==> identity.requires(()),
    ensures if !exact_acquisition(binding) {
        out is Err && out->Err_0@ == "local acquisition differs from its sealed publication; preserve it"@
    } else { exists|observed: Result<String, String>| #[trigger] identity.ensures((), observed) && match observed {
        Err(error) => out == Err::<(), String>(error),
        Ok(actual) => if actual@ == binding.identity@ { out == Ok::<(), String>(()) } else {
            out is Err && out->Err_0@ == "local acquisition differs from its sealed publication; preserve it"@
        },
    } },
{
    if binding.members.len() != 1 || binding.members[0].as_str() != binding.id
        || binding.stored_path != binding.request_path || binding.tree
        || binding.producer != "check-original" || binding.phase != "released" || !binding.sealed
        || !acquisition_text(binding.stored_digest, binding.receipt_digest)
        || !acquisition_text(binding.outcome_kind, "addressed-original")
        || !acquisition_text(binding.outcome_digest, binding.receipt_digest)
    {
        return Err("local acquisition differs from its sealed publication; preserve it".to_owned());
    }
    let observed = identity();
    assert(identity.ensures((), observed));
    if observed?.as_str() != binding.identity {
        return Err("local acquisition differs from its sealed publication; preserve it".to_owned());
    }
    Ok(())
}

pub(crate) fn settle_expiry<Update>(deadline: Option<u64>, update: Update)
    where Update: FnOnce(u64),
    requires deadline is Some ==> update.requires((deadline->Some_0,)),
    ensures deadline is Some ==> update.ensures((deadline->Some_0,), ()),
{
    if let Some(at) = deadline { update(at); }
}

/// Both failure and success return through the same clearing operation. The
/// clock and counters are the enclosing inventory's, not per-child budgets.
pub(crate) fn budgeted_round<T, Begin, Run, Clear>(metadata: u64, nodes: usize, begin: Begin, run: Run, clear: Clear)
    -> (out: Result<T, String>)
    where Begin: FnOnce(u64, usize), Run: FnOnce() -> Result<T, String>, Clear: FnOnce(),
    requires begin.requires((metadata, nodes)), run.requires(()), clear.requires(()),
    ensures begin.ensures((metadata, nodes), ()), run.ensures((), out), clear.ensures((), ()),
{
    begin(metadata, nodes);
    let result = run();
    clear();
    result
}

pub(crate) fn transaction_lease(id: &str) -> (parameters: (Option<&str>, bool))
    ensures if id@.len() == 0 { parameters.0 is None && parameters.1 }
        else { parameters == (Some(id), false) },
{
    if id.is_empty() { (None, true) } else { (Some(id), false) }
}

/// An existing declaration remains authoritative. A new declaration must be
/// durable before the caller can try to acquire the capability.
pub(crate) fn prepare_transaction<R, Birth, Save>(existing: Option<R>, birth: Birth, save: Save)
    -> (out: Result<R, String>)
    where Birth: FnOnce() -> Result<R, String>, Save: FnOnce(&R) -> Result<(), String>,
    requires existing is None ==> birth.requires(()),
        forall|row: R| existing is None && #[trigger] birth.ensures((), Ok::<R, String>(row)) ==> save.requires((&row,)),
    ensures match existing {
        Some(record) => out == Ok::<R, String>(record),
        None => exists|created: Result<R, String>| #[trigger] birth.ensures((), created) && match created {
            Err(error) => out == Err::<R, String>(error),
            Ok(record) => match out {
                Err(error) => save.ensures((&record,), Err::<(), String>(error)),
                Ok(actual) => actual == record && save.ensures((&record,), Ok::<(), String>(())),
            },
        },
    },
{
    if let Some(record) = existing { return Ok(record); }
    let created = birth();
    assert(birth.ensures((), created));
    let record = created?;
    save(&record)?;
    Ok(record)
}

#[verifier::prophetic]
pub(crate) open spec fn activated_transaction<R, L, Acquire, Bind, Save>(record: R, acquire: Acquire,
    bind: Bind, save: Save, out: Result<L, String>) -> bool
    where Acquire: FnOnce(&R) -> Result<L, String>, Bind: FnOnce(R, &L) -> R, Save: FnOnce(&R) -> Result<(), String>,
{
    exists|obtained: Result<L, String>| #[trigger] acquire.ensures((&record,), obtained) && match obtained {
        Err(error) => out == Err::<L, String>(error),
        Ok(lease) => exists|active: R| #[trigger] bind.ensures((record, &lease), active) && match out {
            Err(error) => save.ensures((&active,), Err::<(), String>(error)),
            Ok(actual) => actual == lease && save.ensures((&active,), Ok::<(), String>(())),
        },
    }
}

pub(crate) fn activate_transaction<R, L, Acquire, Bind, Save>(record: R, acquire: Acquire, bind: Bind, save: Save)
    -> (out: Result<L, String>)
    where Acquire: FnOnce(&R) -> Result<L, String>, Bind: FnOnce(R, &L) -> R, Save: FnOnce(&R) -> Result<(), String>,
    requires acquire.requires((&record,)),
        forall|lease: L| #[trigger] acquire.ensures((&record,), Ok::<L, String>(lease)) ==> bind.requires((record, &lease)),
        forall|lease: L, active: R| #[trigger] acquire.ensures((&record,), Ok::<L, String>(lease))
            && #[trigger] bind.ensures((record, &lease), active) ==> save.requires((&active,)),
    ensures activated_transaction(record, acquire, bind, save, out),
{
    let ghost original = record;
    let obtained = acquire(&record);
    assert(acquire.ensures((&record,), obtained));
    let lease = obtained?;
    let active = bind(record, &lease);
    assert(bind.ensures((original, &lease), active));
    save(&active)?;
    Ok(lease)
}

pub(crate) fn retire_undeclared<Remove>(key: &str, present: Result<bool, String>, remove: Remove)
    -> (out: Result<bool, String>)
    where Remove: FnOnce() -> Result<bool, String>,
    requires present == Ok::<bool, String>(false) ==> remove.requires(()),
    ensures match present {
        Err(error) => out == Err::<bool, String>(error),
        Ok(true) => out is Err && out->Err_0@ == "retention transaction "@ + key@ + " has an undeclared capability; preserve it"@,
        Ok(false) => remove.ensures((), out),
    },
{
    if present? {
        let mut error = "retention transaction ".to_owned();
        error.push_str(key);
        error.push_str(" has an undeclared capability; preserve it");
        return Err(error);
    }
    remove()
}

/// No declaration retirement while the selected capability is still owned or
/// its original removal fails. An already absent capability resumes at the
/// declaration while retaining the same directory exclusion.
pub(crate) fn retire_declared<R, O, Acquire, Dispose, Finish>(record: R, present: Result<bool, String>,
    acquire: Acquire, dispose: Dispose, finish: Finish) -> (out: Result<bool, String>)
    where Acquire: FnOnce(&R) -> Result<Option<O>, String>, Dispose: FnOnce(R, O) -> Result<(), String>,
        Finish: FnOnce() -> Result<bool, String>,
    requires present == Ok::<bool, String>(true) ==> acquire.requires((&record,)),
        forall|owner: O| present == Ok::<bool, String>(true)
            && #[trigger] acquire.ensures((&record,), Ok::<Option<O>, String>(Some(owner))) ==> dispose.requires((record, owner)),
        present == Ok::<bool, String>(false) ==> finish.requires(()),
        forall|owner: O| present == Ok::<bool, String>(true)
            && #[trigger] acquire.ensures((&record,), Ok::<Option<O>, String>(Some(owner)))
            && #[trigger] dispose.ensures((record, owner), Ok::<(), String>(())) ==> finish.requires(()),
    ensures match present {
        Err(error) => out == Err::<bool, String>(error),
        Ok(false) => finish.ensures((), out),
        Ok(true) => exists|obtained: Result<Option<O>, String>| #[trigger] acquire.ensures((&record,), obtained)
            && match obtained {
                Err(error) => out == Err::<bool, String>(error),
                Ok(None) => out == Ok::<bool, String>(false),
                Ok(Some(owner)) => exists|removed: Result<(), String>| #[trigger] dispose.ensures((record, owner), removed)
                    && match removed { Err(error) => out == Err::<bool, String>(error), Ok(()) => finish.ensures((), out) },
            },
    },
{
    if present? {
        let ghost original = record;
        let obtained = acquire(&record);
        assert(acquire.ensures((&record,), obtained));
        let Some(owner) = obtained? else { return Ok(false); };
        let ghost selected = owner;
        let removed = dispose(record, owner);
        assert(dispose.ensures((original, selected), removed));
        removed?;
    }
    finish()
}

#[verifier::prophetic]
pub(crate) open spec fn reservation_checked<'a, M, Scope, Source>(producer: &'a str, path: &'a str,
    metadata: M, scope: Scope, source: Source, out: Result<(), String>) -> bool
    where M: FnOnce(&'a str) -> Result<(), String>, Scope: FnOnce(&'a str, &'a str) -> bool,
        Source: FnOnce(&'a str) -> Result<(), String>,
{
    exists|checked: Result<(), String>| #[trigger] metadata.ensures((path,), checked) && match checked {
        Err(error) => out == Err::<(), String>(error),
        Ok(()) => (scope.ensures((producer, path), false) && out is Err
            && out->Err_0@ == "unregistered output producer/scope: "@ + producer@ + ": "@ + path@)
            || (scope.ensures((producer, path), true) && source.ensures((path,), out)),
    }
}

pub(crate) fn admit_reservation<'a, Relative, Metadata, Scope, Source>(limit: Result<u64, String>,
    producer: &'a str, path: &'a str, relative: Relative, metadata: Metadata, scope: Scope, source: Source)
    -> (out: Result<u64, String>)
    where Relative: FnOnce(&'a str) -> Result<(), String>, Metadata: FnOnce(&'a str) -> Result<(), String>,
        Scope: FnOnce(&'a str, &'a str) -> bool, Source: FnOnce(&'a str) -> Result<(), String>,
    requires limit is Ok ==> relative.requires((path,)),
        limit is Ok && relative.ensures((path,), Ok::<(), String>(())) ==> metadata.requires((path,)),
        limit is Ok && relative.ensures((path,), Ok::<(), String>(()))
            && metadata.ensures((path,), Ok::<(), String>(())) ==> scope.requires((producer, path)),
        limit is Ok && relative.ensures((path,), Ok::<(), String>(()))
            && metadata.ensures((path,), Ok::<(), String>(())) && scope.ensures((producer, path), true) ==> source.requires((path,)),
    ensures match limit {
        Err(error) => out == Err::<u64, String>(error),
        Ok(bound) => exists|syntax: Result<(), String>| #[trigger] relative.ensures((path,), syntax) && match syntax {
            Err(error) => out == Err::<u64, String>(error),
            Ok(()) => match out {
                Err(error) => reservation_checked(producer, path, metadata, scope, source, Err(error)),
                Ok(actual) => actual == bound && reservation_checked(producer, path, metadata, scope, source, Ok(())),
            },
        },
    },
{
    let bound = limit?;
    let syntax = relative(path);
    assert(relative.ensures((path,), syntax));
    syntax?;
    let checked = metadata(path);
    assert(metadata.ensures((path,), checked));
    checked?;
    let allowed = scope(producer, path);
    assert(scope.ensures((producer, path), allowed));
    if !allowed {
        let mut error = "unregistered output producer/scope: ".to_owned();
        error.push_str(producer);
        error.push_str(": ");
        error.push_str(path);
        return Err(error);
    }
    source(path)?;
    Ok(bound)
}

pub(crate) fn reservation_birth<Birth, Clock, Window, W>(lifetime: Option<u64>, birth: Birth, clock: Clock, window: Window)
    -> (out: Result<Option<W>, String>)
    where Birth: FnOnce() -> Result<u64, String>, Clock: FnOnce() -> Result<u64, String>,
        Window: FnOnce(u64, u64) -> Result<W, String>,
    requires lifetime is Some ==> birth.requires(()),
        lifetime is Some && (exists|born: u64| #[trigger] birth.ensures((), Ok::<u64, String>(born))) ==> clock.requires(()),
        forall|born: u64, now: u64| lifetime is Some && #[trigger] birth.ensures((), Ok::<u64, String>(born))
            && #[trigger] clock.ensures((), Ok::<u64, String>(now)) && born <= now ==> window.requires((born, lifetime->Some_0)),
    ensures match lifetime {
        None => out == Ok::<Option<W>, String>(None),
        Some(duration) => exists|born: Result<u64, String>| #[trigger] birth.ensures((), born) && match born {
            Err(error) => out == Err::<Option<W>, String>(error),
            Ok(at) => exists|instant: Result<u64, String>| #[trigger] clock.ensures((), instant) && match instant {
                Err(error) => out == Err::<Option<W>, String>(error),
                Ok(now) => if at > now { out is Err && out->Err_0@ == "original birth time is in the future"@ }
                else { match out {
                    Err(error) => window.ensures((at, duration), Err::<W, String>(error)),
                    Ok(Some(value)) => window.ensures((at, duration), Ok::<W, String>(value)),
                    Ok(None) => false,
                } },
            },
        },
    },
{
    let Some(seconds) = lifetime else { return Ok(None); };
    let born = birth();
    assert(birth.ensures((), born));
    let at = born?;
    let instant = clock();
    assert(clock.ensures((), instant));
    if at > instant? { return Err("original birth time is in the future".to_owned()); }
    Ok(Some(window(at, seconds)?))
}

pub(crate) fn finish_recovery<P, Written, Build, Account, Count>(saved: Result<(), String>, build: Build,
    account: Account, count: Count) -> (out: Result<P, String>)
    where Build: FnOnce() -> P, Account: FnOnce(&P) -> Result<Written, String>,
        Count: FnOnce(&P, Written),
    requires saved is Ok ==> build.requires(()),
        forall|publication: P| saved is Ok && #[trigger] build.ensures((), publication) ==> account.requires((&publication,)),
        forall|publication: P, written: Written| #[trigger] account.ensures((&publication,), Ok::<Written, String>(written))
            && saved is Ok && #[trigger] build.ensures((), publication) ==> count.requires((&publication, written)),
    ensures match saved {
        Err(error) => out == Err::<P, String>(error),
        Ok(()) => exists|publication: P| #[trigger] build.ensures((), publication) && match out {
            Err(error) => account.ensures((&publication,), Err::<Written, String>(error)),
            Ok(actual) => actual == publication && exists|written: Written| #[trigger] account.ensures((&publication,), Ok::<Written, String>(written))
                && count.ensures((&publication, written), ()),
        },
    },
{
    saved?;
    let publication = build();
    assert(build.ensures((), publication));
    let written = account(&publication)?;
    count(&publication, written);
    Ok(publication)
}

pub(crate) fn recover_admitted<'a, I, T, Scope, Recover>(inventory: I, syntax: Result<(), String>, producer: &'a str, path: &'a str,
    scope: Scope, recover: Recover) -> (out: Result<Option<T>, String>)
    where Scope: FnOnce(&I, &'a str, &'a str) -> bool, Recover: FnOnce(I, &'a str, &'a str) -> Result<T, String>,
    requires syntax is Ok ==> scope.requires((&inventory, producer, path)),
        syntax is Ok && scope.ensures((&inventory, producer, path), true) ==> recover.requires((inventory, producer, path)),
    ensures match syntax {
        Err(error) => out == Err::<Option<T>, String>(error),
        Ok(()) => (scope.ensures((&inventory, producer, path), false) && out == Ok::<_, String>(None))
            || (scope.ensures((&inventory, producer, path), true) && match out {
                Err(error) => recover.ensures((inventory, producer, path), Err::<T, String>(error)),
                Ok(Some(value)) => recover.ensures((inventory, producer, path), Ok::<T, String>(value)),
                Ok(None) => false,
            }),
    },
{
    syntax?;
    if !scope(&inventory, producer, path) { return Ok(None); }
    Ok(Some(recover(inventory, producer, path)?))
}

/// A creation reservation never reads or replaces an existing destination;
/// adopting an existing original requires its actual physical file type.
pub(crate) fn reservation_destination<I>(creation_tree: Option<bool>, metadata: Result<Option<(bool, bool)>, String>, identify: I)
    -> (out: Result<(String, bool), String>)
    where I: FnOnce() -> Result<String, String>,
    requires creation_tree is None && metadata is Ok && metadata->Ok_0 is Some
        && (metadata->Ok_0->Some_0.0 || metadata->Ok_0->Some_0.1) ==> identify.requires(()),
    ensures match metadata {
        Err(error) => out == Err::<(String, bool), String>(error),
        Ok(observed) => match creation_tree {
            Some(tree) => if observed is None { out is Ok && out->Ok_0.0@.len() == 0 && out->Ok_0.1 == tree }
                else { out is Err && out->Err_0@ == "creation destination already exists; preserve it"@ },
            None => match observed {
                Some((file, tree)) if file || tree => match out {
                    Err(error) => identify.ensures((), Err::<String, String>(error)),
                    Ok((id, actual)) => actual == tree && identify.ensures((), Ok::<String, String>(id)),
                },
                _ => out is Err && out->Err_0@ == "output must be a physical file/directory"@,
            },
        },
    },
{
    let observed = metadata?;
    if let Some(tree) = creation_tree {
        if observed.is_some() { return Err("creation destination already exists; preserve it".to_owned()); }
        return Ok((String::new(), tree));
    }
    match observed {
        Some((file, tree)) if file || tree => Ok((identify()?, tree)),
        _ => Err("output must be a physical file/directory".to_owned()),
    }
}

pub(crate) fn reserve_capability_clear(present: bool) -> (out: Result<(), String>)
    ensures if present { out is Err && out->Err_0@ == "reserved output capability already exists; preserve it"@ }
        else { out == Ok::<(), String>(()) },
{
    if present { Err("reserved output capability already exists; preserve it".to_owned()) } else { Ok(()) }
}

pub(crate) fn policy_directory<'a, W, P: ?Sized, Observed, Plain>(writes: Option<W>, directory: &'a P,
    observed: Observed, plain: Plain) -> (out: Result<Option<W>, String>)
    where Observed: FnOnce(W, &'a P) -> Result<W, String>, Plain: FnOnce(&'a P) -> Result<(), String>,
    requires writes is Some ==> observed.requires((writes->Some_0, directory)),
        writes is None ==> plain.requires((directory,)),
    ensures match writes {
        Some(original) => match out {
            Err(error) => observed.ensures((original, directory), Err::<W, String>(error)),
            Ok(Some(actual)) => observed.ensures((original, directory), Ok::<W, String>(actual)),
            Ok(None) => false,
        },
        None => match out {
            Err(error) => plain.ensures((directory,), Err::<(), String>(error)),
            Ok(value) => value is None && plain.ensures((directory,), Ok::<(), String>(())),
        },
    },
{
    match writes {
        Some(original) => Ok(Some(observed(original, directory)?)),
        None => { plain(directory)?; Ok(None) },
    }
}

pub(crate) fn inventory_producer<Scan, T>(registered: bool, producer: &str, scan: Scan) -> (out: Result<T, String>)
    where Scan: FnOnce() -> Result<T, String>,
    requires registered ==> scan.requires(()),
    ensures if registered { scan.ensures((), out) } else {
        out is Err && out->Err_0@ == "unregistered retained producer: "@ + producer@
    },
{
    if registered { return scan(); }
    let mut error = "unregistered retained producer: ".to_owned();
    error.push_str(producer);
    Err(error)
}

pub(crate) fn snapshot_available<Clock>(visited: usize, read: u64, nodes: usize, metadata: u64, millis: u64, clock: Clock)
    -> (available: bool)
    where Clock: FnOnce() -> u128,
    requires visited < nodes && read < metadata ==> clock.requires(()),
    ensures if visited >= nodes || read >= metadata { !available } else {
        exists|elapsed: u128| #[trigger] clock.ensures((), elapsed) && available == (elapsed < millis as u128)
    },
{
    if visited >= nodes || read >= metadata { return false; }
    let elapsed = clock();
    assert(clock.ensures((), elapsed));
    elapsed < millis as u128
}

pub(crate) fn snapshot_metadata(read: &mut u64, length: Result<u64, String>, limit: u64) -> (out: Result<(), String>)
    ensures match length {
        Err(error) => *final(read) == *old(read) && out == Err::<(), String>(error),
        Ok(bytes) => {
            let sum = *old(read) as int + bytes as int;
            &&& *final(read) as int == if sum > u64::MAX as int { u64::MAX as int } else { sum }
            &&& if *final(read) > limit { out is Err && out->Err_0@ == "producer status metadata byte bound; scope unknown"@ }
                else { out == Ok::<(), String>(()) }
        },
    },
{
    *read = read.saturating_add(length?);
    if *read > limit { Err("producer status metadata byte bound; scope unknown".to_owned()) } else { Ok(()) }
}

pub(crate) fn stage_creation<'a, P: ?Sized, Tree, Copy, File>(bound: bool, tree: bool, snapshot: Option<&'a P>,
    make_tree: Tree, copy: Copy, make_file: File) -> (out: Result<(), String>)
    where Tree: FnOnce() -> Result<(), String>, Copy: FnOnce(&'a P) -> Result<(), String>, File: FnOnce() -> Result<(), String>,
    requires !bound && tree ==> make_tree.requires(()),
        !bound && !tree && snapshot is Some ==> copy.requires((snapshot->Some_0,)),
        !bound && !tree && snapshot is None ==> make_file.requires(()),
    ensures if bound { out is Err && out->Err_0@ == "bound creation inode missing; preserve intent"@ }
        else if tree { make_tree.ensures((), out) }
        else if snapshot is Some { copy.ensures((snapshot->Some_0,), out) }
        else { make_file.ensures((), out) },
{
    if bound { return Err("bound creation inode missing; preserve intent".to_owned()); }
    if tree { make_tree() }
    else if let Some(original) = snapshot { copy(original) }
    else { make_file() }
}

pub(crate) fn publish_creation<'a, P: ?Sized, Save, Publish, Sync>(synced: Result<(), String>, staged: &'a P, target: &'a P,
    save: Save, publish: Publish, sync: Sync) -> (out: Result<(), String>)
    where Save: FnOnce() -> Result<(), String>, Publish: FnOnce(&'a P, &'a P) -> Result<(), String>, Sync: FnOnce(&'a P) -> Result<(), String>,
    requires synced is Ok ==> save.requires(()),
        synced is Ok && save.ensures((), Ok::<(), String>(())) ==> publish.requires((staged, target)),
        synced is Ok && save.ensures((), Ok::<(), String>(())) && publish.ensures((staged, target), Ok::<(), String>(())) ==> sync.requires((target,)),
    ensures match synced {
        Err(error) => out == Err::<(), String>(error),
        Ok(()) => (out is Err && save.ensures((), out)) || (save.ensures((), Ok::<(), String>(()))
            && ((out is Err && publish.ensures((staged, target), out))
                || (publish.ensures((staged, target), Ok::<(), String>(())) && sync.ensures((target,), out)))),
    },
{
    synced?;
    save()?;
    publish(staged, target)?;
    sync(target)
}

pub(crate) fn created_identity(observed: Result<String, String>, expected: &str) -> (out: Result<(), String>)
    ensures match observed {
        Err(error) => out == Err::<(), String>(error),
        Ok(id) => if id@ == expected@ { out == Ok::<(), String>(()) } else { out is Err && out->Err_0@ == "created output identity changed"@ },
    },
{
    if observed?.as_str() != expected { Err("created output identity changed".to_owned()) } else { Ok(()) }
}

pub(crate) fn migration_schema(previous: &str, current: &str) -> (out: Result<(), String>)
    ensures if previous@ == current@ { out == Ok::<(), String>(()) } else {
        out is Err && out->Err_0@ == "unsupported retention policy migration"@
    },
{
    if previous == current { Ok(()) } else { Err("unsupported retention policy migration".to_owned()) }
}

pub(crate) fn settle_acquisition<'a, R, I, Locate, Handoff>(registered: bool, receipt: &'a R, locate: Locate, handoff: Handoff)
    -> (out: Result<(), String>)
    where Locate: FnOnce(&'a R) -> Result<Option<I>, String>, Handoff: FnOnce(&'a R, I) -> Result<(), String>,
    requires registered ==> locate.requires((receipt,)),
        forall|id: I| registered && #[trigger] locate.ensures((receipt,), Ok::<Option<I>, String>(Some(id)))
            ==> handoff.requires((receipt, id)),
    ensures if !registered { out == Ok::<(), String>(()) } else {
        exists|selected: Result<Option<I>, String>| #[trigger] locate.ensures((receipt,), selected) && match selected {
            Err(error) => out == Err::<(), String>(error),
            Ok(None) => out == Ok::<(), String>(()),
            Ok(Some(id)) => handoff.ensures((receipt, id), out),
        }
    },
{
    if !registered { return Ok(()); }
    let selected = locate(receipt);
    assert(locate.ensures((receipt,), selected));
    if let Some(id) = selected? { handoff(receipt, id) } else { Ok(()) }
}

pub(crate) fn settle_role<M, Admit>(members: Option<M>, admit: Admit) -> (out: Result<bool, String>)
    where Admit: FnOnce(M) -> Result<(), String>,
    requires members is Some ==> admit.requires((members->Some_0,)),
    ensures match members {
        None => out == Ok::<bool, String>(false),
        Some(selected) => match out {
            Err(error) => admit.ensures((selected,), Err::<(), String>(error)),
            Ok(done) => done && admit.ensures((selected,), Ok::<(), String>(())),
        },
    },
{
    let Some(selected) = members else { return Ok(false); };
    admit(selected)?;
    Ok(true)
}

pub(crate) fn creation_role(occupied: bool) -> (out: Result<(), String>)
    ensures if occupied { out is Err && out->Err_0@ == "creation consumer role already exists"@ }
        else { out == Ok::<(), String>(()) },
{
    if occupied { Err("creation consumer role already exists".to_owned()) } else { Ok(()) }
}

pub(crate) fn commit_creation<'a, Save, Attach>(identity: String, save: Save, attach: Attach) -> (out: Result<(), String>)
    where Save: FnOnce() -> Result<(), String>, Attach: FnOnce(String),
    requires save.requires(()), save.ensures((), Ok::<(), String>(())) ==> attach.requires((identity,)),
    ensures match out {
        Err(error) => save.ensures((), Err::<(), String>(error)),
        Ok(()) => save.ensures((), Ok::<(), String>(())) && attach.ensures((identity,), ()),
    },
{
    save()?;
    attach(identity);
    Ok(())
}

pub(crate) fn reservation_clear(conflict: bool) -> (out: Result<(), String>)
    ensures if conflict { out is Err && out->Err_0@ == "overlapping/already enrolled output identity"@ }
        else { out == Ok::<(), String>(()) },
{
    if conflict { Err("overlapping/already enrolled output identity".to_owned()) } else { Ok(()) }
}

pub(crate) fn migration_transaction<'a, R, Exclude, Retire>(key: &'a str, active: Option<R>, exclude: Exclude, retire: Retire)
    -> (out: Result<(), String>)
    where Exclude: FnOnce(R) -> Result<(), String>, Retire: FnOnce(&'a str) -> Result<bool, String>,
    requires active is Some ==> exclude.requires((active->Some_0,)), active is None ==> retire.requires((key,)),
    ensures match active {
        Some(record) => exclude.ensures((record,), out),
        None => exists|retired: Result<bool, String>| #[trigger] retire.ensures((key,), retired) && match retired {
            Err(error) => out == Err::<(), String>(error),
            Ok(true) => out == Ok::<(), String>(()),
            Ok(false) => out is Err && out->Err_0@ == "retention transaction "@ + key@ + " is still owned; preserve before policy migration"@,
        },
    },
{
    if let Some(record) = active { return exclude(record); }
    let retired = retire(key);
    assert(retire.ensures((key,), retired));
    if retired? { return Ok(()); }
    let mut error = "retention transaction ".to_owned();
    error.push_str(key);
    error.push_str(" is still owned; preserve before policy migration");
    Err(error)
}

pub(crate) fn reservation_phase(creating: bool) -> (phase: &'static str)
    ensures phase@ == if creating { "creating"@ } else { "publishing"@ },
{
    if creating { "creating" } else { "publishing" }
}

pub(crate) fn migration_publish<S, Write>(publish: bool, state: S, write: Write) -> (out: Result<S, String>)
    where Write: FnOnce(S) -> Result<S, String>,
    requires publish ==> write.requires((state,)),
    ensures if publish { write.ensures((state,), out) } else { out == Ok::<S, String>(state) },
{
    if publish { write(state) } else { Ok(state) }
}

pub(crate) fn migration_exclusion<'a, T, Acquire>(admitted: bool, acquire: bool, expected: Option<&'a str>, owner: Acquire)
    -> (out: Result<Option<T>, String>)
    where Acquire: FnOnce(Option<&'a str>) -> Result<T, String>,
    requires admitted && acquire ==> owner.requires((expected,)),
    ensures if !admitted { out is Err && out->Err_0@ == "output capability identity is unknown; preserve original"@ }
        else if !acquire { out == Ok::<Option<T>, String>(None) } else { match out {
            Err(error) => owner.ensures((expected,), Err::<T, String>(error)),
            Ok(Some(actual)) => owner.ensures((expected,), Ok::<T, String>(actual)),
            Ok(None) => false,
        } },
{
    if !admitted { return Err("output capability identity is unknown; preserve original".to_owned()); }
    if !acquire { return Ok(None); }
    Ok(Some(owner(expected)?))
}
}
#[cfg(any(not(verus_keep_ghost), feature = "linked-identifiers"))]
pub use manifest::seal_policy::{bounded_expiry, within_creation_window};

#[cfg(not(verus_keep_ghost))]
use crate::units;
#[cfg(not(verus_keep_ghost))]
use crate::verified_identifiers as identifiers;
#[cfg(not(verus_keep_ghost))]
use crate::verified_release as release;
#[cfg(not(verus_keep_ghost))]
use crate::{decode, no_symlink_parents, ownership::Lease, sha256};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    cell::{Cell, RefCell},
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{Read, Write},
    path::{Path, PathBuf},
    rc::{Rc, Weak},
    sync::Arc,
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// The standalone library verifies accounting. Sealed members have their own
// strict roots and are also checked together with release by Cargo.
#[cfg(any(not(verus_keep_ghost), feature = "linked-identifiers"))]
#[path = "manifest.rs"]
mod manifest;
#[cfg(not(verus_keep_ghost))]
use manifest::Manifest;
#[cfg(any(not(verus_keep_ghost), feature = "linked-identifiers"))]
pub use manifest::sealed_member_matches;
#[path = "partition.rs"]
pub(crate) mod partition;
#[cfg(not(verus_keep_ghost))]
pub use partition::ObservationToken;
#[cfg(not(verus_keep_ghost))]
use partition::{Gate, read_access};
#[cfg(all(not(verus_keep_ghost), feature = "retention-test"))]
#[doc(hidden)]
pub use read_access::consumer_read_observed;
#[cfg(not(verus_keep_ghost))]
use read_access::{Member, ScopeOwner};
#[cfg(not(verus_keep_ghost))]
pub use read_access::{consumer_read_guard, read_guard};

#[cfg(not(verus_keep_ghost))]
pub const POLICY_PATH: &str = ".chrono-harness/retention.json";
#[cfg(not(verus_keep_ghost))]
const STATE: &str = ".chrono-harness/state/output-retention-v1";
#[cfg(not(verus_keep_ghost))]
const MAX_STATE: u64 = 8 * 1024 * 1024;
#[cfg(not(verus_keep_ghost))]
const RETAINED_MEASUREMENT_FIELDS: [&str; 8] = [
    "remaining_outputs",
    "remaining_capability_retirements",
    "known_retained_file_logical_bytes",
    "known_retained_allocated_bytes",
    "unmeasured_allocated_outputs",
    "unmeasured_tree_outputs",
    "reserved_logical_bytes",
    "overflow_outputs",
];

#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Policy {
    pub schema: String,
    /// Adopt only after compatible readers and explicit migration are ready.
    #[serde(default)]
    pub max_lifetime_seconds: Option<u64>,
    #[serde(default)]
    pub terminal_limits: BTreeMap<String, TerminalLimits>,
    pub producers: BTreeMap<String, Vec<String>>,
    pub keep_seconds: u64,
    #[serde(default = "default_diagnostic_seconds")]
    pub diagnostic_keep_seconds: u64,
    pub max_related_outputs: usize,
    pub max_summaries: usize,
    pub max_nodes_per_round: usize,
    pub max_bytes_per_round: u64,
    pub max_millis_per_round: u64,
    #[serde(default = "default_output_bytes")]
    pub max_output_bytes: u64,
    #[serde(default = "default_metadata_seconds")]
    pub metadata_keep_seconds: u64,
    #[serde(default = "default_manifest_nodes")]
    pub max_manifest_nodes: usize,
    #[serde(default = "default_metadata_bytes")]
    pub max_metadata_bytes_per_round: u64,
}
/// Maintenance targets for resolved terminal originals of an explicitly named
/// producer. Roots, live capabilities and unknown outcomes still take priority.
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct TerminalLimits {
    pub keep_seconds: u64,
    pub metadata_keep_seconds: u64,
    pub max_count: u64,
    pub max_bytes: u64,
}

verus! {
fn default_metadata_bytes() -> (value: u64)
    ensures value == 67108864,
{
    64 * 1024 * 1024
}
fn default_output_bytes() -> (value: u64)
    ensures value == 1073741824,
{
    1024 * 1024 * 1024
}
fn default_metadata_seconds() -> (value: u64)
    ensures value == 86400,
{
    86400
}
fn default_diagnostic_seconds() -> (value: u64)
    ensures value == 86400,
{
    86400
}
fn default_manifest_nodes() -> (value: usize)
    ensures value == 16384,
{
    16384
}
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct Node {
    path: String,
    identity: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    entry: Option<manifest::Entry>,
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct Creation {
    parent_identity: String,
    staged: String,
}
#[cfg(not(verus_keep_ghost))]
use manifest::seal_policy::Lifetime;
#[derive(Clone, Copy, PartialEq)]
#[cfg(not(verus_keep_ghost))]
enum NewOutput<'a> {
    Original {
        tree: bool,
        consumer_prefix: Option<&'a str>,
    },
    BatchDirectory,
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct Output {
    id: String,
    producer: String,
    path: String,
    identity: String,
    tree: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    batch_directory: bool,
    sha256: Option<String>,
    length: Option<u64>,
    lease: String,
    lease_id: String,
    // Keep producer keys opaque, including the private raw-value key used by serde_json.
    #[serde(deserialize_with = "crate::strict_json_value")]
    outcome: Value,
    phase: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    expiring_slot: Option<ArchivedSlot>,
    #[serde(
        default,
        deserialize_with = "strict_return",
        skip_serializing_if = "Option::is_none"
    )]
    observed_return: Option<Value>,
    expires: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    lifetime: Option<Lifetime>,
    references: Vec<String>,
    stack: Vec<Node>,
    removed_logical_bytes: u64,
    #[serde(default)]
    manifest: Manifest,
    #[serde(default)]
    reserved_bytes: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    byte_limit: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    creation: Option<Creation>,
    #[serde(default)]
    overflow_disposal: bool,
}

// A round owns typed records for only the explicitly addressed graph.
#[derive(Clone, Deserialize)]
#[serde(from = "Output")]
#[cfg(not(verus_keep_ghost))]
struct OutputRecord {
    value: Arc<Output>,
}
#[cfg(not(verus_keep_ghost))]
impl From<Output> for OutputRecord {
    // verus-boundary 168ce6335067170199e2c907e8598df247ad49e24f2e4c3ba1fd2826a82723b2 Move the supplied native output into its reference-counted allocation.
    fn from(value: Output) -> Self {
        Self {
            value: Arc::new(value),
        }
    }
}
#[cfg(not(verus_keep_ghost))]
impl Serialize for OutputRecord {
    // verus-boundary d32f5a96ae7280dc5e00db06612c090aaf035017ede94af0c6f9e61b17f06e7f Serialize the original shared output through the caller's native Serde serializer.
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.value.serialize(serializer)
    }
}
#[cfg(not(verus_keep_ghost))]
impl std::ops::Deref for OutputRecord {
    type Target = Output;
    // verus-boundary 04cb063ebe7c54bee370afd357e42052c8fe82c6e2d70319622fb9ec5e4cba0e Borrow the original Arc-backed output.
    fn deref(&self) -> &Output {
        &self.value
    }
}
#[cfg(not(verus_keep_ghost))]
impl std::ops::DerefMut for OutputRecord {
    // verus-boundary b36b2624412a1fea4db5fbb549252014e353fb8f66a35abe8a62dd046b97b874 Borrow the original Arc-backed output mutably through copy-on-write for the excluded record.
    fn deref_mut(&mut self) -> &mut Output {
        Arc::make_mut(&mut self.value)
    }
}
#[derive(Default)]
#[cfg(not(verus_keep_ghost))]
struct Ledger {
    policy_sha256: String,
    outputs: Vec<OutputRecord>,
    roots: BTreeMap<String, Vec<String>>,
    summaries: Vec<Value>,
    cursor: usize,
    retired_leases: Vec<Node>,
}
#[cfg(not(verus_keep_ghost))]
::std::thread_local! {
    static READ_SCOPES: RefCell<Vec<Weak<ReadInputs>>> = const { RefCell::new(Vec::new()) };
}
#[cfg(not(verus_keep_ghost))]
trait Exclusion {
    fn verify(&self) -> Result<(), String>;
}
#[cfg(not(verus_keep_ghost))]
impl Exclusion for Lease {
    // verus-boundary 6c914a8f397c7f17f29b824565a73f8fcc0e701c6bcf078182d3a1e42a3def83 Recheck the held file descriptor and identity through Lease::stable for the consumer recovery path.
    fn verify(&self) -> Result<(), String> {
        self.stable()
    }
}
#[cfg(not(verus_keep_ghost))]
impl Exclusion for Gate {
    // verus-boundary 6c914a8f397c7f17f29b824565a73f8fcc0e701c6bcf078182d3a1e42a3def83 Recheck the acquired directory leases through Gate::stable before the inventory policy read.
    fn verify(&self) -> Result<(), String> {
        self.stable()
    }
}
#[cfg(not(verus_keep_ghost))]
impl Exclusion for crate::ownership::DirectoryLease {
    // verus-boundary 6c914a8f397c7f17f29b824565a73f8fcc0e701c6bcf078182d3a1e42a3def83 Forward the held directory to DirectoryLease::stable for its physical kind and identity check.
    fn verify(&self) -> Result<(), String> {
        self.stable()
    }
}
#[cfg(not(verus_keep_ghost))]
struct ReadInputs {
    root: PathBuf,
    retain_inputs: bool,
    publication: Option<String>,
    #[cfg(unix)]
    capabilities: RefCell<BTreeMap<String, crate::process_fds::Scope>>,
}
/// A caller keeps the originals it explicitly reads or produces until its
/// output handoff. Enclosing callers receive the exact child output capability;
/// the existing process engine forwards these capabilities to subprocesses.
#[cfg(not(verus_keep_ghost))]
pub struct ReadScope(Rc<ReadInputs>);
#[cfg(not(verus_keep_ghost))]
impl Drop for ReadScope {
    // verus-boundary d88290aa6d1813fe0c105909bcf8d1e3907a5c67585bbe744a00b1294dc56697 Supply thread-local weak pointer identity and liveness to active_scope.
    fn drop(&mut self) {
        let this = Rc::downgrade(&self.0);
        READ_SCOPES.with(|scopes| {
            scopes.borrow_mut().retain(|scope| {
                read_access::active_scope(scope.ptr_eq(&this), scope.strong_count())
            })
        });
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 6ab359bfe07f07bfb7fdb3a4bc04816d7cf61585c603eb302f773b064a12b0ed Bind the caller's filesystem root to the unowned reader in enter_scope.
pub fn read_scope(root: &Path) -> Result<ReadScope, String> {
    caller_scope(root, ScopeOwner::Reader)
}
/// An orchestrator whose domain owners durably protect existing inputs keeps
/// only child-produced originals through its report handoff. Child callers
/// retain their own actual inputs under ordinary read scopes.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 8a8fae36ff9a19265a86568f5e718d65b7d138a2fd9c8bd64451ea938a08b3d0 Supply this publication and its inventory root to the outputs-only case of enter_scope.
pub fn published_output_scope(output: &Publication) -> Result<ReadScope, String> {
    caller_scope(&output.inventory.root, ScopeOwner::Outputs(output))
}
/// A report owns its consumed originals through durable dependencies. Forward
/// its single capability instead of one descriptor for every recovery input.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 1702b44eeaf80be5e6815cf2350fb1da0be349c08dbd3bf5dc0305a73799d3e6 Supply the reporting publication and its inventory root to the input-retaining case of enter_scope.
pub fn publication_read_scope(output: &Publication) -> Result<ReadScope, String> {
    caller_scope(&output.inventory.root, ScopeOwner::Report(output))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary ec53ab084d85fbb9ada94ce9bfb2da0dfcf18041f27ffa54e00290defba49507 Canonicalize the filesystem path and supply Rc registration, the thread-local weak list and native lease duplication to enter_scope.
fn caller_scope(root: &Path, owner: ScopeOwner<&Publication>) -> Result<ReadScope, String> {
    read_access::enter_scope(
        fs::canonicalize(root).map_err(|e| e.to_string()),
        owner,
        |root, retain_inputs, parent| {
            let inputs = Rc::new(ReadInputs {
                root,
                retain_inputs,
                publication: parent.map(|output| output.id.clone()),
                #[cfg(unix)]
                capabilities: RefCell::new(BTreeMap::new()),
            });
            READ_SCOPES.with(|scopes| scopes.borrow_mut().push(Rc::downgrade(&inputs)));
            ReadScope(inputs)
        },
        |output, scope| output.inventory.remember_input_for(&scope.0, &output.lease),
    )
}
#[cfg(not(verus_keep_ghost))]
// Serde calls this only when the field is present. Even JSON null occupies
// the slot. The field default supplies None only when the key is absent.
// verus-boundary 632fbc012b3e27c044ee6d7a89e4d63a5b3b284d87cfa4702206324f6fbbd3f7 Pass the present field through strict_json_value and use project_json to wrap only a successful decode in Some.
fn strict_return<'de, D: serde::Deserializer<'de>>(d: D) -> Result<Option<Value>, D::Error> {
    crate::project_json(crate::strict_json_value(d), |value| Ok(Some(value)))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 992c4bb0f95669ccd6712e94b3d4d348c94ca131b1b6274c3b6631ac97cd4790 Decode a Serde sequence with strict_json_value per element. Use project_json to propagate the first error before unwrapping the opaque values in order.
fn strict_summaries<'de, D: serde::Deserializer<'de>>(d: D) -> Result<Vec<Value>, D::Error> {
    // Decode each element as opaque JSON. A second Value conversion would
    // treat a producer's private raw-value key as a serde_json instruction.
    #[derive(Deserialize)]
    #[serde(transparent)]
    struct Summary(#[serde(deserialize_with = "crate::strict_json_value")] Value);

    crate::project_json(Vec::<Summary>::deserialize(d), |rows| {
        Ok(rows.into_iter().map(|row| row.0).collect())
    })
}
#[derive(Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct Transaction {
    schema: String,
    key: String,
    directory_identity: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    volume_attachment: Option<String>,
    lease_id: String,
    phase: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    paths: Vec<String>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Copy)]
enum RoundClock {
    Running(Instant),
    #[cfg(feature = "retention-test")]
    Fixed(Duration),
}
#[cfg(not(verus_keep_ghost))]
impl RoundClock {
    // verus-boundary 4a393f15d5704b10df6cc9ec58763f5095084f7f1bcf97e0d716edb6ea0195d2 Observe the native monotonic Instant at the start of the owning round.
    fn start() -> Self {
        Self::Running(Instant::now())
    }

    // verus-boundary acf839901c122939db2eead0fd4e570303a2f224b662a2c1b463d995778e5b38 Read elapsed monotonic time from the original Instant or the fixed test-only observation.
    fn elapsed(self) -> Duration {
        match self {
            Self::Running(began) => began.elapsed(),
            #[cfg(feature = "retention-test")]
            Self::Fixed(elapsed) => elapsed,
        }
    }
}
#[cfg(all(not(verus_keep_ghost), not(target_os = "macos")))]
use self::no_volume_attachment as volume_attachment;

#[cfg(any(verus_keep_ghost, not(target_os = "macos")))]
verus! {
fn no_volume_attachment<P: ?Sized>(_: &P) -> (out: Result<Option<String>, String>)
    ensures out == Ok::<Option<String>, String>(None),
{
    Ok(None)
}
}

// A detached APFS image can return as a byte-for-byte copy with the same
// st_dev, UUID and file IDs. An I/O Registry ID is unique only within a boot.
// Use it solely to veto reuse, never to replace the physical lease checks.
#[cfg(all(not(verus_keep_ghost), target_os = "macos"))]
fn volume_attachment(directory: &Path) -> Result<Option<String>, String> {
    use std::ffi::{CStr, c_char, c_void};
    use std::os::fd::AsRawFd;
    use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
    let file = fs::OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_DIRECTORY | libc::O_NOFOLLOW)
        .open(directory)
        .map_err(|e| e.to_string())?;
    let fd = file.as_raw_fd();
    let mut fs_info = std::mem::MaybeUninit::<libc::statfs>::uninit();
    // SAFETY: the open directory pins the mount and fstatfs initializes its result on success.
    if unsafe { libc::fstatfs(fd, fs_info.as_mut_ptr()) } != 0 {
        return Err(std::io::Error::last_os_error().to_string());
    }
    let fs_info = unsafe { fs_info.assume_init() };
    if fs_info.f_flags & libc::MNT_ROOTFS as u32 != 0
        || !fs_info
            .f_fstypename
            .iter()
            .map(|c| *c as u8)
            .take(5)
            .eq(b"apfs\0".iter().copied())
    {
        return Ok(None);
    }
    // Darwin sys/attr.h and sys/mount.h. The boot Data volume uses the
    // existing identity contract; its registry entry changes on every reboot.
    const ATTR_VOL_MOUNTEXTFLAGS: u32 = 0x0008_0000;
    const MNT_EXT_ROOT_DATA_VOL: u32 = 1;
    let mut attrs = libc::attrlist {
        bitmapcount: 5,
        reserved: 0,
        commonattr: 0,
        volattr: 0x8000_0000 | ATTR_VOL_MOUNTEXTFLAGS,
        dirattr: 0,
        fileattr: 0,
        forkattr: 0,
    };
    let mut flags = [0u32; 2];
    // SAFETY: one fixed-size volume attribute after the 32-bit length header.
    if unsafe {
        libc::fgetattrlist(
            fd,
            (&mut attrs as *mut libc::attrlist).cast(),
            flags.as_mut_ptr().cast(),
            8,
            0,
        )
    } != 0
    {
        let error = std::io::Error::last_os_error();
        // Darwin 24.1 rejects ATTR_VOL_MOUNTEXTFLAGS. Only recognize the
        // boot Data mount when the pinned directory also shares its device.
        const DATA: &str = "/System/Volumes/Data";
        let data_mount = fs_info
            .f_mntonname
            .iter()
            .map(|c| *c as u8)
            .take(DATA.len() + 1)
            .eq(DATA.bytes().chain([0]));
        if probe_boot_data(error.raw_os_error(), libc::EINVAL, data_mount)
            && same_boot_data_device(
                file.metadata().ok().map(|dir| dir.dev()),
                fs::symlink_metadata(DATA)
                    .ok()
                    .filter(|data| data.is_dir())
                    .map(|data| data.dev()),
            )
        {
            return Ok(None);
        }
        return Err(format!("retention volume flags: {error}"));
    }
    if flags[0] != 8 {
        return Err("retention volume flags unavailable".into());
    }
    if flags[1] & MNT_EXT_ROOT_DATA_VOL != 0 {
        return Ok(None);
    }
    // Linking IOKit at startup loads CoreFoundation, which adds
    // __CF_USER_TEXT_ENCODING even to unrelated commands with an empty env.
    struct MediaApi {
        matching: unsafe extern "C" fn(u32, u32, *const c_char) -> *mut c_void,
        service: unsafe extern "C" fn(u32, *mut c_void) -> u32,
        entry_id: unsafe extern "C" fn(u32, *mut u64) -> i32,
        release: unsafe extern "C" fn(u32) -> i32,
    }
    static API: std::sync::OnceLock<Result<MediaApi, &'static str>> = std::sync::OnceLock::new();
    // SAFETY: load only the system framework, use the signatures in IOKitLib.h,
    // and retain one handle for the lifetime of these four function pointers.
    let api = API
        .get_or_init(|| unsafe {
            let framework = libc::dlopen(
                c"/System/Library/Frameworks/IOKit.framework/IOKit".as_ptr(),
                libc::RTLD_LOCAL | libc::RTLD_NOW,
            );
            if framework.is_null() {
                return Err("retention IOKit unavailable");
            }
            let symbol = |name: &CStr| {
                let addr = libc::dlsym(framework, name.as_ptr());
                if addr.is_null() {
                    Err("retention IOKit symbol unavailable")
                } else {
                    Ok(addr)
                }
            };
            Ok(MediaApi {
                matching: std::mem::transmute(symbol(c"IOBSDNameMatching")?),
                service: std::mem::transmute(symbol(c"IOServiceGetMatchingService")?),
                entry_id: std::mem::transmute(symbol(c"IORegistryEntryGetRegistryEntryID")?),
                release: std::mem::transmute(symbol(c"IOObjectRelease")?),
            })
        })
        .as_ref()
        .map_err(|err| err.to_string())?;
    let source: Vec<u8> = fs_info.f_mntfromname.iter().map(|v| *v as u8).collect();
    let device = source
        .strip_prefix(b"/dev/")
        .and_then(|s| CStr::from_bytes_until_nul(s).ok())
        .ok_or("retention APFS device unavailable")?;
    let mut boot = [0u8; 64];
    let mut n = boot.len();
    // SAFETY: read-only sysctl into a bounded buffer with an in/out length.
    if unsafe {
        libc::sysctlbyname(
            c"kern.bootsessionuuid".as_ptr(),
            boot.as_mut_ptr().cast(),
            &mut n,
            std::ptr::null_mut(),
            0,
        )
    } != 0
        || !(36..=37).contains(&n)
    {
        return Err("retention boot session unavailable".into());
    }
    // SAFETY: the C string is alive during matching. The matching call consumes
    // the dictionary. Release the acquired service even if the ID query fails.
    let mut id = 0;
    unsafe {
        let matching = (api.matching)(0, 0, device.as_ptr());
        if matching.is_null() {
            return Err("retention volume match unavailable".into());
        }
        let service = (api.service)(0, matching);
        if service == 0 {
            return Err("retention volume service unavailable".into());
        }
        let result = (api.entry_id)(service, &mut id);
        (api.release)(service);
        if result != 0 || id == 0 {
            return Err("retention volume attachment unavailable".into());
        }
    }
    boot[36..44].copy_from_slice(&id.to_le_bytes());
    Ok(Some(sha256(&boot[..44])))
}

#[cfg(not(verus_keep_ghost))]
pub(super) type RemovalWrites = BTreeMap<String, manifest::Entry>;

#[cfg(not(verus_keep_ghost))]
pub struct Inventory {
    root: PathBuf,
    volume_attachment: Option<String>,
    policy: Policy,
    policy_bytes: Vec<u8>,
    policy_from_disk: bool,
    directory: PathBuf,
    round_metadata: Cell<Option<u64>>,
    round_began: Cell<Option<RoundClock>>,
    round_node_limit: Cell<Option<usize>>,
    round_verified_left: Cell<Option<u64>>,
}
verus! {
/// Exact existing owner identity supplied by a declared original consumer.
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct OriginalIdentity {
    pub id: String,
    pub path: String,
    pub identity: String,
}
}
/// Physical identity of a fixed publication before its consumer is released.
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Deserialize, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct ArchivedSlot {
    path: String,
    identity: String,
}
#[cfg(not(verus_keep_ghost))]
struct VerifiedSlot {
    digest: String,
    length: u64,
    inline: bool,
}
/// Exact originals held for one actual caller until its durable output accepts them.
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Consumer {
    pub schema: String,
    pub consumer: String,
    pub purpose: String,
    pub originals: Vec<OriginalIdentity>,
}
/// Holding this capability protects producer descendants too. Closing it never fabricates completion.
#[cfg(not(verus_keep_ghost))]
pub struct Publication {
    inventory: Inventory,
    id: String,
    lease: Lease,
    initial: Arc<Output>,
    byte_limit: u64,
    path: String,
    identity: RefCell<String>,
    tree: bool,
    written: Cell<u64>,
    written_nodes: Cell<usize>,
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 16e59579ccc91c9eb129583b1da2d09615baefec4ac9f94a30dba2347e041508 Observe the native clock and preserve the original failure converting its duration since the Unix epoch.
fn now() -> Result<u64, String> {
    Ok(SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_err(|e| e.to_string())?
        .as_secs())
}
#[cfg(not(verus_keep_ghost))]
use crate::artifact_disposal::identity;

#[cfg(not(verus_keep_ghost))]
// verus-boundary 10aa0c4131d3ad8f6382568d4de3129a829c7ed155f17a6437aa443314a683b3 Supply the slice length, MAX_STATE and the fixed pending path replacement to write_metadata.
fn write(path: &Path, raw: &[u8]) -> Result<(), String> {
    // One declared replacement slot under admission exclusion. Hard termination
    // cannot accumulate a new random temporary file on every retry.
    publication_write::write_metadata(raw.len() as u64, MAX_STATE, || {
        replace_file(path, &path.with_extension("pending"), raw).map_err(|e| e.to_string())
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 001e85a3930ec05fc98a35ee3a68df836d67d4d4803bb71827556da8056fb4ee Open the selected path for creation or truncation with the native no-follow and close-on-exec flags on Unix.
fn open_replacement(temporary: &Path) -> std::io::Result<fs::File> {
    let mut options = fs::OpenOptions::new();
    options.write(true).create(true).truncate(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.custom_flags(libc::O_NOFOLLOW | libc::O_CLOEXEC);
    }
    options.open(temporary)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0108e0f213230fd0226b721b40876093e2d276efb413ed04c0d8e0f1f051fdfb Pass symlink_metadata and NotFound to replacement_slot and bind open, write, file sync and rename to write_reserved and sync_after.
fn replace_file(path: &Path, temporary: &Path, raw: &[u8]) -> std::io::Result<()> {
    let probe = fs::symlink_metadata(temporary)
        .map(|m| (m.is_file(), m.file_type().is_symlink()))
        .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e));
    publication_write::write_reserved(
        publication_write::replacement_slot(probe, || {
            std::io::Error::other("retention replacement slot identity/type changed")
        }),
        |()| open_replacement(temporary),
        |mut file| file.write_all(raw).map(|()| file),
        |file| publication_write::sync_after(file.sync_all(), || fs::rename(temporary, path)),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 904017dc5bcd161a03affd65252059f8bd0748c2d0cf15e1c20036cf19403e34 Resolve and open the report parent for the native directory sync, returning the first I/O error.
fn sync_parent(path: &Path) -> std::io::Result<()> {
    fs::File::open(
        path.parent()
            .ok_or_else(|| std::io::Error::other("report parent"))?,
    )?
    .sync_all()
}

/// The fixed report slot has one recoverable replacement file, protected by
/// its own slot lease. A failed write never truncates the previous report.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 4e8b942f681b07ff85ca0d8e44c9f2789892f07392e22d6e3e63a117fb82c8a8 Form the sibling .publication-pending path from the OS filename and delegate replacement followed by parent sync to sync_after.
pub(crate) fn replace_report(path: &Path, raw: &[u8]) -> std::io::Result<()> {
    let name = path
        .file_name()
        .ok_or_else(|| std::io::Error::other("report filename"))?;
    let mut pending = name.to_os_string();
    pending.push(".publication-pending");
    // replace_file synced the file before rename; only the directory entry
    // still needs synchronization after publishing that same inode.
    publication_write::sync_after(
        replace_file(path, &path.with_file_name(pending), raw),
        || sync_parent(path),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 7be815fcada16d0757a707a3422a015360d60c8ba45b225e7f51805a11427aa8 Supply the opened report's sync result and parent directory sync to sync_after.
pub(crate) fn sync_report(path: &Path) -> std::io::Result<()> {
    publication_write::sync_after(fs::File::open(path)?.sync_all(), || sync_parent(path))
}
#[cfg(not(verus_keep_ghost))]
impl Inventory {
    // verus-boundary 03f36d9920e61e9c9ab7952f25bd60f5a6ce2fbbb4919bdce759d088d071c812 Pass the inventory's canonical path to the same reader registration used by standalone callers.
    pub fn read_scope(&self) -> Result<ReadScope, String> {
        read_scope(&self.root)
    }
    // verus-boundary f4b92e1ebe8cd0619d64692cd37b9198e6979de8570fd4c8fc7f5cfe968d2cea Project live thread-local callers through check_rows and protect_known. Pass path equality, publication IDs and native lease callbacks to forward_member.
    fn remember_capability(&self, lease: &Lease, member: Member<'_>) -> Result<(), String> {
        use manifest::seal_policy::{check_rows, protect_known};
        READ_SCOPES.with(|scopes| {
            check_rows(scopes.borrow().as_slice(), (), |(), weak| {
                protect_known(weak.upgrade(), |inputs| {
                    read_access::forward_member(
                        inputs.root == self.root,
                        inputs.retain_inputs,
                        member,
                        inputs.publication.as_deref(),
                        |parent, id| self.extend_dependency(parent, id),
                        || self.remember_input_for(&inputs, lease),
                    )
                })
            })
        })
    }
    // verus-boundary bd44f3614b96808872b8481b30c22edd1eca8a8fcb8ab4fea98ce9be91124bb9 Supply the native descriptor duplication and map insertion to reserve_capability.
    fn remember_input_for(&self, inputs: &ReadInputs, lease: &Lease) -> Result<(), String> {
        #[cfg(unix)]
        {
            use std::os::fd::AsFd;
            let mut capabilities = inputs.capabilities.borrow_mut();
            read_access::reserve_capability(
                capabilities.contains_key(lease.id()),
                capabilities.len(),
                self.policy.max_related_outputs,
                || crate::process_fds::Scope::new(&[lease.capability()?.as_fd()]),
                |scope| {
                    capabilities.insert(lease.id().into(), scope);
                },
            )?;
        }
        Ok(())
    }
    /// Absence preserves old semantics. Existing unknown output directories are never enrolled by opening.
    // verus-boundary 34a2c453e18efb48e14042a58a8cb5cc4e0dc7942700b2de4aa2b64032f5cf59 Forward the original root to open without a fallback or initialization-write recorder.
    pub fn adopted(root: &Path) -> Result<Option<Self>, String> {
        Self::open(root, None, None)
    }
    /// Standalone producers supply their declared policy when the host has not
    /// adopted one. An on-disk policy always takes precedence.
    // verus-boundary 0202a39f6547bdb8e3d2834f85248376ffaa2544e718da567c0b8ab128b53c21 Forward the same root and fallback bytes to open and pass its optional result through require_policy.
    pub fn with_standalone_policy(root: &Path, fallback: &[u8]) -> Result<Self, String> {
        require_policy(Self::open(root, Some(fallback), None))
    }
    // verus-boundary 31dc1fede01cb5f6cdf4bfa415086d62ef22fa6f4aad4b96a5ea544c075f6c35 Bind the actual file open, source bytes and native decoder to policy_source, open_policy, admit_policy_bounds, admit_terminal_limits, admit_scope_list and admit_policy_scope; use policy_directory and inventory_attachment for the original recorded directory creation and volume observations.
    pub(super) fn open(
        root: &Path,
        fallback: Option<&[u8]>,
        mut created: Option<&mut RemovalWrites>,
    ) -> Result<Option<Self>, String> {
        let physical_root = fs::canonicalize(root).map_err(|e| e.to_string())?;
        let root = physical_root.as_path();
        let path = no_symlink_parents(root, POLICY_PATH)?;
        let opened = match fs::File::open(path) {
            Ok(file) => Ok(Some(file)),
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(error) => Err(error.to_string()),
        };
        let source = policy_source(opened, fallback, |file| {
            let mut bytes = Vec::new();
            file.take(1024 * 1024 + 1)
                .read_to_end(&mut bytes)
                .map_err(|e| e.to_string())?;
            Ok(bytes)
        });
        open_policy(source, |bytes, policy_from_disk| {
            let policy: Policy = decode(&bytes)?;
            admit_policy_bounds(
                PolicyBounds {
                    schema: &policy.schema,
                    lifetime: policy.max_lifetime_seconds,
                    related: policy.max_related_outputs,
                    summaries: policy.max_summaries,
                    nodes: policy.max_nodes_per_round,
                    bytes: policy.max_bytes_per_round,
                    millis: policy.max_millis_per_round,
                    output: policy.max_output_bytes,
                    manifest: policy.max_manifest_nodes,
                    metadata: policy.max_metadata_bytes_per_round,
                },
                3 * MAX_STATE,
            )?;
            for (producer, limits) in &policy.terminal_limits {
                admit_terminal_limits(
                    policy.producers.contains_key(producer),
                    limits.keep_seconds,
                    limits.max_count,
                    limits.max_bytes,
                    policy.max_manifest_nodes,
                )?;
            }
            for scopes in policy.producers.values() {
                admit_scope_list(scopes.len())?;
                manifest::seal_policy::check_rows(scopes, (), |(), scope| {
                    admit_policy_scope(
                        scope.as_bytes(),
                        STATE.as_bytes(),
                        crate::relative_path(scope.trim_end_matches('/')),
                    )
                })?;
            }
            let directory = no_symlink_parents(root, STATE)?;
            // An adopted policy already has a physical parent. Attribute only
            // successful, individual mkdir calls between it and the inventory.
            created = policy_directory(
                created,
                directory.as_path(),
                |writes, directory| {
                    let state = directory.parent().ok_or("missing retention state parent")?;
                    Self::create_observed(root, state, writes)?;
                    Self::create_observed(root, directory, writes)?;
                    Ok(writes)
                },
                |directory| fs::create_dir_all(directory).map_err(|e| e.to_string()),
            )?;
            let volume_attachment = inventory_attachment(
                volume_attachment(&directory),
                || directory.join("inventory.json").exists(),
                || {
                    manifest::seal_policy::check_rows(
                        &["objects", "roles", "paths", "transaction-gates"],
                        created.take(),
                        |created, namespace| {
                            let path = no_symlink_parents(&directory, namespace)?;
                            policy_directory(
                                created,
                                path.as_path(),
                                |writes, path| {
                                    Self::create_observed(root, path, writes)?;
                                    Ok(writes)
                                },
                                |path| fs::create_dir_all(path).map_err(|e| e.to_string()),
                            )
                        },
                    )?;
                    Ok(())
                },
            )?;
            Ok(Self {
                root: root.into(),
                volume_attachment,
                policy,
                policy_bytes: bytes,
                policy_from_disk,
                directory,
                round_metadata: Cell::new(None),
                round_began: Cell::new(None),
                round_node_limit: Cell::new(None),
                round_verified_left: Cell::new(None),
            })
        })
    }
    // verus-boundary afaaa90e8cdd2bf9f5969ec3f2913f80f2909855c0102a266d3dc3b6ea911f4a Supplies lease checks, mount identity, filesystem bytes and NotFound observations to charge_before, stable_read and policy_current.
    fn stable(&self, gate: &impl Exclusion) -> Result<(), String> {
        release::stable_read(
            manifest::seal_policy::charge_before(
                self.charge_metadata(self.policy_bytes.len() as u64),
                || gate.verify(),
            ),
            self.volume_attachment.is_some(),
            || Ok(volume_attachment(&self.directory)? == self.volume_attachment),
            || {
                release::policy_current(
                    no_symlink_parents(&self.root, POLICY_PATH),
                    self.policy_from_disk,
                    &self.policy_bytes,
                    |path| fs::read(path).map_err(|e| e.to_string()),
                    |path| matches!(fs::symlink_metadata(path), Err(e) if e.kind() == std::io::ErrorKind::NotFound),
                )
            },
        )
    }
    // verus-boundary 197c882910e677aff6c99590ecaea196175691f2568da874470bb397c34f7049 Binds the current policy bytes to the same checked loader used for migration.
    fn load(&self, gate: &Gate) -> Result<Ledger, String> {
        self.load_bound(gate, &sha256(&self.policy_bytes))
    }
    // verus-boundary a260ed8cbe7439b21909516ab99dff15d0e1b7573a99e73285ba7a827905e040 Supplies partition data, native set operations, policy and finite map iteration to checked_partition, check_inventory, index_output and check_consumers.
    fn load_bound(&self, gate: &Gate, policy_digest: &str) -> Result<Ledger, String> {
        use manifest::seal_policy::{
            References, check_consumers, check_creation, check_header, check_inventory,
            check_references, check_rows, checked_member, checked_partition, cursor_identity,
            index_output, inventory_shape, require_window, valid_window,
        };
        checked_partition(self.partition_load(gate, policy_digest), |l| {
            check_inventory(
                &l.outputs,
                BTreeSet::new(),
                |ids, o| {
                    index_output(
                        ids,
                        &o.path,
                        &o.lease,
                        crate::relative_path,
                        |mut ids| {
                            check_header(
                                ids.insert(o.id.clone()),
                                || {
                                    valid_window(
                                        o.lifetime.clone(),
                                        &o.phase,
                                        o.expires,
                                        require_window(
                                            self.policy.max_lifetime_seconds.is_some(),
                                            o.lifetime.is_none(),
                                            || policy_digest == sha256(&self.policy_bytes),
                                        ),
                                        o.batch_directory,
                                        o.tree,
                                    )
                                },
                                || {
                                    inventory_shape(
                                        &o.phase,
                                        o.path.len(),
                                        o.byte_limit,
                                        self.policy.max_output_bytes,
                                        o.stack.len(),
                                        o.references.len(),
                                        self.policy.max_related_outputs,
                                        o.manifest.entries.len(),
                                        self.policy.max_manifest_nodes,
                                    )
                                },
                                || self.accepts(&o.producer, &o.path),
                            )
                            .map(|()| ids)
                        },
                        || {
                            check_creation(
                                &o.phase,
                                o.creation.as_ref().map(|c| c.staged.as_str()),
                                || format!("creation-{}", o.id),
                            )
                        },
                        || {
                            check_rows(&o.manifest.entries, BTreeSet::new(), |mut paths, entry| {
                                checked_member(
                                    o.path.as_bytes(),
                                    o.tree,
                                    &entry.path,
                                    crate::relative_path,
                                    || paths.insert(&entry.path),
                                )
                                .map(|()| paths)
                            })
                            .map(|_| ())
                        },
                        || {
                            check_rows(&o.stack, (), |(), node| {
                                cursor_identity(
                                    &o.path,
                                    o.tree,
                                    &node.path,
                                    &node.identity,
                                    node.entry.as_ref(),
                                )
                            })
                        },
                    )
                },
                |ids, o| {
                    check_references(
                        References::Output {
                            retained: gate.retained_dependencies().contains(&o.id),
                            retiring: gate.retiring_report(&o.id),
                        },
                        &o.references,
                        |id| ids.contains(id),
                    )
                },
                |ids| {
                    check_consumers(
                        l.roots.values(),
                        |mut values| {
                            let item = values.next();
                            (values, item)
                        },
                        |refs| {
                            check_references(
                                References::Consumer {
                                    limit: self.policy.max_related_outputs,
                                },
                                refs,
                                |id| ids.contains(id),
                            )
                        },
                    )
                },
            )
        })
    }
    // verus-boundary 02fbc950d7ef4b60831b5f5e5c21881459880b9c0bccd695ec79e63406cb2175 Bind opened_record and checked_partition to the handle, byte charge and JSON. Supply fields and observed identities to transaction_header and transaction_binding.
    fn transaction(&self, key: &str) -> Result<(String, Option<Transaction>), String> {
        use manifest::seal_policy::{
            attachment_matches, charge_before, check_rows, checked_partition, opened_record,
            physical_record, with_open_record,
        };
        let (kind, digest) = crate::verified_identifiers::ascii_split_head(key, b'-');
        let removal = release::transaction_key(kind, digest)?;
        let name = release::transaction_name(key);
        let path = no_symlink_parents(&self.directory, &name)?;
        let file = fs::File::open(path)
            .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string()));
        let record = with_open_record(opened_record(file), |file| {
            // Check the opened handle. Path validation already precedes open.
            let metadata = file.metadata().map_err(|e| e.to_string())?;
            physical_record(metadata.is_file(), || Ok(metadata.file_type().is_symlink()))
                .map_err(|_| "retention transaction declaration must be a regular file")?;
            let mut bytes = Vec::new();
            file.take(16385)
                .read_to_end(&mut bytes)
                .map_err(|e| e.to_string())?;
            let decoded = release::transaction_bytes(
                self.charge_metadata(bytes.len() as u64),
                bytes.len(),
                || decode(&bytes),
            );
            checked_partition(decoded, |record: &Transaction| {
                let paths = check_rows(&record.paths, (), |(), path| {
                    release::transaction_path(crate::relative_path(path), path.len())
                });
                let header = release::transaction_header(
                    paths,
                    attachment_matches(
                        record.volume_attachment.as_deref(),
                        self.volume_attachment.as_deref(),
                    ),
                    &record.schema,
                    &record.key,
                    key,
                );
                charge_before(header, || {
                    release::transaction_binding(
                        record.directory_identity == identity(&self.directory)?,
                        &record.phase,
                        record.lease_id.len(),
                        removal,
                        record.paths.len(),
                        self.policy.max_related_outputs,
                        || {
                            let raw =
                                serde_json::to_vec(&record.paths).map_err(|e| e.to_string())?;
                            Ok(key == format!("removal-{}", sha256(&raw)))
                        },
                    )
                })
            })
        })?;
        Ok((name, record))
    }
    // Every transaction publishes its address gate before its declaration and
    // removes that gate after retiring the declaration. Enumerate that existing
    // namespace, so unrelated output capabilities do not consume the round.
    // verus-boundary a786d2a7fc4fdd46eed3efc5f20f897b831d632a54f2b47c2adf689d29a84e7e Decode names from the existing transaction-gates directory and sort those exact native addresses.
    fn transaction_keys(&self) -> Result<Vec<String>, String> {
        let mut keys = Vec::new();
        for entry in
            fs::read_dir(self.directory.join("transaction-gates")).map_err(|e| e.to_string())?
        {
            let entry = entry.map_err(|e| e.to_string())?;
            keys.push(
                entry
                    .file_name()
                    .into_string()
                    .map_err(|_| "transaction address UTF8")?,
            );
        }
        keys.sort();
        Ok(keys)
    }
    // Birth, capability attachment and retirement exclude only this address.
    // verus-boundary a89e417cd8341d8c4366714456a5638d2204e9aecc7ff1a84db967aca607df17 Pass the five-second publisher wait to the native address lease operation.
    fn address_gate(&self, kind: &str, address: &str) -> Result<Lease, String> {
        self.address_gate_wait(kind, address, Some(Duration::from_secs(5)))
    }
    // verus-boundary 7f1c33eaa87a3b1d1dcd7681091d13d215ca68d20679ef57c219b4933f995cc7 Bind the actual key, excluding gate, native lease and durable declaration writes to transaction_admission, prepare_transaction, transaction_lease and activate_transaction.
    fn address_gate_wait(
        &self,
        kind: &str,
        address: &str,
        wait: Option<Duration>,
    ) -> Result<Lease, String> {
        let key = format!("{kind}-{}", sha256(address.as_bytes()));
        let directory = no_symlink_parents(&self.directory, &format!("transaction-gates/{key}"))?;
        fs::create_dir_all(&directory).map_err(|e| e.to_string())?;
        let gate = crate::ownership::DirectoryLease::acquire_local(&directory, true, wait)?
            .ok_or("addressed retention transaction busy")?;
        let path = self.directory.join(&key);
        let (name, existing) = self.transaction(&key)?;
        release::transaction_admission(existing.as_ref().map(|r| r.phase.as_str()), || {
            path.exists()
        })?;
        let declaration = self.directory.join(name);
        let save = |record: &Transaction| {
            self.stable(&gate)?;
            write(
                &declaration,
                &serde_json::to_vec(record).map_err(|e| e.to_string())?,
            )
        };
        let record = prepare_transaction(
            existing,
            || {
                Ok(Transaction {
                    schema: "chrono-output-transaction/v1".into(),
                    key,
                    directory_identity: identity(&self.directory)?,
                    volume_attachment: self.volume_attachment.clone(),
                    lease_id: String::new(),
                    phase: "reserving".into(),
                    paths: Vec::new(),
                })
            },
            &save,
        )?;
        activate_transaction(
            record,
            |record| {
                let (expected, create) = transaction_lease(&record.lease_id);
                Lease::acquire(&path, expected, create, true, wait)?
                    .ok_or("addressed retention transaction busy".into())
            },
            |mut record, lease| {
                record.lease_id = lease.id().into();
                record.phase = "active".into();
                record
            },
            &save,
        )
    }
    /// Explicit owner migration. The caller supplies the exact prior policy bytes;
    /// each selected output and its forward dependencies must still be declared,
    /// and their old producers/readers must be excluded. None selects the inventory.
    /// A creation-window adoption uses the exact physical original's birth time;
    /// missing birth evidence fails. Existing deadlines are never renewed.
    // verus-boundary b49baf95e66bb95b22e3538a7d53888fb70183d43df4c96b506974f602f61146 Bind the actual prior bytes, addressed selection and native custody to migration_schema, round_selection, migration_transaction, migration_custody, migration_exclusion, ordered check_rows and migration_publish; rebind the same excluded records and lifetimes.
    pub fn migrate_policy(
        &self,
        previous_policy: &[u8],
        originals: Option<&[String]>,
    ) -> Result<Value, String> {
        let previous: Policy = decode(previous_policy)?;
        migration_schema(&previous.schema, &self.policy.schema)?;
        partition::round_selection(originals, |ids| self.validate_originals(ids), || Ok(()))?;
        for key in
            partition::round_selection(originals, |_| Ok(Vec::new()), || self.transaction_keys())?
        {
            let active = self
                .transaction(&key)?
                .1
                .filter(|record| record.phase == "active");
            migration_transaction(
                &key,
                active,
                |record| {
                    let _owner = Lease::acquire(
                        &self.directory.join(&key),
                        Some(&record.lease_id),
                        false,
                        true,
                        None,
                    )?
                    .ok_or("live addressed publisher prevents retention migration")?;
                    Ok(())
                },
                |key| self.retire_transaction(key),
            )?;
        }
        let ids =
            partition::round_selection(originals, |ids| Ok(ids.to_vec()), || self.partition_ids())?;
        let previous_digest = sha256(previous_policy);
        let current_digest = sha256(&self.policy_bytes);
        // Rebinding needs only an output and its forward dependencies. Reverse
        // references and consumer roots are unchanged, so do not expand them as
        // disposal does. Preflight, then reacquire and revalidate before writing.
        // A later interruption may leave old/current components, which the same
        // exact migration request already accepts on reentry.
        let (preserved, roots) = manifest::seal_policy::check_rows(
            &[false, true],
            (BTreeSet::new(), BTreeSet::new()),
            |(mut preserved, mut roots), publish| {
                let mut seen = BTreeSet::new();
                for id in &ids {
                    if seen.contains(id) {
                        continue;
                    }
                    let gate = self.addressed_gate(&[id.clone()], &[], &[], None, false, true)?;
                    let l = self.load_bound(&gate, &previous_digest)?;
                    seen.insert(id.clone());
                    seen.extend(l.outputs.iter().map(|output| output.id.clone()));
                    let mut owners = Vec::new();
                    for output in &l.outputs {
                        let capability = self.directory.join(&output.lease);
                        let missing = match fs::symlink_metadata(&capability) {
                            Ok(_) => false,
                            Err(error) if error.kind() == std::io::ErrorKind::NotFound => true,
                            Err(error) => return Err(error.to_string()),
                        };
                        let custody = crate::verified_release::migration_custody(
                            &output.phase,
                            &output.lease_id,
                            missing,
                        );
                        if let Some(owner) = migration_exclusion(
                            custody.admitted,
                            custody.acquire,
                            custody.expected,
                            |expected| {
                                Lease::acquire(&capability, expected, false, true, None)?.ok_or(
                                    "live output producer/consumer prevents retention migration"
                                        .into(),
                                )
                            },
                        )? {
                            owners.push(owner);
                        }
                    }
                    let lifetimes = l
                        .outputs
                        .iter()
                        .map(|output| {
                            Ok((
                                output.id.clone(),
                                self.lifetime_for_existing(
                                    output,
                                    self.policy.max_lifetime_seconds,
                                )?,
                            ))
                        })
                        .collect::<Result<BTreeMap<_, _>, String>>()?;
                    (preserved, roots) = migration_publish(
                        *publish,
                        (preserved, roots),
                        |(mut preserved, mut roots)| {
                            manifest::seal_policy::check_rows(&owners, (), |(), owner| {
                                owner.stable()
                            })?;
                            self.partition_rebind_policy(&gate, &lifetimes)?;
                            preserved.extend(l.outputs.iter().map(|output| output.id.clone()));
                            roots.extend(l.roots.keys().cloned());
                            Ok((preserved, roots))
                        },
                    )?;
                }
                Ok((preserved, roots))
            },
        )?;
        Ok(
            json!({"schema":"chrono-output-policy-migration/v1","previous_policy_sha256":previous_digest,"policy_sha256":current_digest,"outputs_preserved":preserved.len(),"roots_preserved":roots.len(),"effects":"metadata-binding-only","completion":"not-established","scope":{"kind":if originals.is_some(){"declared-components"}else{"registered-inventory"},"complete":false}}),
        )
    }
    /// Enroll exactly the producer-owned path before writing. Caller must exclude old producers
    /// for legacy enrollment; this operation never discovers historical paths by scanning.
    // verus-boundary d115c43a4d1fcb461dccc479557a25fca5c020bf74258cd630dde8cfa7c41e4d Forward the producer-owned existing path and native outcome to begin_rooted without any roots.
    pub fn begin(self, producer: &str, path: &str, outcome: Value) -> Result<Publication, String> {
        self.begin_rooted(producer, path, outcome, &[])
    }
    // verus-boundary 59e48723381b7a2629d28c3a1308b09c740fce4a0033f8042292bb3fa6effb99 Pass the supplied owner roots to native reservation for an existing object. Preserve errors from reservation_limit, admit_creation_root and save_creation.
    pub fn begin_rooted(
        self,
        producer: &str,
        path: &str,
        outcome: Value,
        roots: &[String],
    ) -> Result<Publication, String> {
        self.reserve(producer, path, outcome, roots, None, None)
            .map(|(output, _)| output)
    }
    /// Durable creation intent. No producer-visible output is created until its
    /// inode has been bound at the exact owner staging slot.
    // verus-boundary 59b5a4e9f28827b5490dc3645d56fa3fc6ded306bc5b465b4eb2ad50f101911c Forward file or directory creation intent to native reservation without an initial role or a byte override. Return the reserved lease only.
    pub fn plan(
        self,
        producer: &str,
        path: &str,
        tree: bool,
        outcome: Value,
    ) -> Result<Publication, String> {
        self.reserve(
            producer,
            path,
            outcome,
            &[],
            Some(NewOutput::Original {
                tree,
                consumer_prefix: None,
            }),
            None,
        )
        .map(|(output, _)| output)
    }
    /// A newly allocated business batch owns its directory entries through expiry.
    /// Other batches may add or release names for the same compiled inputs.
    // verus-boundary fb85f8031facf5dabf7a860362158166ea62d996dfe4ea4ce81f495900e94b04 Supply the configured lifetime, native batch reservation and materialization to batch_window and held.
    pub fn create_batch(
        self,
        producer: &str,
        path: &str,
        outcome: Value,
    ) -> Result<Publication, String> {
        publication_write::batch_window(self.policy.max_lifetime_seconds)?;
        let publication = self.reserve(
            producer,
            path,
            outcome,
            &[],
            Some(NewOutput::BatchDirectory),
            None,
        );
        publication_write::held(
            publication.map(|(output, _)| output),
            Publication::materialize,
        )
    }

    /// Declare both a pending output and its existing domain recovery root.
    // verus-boundary e39f1ee7138777ba8c30ffa1e5fe5a80e7d1e297fe0ccf984f542c2767e130e6 Reserve the caller's exact directory and one domain root through the native inventory and admit_creation_root. Leave materialization to the owner.
    pub fn plan_rooted(
        self,
        producer: &str,
        path: &str,
        outcome: Value,
        root: &str,
    ) -> Result<Publication, String> {
        self.reserve(
            producer,
            path,
            outcome,
            &[root.into()],
            Some(NewOutput::Original {
                tree: true,
                consumer_prefix: None,
            }),
            None,
        )
        .map(|(output, _)| output)
    }
    /// Read the original owner's current recovery attachment, without finding
    /// operations by traversing unrelated output directories.
    // verus-boundary 9d3a5faa50c3718f66980bf529f2fd169aba432851d328e5f990c3d49131b938 Project the locked role and native producer fields into recovery_id and first_match. Read the stored path, phase and JSON outcome for that member.
    pub fn rooted_original(
        &self,
        producer: &str,
        role: &str,
    ) -> Result<Option<(String, String, String, Value)>, String> {
        let gate = self.addressed_gate(&[], &[], &[role.into()], None, false, true)?;
        let ledger = self.load(&gate)?;
        self.stable(&gate)?;
        let Some(ids) = ledger.roots.get(role) else {
            return Ok(None);
        };
        let id = publication_write::recovery_id(ids, false)?;
        let index = manifest::seal_policy::first_match(&ledger.outputs, |o| {
            &o.id == id && o.producer == producer
        })
        .ok_or("rooted original has no matching producer")?;
        let output = &ledger.outputs[index];
        Ok(Some((
            output.id.clone(),
            output.path.clone(),
            output.phase.clone(),
            output.outcome.clone(),
        )))
    }

    /// Resume only the original rooted creation, before a domain can have
    /// received its materialized publication. No new attempt is enrolled.
    // verus-boundary 0b804bb78b605c022f1b587db3fe53b1a9ba26201c5ad954baf42068578c7c4f Supply locked records to recovery_id, first_match and resumable_directory before reacquiring the saved native lease and resuming its original creation.
    pub fn materialize_rooted(&self, producer: &str, role: &str) -> Result<(), String> {
        let gate = self.addressed_gate(&[], &[], &[role.into()], None, false, true)?;
        let mut ledger = self.load(&gate)?;
        let ids = ledger
            .roots
            .get(role)
            .ok_or("creation recovery root missing")?;
        let id = publication_write::recovery_id(ids, true)?.clone();
        let index = manifest::seal_policy::first_match(&ledger.outputs, |o| {
            o.id == id && o.producer == producer
        })
        .ok_or("creation recovery producer mismatch")?;
        let output = &mut ledger.outputs[index];
        publication_write::resumable_directory(
            output.tree,
            output.creation.is_some(),
            &output.phase,
        )?;
        let lease = Lease::acquire(
            &self.directory.join(&output.lease),
            (!output.lease_id.is_empty()).then_some(output.lease_id.as_str()),
            output.lease_id.is_empty(),
            true,
            None,
        )?
        .ok_or("creation has live producer/readers")?;
        output.lease_id = lease.id().into();
        output.phase = "creating".into();
        let initial = Arc::clone(&output.value);
        self.save(&ledger, &gate)?;
        let publication = Publication {
            inventory: Inventory::with_standalone_policy(&self.root, &self.policy_bytes)?,
            id,
            path: initial.path.clone(),
            identity: RefCell::new(initial.identity.clone()),
            tree: true,
            written: Cell::new(0),
            written_nodes: Cell::new(1),
            byte_limit: initial.byte_limit.unwrap_or(self.policy.max_output_bytes),
            initial,
            lease,
        };
        publication.materialize_excluded(&mut ledger, &gate, None, None, None)
    }

    /// The enclosing caller observed this evaluator return. This is separate
    /// from publication facts, API transport and an unobserved process exit.
    // verus-boundary 6d0f4d1152eda20dd4b596b3fdfeb4b99ea9d917919fd5986d8be7449ec02a5f Supply the encoded byte count to return_bound. Under the addressed gate, locate the output with status_member and persist the slot only after record_return accepts the opaque value.
    pub fn observe_producer_return(
        &self,
        producer: &str,
        path: &str,
        result: Value,
    ) -> Result<(), String> {
        let bytes = serde_json::to_vec(&result)
            .map_err(|e| e.to_string())?
            .len();
        return_bound(bytes)?;
        let gate = self.addressed_gate(&[], &[path.into()], &[], None, false, true)?;
        let mut ledger = self.load(&gate)?;
        let output = ledger
            .outputs
            .iter_mut()
            .find(|o| release::status_member(&o.producer, &o.path, producer, path))
            .ok_or("producer return original unavailable")?;
        record_return(&mut output.observed_return, result)?;
        self.save(&ledger, &gate)
    }

    // Reservation persists intent and capability identity under addressed
    // exclusion before the producer can create or change original content.
    // verus-boundary 886b79a8aec86f3ad0a595103c9892459a6fe65a2e65ee93651d3ddccc55781d Bind original size, path, producer, metadata and Git observation to admit_reservation, reservation_clear, reservation_destination, reserve_capability_clear, reservation_birth, the existing creation root and consumer contracts and acquire_creation in the same native gate.
    fn reserve(
        self,
        producer: &str,
        path: &str,
        outcome: Value,
        roots: &[String],
        create: Option<NewOutput<'_>>,
        requested_limit: Option<u64>,
    ) -> Result<(Publication, Option<String>), String> {
        // Git source/index facts are independent of inventory admission. Query
        // them before serializing the durable reservation; the destination is
        // still checked and published without replacement under owner exclusion.
        let byte_limit = admit_reservation(
            publication_write::reservation_limit(requested_limit, self.policy.max_output_bytes),
            producer,
            path,
            crate::relative_path,
            |path| {
                publication_write::reservation_metadata(STATE.as_bytes(), path.as_bytes(), || {
                    Ok(serde_json::to_vec(&outcome)
                        .map_err(|e| e.to_string())?
                        .len())
                })
            },
            |producer, path| self.accepts(producer, path),
            |path| crate::artifact_disposal::source_safe(&self.root, path),
        )?;
        let id = unique_path(&self.directory, "output-", "")?
            .file_name()
            .unwrap()
            .to_str()
            .ok_or("output id UTF8")?
            .to_owned();
        let gate =
            self.addressed_gate(&[], &[path.into()], roots, Some((&id, path)), false, true)?;
        let mut l = self.load(&gate)?;
        manifest::seal_policy::check_rows(&l.outputs, (), |(), output| {
            reservation_clear(publication_write::reservation_conflict(
                output.path.as_bytes(),
                path.as_bytes(),
            ))
        })?;
        let physical = no_symlink_parents(&self.root, path)?;
        let observed = match fs::symlink_metadata(&physical) {
            Ok(metadata) => Ok(Some((metadata.is_file(), metadata.is_dir()))),
            Err(error) if create.is_some() && error.kind() == std::io::ErrorKind::NotFound => {
                Ok(None)
            }
            Err(error) => Err(error.to_string()),
        };
        let (output_identity, tree) = reservation_destination(
            create.map(|kind| !matches!(kind, NewOutput::Original { tree: false, .. })),
            observed,
            || identity(&physical),
        )?;
        let lease_path = self.directory.join(&id);
        reserve_capability_clear(lease_path.exists())?;
        let lifetime = reservation_birth(
            self.policy.max_lifetime_seconds,
            || {
                if create.is_some() {
                    now()
                } else {
                    let created = fs::symlink_metadata(&physical)
                        .map_err(|e| e.to_string())?
                        .created()
                        .map_err(|e| format!("original birth time unavailable: {e}"))?;
                    Ok(created
                        .duration_since(UNIX_EPOCH)
                        .map_err(|e| e.to_string())?
                        .as_secs())
                }
            },
            now,
            Lifetime::new,
        )?;
        let batch_directory = create == Some(NewOutput::BatchDirectory);
        let keep = self.keep_seconds(producer);
        let requested_expiry = crate::verified_release::requested_expiry(
            now()?,
            keep,
            batch_directory,
            self.policy.diagnostic_keep_seconds,
        );
        let expires = lifetime.as_ref().map_or(requested_expiry, |window| {
            bounded_expiry(requested_expiry, window.deadline)
        });
        let object = Output {
            id: id.clone(),
            producer: producer.into(),
            path: path.into(),
            identity: output_identity,
            tree,
            batch_directory,
            sha256: None,
            length: None,
            lease: id.clone(),
            lease_id: String::new(),
            outcome,
            phase: "reserving".into(),
            expiring_slot: None,
            observed_return: None,
            expires,
            lifetime,
            references: vec![],
            stack: vec![],
            removed_logical_bytes: 0,
            manifest: Manifest::default(),
            reserved_bytes: byte_limit,
            byte_limit: requested_limit,
            creation: if create.is_some() {
                Some(Creation {
                    parent_identity: identity(physical.parent().ok_or("output parent")?)?,
                    staged: format!("creation-{id}"),
                })
            } else {
                None
            },
            overflow_disposal: false,
        };
        object.admit(now()?)?;
        for role in roots {
            publication_write::admit_creation_root(
                role.len(),
                || l.roots.contains_key(role),
                l.roots.len(),
                self.policy.max_related_outputs,
            )?;
            l.roots.insert(role.clone(), vec![id.clone()]);
        }
        // Only the owner knows the generated ID's actual width. Reject a name
        // that cannot be bound before recording an interrupted creation.
        let prefix = match create {
            Some(NewOutput::Original {
                consumer_prefix, ..
            }) => consumer_prefix,
            _ => None,
        };
        let consumer = publication_write::creation_consumer(prefix, &id);
        let lease = publication_write::save_creation(consumer.as_deref(), || {
            l.outputs.push(object.into());
            // Persist intent before creating the capability. Do not return it
            // until its exact identity has also been attached.
            publication_write::acquire_creation(
                self.save(&l, &gate),
                || Lease::acquire(&lease_path, None, true, false, None),
                |lease| {
                    let last = l
                        .outputs
                        .last_mut()
                        .ok_or("publication reservation missing")?;
                    last.lease_id = lease.id().into();
                    last.phase = reservation_phase(create.is_some()).into();
                    self.save(&l, &gate)
                },
            )
        })?;
        let publication = Publication {
            inventory: self,
            id,
            lease,
            initial: Arc::clone(&l.outputs.last().ok_or("publication missing")?.value),
            byte_limit,
            path: path.into(),
            identity: RefCell::new(
                l.outputs
                    .last()
                    .ok_or("publication missing")?
                    .identity
                    .clone(),
            ),
            tree,
            written: Cell::new(0),
            written_nodes: Cell::new(1),
        };
        Ok((publication, consumer))
    }
    /// Continue the same explicitly staged directory under its original EX
    /// capability. Completed originals are immutable; recovery accounting alone
    /// does not complete an interrupted publication. Domain qualification and
    /// its durable report reference remain the caller's responsibility.
    // verus-boundary e2e9a1c739d3969faaca193d38baf729b24e7e4e37ea9ae3a39134321690ca50 Forward the actual inventory, producer and path to recover_unfinished_directory with no domain repair callback.
    pub fn resume_unfinished_directory(
        self,
        producer: &str,
        path: &str,
    ) -> Result<Option<Publication>, String> {
        self.recover_unfinished_directory(producer, path, || Ok(()))
    }
    /// Run the owning producer's repair under the exact original exclusive
    /// capability before accounting its finished recovery files.
    // verus-boundary 2d387a68be88089e246094a89c8fe37406115bd00b9c7830f13cf99b398a73fe Bind the same inventory, producer and path to recover_admitted and the original physical observation, lease, resumable and repair_directory; apply finish_recovery to the same durable save, publication and accounting result.
    pub fn recover_unfinished_directory(
        self,
        producer: &str,
        path: &str,
        repair: impl FnOnce() -> Result<(), String>,
    ) -> Result<Option<Publication>, String> {
        let syntax = crate::relative_path(path);
        recover_admitted(
            self,
            syntax,
            producer,
            path,
            |owner, producer, path| owner.accepts(producer, path),
            |owner, producer, path| {
                crate::artifact_disposal::source_safe(&owner.root, path)?;
                let gate = owner.addressed_gate(&[], &[path.into()], &[], None, false, true)?;
                let mut ledger = owner.load(&gate)?;
                let output = ledger
                    .outputs
                    .iter_mut()
                    .find(|o| o.path == path)
                    .ok_or("staged directory has no original publication")?;
                output.admit(now()?)?;
                publication_write::accounting::resumable(
                    &output.producer,
                    producer,
                    output.tree,
                    output.creation.is_some(),
                    &output.phase,
                    output.outcome["completion"] == "not-established",
                )?;
                let lease = Lease::acquire(
                    &owner.directory.join(&output.lease),
                    Some(&output.lease_id),
                    false,
                    true,
                    None,
                )?
                .ok_or("unfinished directory has live producer/readers")?;
                let physical = no_symlink_parents(&owner.root, path)?;
                publication_write::accounting::repair_directory(
                    fs::symlink_metadata(&physical)
                        .map_err(|e| e.to_string())?
                        .is_dir(),
                    || identity(&physical).map(|id| id == output.identity),
                    repair,
                )?;
                let byte_limit = output.byte_limit.unwrap_or(owner.policy.max_output_bytes);
                // Resumption can add domain publication records. Do not reuse a
                // snapshot taken before those writes, or erase the original outcome.
                output.manifest = Manifest::default();
                output.reserved_bytes = byte_limit;
                output.phase = "publishing".into();
                let initial = Arc::clone(&output.value);
                finish_recovery(
                    owner.save(&ledger, &gate),
                    || {
                        drop((gate, ledger));
                        Publication {
                            id: initial.id.clone(),
                            path: path.into(),
                            identity: RefCell::new(initial.identity.clone()),
                            tree: true,
                            initial,
                            lease,
                            byte_limit,
                            written: Cell::new(0),
                            written_nodes: Cell::new(0),
                            inventory: owner,
                        }
                    },
                    |publication| {
                        let nodes = publication.inventory.policy.max_nodes_per_round;
                        let millis = publication.inventory.policy.max_millis_per_round;
                        publication.account_rounds(
                            None,
                            None,
                            true,
                            || {},
                            |began, steps| {
                                steps >= nodes || began.elapsed().as_millis() >= millis as u128
                            },
                        )
                    },
                    |publication, (written, written_nodes)| {
                        publication.written.set(written);
                        publication.written_nodes.set(written_nodes);
                    },
                )
            },
        )
    }
    /// A producer selects a finite diagnostic window, including interruption
    /// before completion. Actual caller
    /// and recovery roots remain authoritative and are never released here.
    // verus-boundary 28d57ecf4c041e6eee17214b1d4a7333a37e838b460700cbfe923922f15b088d Bind the actual member gate, original phase, physical identity and clock to diagnostic_identity, original window admission and diagnostic_expiry before saving.
    pub fn retain_diagnostic_path(&self, path: &str) -> Result<(), String> {
        let gate = self.member_gate(&[], &[path.into()])?;
        let mut ledger = self.load(&gate)?;
        let output = ledger
            .outputs
            .iter_mut()
            .find(|output| output.path == path)
            .ok_or("diagnostic original is not enrolled")?;
        output.admit(now()?)?;
        diagnostic_identity(&output.phase, &output.identity, || {
            identity(&no_symlink_parents(&self.root, path)?)
        })?;
        output.expires = manifest::seal_policy::diagnostic_expiry(
            output.expires,
            now()?,
            self.policy.diagnostic_keep_seconds,
            output.lifetime.clone(),
        );
        self.save(&ledger, &gate)
    }
    /// The successful local check has published both copies of its report.
    /// Retire only the provisional reader of this exact acquisition and leave
    /// the bytes available through the already registered creation window.
    // verus-boundary 91f3935378e028b6fb984897ea4a2d930b08cab3bf841a3082c1fc46247ce073 Bind the actual receipt, selected acquisition ID and recheck role to settle_acquisition, settle_role, admit_local_acquisition and settle_expiry before releasing and saving the exact role.
    pub(crate) fn settle_local_acquisition(
        &self,
        receipt: &crate::prepared::Original,
    ) -> Result<(), String> {
        settle_acquisition(
            self.accepts("check-original", &receipt.path),
            receipt,
            |receipt| {
                let gate = self.member_gate(&[], std::slice::from_ref(&receipt.path))?;
                let ledger = self.load(&gate)?;
                Ok(ledger
                    .outputs
                    .iter()
                    .find(|o| o.path == receipt.path)
                    .map(|output| output.id.clone()))
            },
            |receipt, id| {
                let role = format!("consumer:publication-recheck:{id}");
                let gate = self.addressed_gate_scope(
                    std::slice::from_ref(&id),
                    std::slice::from_ref(&receipt.path),
                    std::slice::from_ref(&role),
                    None,
                    false,
                    true,
                    true,
                )?;
                let mut ledger = self.load(&gate)?;
                if !settle_role(ledger.roots.get(&role), |members| {
                    let output = ledger
                        .outputs
                        .iter_mut()
                        .find(|o| o.id == id)
                        .ok_or("acquisition publication disappeared before handoff")?;
                    admit_local_acquisition(
                        &AcquisitionBinding {
                            id: &id,
                            members,
                            stored_path: &output.path,
                            request_path: &receipt.path,
                            tree: output.tree,
                            producer: &output.producer,
                            phase: &output.phase,
                            sealed: output.manifest.sealed,
                            stored_digest: output.sha256.as_deref(),
                            receipt_digest: &receipt.sha256,
                            outcome_kind: output.outcome["kind"].as_str(),
                            outcome_digest: output.outcome["sha256"].as_str(),
                            identity: &output.identity,
                        },
                        || identity(&no_symlink_parents(&self.root, &receipt.path)?),
                    )?;
                    settle_expiry(
                        output.lifetime.as_ref().map(|window| window.deadline),
                        |at| output.expires = at,
                    );
                    Ok(())
                })? {
                    return Ok(());
                }
                self.reference_locked(&mut ledger, &role, &[])?;
                self.save(&ledger, &gate)
            },
        )
    }

    /// Explicit original addresses supplied by the actual consumer, never inferred from JSON or names.
    // verus-boundary 73211d38b0d4e26c58ee27d3bedcef6725bb82c74b2b02b4dabfb5c366418455 Forwards an ordinary membership request to partition_reference_paths with installation enabled.
    pub fn reference_paths(&self, consumer: &str, paths: &[String]) -> Result<(), String> {
        self.partition_reference_paths(consumer, paths, false)
    }
    /// Release only memberships absent from the consumer's durable declaration.
    /// The caller owns that declaration through this transition and has already
    /// published its shrink. This never admits any newly requested member.
    // verus-boundary 5c41756ed68c3c10e3ce7b4391c4d3e12287e9b16856dc9bcbca750813bd75af Forwards the already committed declaration to partition_reference_paths in shrink-only mode.
    pub fn prune_reference_paths(&self, consumer: &str, paths: &[String]) -> Result<(), String> {
        self.partition_reference_paths(consumer, paths, true)
    }
    // verus-boundary cccbc30177d61c64f8a0bc5b083b6286405592c191ffdc8bca0e86171f04cd4f Binds the path gate, active_index and map insertion to extend_root and add_member.
    fn extend_reference_path(&self, consumer: &str, path: &str) -> Result<(), String> {
        let gate =
            self.addressed_gate(&[], &[path.into()], &[consumer.into()], None, false, true)?;
        use manifest::seal_policy::{active_index, add_member, extend_root};
        let ledger = self.load(&gate)?;
        let id = active_index(&ledger.outputs, path, |o| (&o.path, &o.phase))
            .map(|i| ledger.outputs[i].id.clone());
        let present = ledger.roots.contains_key(consumer);
        let roots = ledger.roots.len();
        extend_root(
            ledger,
            id,
            present,
            roots,
            self.policy.max_related_outputs,
            |l, id| self.admit(l, std::slice::from_ref(id)),
            |mut l, id| {
                add_member(l.roots.entry(consumer.into()).or_default(), id);
                self.save(&l, &gate)
            },
        )
    }
    // The live parent publication owns this transition. Exclude only the two
    // endpoint declarations; unchanged outward edges remain durably protected.
    // verus-boundary 4a64e7a5969e65c334a44f555ce43771fd8a021960e0dbf1bd08b827e73e0dfa Holds both endpoint gates and supplies standard sorting to append_edge after active_index selects each live endpoint.
    fn extend_dependency(&self, source: &str, target: &str) -> Result<(), String> {
        let gate = self.addressed_gate_scope(
            &[source.into(), target.into()],
            &[],
            &[],
            None,
            false,
            true,
            true,
        )?;
        let mut ledger = self.load(&gate)?;
        self.admit(&ledger, &[source.into(), target.into()])?;
        use manifest::seal_policy::{active_index, append_edge};
        active_index(&ledger.outputs, target, |o| (&o.id, &o.phase))
            .ok_or("child original unavailable/disposing")?;
        let parent = active_index(&ledger.outputs, source, |o| (&o.id, &o.phase))
            .ok_or("parent publication unavailable/disposing")?;
        append_edge(
            &mut ledger.outputs[parent].references,
            target,
            self.policy.max_related_outputs,
            |mut ids| {
                ids.sort();
                ids
            },
        )?;
        self.save(&ledger, &gate)
    }
    /// Bind a retained report to the exact originals its producer already declares.
    /// Install each new edge before retiring old edges. A failed or concurrent
    /// transition leaves conservative protection, rather than an unprotected gap.
    // verus-boundary dcfaee362acf170d6debb050162ae7f7a580a987ba277cbc933a1c1d91679433 Supplies addressed ledgers, set operations and durable edge writes to select_original and reconcile while holding the report lease.
    pub fn dependencies_paths(&self, path: &str, paths: &[String]) -> Result<(), String> {
        use manifest::seal_policy::{
            admit_edges, check_rows, locate, protect_known, reconcile, report_source,
            select_original,
        };
        check_rows(paths, (), |(), original| crate::relative_path(original))?;
        let gate = self.addressed_gate_scope(&[], &[path.into()], &[], None, false, true, true)?;
        let ledger = self.load(&gate)?;
        let row = locate(&ledger.outputs, path, |o| o.path.as_str());
        let report = report_source(row.map(|o| (o, o.phase.as_str())))?;
        protect_known(report, |output| {
            let source = output.id.clone();
            let expected: BTreeSet<_> = output.references.iter().cloned().collect();
            let owner = Lease::acquire(
                &self.directory.join(&output.lease),
                Some(&output.lease_id),
                false,
                false,
                None,
            )?
            .ok_or("report has an exclusive consumer")?;
            drop(gate);
            reconcile(
                paths,
                (expected, BTreeSet::<String>::new()),
                |(expected, mut desired), original| {
                    let gate = self.addressed_gate_scope(
                        std::slice::from_ref(&source),
                        std::slice::from_ref(original),
                        &[],
                        None,
                        false,
                        true,
                        true,
                    )?;
                    let mut ledger = self.load(&gate)?;
                    let ids = check_rows(&ledger.outputs, BTreeSet::new(), |ids, o| {
                        select_original(
                            ids,
                            original.as_bytes(),
                            o.path.as_bytes(),
                            o.tree,
                            &o.phase,
                            |mut ids| {
                                ids.insert(o.id.clone());
                                ids
                            },
                        )
                    })?;
                    let added = ids.difference(&expected).cloned().collect();
                    admit_edges(added, &source, |new| self.admit(&ledger, new))?;
                    let next = expected.union(&ids).cloned().collect();
                    self.replace_dependency_members(&mut ledger, &source, &expected, &next)?;
                    self.save(&ledger, &gate)?;
                    desired.extend(ids);
                    Ok((next, desired))
                },
                |(expected, desired)| expected.difference(desired).cloned().collect(),
                |(expected, desired), target| {
                    let gate = self.addressed_gate_scope(
                        &[source.clone(), target.clone()],
                        &[],
                        &[],
                        None,
                        false,
                        true,
                        true,
                    )?;
                    let mut ledger = self.load(&gate)?;
                    let mut next = expected.clone();
                    next.remove(target);
                    self.replace_dependency_members(&mut ledger, &source, &expected, &next)?;
                    self.save(&ledger, &gate)?;
                    Ok((next, desired))
                },
                || owner.stable(),
            )
        })
    }
    // verus-boundary 87899f91a4b09e8446ab09d16006daa2d77dfa06bfd2960d7b8ea05ff80cff37 Supplies exact set equality and the registered limit to replace_edges before writing the ordered set.
    fn replace_dependency_members(
        &self,
        ledger: &mut Ledger,
        source: &str,
        expected: &BTreeSet<String>,
        next: &BTreeSet<String>,
    ) -> Result<(), String> {
        use manifest::seal_policy::{active_index, replace_edges};
        let position = active_index(&ledger.outputs, source, |o| (&o.id, &o.phase))
            .ok_or("report unavailable/disposing")?;
        let output = &mut ledger.outputs[position];
        replace_edges(
            output.references.iter().cloned().collect::<BTreeSet<_>>() == *expected,
            next.len(),
            self.policy.max_related_outputs,
        )?;
        output.references = next.iter().cloned().collect();
        Ok(())
    }
    /// Consumer roles are explicit roots. Replacing/releasing a role releases its prior closure.
    // verus-boundary 375c1e67d36e630eead06303e6e86d920d9375d45cc4d07259c0969b730be8c7 Connects consumer_name and reference_locked to native gate, persistence and maintenance notification.
    pub fn reference(&self, consumer: &str, ids: &[String]) -> Result<(), String> {
        manifest::seal_policy::consumer_name(consumer.len())?;
        let gate = self.addressed_gate(ids, &[], &[consumer.into()], None, false, true)?;
        let mut l = self.load(&gate)?;
        self.reference_locked(&mut l, consumer, ids)?;
        self.save(&l, &gate)?;
        drop(gate);
        crate::maintenance_signal::announce_adopted(&self.root, "retention-reference");
        Ok(())
    }
    // verus-boundary 313b1b19ec6a0272626dd79428819defe28718c898e525b8cd0782cc52eb6bb2 Binds ledger and root map operations to root_capacity, require_targets, additions, admission and change_root.
    fn reference_locked(
        &self,
        l: &mut Ledger,
        consumer: &str,
        ids: &[String],
    ) -> Result<(), String> {
        use manifest::seal_policy::{
            active_index, additions, change_root, require_targets, root_capacity,
        };
        let previous = l.roots.get(consumer);
        root_capacity(
            ids.len(),
            previous.is_some(),
            l.roots.len(),
            self.policy.max_related_outputs,
        )?;
        require_targets(
            ids,
            |id| active_index(&l.outputs, id, |o| (&o.id, &o.phase)).is_some(),
            |id| format!("original output unavailable/disposing: {id}"),
        )?;
        let added = additions(ids, previous.map(Vec::as_slice).unwrap_or_default());
        self.admit(l, &added)?;
        change_root(
            &mut l.roots,
            ids,
            |roots| {
                roots.remove(consumer);
            },
            |roots| {
                roots.insert(consumer.into(), ids.into());
            },
        );
        Ok(())
    }
    // verus-boundary 24445e809a35961c835978b12b4cb1cc1e91589dc29766047f24d512a9bd7a58 Supplies sorted distinct IDs and native fields to consumer_capacity, check_rows and original_bounds.
    fn consumer_ids(&self, originals: &[OriginalIdentity]) -> Result<Vec<String>, String> {
        let ids: BTreeSet<_> = originals.iter().map(|o| o.id.clone()).collect();
        use manifest::seal_policy::{check_rows, consumer_capacity, original_bounds};
        consumer_capacity(originals.len(), ids.len(), self.policy.max_related_outputs)?;
        check_rows(originals, (), |(), original| {
            crate::relative_path(&original.path)?;
            original_bounds(
                original.path.len(),
                original.id.len(),
                original.identity.len(),
            )
        })?;
        Ok(ids.into_iter().collect())
    }
    // verus-boundary f82277f996ccd906f884f0d13c005441c56ebaa532fc202f74ba02793797bfa9 Supplies native locking, time and filesystem observations to check_rows, consumer_binding and original_lease.
    fn original_leases(
        &self,
        l: &Ledger,
        originals: &[OriginalIdentity],
        exclusive: bool,
    ) -> Result<Vec<Lease>, String> {
        use manifest::seal_policy::{check_rows, consumer_binding, locate, original_lease};
        check_rows(originals, Vec::new(), |mut leases, original| {
            let o = locate(&l.outputs, &original.id, |o| o.id.as_str())
                .ok_or("required consumer original is unavailable")?;
            consumer_binding(
                &o.path,
                &o.identity,
                &o.phase,
                &original.path,
                &original.identity,
            )?;
            let lease = original_lease(
                exclusive,
                &original.identity,
                || o.admit(now()?),
                || {
                    Lease::acquire(
                        &self.directory.join(&o.lease),
                        Some(&o.lease_id),
                        false,
                        exclusive,
                        None,
                    )
                },
                || identity(&no_symlink_parents(&self.root, &o.path)?),
            )?;
            leases.push(lease);
            Ok(leases)
        })
    }
    /// The actual producer names its new diagnostic consumer, bound to this exact output.
    // verus-boundary 0cb32b08b5be0ad82f030f7fbc67fd30c7ccb7f8a438cb871db9e62bdb8d1622 Projects the addressed output for locate and protect_known and drops the path gate before reacquisition.
    pub fn protect_path_consumer(&self, consumer: &str, path: &str) -> Result<(), String> {
        let gate = self.addressed_gate(&[], &[path.into()], &[], None, false, true)?;
        let ledger = self.load(&gate)?;
        use manifest::seal_policy::{locate, protect_known};
        let row = locate(&ledger.outputs, path, |o| o.path.as_str());
        protect_known(row, |output| {
            let originals = [OriginalIdentity {
                id: output.id.clone(),
                path: output.path.clone(),
                identity: output.identity.clone(),
            }];
            drop(gate);
            self.protect_consumer(consumer, &originals)
        })
    }
    /// Durable roots survive interrupted repair work; ordinary entry never guesses release.
    /// Existing roots can only be repeated, never silently replaced by a smaller declaration.
    // verus-boundary d2a08bf5ce90f7dc9b1fe5ad0778cd816a3049953dec01cea5439ce0768c8941 Binds the stored root to existing_root and holds original leases through durable reference replacement.
    pub fn protect_consumer(
        &self,
        consumer: &str,
        originals: &[OriginalIdentity],
    ) -> Result<(), String> {
        let role = self.consumer_role(consumer)?;
        let ids = self.consumer_ids(originals)?;
        let gate = self.addressed_gate(&ids, &[], &[role.clone()], None, false, true)?;
        let mut l = self.load(&gate)?;
        manifest::seal_policy::existing_root(l.roots.get(&role), &ids)?;
        let _leases = self.original_leases(&l, originals, false)?;
        self.reference_locked(&mut l, &role, &ids)?;
        self.save(&l, &gate)
    }
    /// Transfer an actual caller's root to its already protected output before
    /// releasing the producer handoff. No historical consumer is inferred.
    // verus-boundary 667d4721e6962dcaf149d71ce65f40804d69b911278778afdf37273e2a6d9d24 Forwards a path-only transfer to transfer_consumer_to without a live publication capability.
    pub fn transfer_consumer(&self, consumer: &Consumer, destination: &str) -> Result<(), String> {
        self.transfer_consumer_to(consumer, destination, None)
    }
    // verus-boundary 8bdbe70465039daf9ad29c70f8b28dd8e1119fa8b0135e2fc21b93e959de61f4 Bind live leases and exact roots to protected_destination and finish_handoff. Map a saved lease to its original for handoff_input.
    fn transfer_consumer_to(
        &self,
        consumer: &Consumer,
        destination: &str,
        publication: Option<&Publication>,
    ) -> Result<(), String> {
        use manifest::seal_policy::{
            Binding, active_index, check_consumers, continue_search, exact_handoff, finish_handoff,
            handoff_request, locate, protected_destination, published_destination,
            require_destination,
        };
        handoff_request(&consumer.schema, consumer.purpose.trim())?;
        let role = self.consumer_role(&consumer.consumer)?;
        let ids = self.consumer_ids(&consumer.originals)?;
        let gate = self.addressed_gate(
            &ids,
            &[destination.into()],
            &[role.clone()],
            None,
            false,
            true,
        )?;
        let mut l = self.load(&gate)?;
        exact_handoff(l.roots.get(&role), &ids)?;
        let leases = self.original_leases(&l, &consumer.originals, false)?;
        let target = active_index(&l.outputs, destination, |o| (&o.path, &o.phase))
            .ok_or("caller handoff destination unavailable")?;
        let output = &l.outputs[target];
        self.admit(&l, &[ids.clone(), vec![output.id.clone()]].concat())?;
        let protected = protected_destination(
            publication,
            |p| {
                p.lease.stable()?;
                published_destination(
                    Binding {
                        id: &output.id,
                        identity: &output.identity,
                        lease: &output.lease,
                        lease_id: &output.lease_id,
                    },
                    Binding {
                        id: &p.id,
                        identity: &p.identity.borrow(),
                        lease: &p.initial.lease,
                        lease_id: p.lease.id(),
                    },
                    || identity(&self.root.join(destination)),
                )
            },
            || {
                check_consumers(
                    l.roots.values(),
                    |mut values| {
                        let item = values.next();
                        (values, item)
                    },
                    |refs| continue_search(refs, &output.id),
                )
                .is_err()
            },
        )?;
        require_destination(&ids, &output.id, protected)?;
        let references: BTreeSet<_> = l.outputs[target]
            .references
            .iter()
            .chain(&ids)
            .cloned()
            .collect();
        finish_handoff(
            references.len(),
            self.policy.max_related_outputs,
            &leases,
            || {
                l.outputs[target].references = references.into_iter().collect();
                l.roots.remove(&role);
                self.save(&l, &gate)?;
                drop(gate);
                Ok(l)
            },
            |saved, lease| {
                let input = locate(&saved.outputs, lease.id(), |o| o.lease_id.as_str());
                read_access::handoff_input(input.map(|o| o.id.as_str()), |member| {
                    self.remember_capability(lease, member)
                })?;
                Ok(saved)
            },
        )
    }
    /// Called after the responsible consumer's exact, external domain receipt is verified.
    /// Never changes expiry or original outcomes and never declares work complete.
    // verus-boundary 53fb38ed56bc04d0d3e3d8cc9ca2d4a5cd85e0be1f7d6ee18a46dc87ca433294 Supplies digest checks, JSON fields, exclusive leases and durable writes to release_root, release_or_replay and first_receipt.
    pub fn release_consumer(
        &self,
        consumer: &str,
        originals: &[OriginalIdentity],
        declaration_digest: &str,
        receipt_digest: &str,
    ) -> Result<Value, String> {
        use manifest::seal_policy::{
            Receipt, first_receipt, release_evidence, release_or_replay, release_root,
            summary_excess,
        };
        release_evidence(crate::wire::is_digest(declaration_digest), || {
            crate::wire::is_digest(receipt_digest)
        })?;
        let role = self.consumer_role(consumer)?;
        let ids = self.consumer_ids(originals)?;
        let gate = self.addressed_gate(&ids, &[], &[role.clone()], None, false, true)?;
        let l = self.load(&gate)?;
        let fresh = release_root(l.roots.get(&role), &ids)?;
        let mut receipt = release_or_replay(
            fresh,
            l,
            |mut l| {
                let leases = self.original_leases(&l, originals, true)?;
                self.reference_locked(&mut l, &role, &[])?;
                let receipt = json!({"schema":"chrono-retention-consumer-release/v1","consumer":consumer,"declaration_sha256":declaration_digest,"receipt_sha256":receipt_digest,"original_count":ids.len(),"effects":"consumer-root-release-only","disposal":"not-attempted","completion":"not-established"});
                l.summaries.push(receipt.clone());
                let excess = summary_excess(l.summaries.len(), self.policy.max_summaries);
                l.summaries.drain(..excess);
                self.save(&l, &gate)?;
                drop(leases);
                Ok(receipt)
            },
            |l| {
                let receipt = first_receipt(
                    &l.summaries,
                    |s| Receipt {
                        schema: s["schema"].as_str(),
                        consumer: s["consumer"].as_str(),
                        declaration: s["declaration_sha256"].as_str(),
                        receipt: s["receipt_sha256"].as_str(),
                    },
                    consumer,
                    declaration_digest,
                    receipt_digest,
                )?
                .clone();
                self.stable(&gate)?;
                Ok(receipt)
            },
        )?;
        drop(gate);
        receipt["maintenance_request"] =
            crate::maintenance_signal::request_adopted(&self.root, "retention-release");
        Ok(receipt)
    }
    /// A terminal caller preserves an exact original outside the retired host.
    /// This ends only its explicitly named roots; maintenance still owns disposal.
    #[allow(clippy::too_many_arguments)]
    // verus-boundary 2e5bb0654edc439eb712053619c7457acc17ccc8a883ae83b97e529029837fe2 Supplies receipt equality, locked ledger rows, slot identity and durable IO to preserved_release, inline_intent, current_pointer and retire_pointer.
    pub(super) fn release_preserved(
        &self,
        original: &OriginalIdentity,
        roles: &[String],
        survivor_root: &Path,
        survivor_path: &str,
        digest: &str,
        length: u64,
        archived_slot: Option<&ArchivedSlot>,
        current_consumers_released: bool,
        reason: &str,
    ) -> Result<Value, String> {
        use manifest::seal_policy::{
            archive_location, archive_migration, archived_generation, archived_or_local,
            check_rows, current_pointer, current_roots, first_match, guard_slot, inline_intent,
            membership_update, ordinary_release, physical_original, preserved_bytes,
            preserved_path, preserved_release, protect_known, release_request,
            require_archive_slot, retire_pointer, run_pointer, sealed_file, summary_excess,
            survivor_binding, survivor_location,
        };
        let valid = crate::verified_release::valid_request(
            roles,
            self.policy.max_related_outputs,
            reason.trim(),
            reason.len(),
            current_consumers_released,
            length,
            self.policy.max_output_bytes,
        );
        release_request(
            valid && crate::wire::is_digest(digest),
            survivor_root.is_absolute(),
            || Ok(fs::canonicalize(survivor_root).map_err(|e| e.to_string())? == survivor_root),
        )?;
        crate::relative_path(&original.path)?;
        let survivor = no_symlink_parents(survivor_root, survivor_path)?;

        let verify = |path: &Path| -> Result<String, String> {
            let before = fs::symlink_metadata(path).map_err(|e| e.to_string())?;
            physical_original(
                before.is_file(),
                before.file_type().is_symlink(),
                before.len(),
                length,
            )?;
            let signature = identity(path)?;
            let file = fs::File::open(path).map_err(|e| e.to_string())?;
            preserved_bytes(
                &signature,
                &identity(path)?,
                digest,
                length,
                || crate::copy_hashed(&file, std::io::sink()),
                || identity(path),
                || {
                    Ok(before.modified().map_err(|e| e.to_string())?
                        == fs::symlink_metadata(path)
                            .map_err(|e| e.to_string())?
                            .modified()
                            .map_err(|e| e.to_string())?)
                },
            )?;
            Ok(signature)
        };
        let survivor_identity = survivor_location(survivor.starts_with(&self.root), || {
            let id = verify(&survivor)?;
            let independent =
                crate::verified_release::independent_original(&original.identity, &id);
            Ok((id, independent))
        })?;
        let mut receipt = json!({"schema":"chrono-preserved-original-release/v1","id":original.id,
            "original":original,"roles":roles,"survivor_root":survivor_root,
            "survivor_path":survivor_path,"survivor_identity":survivor_identity,
            "sha256":digest,"length":length,"reason":reason,
            "effects":"consumer-root-release-only","disposal":"not-attempted",
            "completion":"not-established"});
        // Use the same lock order as the publisher. Keep the fixed generation
        // excluded through directory synchronization and the durable role update.
        let run_report = format!("{}/report.json", original.path);
        let slot_guard = guard_slot(archived_slot, |slot| {
            crate::units::artifact_path(&slot.path)?;
            archive_location(
                roles,
                &current_report_role(&slot.path),
                survivor_path,
                &original.path,
                &run_report,
                survivor_root.starts_with(&self.root),
                self.root.starts_with(survivor_root),
            )?;
            receipt["archived_slot"] = json!(slot);
            receipt["effects"] = json!("fixed-slot-retirement-and-consumer-root-release");
            self.address_gate("slot", &slot.path)
        })?;
        let gate = self.addressed_gate(
            &[original.id.clone()],
            &[original.path.clone()],
            roles,
            None,
            false,
            true,
        )?;
        let ledger = self.load(&gate)?;
        let replay = first_match(&ledger.summaries, |s| s == &receipt);
        preserved_release(
            replay,
            ledger,
            |mut ledger| {
                let index = first_match(&ledger.outputs, |o| o.id == original.id)
                    .ok_or("preserved original is unavailable")?;
                let output = &mut ledger.outputs[index];
                // Older installations recorded a finite diagnostic window in policy
                // and a terminal expiry on the run, but no creation deadline.
                let migrate = archive_migration(
                    archived_slot.is_some(),
                    output.lifetime.is_some(),
                    self.policy.max_lifetime_seconds.is_some(),
                    &output.phase,
                    output.expires,
                    now,
                )?;
                membership_update(migrate, || {
                    output.lifetime = self
                        .lifetime_for_existing(output, Some(self.policy.diagnostic_keep_seconds))?;
                    Ok(())
                })?;
                let output = ledger.outputs[index].clone();
                require_archive_slot(output.tree, archived_slot.is_some())?;
                let roots: Vec<_> = ledger.roots.iter().collect();
                let actual = check_rows(&roots, Vec::new(), |mut actual, (role, ids)| {
                    membership_update(
                        crate::verified_release::contains(ids, &original.id),
                        || {
                            actual.push((*role).clone());
                            Ok(())
                        },
                    )?;
                    Ok(actual)
                })?;
                current_roots(crate::verified_release::same_members(&actual, roles))?;
                let originals: Vec<_> = archived_or_local(
                    archived_slot.is_some(),
                    || {
                        let observed = now()?;
                        archived_generation(
                            &output.producer,
                            &ledger.roots[&roles[0]],
                            &original.id,
                            output.lifetime.as_ref().map(|life| life.deadline),
                            observed,
                            &output.path,
                            &original.path,
                            &output.identity,
                            &original.identity,
                            crate::verified_release::archived_report_binding(
                                output.tree,
                                survivor_path == run_report,
                                output.references.is_empty(),
                                sealed_file(
                                    survivor_path,
                                    &original.path,
                                    output.sha256.as_deref(),
                                    digest,
                                    output.length,
                                    length,
                                ),
                            ),
                        )?;
                        Ok(ledger
                            .outputs
                            .iter()
                            .map(|o| OriginalIdentity {
                                id: o.id.clone(),
                                path: o.path.clone(),
                                identity: o.identity.clone(),
                            })
                            .collect())
                    },
                    || {
                        ordinary_release(
                            &output.producer,
                            first_match(roles, |r| r.starts_with("current-report:")).is_some(),
                        )?;
                        Ok(vec![original.clone()])
                    },
                )?;
                let leases = self.original_leases(&ledger, &originals, true)?;
                let source_path = preserved_path(output.tree, &original.path, &run_report);
                let source = no_symlink_parents(&self.root, source_path)?;
                let source_identity = verify(&source)?;
                survivor_binding(
                    output.tree,
                    &source_identity,
                    &original.identity,
                    &survivor_identity,
                    || verify(&survivor),
                )?;
                protect_known(slot_guard.as_ref(), |(slot, guard)| {
                    let slot = *slot;
                    let path = no_symlink_parents(&self.root, &slot.path)?;
                    let slot_owner = self.removal_gate(std::slice::from_ref(&slot.path))?;
                    let verified = archived_or_local(
                        output.tree,
                        || {
                            let archived_slot = no_symlink_parents(survivor_root, &slot.path)?;
                            run_pointer(&slot.identity, &verify(&archived_slot)?, || {
                                Ok(self
                                    .verified_archive_members(&ledger, slot, survivor_root)?
                                    .contains(run_report.as_str()))
                            })?;
                            Ok(VerifiedSlot {
                                digest: digest.to_owned(),
                                length,
                                inline: false,
                            })
                        },
                        || self.verify_check_archive(&ledger, &output, slot, survivor_root, digest),
                    )?;
                    let metadata = fs::symlink_metadata(&path)
                        .map(|meta| meta.is_file())
                        .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string()));
                    let save_intent = inline_intent(
                        verified.inline,
                        matches!(&metadata, Err((true, _))),
                        output.expiring_slot.as_ref().map(|pending| pending == slot),
                    )?;
                    retire_pointer(metadata, |file| {
                        current_pointer(
                            file,
                            &slot.identity,
                            &verified.digest,
                            verified.length,
                            || identity(&path),
                            || crate::file_identity(&path),
                        )?;
                        crate::artifact_disposal::source_safe(&self.root, &slot.path)?;
                        membership_update(save_intent, || {
                            ledger.outputs[index].expiring_slot = Some(slot.clone());
                            self.save(&ledger, &gate)
                        })?;
                        crate::artifact_disposal::dispose_entry(
                            &self.root,
                            &slot.path,
                            &slot.identity,
                            || {
                                guard.stable()?;
                                self.stable(&slot_owner)?;
                                self.stable(&gate)
                            },
                        )?;
                        Ok(())
                    })?;
                    fs::File::open(path.parent().ok_or("report slot parent")?)
                        .and_then(|dir| dir.sync_all())
                        .map_err(|e| e.to_string())?;
                    self.expire_archived_slot_address(
                        &slot_owner,
                        &slot.path,
                        output
                            .lifetime
                            .as_ref()
                            .ok_or("archived slot deadline missing")?
                            .deadline,
                    )
                })?;
                check_rows(roles, &mut ledger, |ledger, role| {
                    let remaining =
                        crate::verified_release::without(&ledger.roots[role], &original.id);
                    self.reference_locked(ledger, role, &remaining)?;
                    Ok(ledger)
                })?;
                check_rows(&leases, (), |(), lease| lease.stable())?;
                self.stable(&gate)?;
                ledger.summaries.push(receipt.clone());
                let excess = summary_excess(ledger.summaries.len(), self.policy.max_summaries);
                ledger.summaries.drain(..excess);
                self.save(&ledger, &gate)
            },
            |_| self.stable(&gate),
        )?;
        Ok(receipt)
    }
    /// Keep the existing slot and every declared input readable until the
    /// requesting session closes. Never enroll the receiver at the old host.
    // verus-boundary 91fe3a4c4d126cfc053189b260327b5a197592c3fdf1ff3709585709903575f0 Project the locked inventory, native leases and path set through handoff_generation, check_rows, handoff_member and require_targets into a JSON snapshot.
    pub(super) fn check_handoff(&self, slot: &str) -> Result<(Value, Vec<Lease>), String> {
        use manifest::seal_policy::{
            check_rows, handoff_generation, handoff_member, locate, require_targets, sealed_input,
        };
        crate::units::artifact_path(slot)?;
        let role = current_report_role(slot);
        let slot_path = no_symlink_parents(&self.root, slot)?;
        let publisher = self.address_gate_wait("slot", slot, None)?;
        let signature = identity(&slot_path)?;
        let ledger = self.with_round_budget(|| {
            let gate =
                self.addressed_gate(&[], &[], std::slice::from_ref(&role), None, false, false)?;
            read_access::confirmed(self.load(&gate), |_| self.stable(&gate))
        })?;
        let id = handoff_generation(ledger.roots.get(&role).map_or(&[], Vec::as_slice))?;
        let output = locate(&ledger.outputs, id, |o| o.id.as_str())
            .ok_or("missing current check original")?;
        let digest = output
            .sha256
            .as_deref()
            .ok_or("missing sealed check digest")?;
        // The existing consumer reader acquires its own metadata gates. It
        // verifies the path back to this role even after the creation deadline.
        let state = (vec![publisher], BTreeSet::new(), Vec::new());
        let (leases, paths, members) = check_rows(
            &ledger.outputs,
            state,
            |(mut leases, paths, members), member| {
                sealed_input(
                    &member.phase,
                    member.manifest.sealed,
                    member.manifest.entries.len(),
                    || format!("unsealed report input: {}", member.path),
                )?;
                leases.push(
                    consumer_read_guard(&self.root, &member.path, &role)?
                        .ok_or("check input has no retained reader")?,
                );
                check_rows(
                    &member.manifest.entries,
                    (leases, paths, members),
                    |(leases, mut paths, mut members), entry| {
                        handoff_member(entry, slot, paths.insert(entry.path.as_str()))?;
                        Manifest::validate(entry, &self.root)?;
                        members.push(json!({
                            "path":entry.path, "identity":entry.identity,
                            "directory":entry.directory, "bytes":entry.bytes
                        }));
                        Ok((leases, paths, members))
                    },
                )
            },
        )?;
        let (_, originals) = self.check_publication(output, slot, digest, &self.root, false)?;
        require_targets(
            &originals,
            |p| paths.contains(p.as_str()),
            |_| "check handoff lacks a published input".into(),
        )?;
        read_access::recovery_identity(&identity(&slot_path)?, &signature)?;
        check_rows(&leases, (), |(), lease| lease.stable())?;
        Ok((
            json!({
                "schema":"chrono-check-handoff/v1", "roles":[role],
                "original":{"id":id,"path":output.path,"identity":output.identity},
                "archived_slot":{"path":slot,"identity":signature},
                "sha256":digest, "length":output.length, "outcome":output.outcome,
                "lifetime":output.lifetime, "members":members
            }),
            leases,
        ))
    }

    // verus-boundary 8703c82760beb7a4270efd7afbe6f16825aba05d2208ddec086fa4e9cd4d1b1f Supply the observed archive identities and member set to pointer_copy, require_targets and recovery_identity.
    fn verify_check_archive(
        &self,
        ledger: &Ledger,
        output: &Output,
        slot: &ArchivedSlot,
        archive: &Path,
        digest: &str,
    ) -> Result<VerifiedSlot, String> {
        use manifest::seal_policy::{pointer_copy, require_targets};
        let pointer = no_symlink_parents(archive, &slot.path)?;
        let signature = identity(&pointer)?;
        pointer_copy(&signature, &slot.identity)?;
        let (verified, originals) =
            self.check_publication(output, &slot.path, digest, archive, true)?;
        let members = self.verified_archive_members(ledger, slot, archive)?;
        require_targets(
            &originals,
            |path| members.contains(path.as_str()),
            |_| "archived check does not cover its published inputs".into(),
        )?;
        read_access::recovery_identity(&identity(&pointer)?, &signature)?;
        Ok(verified)
    }

    /// Source reads already hold the slot and original leases. An independent
    /// receiver may have its own enrolled readers, so honor them during replay.
    // verus-boundary 22b8e6c74145ba8a77cf4f5013c9e5c027637f62f18ca793b458202b62ef469e Bind bounded native reads, JSON fields and hashes to recovered_report_kind, local_publication, archive_slot_limit, inline_slot and pointer_reference.
    fn check_publication(
        &self,
        output: &Output,
        slot: &str,
        digest: &str,
        root: &Path,
        archived: bool,
    ) -> Result<(VerifiedSlot, Vec<String>), String> {
        use manifest::seal_policy::{
            archive_slot_limit, archived_or_local, inline_slot, local_publication,
            pointer_reference,
        };
        let read = |path: &str, limit| {
            archived_or_local(
                archived,
                || crate::units::read_bounded(root, path, limit),
                || super::retention_command::bounded_bytes(root, path, limit),
            )
        };
        let limit = 64 * 1024 * 1024;
        let raw = read(&output.path, limit)?;
        let report: Value = decode(&raw)?;
        let kind = release::recovered_report_kind(
            report["schema"].as_str(),
            None,
            report["retained_report"].as_str(),
            None,
            &output.path,
        );
        let request: crate::Request = serde_json::from_value(report["request"].clone())
            .map_err(|e| format!("archived check request: {e}"))?;
        let exit_code = output.outcome["exit_code"]
            .as_u64()
            .ok_or("archived check exit code")?;
        let originals =
            crate::scoped_report::archived_inputs(&report["publication"], slot, exit_code)?;
        local_publication(
            &sha256(&raw),
            digest,
            matches!(kind, 1 | 2),
            output.producer == "check-original"
                && !output.tree
                && output.length == Some(raw.len() as u64)
                && (kind != 1
                    || report["transport_failure"] == output.outcome["transport_failure"]),
            request.scope.is_some(),
            request.host_root == self.root,
            output.outcome["request_id"] == request.request_id,
        )?;
        let bound = archive_slot_limit(
            kind == 1,
            self.policy.max_bytes_per_round.min(limit),
            raw.len() as u64,
        )?;
        let pointer_raw = read(slot, bound)?;
        let slot_digest = archived_or_local(
            kind == 1,
            || {
                inline_slot(
                    &raw,
                    &pointer_raw,
                    exit_code,
                    report["response"]["status"].as_str(),
                    report["transport_failure"].is_string(),
                    report.get("response").is_some(),
                )
                .map(|()| digest.to_owned())
            },
            || {
                let reference: crate::units::ReportReference = decode(&pointer_raw)?;
                pointer_reference(
                    &reference.schema,
                    crate::units::REPORT_REFERENCE,
                    &reference.original.path,
                    &output.path,
                    &reference.original.sha256,
                    digest,
                )
                .map(|()| sha256(&pointer_raw))
            },
        )?;
        Ok((
            VerifiedSlot {
                digest: slot_digest,
                length: pointer_raw.len() as u64,
                inline: kind == 1,
            },
            originals,
        ))
    }

    // verus-boundary 2f37d06c54e5c4eae4ba3ba7b92b824a72ca8e63baf165c69cc3c392b3440fc5 Feeds observed entries, file identities and BTree set operations into nested check_rows, archived_entry, archive_payload and independent_archive.
    fn verified_archive_members<'a>(
        &self,
        ledger: &'a Ledger,
        slot: &ArchivedSlot,
        archive: &Path,
    ) -> Result<BTreeSet<&'a str>, String> {
        use manifest::seal_policy::{
            archive_payload, archived_content, archived_entry, check_rows, independent_archive,
            sealed_input,
        };
        let initial = (
            BTreeSet::new(),
            BTreeSet::from([slot.identity.clone()]),
            BTreeSet::from([identity(&no_symlink_parents(archive, &slot.path)?)?]),
        );
        let (members, source_ids, archived_ids) =
            check_rows(&ledger.outputs, initial, |sets, member| {
                sealed_input(
                    &member.phase,
                    member.manifest.sealed,
                    member.manifest.entries.len(),
                    || format!("unsealed report input: {}", member.path),
                )?;
                check_rows(
                    &member.manifest.entries,
                    sets,
                    |(mut members, mut source_ids, mut archived_ids), entry| {
                        let source = manifest::observe(&self.root, &entry.path)?;
                        let copy = manifest::observe(archive, &entry.path)?;
                        archived_entry(
                            entry,
                            &source,
                            &copy,
                            &slot.path,
                            source.identity.ends_with(":file"),
                            copy.identity.ends_with(":file"),
                            || members.insert(entry.path.as_str()),
                            || format!("archived entry identity/type differs: {}", entry.path),
                        )?;
                        archive_payload(entry, || {
                            let path = no_symlink_parents(&self.root, &entry.path)?;
                            let archived = no_symlink_parents(archive, &entry.path)?;
                            archived_content(
                                crate::file_identity(&path)?,
                                crate::file_identity(&archived)?,
                                &source.stamp,
                                &copy.stamp,
                                || Ok(manifest::observe(&self.root, &entry.path)?.stamp),
                                || Ok(manifest::observe(archive, &entry.path)?.stamp),
                                || format!("archived file content changed: {}", entry.path),
                            )?;
                            source_ids.insert(source.identity);
                            archived_ids.insert(copy.identity);
                            Ok(())
                        })?;
                        Ok((members, source_ids, archived_ids))
                    },
                )
            })?;
        independent_archive(source_ids.is_disjoint(&archived_ids))?;
        Ok(members)
    }
    /// Edges are not roots. Released historical cycles can be reclaimed.
    // verus-boundary 0b258a85f31e1869ed0a45a11893faeaef02ed016805a4e49a7b9fdfaa800e41 Supplies ledger rows to require_targets, additions and admit_edges, then persists the active source.
    pub fn dependencies(&self, id: &str, references: &[String]) -> Result<(), String> {
        let gate = self.addressed_gate(
            &[references, &[id.into()]].concat(),
            &[],
            &[],
            None,
            false,
            true,
        )?;
        let mut l = self.load(&gate)?;
        use manifest::seal_policy::{
            active_index, additions, admit_edges, dependency_capacity, locate, require_targets,
        };
        dependency_capacity(references.len(), self.policy.max_related_outputs)?;
        require_targets(
            references,
            |target| active_index(&l.outputs, target, |o| (&o.id, &o.phase)).is_some(),
            |_| "unavailable output dependency".to_string(),
        )?;
        let existing =
            locate(&l.outputs, id, |o| o.id.as_str()).ok_or("output unavailable/disposing")?;
        let added = additions(references, &existing.references);
        admit_edges(added, id, |ids| self.admit(&l, ids))?;
        let pos = active_index(&l.outputs, id, |o| (&o.id, &o.phase))
            .ok_or("output unavailable/disposing")?;
        l.outputs[pos].references = references.into();
        self.save(&l, &gate)
    }
    // verus-boundary 66a220f0ae55f571b5cd9b682f4d2120616daa0725aeb9ae711108da593681cc Borrow the native policy map entry for the exact producer key.
    pub fn terminal_limits(&self, producer: &str) -> Option<&TerminalLimits> {
        self.policy.terminal_limits.get(producer)
    }

    /// Observe the real path/object/consumer exclusion boundary in regressions.
    #[cfg(feature = "retention-test")]
    #[doc(hidden)]
    // verus-boundary 5c262340f172121d11b17946eea9beab22b1c0f7db29148efeedf7b04a30821b Pass the exact addressed gate result to after_observation, then invoke the original test observer and recheck that gate.
    pub fn metadata_observed(
        &self,
        path: &str,
        roles: &[String],
        observe: impl FnOnce(),
    ) -> Result<(), String> {
        release::after_observation(
            self.addressed_gate(&[], &[path.into()], roles, None, false, true),
            |gate| {
                observe();
                self.stable(&gate)
            },
        )
    }

    // verus-boundary 8151a28c9abfa1149a71cdd1c4da4655e0f8aaa65c1bd7c458382a808cc95135 Project the optional policy field and default duration into producer_keep.
    fn keep_seconds(&self, producer: &str) -> u64 {
        crate::verified_release::producer_keep(
            self.policy.keep_seconds,
            self.terminal_limits(producer)
                .map(|limits| limits.keep_seconds),
        )
    }

    // Explicit status/maintenance may enumerate this owner's existing addressed
    // records. Ordinary production never enumerates terminal history.
    // verus-boundary ffecdfdde4d7ebd83a4090ce98222d3e5ef100eff21a97ad4577b0e2e01ca517 Stream the native object namespace through inventory_producer, snapshot_available and snapshot_metadata, preserving the original producer projection and per-address observation errors.
    fn producer_snapshot(
        &self,
        producer: &str,
    ) -> Result<(Vec<OutputRecord>, bool, Vec<Value>), String> {
        inventory_producer(
            self.policy.producers.contains_key(producer),
            producer,
            || {
                let began = Instant::now();
                let mut outputs = Vec::new();
                let mut errors = Vec::new();
                let mut read_bytes = 0u64;
                let mut complete = true;
                for (n, entry) in fs::read_dir(self.directory.join("objects"))
                    .map_err(|e| e.to_string())?
                    .enumerate()
                {
                    if !snapshot_available(
                        n,
                        read_bytes,
                        self.policy.max_nodes_per_round,
                        self.policy.max_metadata_bytes_per_round,
                        self.policy.max_millis_per_round,
                        || began.elapsed().as_millis(),
                    ) {
                        complete = false;
                        break;
                    }
                    let entry = entry.map_err(|e| e.to_string())?;
                    let id = entry
                        .file_name()
                        .into_string()
                        .map_err(|_| "retention object address UTF8")?;
                    let record = self.object_directory(&id)?.join("record.json");
                    let observed = (|| {
                        snapshot_metadata(
                            &mut read_bytes,
                            fs::symlink_metadata(&record)
                                .map(|record| record.len())
                                .map_err(|e| e.to_string()),
                            self.policy.max_metadata_bytes_per_round,
                        )?;
                        let gate = self.addressed_gate(
                            std::slice::from_ref(&id),
                            &[],
                            &[],
                            None,
                            false,
                            false,
                        )?;
                        let ledger = self.load(&gate)?;
                        self.stable(&gate)?;
                        Ok::<_, String>(ledger.outputs.iter().find(|o| o.id == id).cloned())
                    })();
                    match observed {
                        Ok(Some(output)) if output.producer == producer => outputs.push(output),
                        Ok(_) => (),
                        Err(error) => {
                            complete = false;
                            errors.push(json!({"id":id,"error":error}));
                        }
                    }
                }
                Ok((outputs, complete, errors))
            },
        )
    }

    /// An exact unavailable path is deliberately ambiguous after retirement.
    /// Status never reconstructs success from missing bytes or process identity.
    // verus-boundary e89b3c253dd25834412e65d308351c2acfbb3a9fcd1b40b6a93fd49abe929470 Binds status_source and confirmed to the path gate and ledger. Projects status_member, status_bytes and availability into the JSON reply.
    pub fn producer_status(&self, producer: &str, path: Option<&str>) -> Result<Value, String> {
        let (outputs, complete, errors) = release::status_source(
            path,
            |p| {
                release::after_observation(crate::relative_path(p), |()| {
                    Ok(self.accepts(producer, p))
                })
            },
            |p| {
                let gate = self.addressed_gate(&[], &[p.into()], &[], None, false, false)?;
                let ledger = read_access::confirmed(self.load(&gate), |_| self.stable(&gate))?;
                let outputs = ledger
                    .outputs
                    .into_iter()
                    .filter(|o| release::status_member(&o.producer, &o.path, producer, p))
                    .collect();
                Ok((outputs, true, Vec::new()))
            },
            || self.producer_snapshot(producer),
        )?;
        let records: Vec<_> = outputs.iter().map(|o| json!({
            "id":o.id,"path":o.path,"identity":o.identity,"phase":o.phase,
            "outcome":o.outcome,"observed_return":o.observed_return,"sealed":o.manifest.sealed,"expires":o.expires,"lifetime":o.lifetime,
            "logical_bytes":release::status_bytes(o.manifest.sealed, o.manifest.bytes),
        })).collect();
        Ok(
            json!({"schema":"chrono-retained-producer-status/v1","producer":producer,
            "availability":release::availability(path.is_some(), records.len()),
            "records":records,"scope_complete":complete,"errors":errors,
            "terminal_limits":self.policy.terminal_limits.get(producer),"success_inferred":false}),
        )
    }

    /// One explicit, bounded maintenance action through the current custodian.
    /// Overflow only shortens terminal eligibility; ordinary guards still own
    /// whether any original can actually be removed.
    // verus-boundary 9e74862f0f8a47a057a8baa9fb652a6294c76fa146ec514d59f989af43b0b89d Supplies the system clock to after_observation before producer maintenance.
    pub fn maintain_producer(&self, producer: &str) -> Result<Value, String> {
        release::after_observation(now(), |at| self.maintain_producer_at(producer, at))
    }
    // verus-boundary 2c5e24b932b2ecd7f1bf8954221238fa740158d36bd5459365230548ca43ea0a Supplies registration lookup to registered_round and projects the selected producer's quota fields from the native report.
    pub fn maintain_producer_at(&self, producer: &str, observed: u64) -> Result<Value, String> {
        let round = release::registered_round(
            self.policy.producers.contains_key(producer),
            observed,
            |at| self.maintain_at(at),
        )?;
        let quota = &round["terminal_quotas"][producer];
        Ok(json!({"schema":"chrono-retained-producer-maintenance/v1",
            "quota_scope_complete":quota["scope_complete"],"quota_errors":quota["errors"],
            "quota_expired":quota["expired"],"round":round}))
    }
    // verus-boundary fea361d876606959e73902d86b53f397d62d55a693b6482ec93152a24e0500fa Supplies snapshot rows, sorting, clock and persistence to quota_order, quota_coverage, quota_sweep, charge_terminal and record_expiry. Formats the resulting IDs and errors.
    fn terminal_quota(&self, producer: &str, observed: u64) -> Result<Value, String> {
        let (mut outputs, complete, mut errors) = self.producer_snapshot(producer)?;
        outputs.sort_by(|a, b| {
            release::quota_order(a.expires, a.id.as_bytes(), b.expires, b.id.as_bytes())
        });
        let (complete, expired, failures) =
            release::quota_coverage(complete, self.terminal_limits(producer), |limits| {
                let began = Instant::now();
                let ((_, _, (expired, failures)), cutoff) = release::quota_sweep(
                    outputs.iter(),
                    outputs.len(),
                    (0, 0, (Vec::new(), Vec::new())),
                    self.policy.max_millis_per_round,
                    |mut rows| {
                        let next = rows.next();
                        (rows, next)
                    },
                    || began.elapsed().as_millis(),
                    |(count, bytes, state), output| {
                        let expired_count = state.0.len();
                        release::charge_terminal(
                            count,
                            bytes,
                            state,
                            &output.phase,
                            output.manifest.sealed,
                            output.manifest.bytes,
                            limits.max_count,
                            limits.max_bytes,
                            expired_count,
                            self.policy.max_nodes_per_round,
                            |(expired, failures)| {
                                release::record_expiry(
                                    self.expire_terminal_output(
                                        &output.id,
                                        &output.identity,
                                        observed,
                                    ),
                                    &output.id,
                                    expired,
                                    failures,
                                )
                            },
                        )
                    },
                );
                (cutoff.is_some(), expired, failures)
            });
        errors.extend(
            failures
                .into_iter()
                .map(|(id, error)| json!({"id":id,"error":error})),
        );
        Ok(json!({"scope_complete":complete,"errors":errors,"expired":expired}))
    }

    // verus-boundary dfd958c4b79dd4f2437bde16b53b207f1b2f253cb835caa536da67d3ec7a0c18 Projects the locked ledger through first_match and expiry_target and persists only the change requested by terminal_expiry and commit_expiry.
    fn expire_terminal_output(
        &self,
        id: &str,
        expected_identity: &str,
        observed: u64,
    ) -> Result<bool, String> {
        let gate =
            self.addressed_gate_scope(&[id.to_owned()], &[], &[], None, false, false, true)?;
        let mut ledger = self.load(&gate)?;
        let index = manifest::seal_policy::first_match(&ledger.outputs, |o| o.id == id);
        release::expiry_target(index, |i| {
            let current = &ledger.outputs[i];
            let plan = release::terminal_expiry(
                &current.phase,
                current.manifest.sealed,
                &current.identity,
                expected_identity,
                current.expires,
                observed,
            );
            release::commit_expiry(plan, |expires| {
                ledger.outputs[i].expires = expires;
                self.save(&ledger, &gate)
            })
        })
    }

    /// Ordinary entries coalesce concurrent reclamation without waiting behind
    /// another bounded pass. Publication still acquires authoritative admission.
    // verus-boundary 98a6eb0c98235bbd012e82939b59ddd9bf77a70218a7e67b253b35fd288d00af Supplies the system clock to after_observation for the global pass.
    pub fn maintain(&self) -> Result<Value, String> {
        release::after_observation(now(), |at| self.maintain_at(at))
    }
    /// Timestamp is a supplied observation for deterministic owner tests, not a live-user heuristic.
    // verus-boundary 5c8e4061459fe7e226c04cfd879eb26a7ae76effa5ac973d7105de6263d535bf Connects quota_round to the global partition traversal and serializes its paired result.
    pub fn maintain_at(&self, observed: u64) -> Result<Value, String> {
        let (mut round, quotas) =
            release::quota_round(self.terminal_quotas_at(observed), observed, |at, ids| {
                self.maintain_round(at, ids)
            })?;
        round["terminal_quotas"] = json!(quotas);
        Ok(round)
    }

    // verus-boundary e68036a97244e9008632cacbf16500026f9002abd4530cf27896934f7c52bd68 Supplies the ordered producer map, clock and JSON observations to quota_sweep, quota_result and quota_cutoff.
    fn terminal_quotas_at(&self, observed: u64) -> serde_json::Map<String, Value> {
        let began = Instant::now();
        let (quotas, cutoff) = release::quota_sweep(
            self.policy.terminal_limits.keys(),
            self.policy.terminal_limits.len(),
            serde_json::Map::new(),
            self.policy.max_millis_per_round,
            |mut keys| {
                let next = keys.next();
                (keys, next)
            },
            || began.elapsed().as_millis(),
            |mut quotas, producer| {
                let quota = release::quota_result(
                    self.terminal_quota(producer, observed),
                    |error| json!({"scope_complete":false,"expired":[],"errors":[error]}),
                );
                quotas.insert(producer.clone(), quota);
                quotas
            },
        );
        release::quota_cutoff(quotas, cutoff, |mut quotas, producer| {
            quotas.insert(producer.clone(), json!({"scope_complete":false,"expired":[],"errors":["quota observation deadline; scope unknown"]}));
            quotas
        })
    }
    /// Shared explicit selection bounds for migration and maintenance.
    // verus-boundary e4ddb82f71556ef4dd9abec0a476a543290df55c30b8f6ab64868ed700db2f47 Provides native record metadata to declared_originals, check_rows and original_file in caller order.
    fn validate_originals(&self, originals: &[String]) -> Result<(), String> {
        release::declared_originals(originals, self.policy.max_related_outputs, || {
            manifest::seal_policy::check_rows(originals, (), |(), id| {
                let path = self.object_directory(id)?.join("record.json");
                release::original_file(
                    fs::symlink_metadata(path)
                        .map(|m| m.is_file())
                        .map_err(|e| e.to_string()),
                )
            })
        })
    }
    /// A caller can name its actual remaining originals without re-enumerating
    /// unrelated diagnostic metadata. The same limits and dependency guards apply.
    // verus-boundary a95008efb61cf260fb9c6f00ccb75cc7874360156379d1962a457ed4e8df488a Supplies the clock observation to after_observation for the caller's original IDs.
    pub fn maintain_originals(&self, originals: &[String]) -> Result<Value, String> {
        release::after_observation(now(), |at| self.maintain_originals_at(originals, at))
    }
    /// Use the caller's time observation, as in maintain_at, for the same
    /// addressed maintenance without observing unrelated terminal quotas.
    // verus-boundary fdb4845437b94818c7966a6986825571fea1400565d22d51002a2ce388f61139 Binds the declaration result and actual ID slice to addressed_round before invoking partition maintenance.
    pub fn maintain_originals_at(
        &self,
        originals: &[String],
        observed: u64,
    ) -> Result<Value, String> {
        release::addressed_round(
            originals,
            observed,
            self.validate_originals(originals),
            |at, ids| self.maintain_round(at, ids),
        )
    }
    /// Exercise the same addressed round after its preparation time has elapsed.
    #[cfg(feature = "retention-test")]
    #[doc(hidden)]
    // verus-boundary 9d10add60dc86776b5f1852ab1182a3c0999722e20a60384b420b9df7e2f651c Forward the exact original ID and caller time with the original policy's elapsed-millisecond observation to maintain_originals_with_elapsed_at.
    pub fn maintain_late_original_at(&self, id: &str, observed: u64) -> Result<Value, String> {
        self.maintain_originals_with_elapsed_at(
            &[id.to_owned()],
            observed,
            Duration::from_millis(self.policy.max_millis_per_round),
        )
    }
    /// Supply a fixed elapsed observation throughout the actual addressed round.
    #[cfg(feature = "retention-test")]
    #[doc(hidden)]
    // verus-boundary 5b188e758e25c17be41671bc82a6a31b9612b13ac7f736787cac7288964aeee7 Connects the clock observation to after_observation for the fixed elapsed-time test adapter.
    pub fn maintain_originals_with_elapsed(
        &self,
        originals: &[String],
        elapsed: Duration,
    ) -> Result<Value, String> {
        release::after_observation(now(), |at| {
            self.maintain_originals_with_elapsed_at(originals, at, elapsed)
        })
    }
    #[cfg(feature = "retention-test")]
    // verus-boundary 2e3fbd369be7dfae852ff98f8c26598cae930f683cba856220d182c6a7f58963 Binds the same addressed_round check to the fixed-clock partition adapter.
    fn maintain_originals_with_elapsed_at(
        &self,
        originals: &[String],
        observed: u64,
        elapsed: Duration,
    ) -> Result<Value, String> {
        release::addressed_round(
            originals,
            observed,
            self.validate_originals(originals),
            |at, ids| self.fixed_round_at(at, ids, elapsed),
        )
    }
    /// Exercise global discovery at a fixed point in the round's time budget.
    #[cfg(feature = "retention-test")]
    #[doc(hidden)]
    // verus-boundary 147e24979b1d0d5beecf9d3bed1cb57d85917c9f3877e2c684759ea061d01570 Forward the original observed and elapsed times without a selected original slice to fixed_round_at.
    pub fn maintain_with_elapsed_at(
        &self,
        observed: u64,
        elapsed: Duration,
    ) -> Result<Value, String> {
        self.fixed_round_at(observed, None, elapsed)
    }
    #[cfg(feature = "retention-test")]
    // verus-boundary 1d25fcf05256653ae2fec04f851c047e647e07e5de4f0529453af62e16636726 Use the owning round budget and supply the caller's fixed native duration and original slice to partition_round.
    fn fixed_round_at(
        &self,
        observed: u64,
        originals: Option<&[String]>,
        elapsed: Duration,
    ) -> Result<Value, String> {
        self.with_round_budget(|| {
            self.round_began.set(Some(RoundClock::Fixed(elapsed)));
            self.partition_round(observed, originals)
        })
    }
    // verus-boundary 86a86de9c4daaafca80d7836e4ff6b89ce412a903fb235e22d78525bd89cdaaf Forward the original observed time and original selection through with_round_budget to partition_round.
    fn maintain_round(&self, observed: u64, originals: Option<&[String]>) -> Result<Value, String> {
        self.with_round_budget(|| self.partition_round(observed, originals))
    }

    // verus-boundary 13139268fd749abedab1307c848e31e9242e75f514218b2ffef05b318b823dc0 Bind the original metadata and node budgets, native monotonic clock, action and clearing of all four round cells to budgeted_round.
    fn with_round_budget<T>(
        &self,
        action: impl FnOnce() -> Result<T, String>,
    ) -> Result<T, String> {
        budgeted_round(
            self.policy.max_metadata_bytes_per_round,
            self.policy.max_nodes_per_round,
            |metadata, nodes| {
                self.round_metadata.set(Some(metadata));
                self.round_began.set(Some(RoundClock::start()));
                self.round_node_limit.set(Some(nodes));
            },
            action,
            || {
                self.round_node_limit.set(None);
                self.round_began.set(None);
                self.round_metadata.set(None);
                self.round_verified_left.set(None);
            },
        )
    }
    /// Under admission exclusion, only reverse-reachable outputs can still
    /// consume this original. Keep their exclusive capabilities through the
    /// physical effect; an unknown or live consumer preserves the candidate.
    fn exclude_consumers(
        &self,
        l: &Ledger,
        id: &str,
        consumers: &BTreeMap<String, Vec<String>>,
        began: RoundClock,
    ) -> Result<Vec<Lease>, String> {
        let mut seen = BTreeSet::from([id.to_owned()]);
        let mut pending = consumers.get(id).cloned().unwrap_or_default();
        let mut leases = Vec::new();
        while let Some(consumer) = pending.pop() {
            if !seen.insert(consumer.clone()) {
                continue;
            }
            let Some(output) = l.outputs.iter().find(|o| o.id == consumer) else {
                continue; // This consumer was already retired in the current round.
            };
            if began.elapsed().as_millis() >= self.policy.max_millis_per_round as u128 {
                return Err("bounded consumer exclusion; original preserved".into());
            }
            let lease = Lease::acquire(
                &self.directory.join(&output.lease),
                Some(&output.lease_id),
                false,
                true,
                None,
            )?
            .ok_or("live producer/consumer descendants")?;
            leases.push(lease);
            pending.extend(consumers.get(&consumer).into_iter().flatten().cloned());
        }
        Ok(leases)
    }
    // verus-boundary 3c7cea81d2b1350eac6698d08c66c8b3752a44a6be9973ccb3449c876e633dd0 Bind the original excluding directory lease and native capability presence to retire_undeclared or retire_declared, the exact owner lease, durable retirement and original declaration disposal.
    fn retire_transaction(&self, key: &str) -> Result<bool, String> {
        let directory = no_symlink_parents(&self.directory, &format!("transaction-gates/{key}"))?;
        fs::create_dir_all(&directory).map_err(|e| e.to_string())?;
        let Some(gate) = crate::ownership::DirectoryLease::acquire_local(&directory, true, None)?
        else {
            return Ok(false);
        };
        let (name, record) = self.transaction(key)?;
        let path = self.directory.join(key);
        let capability = match fs::symlink_metadata(&path) {
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(false),
            Err(error) => Err(error.to_string()),
            Ok(_) => Ok(true),
        };
        let Some(record) = record else {
            return retire_undeclared(key, capability, || {
                self.stable(&gate)?;
                fs::remove_dir(&directory)
                    .map(|()| true)
                    .map_err(|e| e.to_string())
            });
        };
        let declaration = self.directory.join(&name);
        retire_declared(
            record,
            capability,
            |record| {
                let (expected, _) = transaction_lease(&record.lease_id);
                Lease::acquire(&path, expected, false, true, None)
            },
            |mut record, owner| {
                record.lease_id = owner.id().into();
                record.phase = "retiring".into();
                self.stable(&gate)?;
                let bytes = serde_json::to_vec(&record).map_err(|e| e.to_string())?;
                self.charge_metadata(bytes.len() as u64)?;
                write(&declaration, &bytes)?;
                crate::artifact_disposal::dispose_entry(
                    &self.directory,
                    key,
                    &identity(&path)?,
                    || {
                        self.stable(&gate)?;
                        owner.stable()
                    },
                )
            },
            || {
                crate::artifact_disposal::dispose_entry(
                    &self.directory,
                    &name,
                    &identity(&declaration)?,
                    || self.stable(&gate),
                )?;
                fs::remove_dir(&directory)
                    .map(|()| true)
                    .map_err(|e| e.to_string())
            },
        )
    }
    fn maintain_locked(
        &self,
        observed: u64,
        gate: &Gate,
        admitted: Option<&str>,
    ) -> Result<Value, String> {
        let began = self.round_began.get().unwrap_or_else(RoundClock::start);
        let entered_micros = began.elapsed().as_micros() as u64;
        let mut l = self.load(&gate)?;
        let loaded_micros = began.elapsed().as_micros() as u64;
        let mut metadata_steps = 0usize;
        let mut accounting_errors = Vec::new();
        // Recover only explicit reservations; never discover unknown files by scanning.
        for index in 0..l.outputs.len() {
            if !gate.maintains_output(&l.outputs[index].id) {
                continue;
            }
            if metadata_steps
                >= self
                    .round_node_limit
                    .get()
                    .unwrap_or(self.policy.max_nodes_per_round)
                || !self.metadata_room()
                || began.elapsed().as_millis() >= self.policy.max_millis_per_round as u128
            {
                break;
            }
            if l.outputs[index].phase == "reserving" {
                metadata_steps += 1;
                let path = self.directory.join(&l.outputs[index].lease);
                if let Some(capability) = Lease::acquire(&path, None, true, true, None)? {
                    l.outputs[index].lease_id = capability.id().into();
                    l.outputs[index].phase =
                        reservation_phase(l.outputs[index].creation.is_some()).into();
                    self.save(&l, &gate)?;
                }
            }
            if l.outputs[index].phase == "creating"
                && !domain_recovery_rooted(&l, &l.outputs[index])
                && metadata_steps
                    < self
                        .round_node_limit
                        .get()
                        .unwrap_or(self.policy.max_nodes_per_round)
                && self.metadata_room()
                && began.elapsed().as_millis() < self.policy.max_millis_per_round as u128
            {
                let output = l.outputs[index].clone();
                if let Ok(Some(owner)) = Lease::acquire(
                    &self.directory.join(&output.lease),
                    Some(&output.lease_id),
                    false,
                    true,
                    None,
                ) {
                    metadata_steps += 1;
                    match self.recover_creation(&mut l.outputs[index], &gate, &owner) {
                        Ok(()) => self.save(&l, &gate)?,
                        Err(error) => {
                            accounting_errors.push(json!({"id":output.id,"reason":error}))
                        }
                    }
                }
            }
        }
        while metadata_steps
            < self
                .round_node_limit
                .get()
                .unwrap_or(self.policy.max_nodes_per_round)
            && !l.retired_leases.is_empty()
            && self.metadata_room()
            && began.elapsed().as_millis() < self.policy.max_millis_per_round as u128
        {
            metadata_steps += 1;
            let pending = l.retired_leases[0].clone();
            let path = self.directory.join(&pending.path);
            match fs::symlink_metadata(&path) {
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
                Err(e) => return Err(e.to_string()),
                Ok(_) => crate::artifact_disposal::dispose_entry(
                    &self.directory,
                    &pending.path,
                    &pending.identity,
                    || self.stable(gate),
                )?,
            }
            l.retired_leases.remove(0);
            self.save(&l, &gate)?;
        }
        // Accounting is independent of retirement eligibility: a current root
        // may retain a sealed output, but must not defer byte accounting forever.
        // Legacy entries reserve the policy ceiling until this bounded pass seals them.
        let account_order: Vec<_> = (0..l.outputs.len())
            .map(|n| (l.cursor + n) % l.outputs.len().max(1))
            .collect();
        for index in account_order {
            if !gate.maintains_output(&l.outputs[index].id) {
                continue;
            }
            if !self.metadata_room()
                || metadata_steps
                    >= self
                        .round_node_limit
                        .get()
                        .unwrap_or(self.policy.max_nodes_per_round)
                || began.elapsed().as_millis() >= self.policy.max_millis_per_round as u128
            {
                break;
            }
            if l.outputs[index].manifest.sealed
                || domain_recovery_rooted(&l, &l.outputs[index])
                || l.outputs[index].overflow_disposal
                || matches!(l.outputs[index].phase.as_str(), "reserving" | "creating")
            {
                continue;
            }
            let output = l.outputs[index].clone();
            let Ok(Some(_owner)) = Lease::acquire(
                &self.directory.join(&output.lease),
                Some(&output.lease_id),
                false,
                true,
                None,
            ) else {
                continue;
            };
            // A publishing producer which vanished retains its unknown original outcome.
            if l.outputs[index].phase == "publishing" {
                l.outputs[index].outcome = json!({"original":output.outcome,"publication":"interrupted","completion":"not-established"});
                l.outputs[index].phase = "sealing".into();
            }
            while self.metadata_room()
                && !l.outputs[index].manifest.sealed
                && metadata_steps
                    < self
                        .round_node_limit
                        .get()
                        .unwrap_or(self.policy.max_nodes_per_round)
                && began.elapsed().as_millis() < self.policy.max_millis_per_round as u128
            {
                metadata_steps += 1;
                if let Err(error) = l.outputs[index].manifest.step(
                    &self.root,
                    &output.path,
                    self.policy.max_manifest_nodes,
                ) {
                    accounting_errors.push(json!({"id":output.id,"reason":error.into_message()}));
                    break;
                }
                if l.outputs[index].manifest.sealed {
                    l.outputs[index].reserved_bytes = l.outputs[index].manifest.bytes;
                    if crate::verified_release::resumed_seal(
                        l.outputs[index].phase == "sealing",
                        l.outputs[index].manifest.sealed,
                        l.outputs[index].outcome["completion"] == "not-established",
                    ) {
                        l.outputs[index].phase = "released".into();
                    }
                }
                self.save(&l, &gate)?;
            }
            l.cursor = (index + 1) % l.outputs.len().max(1);
        }
        let mut rooted = BTreeSet::new();
        let mut protection_reasons = BTreeMap::new();
        let mut pending: Vec<_> = l.roots.values().flatten().cloned().collect();
        for id in gate.retained_dependencies() {
            pending.push(id.clone());
            protection_reasons.insert(id.clone(), "original outside this retirement target".into());
        }
        for o in &l.outputs {
            if matches!(o.phase.as_str(), "reserving" | "creating") {
                pending.push(o.id.clone());
            }
            // A finite window retains bytes that still exist; it cannot turn an
            // already removed successful fixture into permanent metadata.
            if o.expires > observed {
                let absent = matches!(fs::symlink_metadata(self.root.join(&o.path)),Err(ref e) if e.kind()==std::io::ErrorKind::NotFound);
                if !absent {
                    protection_reasons.insert(o.id.clone(), "retention window".to_string());
                    pending.push(o.id.clone());
                }
            }
        }
        while let Some(id) = pending.pop() {
            if rooted.insert(id.clone()) {
                if let Some(o) = l.outputs.iter().find(|o| o.id == id) {
                    pending.extend(o.references.clone());
                }
            }
        }
        let mut nodes = metadata_steps;
        let mut bytes = 0u64;
        let mut verified_bytes = 0u64;
        let mut protected = vec![];
        let mut disposed = vec![];
        let count = l.outputs.len();
        let start = if count == 0 { 0 } else { l.cursor % count };
        // Retire an unrooted report before the originals it references. This
        // spends a bounded round on retiring the consumer first and prevents
        // an obsolete report from outliving reclaimed inputs. Continue partial
        // disposal before opening new candidates, and prefer independent
        // continuations so a dependency closure cannot consume the whole
        // admission window. Stable sorting preserves the durable cursor among
        // peers; cycles remain reclaimable.
        let mut consumers: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for output in &l.outputs {
            for original in &output.references {
                consumers
                    .entry(original.clone())
                    .or_default()
                    .push(output.id.clone());
            }
        }
        // Compute priorities from each existing output once. Looking up the
        // output inside every comparison makes preparation quadratic and can
        // exhaust a bounded round before any retirement is attempted.
        let mut order: Vec<_> = (0..count)
            .map(|n| {
                let output = &l.outputs[(start + n) % count];
                let has_consumers = consumers.contains_key(&output.id);
                (
                    output.id.clone(),
                    (
                        output.phase != "disposing",
                        has_consumers || !output.references.is_empty(),
                        has_consumers,
                    ),
                )
            })
            .collect();
        order.sort_by_key(|(_, priority)| *priority);
        let prepared_micros = began.elapsed().as_micros() as u64;
        let node_limit = self
            .round_node_limit
            .get()
            .unwrap_or(self.policy.max_nodes_per_round);
        // One node selects the object and another processes its sealed member.
        // An already-spent node or byte allowance cannot authorize the step.
        for (id, _) in order {
            let admitted_member =
                admitted == Some(id.as_str()) && node_limit.saturating_sub(nodes) >= 2;
            let metadata_room = self.metadata_room();
            let elapsed = began.elapsed();
            if let Some(reason) = crate::verified_release::retirement_deferral(
                metadata_room,
                nodes,
                node_limit,
                elapsed.as_millis(),
                self.policy.max_millis_per_round,
                admitted_member,
            ) {
                protected.push(json!({
                    "id": id,
                    "reason": reason,
                    "budget": {
                        "metadata_room": metadata_room,
                        "nodes_used": nodes,
                        "node_limit": node_limit,
                        "time_limit_millis": self.policy.max_millis_per_round,
                        "entered_micros": entered_micros,
                        "loaded_micros": loaded_micros,
                        "prepared_micros": prepared_micros,
                        "elapsed_micros": elapsed.as_micros() as u64
                    }
                }));
                break;
            }
            let i = l
                .outputs
                .iter()
                .position(|o| o.id == id)
                .ok_or("output disappeared")?;
            l.cursor = (i + 1) % count.max(1);
            if rooted.contains(&id) {
                let mut protection = json!({"id":id,"reason":protection_reasons.get(&id).map(String::as_str).unwrap_or("current consumer/reference closure")});
                if let Some(window) = &l.outputs[i].lifetime {
                    if observed >= window.deadline {
                        protection["deadline_missed"] = json!(true);
                        protection["deadline"] = json!(window.deadline);
                    }
                }
                protected.push(protection);
                continue;
            }
            nodes += 1;
            let o = l.outputs[i].clone();
            let lease_path = self.directory.join(&o.lease);
            let lease = match Lease::acquire(&lease_path, Some(&o.lease_id), false, true, None) {
                Ok(Some(v)) => v,
                Ok(None) => {
                    protected.push(json!({"id":id,"reason":"live producer/consumer descendants"}));
                    continue;
                }
                Err(e) => {
                    protected.push(json!({"id":id,"reason":e}));
                    continue;
                }
            };
            let consumer_leases = match self.exclude_consumers(&l, &id, &consumers, began) {
                Ok(leases) => leases,
                Err(error) => {
                    protected.push(json!({"id":id,"reason":error}));
                    continue;
                }
            };
            let selected_at_node = nodes;
            let mut disposal_fact = "verified-absent";
            let effect = (|| -> Result<bool, String> {
                let root = no_symlink_parents(&self.root, &o.path)?;
                match fs::symlink_metadata(&root) {
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                        disposal_fact = crate::verified_release::absent_disposal_fact(&o.phase);
                        return Ok(true);
                    }
                    Err(e) => return Err(e.to_string()),
                    Ok(_) => (),
                }
                if !gate.excludes_path(&o.path) {
                    return Err("retiring report path reappeared; preserve replacement".into());
                }
                if identity(&root)? != o.identity {
                    return Err("output identity changed; preserve replacement".into());
                }
                if l.outputs[i].phase == "publishing" {
                    l.outputs[i].outcome = json!({"original":o.outcome,"publication":"interrupted","completion":"not-established"});
                    l.outputs[i].phase = "sealing".into();
                }
                while self.metadata_room()
                    && !l.outputs[i].manifest.sealed
                    && !l.outputs[i].overflow_disposal
                    && nodes
                        < self
                            .round_node_limit
                            .get()
                            .unwrap_or(self.policy.max_nodes_per_round)
                    && began.elapsed().as_millis() < self.policy.max_millis_per_round as u128
                {
                    nodes += 1;
                    let step = l.outputs[i].manifest.step(
                        &self.root,
                        &o.path,
                        self.policy.max_manifest_nodes,
                    );
                    if manifest::seal_policy::persist_seal(
                        step,
                        o.tree,
                        &mut l,
                        |ledger| self.save(ledger, &gate),
                        |ledger| {
                            ledger.outputs[i].overflow_disposal = true;
                            ledger.outputs[i].phase = "disposing".into();
                            self.save(ledger, &gate)
                        },
                    )? {
                        break;
                    }
                }
                if l.outputs[i].overflow_disposal {
                    while self.metadata_room()
                        && nodes
                            < self
                                .round_node_limit
                                .get()
                                .unwrap_or(self.policy.max_nodes_per_round)
                        && began.elapsed().as_millis() < self.policy.max_millis_per_round as u128
                    {
                        nodes += 1;
                        if l.outputs[i].stack.is_empty() {
                            let entry = manifest::observe(&self.root, &o.path)?;
                            l.outputs[i].stack.push(Node {
                                path: o.path.clone(),
                                identity: o.identity.clone(),
                                entry: Some(entry),
                            });
                            self.save(&l, &gate)?;
                        }
                        let pending = l.outputs[i]
                            .stack
                            .last()
                            .cloned()
                            .ok_or("overflow disposal cursor")?;
                        let physical =
                            crate::artifact_disposal::entry_path(&self.root, &pending.path)?;
                        match fs::symlink_metadata(&physical) {
                            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                                l.outputs[i].stack.pop();
                                self.save(&l, &gate)?;
                                if pending.path == o.path {
                                    return Ok(true);
                                }
                                continue;
                            }
                            Err(e) => return Err(e.to_string()),
                            Ok(_) => (),
                        }
                        if identity(&physical)? != pending.identity {
                            return Err(
                                "overflow descendant identity changed; preserve replacement".into(),
                            );
                        }
                        let entry = pending
                            .entry
                            .as_ref()
                            .ok_or("overflow cursor lacks original entry")?;
                        Manifest::validate_for_disposal(entry, &self.root, o.batch_directory)?;
                        if let Some(known) = l.outputs[i]
                            .manifest
                            .entries
                            .iter()
                            .find(|e| e.path == pending.path)
                        {
                            Manifest::validate_for_disposal(known, &self.root, o.batch_directory)?;
                        }
                        if entry.directory {
                            if let Some(child) =
                                fs::read_dir(&physical).map_err(|e| e.to_string())?.next()
                            {
                                if l.outputs[i].stack.len() >= 128 {
                                    return Err(
                                        "overflow disposal depth capacity; preserve remainder"
                                            .into(),
                                    );
                                }
                                let name = child
                                    .map_err(|e| e.to_string())?
                                    .file_name()
                                    .into_string()
                                    .map_err(|_| "overflow path UTF8")?;
                                let child = manifest::observe(
                                    &self.root,
                                    &format!("{}/{name}", pending.path),
                                )?;
                                l.outputs[i].stack.push(Node {
                                    path: child.path.clone(),
                                    identity: child.identity.clone(),
                                    entry: Some(child),
                                });
                                self.save(&l, &gate)?;
                                continue;
                            }
                        }
                        crate::artifact_disposal::dispose_entry(
                            &self.root,
                            &pending.path,
                            &pending.identity,
                            || {
                                self.stable(gate)?;
                                lease.stable()?;
                                for consumer in &consumer_leases {
                                    consumer.stable()?;
                                }
                                crate::artifact_disposal::source_safe(&self.root, &o.path)?;
                                if identity(&root)? != o.identity {
                                    return Err("output changed before overflow disposal".into());
                                }
                                Manifest::validate_for_disposal(
                                    entry,
                                    &self.root,
                                    o.batch_directory,
                                )
                            },
                        )?;
                        bytes = bytes.saturating_add(entry.bytes);
                        l.outputs[i].removed_logical_bytes = l.outputs[i]
                            .removed_logical_bytes
                            .saturating_add(entry.bytes);
                        l.outputs[i].reserved_bytes =
                            l.outputs[i].reserved_bytes.saturating_sub(entry.bytes);
                        l.outputs[i]
                            .manifest
                            .entries
                            .retain(|e| e.path != pending.path);
                        l.outputs[i].stack.pop();
                        self.save(&l, &gate)?;
                        if pending.path == o.path {
                            return Ok(true);
                        }
                    }
                    return Ok(false);
                }
                if !l.outputs[i].manifest.sealed {
                    return Ok(false);
                }
                l.outputs[i].reserved_bytes = l.outputs[i]
                    .manifest
                    .bytes
                    .saturating_sub(l.outputs[i].removed_logical_bytes);
                let mut first_member = admitted_member;
                let mut entered_disposal = l.outputs[i].phase != "disposing";
                l.outputs[i].phase = "disposing".into();
                while self.metadata_room()
                    && nodes
                        < self
                            .round_node_limit
                            .get()
                            .unwrap_or(self.policy.max_nodes_per_round)
                    && crate::verified_release::retirement_time_available(
                        first_member,
                        began.elapsed().as_millis(),
                        self.policy.max_millis_per_round,
                    )
                {
                    first_member = false;
                    let Some(entry) = l.outputs[i].manifest.entries.last().cloned() else {
                        return Ok(true);
                    };
                    nodes += 1;
                    // 先在预算内接纳这一步，再持久保存意图并执行同一步。
                    // 保存本身耗尽时间片时，不能让已接纳的动作永远只有意图。
                    if entered_disposal {
                        self.save(&l, &gate)?;
                        entered_disposal = false;
                    }
                    let path = crate::artifact_disposal::entry_path(&self.root, &entry.path)?;
                    match fs::symlink_metadata(&path) {
                        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                            l.outputs[i].manifest.entries.pop();
                            crate::verified_release::checkpoint_disposal(
                                (),
                                o.tree,
                                l.outputs[i].manifest.entries.len(),
                                &|()| ((), self.save(&l, &gate)),
                            )
                            .1?;
                            continue;
                        }
                        Err(e) => return Err(e.to_string()),
                        Ok(_) => (),
                    }
                    Manifest::validate_for_disposal(&entry, &self.root, o.batch_directory)?;
                    if !o.tree
                        && o.sha256.is_some()
                        && entry.bytes <= self.policy.max_bytes_per_round
                        && entry.bytes
                            > self
                                .round_verified_left
                                .get()
                                .unwrap_or(self.policy.max_bytes_per_round)
                                .saturating_sub(verified_bytes)
                    {
                        return Err(
                            "output exceeds remaining round byte bound; preserve remainder".into(),
                        );
                    }
                    if !o.tree
                        && o.sha256.is_some()
                        && entry.bytes <= self.policy.max_bytes_per_round
                    {
                        verified_bytes += entry.bytes;
                        if let Some(expected) = &o.sha256 {
                            if crate::file_identity(&path)?
                                != (expected.clone(), o.length.ok_or("output length")?)
                            {
                                return Err("original output content changed".into());
                            }
                        }
                    }
                    crate::artifact_disposal::dispose_entry(
                        &self.root,
                        &entry.path,
                        &entry.identity,
                        || {
                            self.stable(gate)?;
                            lease.stable()?;
                            for consumer in &consumer_leases {
                                consumer.stable()?;
                            }
                            crate::artifact_disposal::source_safe(&self.root, &o.path)?;
                            Manifest::validate_for_disposal(&entry, &self.root, o.batch_directory)?;
                            if identity(&root)? != o.identity {
                                return Err("output changed before disposal".into());
                            }
                            Ok(())
                        },
                    )?;
                    bytes = bytes.saturating_add(entry.bytes);
                    l.outputs[i].removed_logical_bytes = l.outputs[i]
                        .removed_logical_bytes
                        .saturating_add(entry.bytes);
                    l.outputs[i].reserved_bytes =
                        l.outputs[i].reserved_bytes.saturating_sub(entry.bytes);
                    l.outputs[i].manifest.entries.pop();
                    // 已持久的 disposing 意图可恢复缺失项。部分树游标逐步保存；
                    // 最后一项交给下面的终态／引用脱离保存，避免重复落盘空清单。
                    crate::verified_release::checkpoint_disposal(
                        (),
                        o.tree,
                        l.outputs[i].manifest.entries.len(),
                        &|()| ((), self.save(&l, &gate)),
                    )
                    .1?;
                }
                Ok(l.outputs[i].manifest.entries.is_empty())
            })();
            match effect {
                Ok(true) => {
                    if gate.retiring_report(&id) {
                        // The report can no longer be consumed. Keep its
                        // existing disposing declaration until every outgoing
                        // edge is detached, so interruption never leaves an
                        // original with an unavailable reverse-reference owner.
                        l.outputs[i].phase = "disposing".into();
                        l.outputs[i].manifest.entries.clear();
                        l.outputs[i].reserved_bytes = 0;
                        if !l.outputs[i].references.is_empty()
                            && nodes
                                < self
                                    .round_node_limit
                                    .get()
                                    .unwrap_or(self.policy.max_nodes_per_round)
                            && self.metadata_room()
                            && crate::verified_release::retirement_time_available(
                                admitted_member && nodes == selected_at_node,
                                began.elapsed().as_millis(),
                                self.policy.max_millis_per_round,
                            )
                        {
                            nodes += 1;
                            l.outputs[i]
                                .references
                                .retain(|target| !gate.retained_dependencies().contains(target));
                        }
                        if !l.outputs[i].references.is_empty() {
                            self.save(&l, &gate)?;
                            protected.push(json!({"id":id,"reason":"report bytes absent; bounded reference detachment resumes on ordinary entry"}));
                            continue;
                        }
                        if !gate.excludes_path(&o.path) {
                            self.save(&l, &gate)?;
                            protected.push(json!({"id":id,"reason":"report edges detached; final retirement requires path exclusion"}));
                            continue;
                        }
                    }
                    let o = Arc::unwrap_or_clone(l.outputs.remove(i).value);
                    let summary = json!({"id":o.id,"producer":o.producer,"path":o.path,"identity":o.identity,"sha256":o.sha256,"original_outcome":o.outcome,"observed_return":o.observed_return,"original":disposal_fact,"removed_logical_bytes":o.removed_logical_bytes,"physical_bytes_reclaimed":null,"large_original_recheck":if o.length.is_some_and(|n|n>self.policy.max_bytes_per_round) {"sealed-identity-and-content-stamp; digest-not-reread"} else {"not-applicable"}});
                    disposed.push(summary.clone());
                    l.summaries.push(summary);
                    let excess = l.summaries.len().saturating_sub(self.policy.max_summaries);
                    l.summaries.drain(..excess);
                    for output in &mut l.outputs {
                        output.references.retain(|r| r != &id);
                    }
                    l.retired_leases.push(Node {
                        path: o.lease,
                        identity: identity(&lease_path)?,
                        entry: None,
                    });
                    self.save(&l, &gate)?;
                    drop(lease);
                    // The explicit retirement queue survives interruption at either side
                    // of unlink. Its size participates in admission capacity.
                    if nodes
                        < self
                            .round_node_limit
                            .get()
                            .unwrap_or(self.policy.max_nodes_per_round)
                    {
                        nodes += 1;
                        crate::artifact_disposal::dispose_entry(
                            &self.directory,
                            &l.retired_leases.last().ok_or("retirement pending")?.path,
                            &l.retired_leases.last().unwrap().identity,
                            || self.stable(gate),
                        )?;
                        l.retired_leases.pop();
                        self.save(&l, &gate)?;
                    }
                }
                Ok(false) => protected.push(
                    json!({"id":id,"reason":"bounded partial disposal; resumes on ordinary entry"}),
                ),
                Err(error) => protected.push(json!({"id":id,"reason":error})),
            }
        }
        let disposal_finished_micros = began.elapsed().as_micros() as u64;
        self.save(&l, &gate)?;
        let saved_micros = began.elapsed().as_micros() as u64;
        let result = json!({"nodes":nodes,"metadata_inventory_entries":count,"accounting_errors":accounting_errors,"metadata_graph_edges":l.outputs.iter().map(|o|o.references.len()).sum::<usize>(),"removed_logical_bytes":bytes,"verified_bytes":verified_bytes,"protected":protected,"disposed":disposed});
        // Emit after bounded work: sink IO must not consume its disposal window.
        // Every checkpoint uses the same owning round's start, including gates.
        tracing::debug!(
            event_id = "retention.round.component",
            host = %self.root.display(),
            entered_micros,
            loaded_micros,
            prepared_micros,
            disposal_finished_micros,
            saved_micros,
            outputs = count,
            nodes,
            removed_logical_bytes = bytes,
            max_millis_per_round = self.policy.max_millis_per_round,
            "bounded retention component returned"
        );
        Ok(result)
    }

    // verus-boundary 68c0f118a24b8036914ddd0e6f49d33a76115866acc33dca99368c76bd0e1106 Project the held leases, inode observations and NotFound into creation_parent, creation_destination and at_destination. Supply disposal status and the interrupted JSON to finish_creation.
    fn recover_creation(
        &self,
        output: &mut Output,
        gate: &Gate,
        owner: &Lease,
    ) -> Result<(), String> {
        let creation = output.creation.clone().ok_or("creation intent missing")?;
        let target = no_symlink_parents(&self.root, &output.path)?;
        publication_write::creation_parent(
            &identity(target.parent().ok_or("output parent")?)?,
            &creation.parent_identity,
        )?;
        self.stable(gate)?;
        owner.stable()?;
        let probe = |path: &Path| match fs::symlink_metadata(path) {
            Ok(meta) => Ok(Some(meta)),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(e.to_string()),
        };
        let checked = publication_write::at_destination(
            probe(&target),
            |_| {
                publication_write::creation_destination(!output.identity.is_empty(), || {
                    Ok(identity(&target)? == output.identity)
                })
            },
            || {
                // Only this registered empty staging slot is recoverable before
                // inode attachment. Content writes cannot precede attachment.
                let staged = self.directory.join(&creation.staged);
                publication_write::at_destination(
                    probe(&staged),
                    |m| {
                        publication_write::sync_after(
                            check_creation_stage(output, &staged, &m),
                            || {
                                crate::artifact_disposal::dispose_entry(
                                    &self.directory,
                                    &creation.staged,
                                    &identity(&staged)?,
                                    || {
                                        self.stable(gate)?;
                                        owner.stable()
                                    },
                                )
                            },
                        )
                    },
                    || Ok(()),
                )
            },
        );
        publication_write::finish_creation(
            checked,
            &mut output.outcome,
            &mut output.phase,
            &mut output.creation,
            |original| {
                json!({
                    "original": original,
                    "publication": "interrupted-creation",
                    "completion": "not-established"
                })
            },
        )
    }
    /// Actual consumers use a shared capability while reading an original.
    // verus-boundary 257396cf6bb40108b5e7b99e19ade7440032a5f8666d4310505a8026d6d0f533 Load the addressed ledger and clock. Use active_index for the first matching non-disposing ID and acquire_reader for admission, validation and input handoff.
    pub fn consume(&self, id: &str) -> Result<Lease, String> {
        use manifest::seal_policy::{active_index, require_object};
        let gate = self.member_gate(&[id.into()], &[])?;
        let l = self.load(&gate)?;
        let index = require_object(active_index(&l.outputs, id, |o| (&o.id, &o.phase)), || {
            "original evidence unavailable or disposed".to_string()
        })?;
        self.acquire_reader(
            gate,
            &l.outputs[index],
            now()?,
            "original evidence disposal busy",
        )
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary f027bc6fd8bdeed483d8979e06cba46b6abfda4d9123f9eb6bede777eeec92d0 Supply file metadata, directory iteration and native inode comparison to empty_stage and creation_stage for both recovery paths.
fn check_creation_stage(output: &Output, staged: &Path, meta: &fs::Metadata) -> Result<(), String> {
    let empty = publication_write::empty_stage(
        output.tree,
        meta.is_dir(),
        meta.is_file(),
        meta.len(),
        || {
            Ok(fs::read_dir(staged)
                .map_err(|e| e.to_string())?
                .next()
                .is_none())
        },
    );
    publication_write::creation_stage(empty, !output.identity.is_empty(), || {
        Ok(identity(staged)? == output.identity)
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c50015df52ce1f5f21ab108bca2e3ea48c773e95aa6df61d5393469096048fd4 Read the declared JSON role and its actual ledger members for has_id and domain_recovery.
fn domain_recovery_rooted(ledger: &Ledger, output: &Output) -> bool {
    let role = output.outcome["recovery_role"].as_str();
    crate::verified_release::domain_recovery(
        role.is_some(),
        role.is_some_and(|role| {
            ledger
                .roots
                .get(role)
                .is_some_and(|ids| manifest::seal_policy::has_id(ids, &output.id))
        }),
    )
}

#[cfg(not(verus_keep_ghost))]
impl Publication {
    /// Attach the empty inode durably before publishing its exact destination.
    // verus-boundary 7c78d0aa29eef61ce8d9280018670453b6dd8faf79f40b25f0c3f47132402d04 Request native materialization of a reserved inode without an external consumer, reference or snapshot.
    pub fn materialize(&self) -> Result<(), String> {
        self.materialize_with_reference(None, None, None)
    }
    /// The owning domain holds its own metadata exclusion and supplies one
    /// durable reference shared by its originals. Attach before exposing bytes;
    /// that owner later narrows the reference from its published domain state.
    // verus-boundary 8451c13570e50587ce411960da55f46ea94f666fc8aafa26d89c1259c9867310 Pass only the exact reference accepted by owner_reference to the native materialization gate.
    pub fn materialize_for_reference(&self, reference: &str) -> Result<(), String> {
        let reference = publication_write::owner_reference(reference)?;
        self.materialize_with_reference(None, Some(reference), None)
    }
    // verus-boundary 2ed142c182601b3b3da2a72b401c5fb4aedbb6124d28cf1a1891a519a42f1a75 Pass the validated consumer role and owner reference to creation_roles. Reuse the same names under the addressed gate for native materialization.
    fn materialize_with_reference(
        &self,
        consumer: Option<&str>,
        reference: Option<&str>,
        snapshot: Option<&Path>,
    ) -> Result<(), String> {
        self.lease.stable()?;
        let role = consumer
            .map(|c| self.inventory.consumer_role(c))
            .transpose()?;
        let roles = publication_write::creation_roles(role.as_deref(), reference);
        // Materializing this producer changes its own fields and the selected
        // role's membership. Existing members keep their outward dependencies.
        let gate = self.inventory.addressed_gate_scope(
            &[self.id.clone()],
            &[],
            &roles,
            None,
            false,
            true,
            true,
        )?;
        let mut l = self.inventory.load(&gate)?;
        self.materialize_excluded(&mut l, &gate, role.as_deref(), reference, snapshot)
    }
    // verus-boundary 921a22486f5745436ec8ee2c90991f5e8e27e13c4af76e835488cc11660fbd09 Bind the actual original gate and intent, physical parent and destination, stage observation and creation_parent, creation_destination, stage_creation, publish_creation, created_identity, creation_role and commit_creation to the native filesystem and original consumer reference.
    fn materialize_excluded(
        &self,
        l: &mut Ledger,
        gate: &Gate,
        consumer_role: Option<&str>,
        reference: Option<&str>,
        snapshot: Option<&Path>,
    ) -> Result<(), String> {
        self.lease.stable()?;
        manifest::seal_policy::protect_known(reference, |reference| {
            let mut ids = l.roots.get(reference).cloned().unwrap_or_default();
            if !manifest::seal_policy::has_id(&ids, &self.id) {
                ids.push(self.id.clone());
            }
            self.inventory.reference_locked(l, reference, &ids)
        })?;
        let o = l
            .outputs
            .iter_mut()
            .find(|o| o.id == self.id)
            .ok_or("creation intent missing")?;
        let creation = o.creation.clone().ok_or("output is already materialized")?;
        let target = no_symlink_parents(&self.inventory.root, &o.path)?;
        publication_write::creation_parent(
            &identity(target.parent().ok_or("output parent")?)?,
            &creation.parent_identity,
        )?;
        self.inventory.stable(gate)?;
        let staged = self.inventory.directory.join(&creation.staged);
        match fs::symlink_metadata(&target) {
            Ok(_) => publication_write::creation_destination(!o.identity.is_empty(), || {
                Ok(identity(&target)? == o.identity)
            })?,
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                match fs::symlink_metadata(&staged) {
                    Ok(meta) => check_creation_stage(o, &staged, &meta)?,
                    Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                        stage_creation(
                            !o.identity.is_empty(),
                            o.tree,
                            snapshot,
                            || fs::create_dir(&staged).map_err(|e| e.to_string()),
                            |copy| crate::artifact_disposal::publish_entry(copy, &staged),
                            || {
                                fs::OpenOptions::new()
                                    .write(true)
                                    .create_new(true)
                                    .open(&staged)
                                    .map(|_| ())
                                    .map_err(|e| e.to_string())
                            },
                        )?;
                    }
                    Err(error) => return Err(error.to_string()),
                }
                o.identity = identity(&staged)?;
                publish_creation(
                    fs::File::open(&staged)
                        .and_then(|f| f.sync_all())
                        .map_err(|e| e.to_string()),
                    staged.as_path(),
                    target.as_path(),
                    || self.inventory.save(l, gate),
                    crate::artifact_disposal::publish_entry,
                    |target| {
                        fs::File::open(target.parent().ok_or("creation parent")?)
                            .and_then(|f| f.sync_all())
                            .map_err(|e| e.to_string())
                    },
                )?;
            }
            Err(error) => return Err(error.to_string()),
        }
        let o = l
            .outputs
            .iter_mut()
            .find(|o| o.id == self.id)
            .ok_or("creation intent missing")?;
        created_identity(identity(&target), &o.identity)?;
        o.creation = None;
        o.phase = "publishing".into();
        let attached = o.identity.clone();
        manifest::seal_policy::protect_known(consumer_role, |role| {
            creation_role(l.roots.contains_key(role))?;
            self.inventory.reference_locked(l, role, &[self.id.clone()])
        })?;
        commit_creation(
            attached,
            || self.inventory.save(l, gate),
            |identity| *self.identity.borrow_mut() = identity,
        )
    }
}
/// Enroll a real producer output in the adopted owner, recovering prior released work first.
#[cfg(not(verus_keep_ghost))]
// verus-boundary c226b23d2bd3a58eb207bdd2424d2e68e95c8be9dd2a5e9d13dcdc1185f820ef Project canonical filesystem names and the registered producer selection into if_enrolled and creation_roots before native enrollment.
pub fn begin_adopted(
    root: &Path,
    producer: &str,
    path: &Path,
    outcome: Value,
) -> Result<Option<Publication>, String> {
    read_access::if_enrolled(Inventory::adopted(root)?, |inventory| {
        let physical_path = fs::canonicalize(path).map_err(|e| e.to_string())?;
        let relative = physical_path
            .strip_prefix(&inventory.root)
            .map_err(|_| "output is outside adopted host")?
            .to_str()
            .ok_or("output UTF8")?;
        let selected = inventory.accepts(producer, relative);
        read_access::if_enrolled(selected.then_some(inventory), |inventory| {
            let roots = publication_write::creation_roots(producer, relative);
            inventory
                .begin_rooted(producer, relative, outcome, &roots)
                .map(Some)
        })
    })
}
/// Create only after admission and a recoverable owner intent. Unadopted hosts
/// keep their existing output semantics, without enrolling unknown paths.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 2d7dc68fde0e6f3d6d31741a048030c04a588c97ce1dd0f18df75a370a3f8168 Use the native adopted creation entry with the host reservation ceiling and no initial consumer.
pub fn create_adopted(
    root: &Path,
    producer: &str,
    path: &Path,
    tree: bool,
    outcome: Value,
) -> Result<Option<Publication>, String> {
    create_adopted_with_limit(root, producer, path, tree, outcome, None)
}
/// The producer declares a finite reservation within the host ceiling. Unknown
/// external writers keep the default ceiling; this is not a physical quota.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 12fc96374fb4dee1844c9de46eb0214ced8afac7894c987ae3452011678e8cad Forward the caller's tree flag and byte request to create_with_consumer without a caller prefix.
pub fn create_adopted_with_limit(
    root: &Path,
    producer: &str,
    path: &Path,
    tree: bool,
    outcome: Value,
    byte_limit: Option<u64>,
) -> Result<Option<Publication>, String> {
    create_with_consumer(root, producer, path, tree, outcome, byte_limit, None)
}
/// Bind an actual consumer in the existing durable publication, before any
/// content write. The producer supplies the role prefix; the owner mints its
/// independent output identity. No extra inventory transaction is required.
#[cfg(not(verus_keep_ghost))]
// verus-boundary cceb5d0d8310a509ddcf1f7559885dd1ccb368f38d437acbfad5b94976a49373 Supply Unicode whitespace classification to creation_prefix and pass its exact accepted bytes to create_with_consumer.
pub fn create_adopted_for_consumer(
    root: &Path,
    producer: &str,
    path: &Path,
    tree: bool,
    outcome: Value,
    byte_limit: Option<u64>,
    consumer_prefix: &str,
) -> Result<Option<Publication>, String> {
    let consumer_prefix =
        publication_write::creation_prefix(consumer_prefix, consumer_prefix.trim().is_empty())?;
    create_with_consumer(
        root,
        producer,
        path,
        tree,
        outcome,
        byte_limit,
        Some(consumer_prefix),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary e02fa764760441326bd7451ed672872d648af7a61bb2d49ae3d055cef8863b15 Pass canonical paths and the registered producer to adopted and creation_roots. Keep the exact reserved output and checked name together through held.
fn create_with_consumer(
    root: &Path,
    producer: &str,
    path: &Path,
    tree: bool,
    outcome: Value,
    byte_limit: Option<u64>,
    consumer_prefix: Option<&str>,
) -> Result<Option<Publication>, String> {
    let canonical_root = fs::canonicalize(root).map_err(|e| e.to_string())?;
    let physical_path = fs::canonicalize(path.parent().ok_or("output parent")?)
        .map_err(|e| e.to_string())?
        .join(path.file_name().ok_or("output name")?);
    let relative = physical_path
        .strip_prefix(&canonical_root)
        .map_err(|_| "output outside adopted host")?
        .to_str()
        .ok_or("output path UTF8")?;
    crate::relative_path(relative)?;
    let inventory = Inventory::adopted(root)?.filter(|i| i.accepts(producer, relative));
    publication_write::adopted(
        inventory,
        |inventory| {
            let roots = publication_write::creation_roots(producer, relative);
            let reserved = inventory.reserve(
                producer,
                relative,
                outcome,
                &roots,
                Some(NewOutput::Original {
                    tree,
                    consumer_prefix,
                }),
                byte_limit,
            );
            let (output, _) = publication_write::held(reserved, |(output, name)| {
                output.materialize_with_reference(name.as_deref(), None, None)
            })?;
            Ok(Some(output))
        },
        || {
            if tree {
                fs::create_dir(path).map_err(|e| e.to_string())?;
            } else {
                fs::OpenOptions::new()
                    .write(true)
                    .create_new(true)
                    .open(path)
                    .map_err(|e| e.to_string())?;
            }
            Ok(None)
        },
    )
}
#[cfg(not(verus_keep_ghost))]
static OUTPUT_SEQUENCE: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// Reach a long, stable decimal width without millions of filesystem lookups.
#[doc(hidden)]
#[cfg(all(feature = "retention-test", not(verus_keep_ghost)))]
// verus-boundary c272652b6a602435dff37b80c9ff8a01f6bcb990a5c0224c196263e0d913772a In the isolated retention-test process only, advance the same native atomic counter to exercise long generated names without filesystem loops.
pub fn advance_output_sequence_for_test() {
    OUTPUT_SEQUENCE.fetch_max(10_000_000, std::sync::atomic::Ordering::Relaxed);
}

/// Choose an address without creating it; creation belongs to the same publisher.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 5bf0a9b92a215325fe54b54dfed08c9a288b63df597826dd78e381f373e891cb Validate the UTF-8 address parts with address_parts before native clock, directory resolution, process ID and atomic sequence allocation.
pub fn unique_path(directory: &Path, prefix: &str, suffix: &str) -> Result<PathBuf, String> {
    publication_write::address_parts(prefix.as_bytes(), suffix.as_bytes())?;
    let time = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_err(|e| e.to_string())?
        .as_nanos();
    let directory = fs::canonicalize(directory).map_err(|e| e.to_string())?;
    Ok(directory.join(format!(
        "{prefix}{}-{time}-{}{suffix}",
        std::process::id(),
        OUTPUT_SEQUENCE.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    )))
}
#[cfg(not(verus_keep_ghost))]
#[path = "publication_write.rs"]
mod publication_write;
#[cfg(not(verus_keep_ghost))]
pub use publication_write::{
    copy_adopted, current_report_role, directory_adopted, reference_report, settle_report,
    write_adopted,
};
#[cfg(not(verus_keep_ghost))]
pub(crate) use publication_write::{reference_report_held, report_input, report_slot, sync_after};

/// Only a finished producer tree can supply portable originals. A reader of
/// the member takes the owning tree's capability before checking its bytes.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 9364f5edd786ab15b8f1548cfad0372e8c0f51c91a8394df982efe1426ac7838 Observe enrolled trees, leases and file identities for completed, check_member and confirmed.
pub(super) fn completed_member_identity(
    root: &Path,
    path: &str,
) -> Result<Option<(String, u64)>, String> {
    use manifest::seal_policy::{below, first_match, locate};
    read_access::if_enrolled(Inventory::adopted(root)?, |inventory| {
        let gate = inventory.member_gate(&[], &[path.into()])?;
        let ledger = inventory.load(&gate)?;
        let index = first_match(&ledger.outputs, |o| {
            o.tree && below(path.as_bytes(), o.path.as_bytes())
        });
        read_access::if_enrolled(index, |index| {
            let tree = &ledger.outputs[index];
            read_access::completed(read_access::member_phase(&tree.phase), || {
                // Keep the owning tree leased through the post-read identity check.
                let _lease = inventory.acquire_reader(
                    gate,
                    tree,
                    now()?,
                    "collected original has an exclusive consumer",
                )?;
                read_access::tree_identity(
                    &identity(&no_symlink_parents(root, &tree.path)?)?,
                    &tree.identity,
                )?;
                let member = manifest::observe(root, path)?;
                read_access::check_member(
                    member.directory,
                    tree.manifest.sealed,
                    || locate(&tree.manifest.entries, path, |entry| entry.path.as_str()),
                    |entry| Manifest::validate(entry, root),
                )?;
                read_access::confirmed(
                    crate::file_identity(&no_symlink_parents(root, path)?),
                    |_| Manifest::validate(&member, root),
                )
            })
        })
    })
}

#[cfg(not(verus_keep_ghost))]
impl Inventory {
    // verus-boundary b78302aac15ca1dd13ea652c2d3d4262297b2ae3161adcb339f4acf15e368344 Pass lease acquisition, gate validation and the caller handoff to guarded_lease.
    fn acquire_reader(
        &self,
        gate: Gate,
        output: &Output,
        observed: u64,
        busy: &str,
    ) -> Result<Lease, String> {
        read_access::guarded_lease(
            gate,
            output.admit(observed),
            busy,
            || {
                Lease::acquire(
                    &self.directory.join(&output.lease),
                    Some(&output.lease_id),
                    false,
                    false,
                    None,
                )
            },
            |gate| self.stable(&gate),
            |lease| self.remember_capability(lease, Member::Input(&output.id)),
        )
    }
}

/// The transport supplies exactly this many bytes; the existing reservation owns all writes.
#[cfg(not(verus_keep_ghost))]
// verus-boundary c0d79ea178b7d320af4c4b01f07f631fbca9caca5998f70e70596098fe752d49 Pass the framed reader to copy_hashed and its whole-stream digest and byte count to original_content. The transport owns framing and EOF.
pub(super) fn publish_streamed_original(
    root: &Path,
    producer: &str,
    path: &str,
    digest: &str,
    length: u64,
    outcome: Value,
    source: &mut impl Read,
) -> Result<bool, String> {
    publish_owned_with(
        root,
        producer,
        path,
        length,
        digest,
        outcome,
        |file| {
            let (actual, received) = crate::copy_hashed(source, file)?;
            publication_write::original_content(&actual, received, digest, length, || Ok(0))
        },
        None,
        false,
        None,
    )
}

/// Publish a newly addressed original under its opted-in natural producer.
/// Existing unenrolled originals are verified and reused but require explicit legacy migration.
#[cfg(not(verus_keep_ghost))]
// verus-boundary ed7a94e04c531c79e8b4b472b88f6228799ed020ac4eec7a0c05efa56cb241ce Supply the byte slice length, its native digest and a write_all callback to the reserved writer without a report role or parent creation.
pub fn publish_owned_original(
    root: &Path,
    producer: &str,
    path: &str,
    bytes: &[u8],
    outcome: Value,
) -> Result<bool, String> {
    publish_owned_with(
        root,
        producer,
        path,
        bytes.len() as u64,
        &sha256(bytes),
        outcome,
        |file| file.write_all(bytes).map_err(|e| e.to_string()),
        None,
        false,
        None,
    )
}

#[cfg(feature = "retention-test")]
#[doc(hidden)]
#[cfg(not(verus_keep_ghost))]
// verus-boundary c10b9a20ca99dc48719ef8c95b1356ece2d4be32452133108161196b2fbad2ee In retention-test only, observe entry to the native write_all callback after fill_original admits the same byte publication.
pub fn publish_owned_observed(
    root: &Path,
    producer: &str,
    path: &str,
    bytes: &[u8],
    outcome: Value,
    observe: impl FnOnce(),
) -> Result<bool, String> {
    publish_owned_with(
        root,
        producer,
        path,
        bytes.len() as u64,
        &sha256(bytes),
        outcome,
        |file| {
            observe();
            file.write_all(bytes).map_err(|e| e.to_string())
        },
        None,
        false,
        None,
    )
}

#[cfg(all(not(verus_keep_ghost), target_os = "macos"))]
fn clone_into(source: &fs::File, directory: &Path) -> std::io::Result<fs::File> {
    use std::os::{fd::AsRawFd, unix::fs::PermissionsExt};
    const CLONE_NOOWNERCOPY: u32 = 0x0002; // Darwin sys/clonefile.h
    let parent = fs::File::open(directory)?;
    // SAFETY: both descriptors are held open and the new name is a constant
    // relative to the private stage. Do not inherit ownership or the source ACL.
    let rc = unsafe {
        libc::fclonefileat(
            source.as_raw_fd(),
            parent.as_raw_fd(),
            c"bytes".as_ptr(),
            CLONE_NOOWNERCOPY,
        )
    };
    if rc != 0 {
        return Err(std::io::Error::last_os_error());
    }
    let file = fs::File::open(directory.join("bytes"))?;
    file.set_permissions(fs::Permissions::from_mode(0o600))?;
    // clonefile also copies extended attributes. Snapshots contain only data.
    let fd = file.as_raw_fd();
    // SAFETY: a zero-sized request returns the required size.
    let size = unsafe { libc::flistxattr(fd, std::ptr::null_mut(), 0, 0) };
    if size < 0 {
        return Err(std::io::Error::last_os_error());
    }
    if size > 0 {
        let mut attrs = vec![0u8; size as usize];
        // SAFETY: the buffer is writable up to the length passed.
        let count = unsafe { libc::flistxattr(fd, attrs.as_mut_ptr().cast(), attrs.len(), 0) };
        if count < 0 {
            return Err(std::io::Error::last_os_error());
        }
        for key in attrs[..count as usize].split_inclusive(|b| *b == 0) {
            let name = std::ffi::CStr::from_bytes_with_nul(key).map_err(std::io::Error::other)?;
            // SAFETY: name is NUL-terminated, and fd belongs to the clone only.
            if unsafe { libc::fremovexattr(fd, name.as_ptr(), 0) } != 0 {
                return Err(std::io::Error::last_os_error());
            }
        }
    }
    Ok(file)
}

#[cfg(all(not(verus_keep_ghost), target_os = "linux"))]
use self::reflink_into as clone_into;
#[cfg(all(not(verus_keep_ghost), target_os = "linux"))]
fn reflink_into(source: &fs::File, directory: &Path) -> std::io::Result<fs::File> {
    use std::os::{fd::AsRawFd, unix::fs::OpenOptionsExt};
    let file = fs::OpenOptions::new()
        .create_new(true)
        .read(true)
        .write(true)
        .mode(0o600)
        .open(directory.join("bytes"))?;
    // SAFETY: FICLONE takes two open file descriptors, no pointer arguments.
    if unsafe { libc::ioctl(file.as_raw_fd(), libc::FICLONE, source.as_raw_fd()) } != 0 {
        return Err(std::io::Error::last_os_error());
    }
    Ok(file)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0149b553e98830129e9a10221ece0d9bf01461529dbcca855c86008fc4a6b181 Create a private temporary directory and project clone errno and platform constants to copy_instead. Supply the cloned file size and whole-file hash to snapshot_content.
fn stage_snapshot(
    source: &fs::File,
    parent: &Path,
    length: u64,
    digest: &str,
) -> Result<Option<tempfile::TempDir>, String> {
    use std::os::unix::fs::PermissionsExt;
    let dir = tempfile::Builder::new()
        .prefix("retained-input-")
        .permissions(fs::Permissions::from_mode(0o700))
        .tempdir_in(parent)
        .map_err(|e| e.to_string())?;
    let copy = match clone_into(source, dir.path()) {
        Ok(f) => f,
        Err(e) => {
            if publication_write::copy_instead(
                e.raw_os_error(),
                [
                    libc::EXDEV,
                    libc::ENOTSUP,
                    libc::ENOSYS,
                    libc::ENOTTY,
                    libc::EOPNOTSUPP,
                ],
                cfg!(target_os = "linux"),
                libc::EINVAL,
            ) {
                return Ok(None);
            }
            return Err(format!("clone retained input: {e}"));
        }
    };
    publication_write::snapshot_content(
        copy.metadata().map_err(|e| e.to_string())?.len(),
        length,
        digest,
        || crate::copy_hashed(copy, std::io::sink()),
    )?;
    Ok(Some(dir))
}

// Reserve on the actual destination. An allocation owned by this file is
// visible to other writers on the volume without a process-local counter.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 1e10e5f06134ebd3cb4a1bb0a0b992eadb704dd8e1379f9e366d43604095a482 Request the positive offset checked by reserve_extent on the actual descriptor with F_PREALLOCATE or fallocate. Propagate the native failure before any payload write.
fn reserve_payload(file: &fs::File, size: i64) -> Result<(), String> {
    use std::os::fd::AsRawFd;
    #[cfg(feature = "retention-test")]
    if let Some(error) = RESERVATION_ERROR.take() {
        return Err(format!(
            "reserve {size} bytes for retained original: {error}"
        ));
    }
    #[cfg(target_os = "macos")]
    let result = {
        let mut request = libc::fstore_t {
            fst_flags: libc::F_ALLOCATEALL,
            fst_posmode: libc::F_PEOFPOSMODE,
            fst_offset: 0,
            fst_length: size,
            fst_bytesalloc: 0,
        };
        // SAFETY: the descriptor and the writable fstore live through fcntl.
        unsafe { libc::fcntl(file.as_raw_fd(), libc::F_PREALLOCATE, &mut request) }
    };
    #[cfg(target_os = "linux")]
    // SAFETY: this descriptor is open and the checked range starts at zero.
    let result = unsafe { libc::fallocate(file.as_raw_fd(), libc::FALLOC_FL_KEEP_SIZE, 0, size) };
    if result != 0 {
        let e = std::io::Error::last_os_error();
        return Err(format!("reserve {size} bytes for retained original: {e}"));
    }
    Ok(())
}

#[cfg(all(feature = "retention-test", not(verus_keep_ghost)))]
::std::thread_local! {
    static RESERVATION_ERROR: Cell<Option<std::io::Error>> = const { Cell::new(None) };
}

#[doc(hidden)]
#[cfg(all(feature = "retention-test", not(verus_keep_ghost)))]
// verus-boundary 38963f7c24cd2b2075ecd26c372a07fd9605c935644a01b911663709ea5e6982 In retention-test only, set the thread-local I/O error consumed by the next positive reservation on this thread.
pub fn fail_next_reservation(error: std::io::Error) {
    RESERVATION_ERROR.set(Some(error));
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3b36975b276549cae2f999b4ceb9b9910d99f2c8acd0757763bee8e7d0d2cd65 Native publication orchestration. It admits the registered output, revalidates existing identity, materializes new output, writes and syncs bytes, then completes only after the sync result is successful.
fn publish_owned_with(
    root: &Path,
    producer: &str,
    path: &str,
    length: u64,
    digest: &str,
    outcome: Value,
    write_content: impl FnOnce(&mut fs::File) -> Result<(), String>,
    consumer: Option<&str>,
    create_parent: bool,
    input: Option<&Path>,
) -> Result<bool, String> {
    let began = Instant::now();
    let Some(inventory) = Inventory::adopted(root)? else {
        return Ok(false);
    };
    if !inventory.accepts(producer, path) {
        return Ok(false);
    }
    publication_write::checked_length(Ok(()), length, inventory.policy.max_output_bytes)?;
    tracing::debug!(
        event_id = "retention.original.adopted",
        producer,
        path,
        elapsed_seconds = began.elapsed().as_secs_f64(),
        "original publication policy admission returned"
    );
    let _writer = inventory.address_gate("writer", path)?;
    tracing::debug!(
        event_id = "retention.original.writer_acquired",
        producer,
        path,
        elapsed_seconds = began.elapsed().as_secs_f64(),
        "original publication writer acquisition returned"
    );
    let target = no_symlink_parents(root, path)?;
    let parent = target.parent().ok_or("original parent")?;
    if create_parent {
        fs::create_dir_all(parent).map_err(|e| e.to_string())?;
    } else if !fs::symlink_metadata(parent)
        .map_err(|e| e.to_string())?
        .is_dir()
    {
        return Err("original parent must be an existing physical directory".into());
    }
    match fs::symlink_metadata(&target) {
        Ok(_) => {
            let _input = read_guard(root, path)?;
            let (actual, count) = crate::file_identity(&target)?;
            publication_write::reuse_original(&actual, count, digest, length)?;
            publication_write::protect_reuse(
                inventory.validate_original_reuse(path),
                consumer,
                |role| inventory.protect_path_consumer(&role, path),
            )?;
            // Reuse leaves the first immutable operation outcome intact.
            tracing::debug!(
                event_id = "retention.original.reused",
                producer,
                path,
                elapsed_seconds = began.elapsed().as_secs_f64(),
                "existing original qualification returned"
            );
            return Ok(true);
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
        Err(e) => return Err(e.to_string()),
    }
    let snapshot = if let Some(input) = input {
        let source = fs::File::open(input).map_err(|e| e.to_string())?;
        let metadata = source.metadata().map_err(|e| e.to_string())?;
        publication_write::original_source(metadata.is_file(), metadata.len(), length)?;
        stage_snapshot(&source, parent, length, digest)?
    } else {
        None
    };
    let (publication, name) = inventory.reserve(
        producer,
        path,
        json!({"publication":"started","outcome":"not-established"}),
        &[],
        Some(NewOutput::Original {
            tree: false,
            consumer_prefix: consumer,
        }),
        None,
    )?;
    tracing::debug!(
        event_id = "retention.original.reserved",
        producer,
        path,
        elapsed_seconds = began.elapsed().as_secs_f64(),
        "original publication reservation returned"
    );
    let prepared = snapshot.as_ref().map(|dir| dir.path().join("bytes"));
    publication.materialize_with_reference(name.as_deref(), None, prepared.as_deref())?;
    tracing::debug!(
        event_id = "retention.original.materialized",
        producer,
        path,
        elapsed_seconds = began.elapsed().as_secs_f64(),
        "original publication materialization returned"
    );
    publication.check_length(length)?;
    let mut file = fs::OpenOptions::new()
        .write(true)
        .open(&target)
        .map_err(|e| e.to_string())?;
    let written = publication_write::fill_original(
        &mut file,
        snapshot.is_some(),
        |f| publication_write::reserve_extent(length, |size| reserve_payload(f, size)),
        write_content,
    );
    publication_write::finish_original(
        written,
        || file.sync_all().map_err(|e| e.to_string()),
        || {
            tracing::debug!(
                event_id = "retention.original.content_synced",
                producer,
                path,
                elapsed_seconds = began.elapsed().as_secs_f64(),
                "original publication content synchronization returned"
            );
            publication.complete(outcome)
        },
    )?;
    tracing::debug!(
        event_id = "retention.original.completion_returned",
        producer,
        path,
        elapsed_seconds = began.elapsed().as_secs_f64(),
        "original publication completion method returned"
    );
    Ok(true)
}

/// The final report keeps its publication role until the actual fixed-slot
/// settlement transfers its closure to the current report. A settled failure
/// then has a finite diagnostic window rather than an invented permanent reader.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 5896f3aa3e4e210425f9c0ab72c60ecf7c99df8080aeeae8db6a17b0960ee25f Pass the exact bytes, length and digest to the native writer with the role chosen by report_consumer. Keep the role until fixed-slot settlement.
pub fn publish_final_original(
    root: &Path,
    producer: &str,
    path: &str,
    bytes: &[u8],
    outcome: Value,
    succeeded: bool,
) -> Result<bool, String> {
    publish_owned_with(
        root,
        producer,
        path,
        bytes.len() as u64,
        &sha256(bytes),
        outcome,
        |file| file.write_all(bytes).map_err(|e| e.to_string()),
        Some(publication_write::report_consumer(succeeded)),
        true,
        None,
    )
}
/// Inputs of an unfinished report stay rooted until the actual fixed-slot
/// publisher hands their closure to a final original. Interruption is not release.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 823cee866a56680506477454c32d1d6186197f15195a4d72be577d1c4d585696 Write the hashed byte slice as an unfinished report input and keep its publication-recheck role through native completion.
pub fn publish_pending_original(
    root: &Path,
    producer: &str,
    path: &str,
    bytes: &[u8],
    outcome: Value,
) -> Result<bool, String> {
    publish_owned_with(
        root,
        producer,
        path,
        bytes.len() as u64,
        &sha256(bytes),
        outcome,
        |file| file.write_all(bytes).map_err(|e| e.to_string()),
        Some("publication-recheck"),
        true,
        None,
    )
}

/// Streaming equivalent for the actual retained-blob publisher.
#[cfg(not(verus_keep_ghost))]
// verus-boundary e4b9a8b00efa276ab4819efd55fd55f4c4b283bccc26f19541cbe50559092ad0 Forward the caller's source file, digest and length with the unfinished report's publication-recheck role to publish_original_file.
pub fn publish_pending_file(
    root: &Path,
    producer: &str,
    path: &str,
    input: &Path,
    digest: &str,
    length: u64,
    outcome: Value,
) -> Result<bool, String> {
    publish_original_file(
        root,
        producer,
        path,
        input,
        digest,
        length,
        outcome,
        Some("publication-recheck"),
    )
}

/// Streaming publication whose actual caller keeps the returned input scope.
/// No unfinished-report role is invented for an independent input export.
#[cfg(not(verus_keep_ghost))]
// verus-boundary f3c2618334c877fe38fb68af24b7201c70bb923c636811ef8dae5f89973a865d Forward the independent source file, digest and length to publish_original_file without creating an unfinished report role.
pub fn publish_owned_file(
    root: &Path,
    producer: &str,
    path: &str,
    input: &Path,
    digest: &str,
    length: u64,
    outcome: Value,
) -> Result<bool, String> {
    publish_original_file(root, producer, path, input, digest, length, outcome, None)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5787e7fc379210416b0267dbf195c300a7fde52f6f7bed46bb2b7a0fbcce61ba Open the native regular file and supply its bounded copy digest, count and extra read to original_content. Forward the same source for snapshot qualification.
fn publish_original_file(
    root: &Path,
    producer: &str,
    path: &str,
    input: &Path,
    digest: &str,
    length: u64,
    outcome: Value,
    consumer: Option<&str>,
) -> Result<bool, String> {
    publish_owned_with(
        root,
        producer,
        path,
        length,
        digest,
        outcome,
        |file| {
            let mut source = fs::File::open(input).map_err(|e| e.to_string())?;
            if !source.metadata().map_err(|e| e.to_string())?.is_file() {
                return Err("original input must be regular".into());
            }
            let (actual, count) = crate::copy_hashed((&mut source).take(length), file)?;
            publication_write::original_content(&actual, count, digest, length, || {
                source.read(&mut [0]).map_err(|e| e.to_string())
            })
        },
        consumer,
        true,
        Some(input),
    )
}

/// A second domain may remove a copied body/cache only when the final-original
/// owner has retired every overlapping publication. Hold only an addressed
/// removal capability across the effect; independent publication remains free.
#[cfg(not(verus_keep_ghost))]
pub struct RemovalGuard {
    inventory: Inventory,
    exclusion: Gate,
}
#[cfg(not(verus_keep_ghost))]
impl RemovalGuard {
    // verus-boundary 703fe07783771abe366964d9cad33dbd777d9756ca8313f27e90eadf6f483c5d Serialize the immutable set of native entry observations captured during this scope's acquisition.
    pub(super) fn observed_writes(&self) -> Result<Value, String> {
        serde_json::to_value(self.exclusion.removal_writes.values().collect::<Vec<_>>())
            .map_err(|e| e.to_string())
    }

    /// Recheck the final-original policy immediately before the other owner's effect.
    /// The declared paths exclude overlapping publications through this capability.
    // verus-boundary eaef23a0ba684d0d5367f341075967457258cba87a3796f6ec8718c276de8afb Pass the held exclusion to the inventory lease, volume and policy recheck in stable_read.
    pub fn stable(&self) -> Result<(), String> {
        self.inventory.stable(&self.exclusion)
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 7b00df43bc070adab5fae494416a1b04579566bf0ddac657a259790eff76d837 Borrow a single owned path as the removal scope for interrupted collection cleanup.
pub fn external_removal_guard(root: &Path, path: &str) -> Result<Option<RemovalGuard>, String> {
    external_removal_guards(root, &[path.to_owned()])
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary c9e500f1b97b03202c8e61a49559ba20c33193efd18caa64143420fab41b94d1 Open a native removal guard without session initialization writes.
pub fn external_removal_guards(
    root: &Path,
    paths: &[String],
) -> Result<Option<RemovalGuard>, String> {
    removal_with_writes(root, paths, RemovalWrites::new())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d72705893bbd045758d5ab44564e2b29f3bf21db0f993e2a5f3fdd56de6d9b40 Bind check_rows and removal_owner to policy adoption, supply the sorted set size to removal_capacity and confirm the live exclusion with confirmed.
pub(super) fn removal_with_writes(
    root: &Path,
    paths: &[String],
    mut created: RemovalWrites,
) -> Result<Option<RemovalGuard>, String> {
    use manifest::seal_policy::{charge_before, check_rows};
    let valid = check_rows(paths, (), |(), path| crate::relative_path(path));
    release::removal_owner(
        charge_before(valid, || Inventory::open(root, None, Some(&mut created))),
        |inventory| {
            let paths: Vec<_> = paths
                .iter()
                .cloned()
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect();
            let exclusion = read_access::confirmed(
                charge_before(
                    release::removal_capacity(paths.len(), inventory.policy.max_related_outputs),
                    || inventory.external_removal_gate(&paths, created),
                ),
                |gate| inventory.stable(gate),
            )?;
            Ok(RemovalGuard {
                inventory,
                exclusion,
            })
        },
    )
}
