//! Scoped report storage keeps original process streams once, independently of read projections.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{ReportSlot, identifiers, report_outcome, report_publication};
#[cfg(not(verus_keep_ghost))]
use crate::{
    verified_identifiers as identifiers,
    verified_release::{ReportSlot, report_outcome, report_publication},
};

verus! {
/// A prepared judge already uses its declared environment contract. Project an
/// inherited environment once before either success or failure is serialized.
pub fn judge_environment<T, F>(process: T, prepared: bool, project: F)
    -> (published: (T, Option<&'static str>))
    where F: FnOnce(T) -> T,
    requires project.requires((process,)),
    ensures if prepared { published == (process, None::<&str>) }
        else { project.ensures((process,), published.0)
            && published.1 == Some("sha256") },
{
    if prepared { (process, None) } else { (project(process), Some("sha256")) }
}

/// Releasing a local slot is an opt-in terminal-success operation.
pub fn local_slot_expired(deadline: u64, observed: u64, successful: bool, sole_consumer: bool) -> (release: bool)
    ensures release == (deadline <= observed && successful && sole_consumer),
{
    deadline <= observed && successful && sole_consumer
}
/// The publisher still owns the fixed pointer while any publication obligation is outstanding.
pub fn archived_slot_ready(valid_publication: bool, same_slot: bool, published_exit: u8,
    recorded_exit: u64, snapshot_failed: bool, pending_recovery: bool, pending_delivery: bool,
) -> (ready: bool)
    ensures ready == (valid_publication && same_slot && published_exit as u64 == recorded_exit
        && !snapshot_failed && !pending_recovery && !pending_delivery),
{
    valid_publication && same_slot && published_exit as u64 == recorded_exit
        && !snapshot_failed && !pending_recovery && !pending_delivery
}
}

#[cfg(not(verus_keep_ghost))]
use crate::{ProcessResult, prepared, sha256};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::path::Path;

#[cfg(not(verus_keep_ghost))]
pub const SCHEMA: &str = "chrono-check-report/v2";
#[cfg(not(verus_keep_ghost))]
const INLINE_STREAMS: [&str; 4] = ["stdout", "stderr", "stdout_bytes", "stderr_bytes"];

verus! {
/// The final original owns the exact remaining publication obligation. It is
/// not another operation ledger and never authorizes judge dispatch.
#[cfg_attr(not(verus_keep_ghost), derive(Serialize, Deserialize), serde(deny_unknown_fields))]
pub(crate) struct Publication {
    schema: String,
    slot: String,
    previous_sha256: Option<String>,
    snapshot_failure: Option<String>,
    originals: Vec<String>,
    native_delivery: Option<String>,
    recovery_root: Option<String>,
    exit_code: u8,
}

/// A sealed original above the ordinary 64 MiB limit must use the full
/// producer's policy. Neither reader is permitted before identity validation.
pub(crate) fn read_sealed<T, R, F>(sealed: bool, length: u64, ordinary: R, full: F)
    -> (out: Result<T, String>)
    where R: FnOnce() -> Result<T, String>, F: FnOnce(u64) -> Result<T, String>,
    requires sealed && length <= 67108864 ==> ordinary.requires(()),
        sealed && length > 67108864 ==> full.requires((length,)),
    ensures if !sealed { out is Err && out->Err_0@ ==
            "original report is not sealed or its physical identity changed; preserve recovery"@ }
        else if length <= 67108864 { ordinary.ensures((), out) }
        else { full.ensures((length,), out) },
{
    if !sealed {
        Err("original report is not sealed or its physical identity changed; preserve recovery".to_owned())
    } else if length > 64 * 1024 * 1024 {
        full(length)
    } else { ordinary() }
}

pub(crate) fn large_report(length: u64, limit: Option<u64>, records: Option<usize>)
    -> (out: Result<(), &'static str>)
    ensures out == if limit is Some && length <= limit->Some_0 && records == Some(1usize) {
        Ok(())
    } else { Err("large report is outside the full producer's output policy") },
{
    if let Some(bound) = limit {
        if length <= bound && records == Some(1usize) { return Ok(()); }
    }
    Err("large report is outside the full producer's output policy")
}

pub(crate) fn full_bytes<F>(size: usize, length: u64, compare: F) -> (out: Result<(), &'static str>)
    where F: FnOnce() -> bool,
    requires size == length ==> compare.requires(()),
    ensures out is Ok ==> size == length && compare.ensures((), true),
        out is Err ==> out->Err_0@ == "original full report length or digest mismatch"@
            && (size != length || compare.ensures((), false)),
{
    if size as u64 == length && compare() { Ok(()) }
    else { Err("original full report length or digest mismatch") }
}

/// Validate the decoded operation and bind the resulting request id to the
/// producer selected by the report format, never to a nested judge's id.
pub(crate) fn recover_identity<T, S, F>(valid: bool, kind: u8, scoped: S, full: F)
    -> (out: Result<(&'static str, T), String>)
    where S: FnOnce(bool) -> Result<T, String>, F: FnOnce() -> Result<T, String>,
    requires valid && (kind == 1 || kind == 2) ==> scoped.requires((kind == 2,)),
        valid && kind == 3 ==> full.requires(()),
    ensures if !valid { out is Err && out->Err_0@ == "original report publication schema/exit code"@ }
        else if kind == 1 || kind == 2 {
            match out {
                Ok((p, id)) => p@ == "check-original"@ && scoped.ensures((kind == 2,), Ok(id)),
                Err(e) => scoped.ensures((kind == 2,), Err(e)),
            }
        } else if kind == 3 {
            match out {
                Ok((p, id)) => p@ == "full-original"@ && full.ensures((), Ok(id)),
                Err(e) => full.ensures((), Err(e)),
            }
        } else { out is Err && out->Err_0@ == "original report format/address is not recoverable"@ },
{
    if !valid { return Err("original report publication schema/exit code".to_owned()); }
    match kind {
        1 | 2 => Ok(("check-original", scoped(kind == 2)?)),
        3 => Ok(("full-original", full()?)),
        _ => Err("original report format/address is not recoverable".to_owned()),
    }
}

/// Both operation formats must name this host. A scoped report without
/// a judge record can skip validation only after the host check.
pub(crate) fn validate_local<F>(same_host: bool, present: bool, validate: F)
    -> (out: Result<(), String>)
    where F: FnOnce() -> Result<(), String>,
    requires same_host && present ==> validate.requires(()),
    ensures if !same_host { out is Err && out->Err_0@ == "original report belongs to another host"@ }
        else if present { validate.ensures((), out) } else { out is Ok },
{
    if !same_host { Err("original report belongs to another host".to_owned()) }
    else if present { validate() } else { Ok(()) }
}

/// A transport failure excuses response decoding, never receipt validation.
pub(crate) fn validate_judge<P, E, R, D, V, C>(retained: bool, transport_failed: bool,
    restore: R, decode: D, receipt: V, response: C) -> (out: Result<(), E>)
    where R: FnOnce() -> Result<P, E>, D: FnOnce() -> Result<P, E>,
        V: FnOnce(&P) -> Result<(), E>, C: FnOnce(&P) -> Result<(), E>,
    requires retained ==> restore.requires(()), !retained ==> decode.requires(()),
        forall|p: P| #![trigger restore.ensures((), Ok(p))] #![trigger decode.ensures((), Ok(p))]
            (if retained { restore.ensures((), Ok(p)) } else { decode.ensures((), Ok(p)) }) ==> receipt.requires((&p,)),
        forall|p: P| !transport_failed && (if retained { restore.ensures((), Ok(p)) }
            else { decode.ensures((), Ok(p)) }) && #[trigger] receipt.ensures((&p,), Ok(()))
            ==> response.requires((&p,)),
    ensures (out is Err && if retained { restore.ensures((), Err(out->Err_0)) }
                else { decode.ensures((), Err(out->Err_0)) })
        || exists|p: P| #![trigger restore.ensures((), Ok(p))] #![trigger decode.ensures((), Ok(p))]
            (if retained { restore.ensures((), Ok(p)) } else { decode.ensures((), Ok(p)) })
            && ((out is Err && receipt.ensures((&p,), out))
                || (receipt.ensures((&p,), Ok(()))
                    && if transport_failed { out is Ok } else { response.ensures((&p,), out) })),
{
    let process = if retained { restore()? } else { decode()? };
    receipt(&process)?;
    if transport_failed { Ok(()) } else { response(&process) }
}

pub(crate) fn producer_result(count: usize, request: Option<&str>, code: Option<u64>,
    expected: &str, exit: u8) -> (out: Result<(), &'static str>)
    ensures out == if count != 1 { Err("original report has no unique matching producer") }
        else if request is Some && request->Some_0@ == expected@ && code == Some(exit as u64) { Ok(()) }
        else { Err("original report outcome differs from sealed producer") },
{
    if count != 1 { Err("original report has no unique matching producer") }
    else if report_outcome(count, request, code, expected, exit) { Ok(()) }
    else { Err("original report outcome differs from sealed producer") }
}

pub(crate) fn recovery_bytes<T, E, F>(kind: u8, raw: T, reference: F) -> (out: Result<T, E>)
    where F: FnOnce() -> Result<T, E>,
    requires kind == 2 ==> reference.requires(()),
    ensures if kind == 2 { reference.ensures((), out) } else { out == Ok::<T, E>(raw) },
{
    if kind == 2 { reference() } else { Ok(raw) }
}

/// Do not claim an overwritten slot. A retry of the same bytes can only
/// synchronize them, without consuming another pending native delivery.
pub(crate) fn publish_recovered<T, H, R, S, D>(plan: ReportSlot, delivery: Option<T>,
    hold: H, replace: R, sync: S, settle: D) -> (out: Result<bool, String>)
    where H: FnOnce(Option<T>) -> Result<(), String>, R: FnOnce() -> Result<(), String>,
        S: FnOnce() -> Result<(), String>, D: FnOnce() -> Result<(), String>,
    requires plan.allowed ==> hold.requires((if plan.already_published { None } else { delivery },)),
        plan.allowed && plan.already_published && hold.ensures((None,), Ok(())) ==> sync.requires(()),
        plan.allowed && !plan.already_published && hold.ensures((delivery,), Ok(())) ==> replace.requires(()),
        plan.allowed && (if plan.already_published {
            hold.ensures((None,), Ok(())) && sync.ensures((), Ok(()))
        } else {
            hold.ensures((delivery,), Ok(())) && replace.ensures((), Ok(()))
        }) ==> settle.requires(()),
    ensures if !plan.allowed { out is Err && out->Err_0@ ==
        "report slot changed after this original; preserve the newer report and recovery"@ }
    else {
        let input = if plan.already_published { None } else { delivery };
        (out is Err && hold.ensures((input,), Err(out->Err_0)))
        || (hold.ensures((input,), Ok(())) && exists|written: Result<(), String>|
            #![trigger sync.ensures((), written)] #![trigger replace.ensures((), written)]
            (if plan.already_published { sync.ensures((), written) }
                else { replace.ensures((), written) })
            && match written {
                Err(e) => out == Err::<bool, String>(e),
                Ok(()) => match out {
                    Ok(reused) => reused == plan.already_published && settle.ensures((), Ok(())),
                    Err(e) => settle.ensures((), Err(e)),
                },
            })
    },
{
    if !plan.allowed {
        return Err("report slot changed after this original; preserve the newer report and recovery".to_owned());
    }
    let reused = plan.already_published;
    hold(if reused { None } else { delivery })?;
    if reused { sync()?; } else { replace()?; }
    settle()?;
    Ok(reused)
}

pub(crate) fn clear_recovery<T, E, F>(settled: Result<bool, E>, role: Option<T>, clear: F)
    -> (out: Result<bool, E>)
    where F: FnOnce(T) -> Result<(), E>,
    requires settled is Ok && role is Some ==> clear.requires((role->Some_0,)),
    ensures if settled is Err || role is None { out == settled }
        else { (out == settled && clear.ensures((role->Some_0,), Ok(())))
            || (out is Err && clear.ensures((role->Some_0,), Err(out->Err_0))) },
{
    let reused = settled?;
    if let Some(r) = role { clear(r)?; }
    Ok(reused)
}

/// A secondary codec error cannot replace the original failed process.
pub(crate) fn process_evidence<T, E>(original: T, compact: Result<T, E>) -> (out: T)
    ensures out == match compact { Ok(value) => value, Err(_) => original },
{
    match compact { Ok(value) => value, Err(_) => original }
}

/// Both retention modes acquire stdout first. Preserve its address when
/// stderr fails. Neither mode can construct a receipt from a partial pair.
pub(crate) fn stream_pair<T, E, F>(stdout: Result<T, E>, stderr: F)
    -> (out: Result<(T, T), (&'static str, E, Option<T>)>)
    where F: FnOnce() -> Result<T, E>,
    requires stdout is Ok ==> stderr.requires(()),
    ensures match stdout {
        Err(e) => out == Err::<(T,T), (&str,E,Option<T>)>(("stdout", e, None::<T>)),
        Ok(first) => match out {
            Ok((a, b)) => a == first && stderr.ensures((), Ok(b)),
            Err((name, e, kept)) => name@ == "stderr"@ && kept == Some(first)
                && stderr.ensures((), Err(e)),
        },
    },
{
    match stdout {
        Err(e) => Err(("stdout", e, None)),
        Ok(first) => match stderr() {
            Ok(second) => Ok((first, second)),
            Err(e) => Err(("stderr", e, Some(first))),
        },
    }
}

/// Compare only after both originals were read. Never open the launch record
/// on a digest failure, and never attach an untrusted stdout to a diagnostic.
pub(crate) fn before_launch<'a, T, L, E, F>(stdout: &'a T, observed: (&str, &str),
    receipt: (&str, &str), bad_stdout: E, bad_stderr: E, launch: F)
    -> (out: Result<L, (&'static str, E, Option<&'a T>)>)
    where F: FnOnce() -> Result<L, E>,
    requires observed.0@ == receipt.0@ && observed.1@ == receipt.1@ ==> launch.requires(()),
    ensures if observed.0@ != receipt.0@ {
        out == Err::<L, (&str,E,Option<&T>)>(("stdout", bad_stdout, None::<&T>))
    } else if observed.1@ != receipt.1@ {
        out == Err::<L, (&str,E,Option<&T>)>(("stderr", bad_stderr, Some(stdout)))
    } else {
        match out {
            Ok(l) => launch.ensures((), Ok(l)),
            Err((name, e, kept)) => name@ == "launch"@ && kept == Some(stdout)
                && launch.ensures((), Err(e)),
        }
    },
{
    if !identifiers::equal_text(observed.0, receipt.0) {
        Err(("stdout", bad_stdout, None))
    } else if !identifiers::equal_text(observed.1, receipt.1) {
        Err(("stderr", bad_stderr, Some(stdout)))
    } else {
        match launch() {
            Ok(l) => Ok(l),
            Err(e) => Err(("launch", e, Some(stdout))),
        }
    }
}

pub(crate) fn has_inline(fields: [bool; 4]) -> (found: bool)
    ensures found == (fields[0] || fields[1] || fields[2] || fields[3]),
{
    fields[0] || fields[1] || fields[2] || fields[3]
}

/// Pass the caller's single read state through stdout and then stderr.
/// Refuse inline streams before the first read.
pub(crate) fn restore_streams<T, E, F>(inline: bool, state: T, rejected: E, read: F)
    -> (out: Result<T, E>)
    where F: Fn(T, &'static str) -> Result<T, E>,
    requires !inline ==> read.requires((state, "stdout")),
        forall|next: T| !inline && #[trigger] read.ensures((state, "stdout"), Ok(next))
            ==> read.requires((next, "stderr")),
    ensures if inline { out == Err::<T, E>(rejected) }
        else { (out is Err && read.ensures((state, "stdout"), out))
            || exists|next: T| #[trigger] read.ensures((state, "stdout"), Ok(next))
                && read.ensures((next, "stderr"), out) },
{
    if inline { return Err(rejected); }
    let next = read(state, "stdout")?;
    read(next, "stderr")
}

/// The retained address and process receipt independently constrain the bytes.
pub(crate) fn check_stream(observed: &str, address: &str, receipt: Option<&str>)
    -> (out: Result<(), ()>)
    ensures out == if observed@ == address@ && receipt is Some && receipt->Some_0@ == address@ {
        Ok(())
    } else { Err(()) },
{
    check_digest(observed, address)?;
    if let Some(expected) = receipt {
        if identifiers::equal_text(expected, address) { return Ok(()); }
    }
    Err(())
}

pub(crate) fn check_digest(observed: &str, address: &str) -> (out: Result<(), ()>)
    ensures out.is_ok() == (observed@ == address@),
{
    if identifiers::equal_text(observed, address) { Ok(()) } else { Err(()) }
}

/// A process retained without pre-registration has no launch file. If one is present,
/// propagate the validator's exact result.
pub(crate) fn restore_launch<T, E, F>(launch: Option<T>, validate: F) -> (out: Result<(), E>)
    where F: FnOnce(T) -> Result<(), E>,
    requires launch is Some ==> validate.requires((launch->Some_0,)),
    ensures match launch { None => out is Ok, Some(l) => validate.ensures((l,), out) },
{
    match launch { None => Ok(()), Some(l) => validate(l) }
}

pub(crate) open spec fn snapshot_limit(n: u64) -> u64 {
    if n == u64::MAX { n } else { (n + 1) as u64 }
}

/// Only regular files are read. A missing slot and a non-file both have no
/// previous digest. Bound the snapshot by one extra byte to detect growth.
pub(crate) fn slot_snapshot<T, E, F>(metadata: Result<Option<u64>, (bool, E)>,
    read: F, changed: E) -> (out: Result<Option<T>, E>)
    where F: FnOnce(u64) -> Result<(T, u64), E>,
    requires forall|n: u64| metadata == Ok::<Option<u64>, (bool, E)>(Some(n))
        ==> read.requires((snapshot_limit(n),)),
    ensures match metadata {
        Err((absent, e)) => out == if absent { Ok(None) } else { Err(e) },
        Ok(None) => out == Ok::<Option<T>, E>(None),
        Ok(Some(n)) => exists|r: Result<(T, u64), E>|
            #[trigger] read.ensures((snapshot_limit(n),), r)
            && out == match r {
                Err(e) => Err(e),
                Ok((digest, size)) => if size == n { Ok(Some(digest)) } else { Err(changed) },
            },
    },
{
    match metadata {
        Err((absent, e)) => if absent { Ok(None) } else { Err(e) },
        Ok(None) => Ok(None),
        Ok(Some(n)) => {
            let limit = if n == u64::MAX { n } else { n + 1 };
            assert(limit == snapshot_limit(n));
            let result = read(limit);
            assert(read.ensures((snapshot_limit(n),), result));
            let (digest, size) = result?;
            if size == n { Ok(Some(digest)) } else { Err(changed) }
        }
    }
}

/// A failed acquisition must not read the slot. Keep the acquired lease even
/// when the snapshot fails so recovery cannot race its publisher.
pub(crate) fn snapshot_under_lease<G, T, E, F>(lease: Result<Option<G>, E>, snapshot: F)
    -> (out: (Option<G>, Option<T>, Option<E>))
    where F: FnOnce() -> Result<Option<T>, E>,
    requires lease is Ok ==> snapshot.requires(()),
    ensures match lease {
        Err(e) => out == (None::<G>, None::<T>, Some(e)),
        Ok(guard) => out.0 == guard && match out.2 {
            None => snapshot.ensures((), Ok(out.1)),
            Some(e) => out.1 is None && snapshot.ensures((), Err(e)),
        }
    },
{
    match lease {
        Err(e) => (None, None, Some(e)),
        Ok(guard) => match snapshot() {
            Ok(digest) => (guard, digest, None),
            Err(e) => (guard, None, Some(e)),
        },
    }
}

impl Publication {
    pub(crate) closed spec fn snapshot_error(&self) -> Option<String> {
        self.snapshot_failure
    }

    pub(crate) fn failure(&self) -> (out: Option<&str>)
        ensures match self.snapshot_error() {
            None => out is None,
            Some(e) => out is Some && out->Some_0@ == e@,
        },
    {
        match &self.snapshot_failure {
            None => None,
            Some(e) => Some(e.as_str()),
        }
    }

    /// Return the original ordered paths only after all obligations settled.
    fn handoff(self, slot: &str, code: u64) -> (out: Result<Vec<String>, &'static str>)
        ensures out == if self.schema@ == "chrono-report-publication/v1"@
            && self.exit_code <= 2 && self.exit_code as u64 == code && self.slot@ == slot@
            && self.snapshot_failure is None && self.recovery_root is None
            && self.native_delivery is None { Ok(self.originals) }
            else { Err("archived check has a different publication or outstanding obligations") },
    {
        if archived_slot_ready(
            report_publication(&self.schema, self.exit_code),
            identifiers::equal_text(&self.slot, slot), self.exit_code, code,
            self.snapshot_failure.is_some(), self.recovery_root.is_some(), self.native_delivery.is_some(),
        ) {
            Ok(self.originals)
        } else {
            Err("archived check has a different publication or outstanding obligations")
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a2dfd208f9011ee916e8fe1142b4b786e6cc56f2063ca73c5278ff0abb90ecdc Supply the held path, filesystem observations and bounded reader to slot_snapshot.
fn slot_digest(root: &Path, slot: &str) -> Result<Option<String>, String> {
    use std::io::Read;
    crate::units::artifact_path(slot)?;
    let _input = crate::retained_artifacts::retention::read_guard(root, slot)?;
    let path = crate::no_symlink_parents(root, slot)?;
    let metadata = std::fs::symlink_metadata(&path)
        .map(|m| m.is_file().then(|| m.len()))
        .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string()));
    slot_snapshot(
        metadata,
        |limit| {
            let file = std::fs::File::open(path).map_err(|e| e.to_string())?;
            crate::copy_hashed(file.take(limit), std::io::sink())
        },
        "report slot length changed during snapshot".into(),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 7a7a1432ad94c1a98555c33446918fa600340a8aa0393a2091ebaed26e04df48 Bind report-slot acquisition and digest IO to snapshot_under_lease and serialize its lease outcome.
pub(crate) fn publication(
    root: &Path,
    slot: &str,
    originals: Vec<String>,
    native_delivery: Option<String>,
    recovery_root: Option<String>,
    exit_code: u8,
) -> (Publication, Option<crate::ownership::Lease>) {
    let (guard, previous_sha256, snapshot_failure) = snapshot_under_lease(
        crate::retained_artifacts::retention::report_slot(root, slot),
        || slot_digest(root, slot),
    );
    let publication = Publication {
        schema: "chrono-report-publication/v1".into(),
        slot: slot.into(),
        previous_sha256,
        snapshot_failure,
        originals,
        native_delivery,
        recovery_root,
        exit_code,
    };
    (publication, guard)
}

/// Only a settled local publication can hand its fixed slot to a mirror.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 07e9f3e1e60d6f85afe655ba112fc8638210ab3c041cfeb94555076439988294 Decode the publication JSON and project the ordered originals authorized by Publication::handoff.
pub(crate) fn archived_inputs(
    value: &Value,
    slot: &str,
    exit_code: u64,
) -> Result<Vec<String>, String> {
    let publication: Publication =
        serde_json::from_value(value.clone()).map_err(|e| e.to_string())?;
    publication.handoff(slot, exit_code).map_err(String::from)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 297f83e84f3f4fcd6ecb753187535b21b7971a7d0b6875c402bdaa1333f96e05 Bind the inventory, JSON codecs, receipt validators and slot IO to read_sealed, recover_identity, validate_judge, producer_result, publish_recovered and clear_recovery.
pub(crate) fn recover(root: &Path, original: &prepared::Original) -> Result<Value, String> {
    use crate::retained_artifacts::retention;
    use crate::verified_release as policy;
    let _activity = retention::read_scope(root)?;
    let inventory = retention::Inventory::adopted(root)?
        .ok_or("report recovery requires the original retained producer")?;
    let _reader = retention::read_guard(root, &original.path)?
        .ok_or("original report is unavailable or not enrolled; preserve recovery")?;
    let path = prepared::original_path(original, None)?;
    let length = std::fs::symlink_metadata(crate::no_symlink_parents(root, &path)?)
        .map_err(|e| e.to_string())?
        .len();
    let raw = read_sealed(
        inventory.published_original(&path, &original.sha256, length)?,
        length,
        || prepared::read_original(root, original, None),
        |size| {
            let status = inventory.producer_status("full-original", Some(&path))?;
            large_report(
                size,
                inventory.output_limit("full-original", &path),
                status["records"].as_array().map(Vec::len),
            )?;
            let bytes = crate::units::read_bounded(root, &path, size)?;
            full_bytes(bytes.len(), size, || {
                check_digest(&sha256(&bytes), &original.sha256).is_ok()
            })?;
            Ok(bytes)
        },
    )?;
    let report = crate::full::expand_scoped_report(crate::json(&raw)?)?;
    let publication: Publication = serde_json::from_value(report["publication"].clone())
        .map_err(|e| format!("original report publication obligation: {e}"))?;
    let kind = policy::recovered_report_kind(
        report["schema"].as_str(),
        report["schema_version"].as_u64(),
        report["retained_report"].as_str(),
        report["report_path"].as_str(),
        &original.path,
    );
    let (producer, request_id) = recover_identity(
        report_publication(&publication.schema, publication.exit_code),
        kind,
        |retained| {
            let request: crate::Request =
                serde_json::from_value(report["request"].clone()).map_err(|e| e.to_string())?;
            validate_local(
                request.host_root == root,
                report["judge"].is_object(),
                || {
                    validate_judge(
                        retained,
                        report.get("transport_failure").is_some(),
                        || {
                            restore_process(&report["judge"], |o| {
                                prepared::read_original(root, o, None)
                            })
                        },
                        || {
                            serde_json::from_value(report["judge"].clone())
                                .map_err(|e| e.to_string())
                        },
                        |p| crate::full::validate_process_receipt(p, "recovered judge"),
                        |p| {
                            let response: crate::Response = crate::decode(&p.stdout_bytes)?;
                            crate::validate_response_protocol(
                                &response,
                                &request.request_id,
                                p.exit_code,
                                &request.protocol,
                            )
                        },
                    )
                },
            )?;
            Ok(request.request_id)
        },
        || {
            let request: crate::wire::Request =
                serde_json::from_value(report["request"].clone()).map_err(|e| e.to_string())?;
            validate_local(request.candidate.root == root, true, || {
                let records = report["judges"]
                    .as_array()
                    .ok_or("original full judges")?
                    .iter()
                    .map(crate::full::expand_record)
                    .collect::<Result<Vec<_>, _>>()?;
                let bindings = records
                    .iter()
                    .map(|row| {
                        serde_json::from_value(row["binding"].clone()).map_err(|e| e.to_string())
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let status: crate::wire::Status =
                    serde_json::from_value(report["status"].clone()).map_err(|e| e.to_string())?;
                crate::full::validate_execution(&request, &bindings, &status, &records)
            })?;
            // The producer seals the operation, not the first judge's request.
            report["operation_request_id"]
                .as_str()
                .map(str::to_owned)
                .ok_or_else(|| "original full operation request identity".to_owned())
        },
    )?;
    let status = inventory.producer_status(producer, Some(&original.path))?;
    let records = status["records"]
        .as_array()
        .ok_or("original report producer status")?;
    let outcome = records.first().map(|record| &record["outcome"]);
    producer_result(
        records.len(),
        outcome.and_then(|value| value["request_id"].as_str()),
        outcome.and_then(|value| value["exit_code"].as_u64()),
        &request_id,
        publication.exit_code,
    )?;
    let _slot = retention::report_slot(root, &publication.slot)?;
    let bytes = recovery_bytes(kind, raw, || {
        serde_json::to_vec(&crate::units::ReportReference {
            schema: crate::units::REPORT_REFERENCE.into(),
            original: original.clone(),
        })
        .map_err(|e| e.to_string())
    })?;
    let current = slot_digest(root, &publication.slot)?;
    let plan = policy::report_slot(
        current.as_deref(),
        publication.previous_sha256.as_deref(),
        &sha256(&bytes),
    );
    let settled = publish_recovered(
        plan,
        publication.native_delivery.as_deref(),
        |delivery| {
            retention::reference_report_held(
                root,
                &publication.slot,
                &original.path,
                &publication.originals,
                delivery,
            )
        },
        || {
            retention::replace_report(&crate::no_symlink_parents(root, &publication.slot)?, &bytes)
                .map_err(|e| e.to_string())
        },
        || {
            retention::sync_report(&crate::no_symlink_parents(root, &publication.slot)?)
                .map_err(|e| e.to_string())
        },
        || retention::settle_report(root, &publication.slot, &original.path),
    );
    let already_published =
        clear_recovery(settled, publication.recovery_root.as_deref(), |role| {
            inventory.reference_paths(role, &[])
        })?;
    Ok(
        json!({"schema":"chrono-report-recovery/v1","status":"recovered",
        "report":original,"slot":publication.slot,"request_id":request_id,
        "original_exit_code":publication.exit_code,"already_published":already_published,
        "judge_dispatch":"not-performed"}),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 529eb774880cf79400b0157b258a800860505dddf56469d8cbd03cbe15d4ee89 Render the stream failure and process_evidence fallback as the existing JSON diagnostic.
fn publication_error(
    process: &ProcessResult,
    stream: &str,
    error: &str,
    stdout: Option<&prepared::Original>,
    paths: Option<(&str, &str, &str)>,
) -> String {
    let original = json!(process);
    // Even an inconsistent receipt must survive a secondary codec failure.
    let compact = crate::full::compact_process(&original);
    let evidence = process_evidence(original, compact);
    format!(
        "E_PROCESS_EVIDENCE: {}",
        json!({"message":format!("cannot retain judge {stream} (exit {}, failure {:?}): {error}",
            process.exit_code, process.failure),"process":evidence,"stdout_original":stdout,
            "evidence_paths":paths.map(|(stdout, stderr, launch)| json!({"stdout":stdout,"stderr":stderr,"launch":launch}))})
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 27005df646a8942be1463cfdcc87db3ae85bc23ae102e46568d9430f16510c20 Bind the two content-addressed file writers to stream_pair and encode the selected originals or first error.
pub fn retain_process(
    root: &Path,
    directory: &str,
    process: &ProcessResult,
) -> Result<Value, String> {
    let (stdout, stderr) = stream_pair(
        prepared::retain_original(root, directory, "judge-stdout", &process.stdout_bytes),
        || prepared::retain_original(root, directory, "judge-stderr", &process.stderr_bytes),
    )
    .map_err(|(stream, error, kept)| {
        publication_error(process, stream, &error, kept.as_ref(), None)
    })?;
    process_record(process, stdout, stderr, None)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 552d728fd196772b95b094bbee3c57db68c2c2e67824b4ec3261d00bc888341a Encode the process as JSON with original addresses in place of the inline stream fields.
fn process_record(
    process: &ProcessResult,
    stdout: prepared::Original,
    stderr: prepared::Original,
    launch: Option<prepared::Original>,
) -> Result<Value, String> {
    let mut value = serde_json::to_value(process).map_err(|e| e.to_string())?;
    let fields = value.as_object_mut().ok_or("judge process object")?;
    for key in INLINE_STREAMS {
        fields.remove(key);
    }
    fields.insert("stdout_original".into(), json!(stdout));
    fields.insert("stderr_original".into(), json!(stderr));
    fields.extend(launch.map(|o| ("launch_original".to_owned(), json!(o))));
    Ok(value)
}

/// Publish a process receipt whose stream files were registered before spawn.
/// The files are the originals: do not copy them into content-addressed names
/// after the process has exited, since an enclosing owner can terminate the
/// runner between those two points.  The launch record remains an independently
/// addressed original and makes a partial receipt traceable.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 3668a4f1ed800c36c01540632b220892f8a9d7574deef6ab8e7d411fc938aba6 Bind pre-registered file reads to stream_pair and before_launch, then validate the launch file against the native receipt.
pub fn retain_process_evidence(
    root: &Path,
    process: &ProcessResult,
    stdout_path: &str,
    stderr_path: &str,
    launch_path: &str,
) -> Result<Value, String> {
    let paths = Some((stdout_path, stderr_path, launch_path));
    let (stdout, stderr) = stream_pair(prepared::original(root, stdout_path), || {
        prepared::original(root, stderr_path)
    })
    .map_err(|(stream, error, kept)| {
        publication_error(process, stream, &error, kept.as_ref(), paths)
    })?;
    let launch = before_launch(
        &stdout,
        (&stdout.sha256, &stderr.sha256),
        (&process.stdout_sha256, &process.stderr_sha256),
        std::borrow::Cow::Borrowed("pre-registered stdout digest differs from process receipt"),
        std::borrow::Cow::Borrowed("pre-registered stderr digest differs from process receipt"),
        || prepared::original(root, launch_path).map_err(std::borrow::Cow::Owned),
    )
    .map_err(|(stream, error, kept)| publication_error(process, stream, &error, kept, paths))?;
    crate::validate_launch_evidence(&crate::no_symlink_parents(root, launch_path)?, process)
        .map_err(|e| publication_error(process, "launch", &e, Some(&stdout), paths))?;
    process_record(process, stdout, stderr, Some(launch))
}

/// The caller owns path admission, transport and the cumulative read budget.
/// Reconstructed text/byte views are transient; they are not new originals.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 428712cf7dbdf867d2426e0013fd09e01c1f6f94e004de387151df92e0b5de21 Decode and project JSON fields, read original bytes and supply the launch validator to restore_streams, check_stream, restore_launch and check_digest.
pub fn restore_process(
    value: &Value,
    read: impl FnMut(&prepared::Original) -> Result<Vec<u8>, String>,
) -> Result<ProcessResult, String> {
    let mut value = value.clone();
    let fields = value
        .as_object_mut()
        .ok_or("retained judge process object")?;
    let inline = INLINE_STREAMS.map(|key| fields.contains_key(key));
    let (fields, mut read) = restore_streams(
        has_inline(inline),
        (fields, read),
        "retained judge process cannot contain inline streams".to_owned(),
        |(fields, mut read), stream| {
            let original: prepared::Original = serde_json::from_value(
                fields
                    .remove(&format!("{stream}_original"))
                    .ok_or_else(|| format!("missing judge {stream} original"))?,
            )
            .map_err(|e| e.to_string())?;
            let raw = read(&original)?;
            check_stream(
                &sha256(&raw),
                &original.sha256,
                fields
                    .get(&format!("{stream}_sha256"))
                    .and_then(Value::as_str),
            )
            .map_err(|()| format!("judge {stream} original digest mismatch: {}", original.path))?;
            fields.insert(stream.into(), json!(String::from_utf8_lossy(&raw)));
            fields.insert(format!("{stream}_bytes"), json!(raw));
            Ok((fields, read))
        },
    )?;
    let launch = fields
        .get("launch_original")
        .cloned()
        .map(|value| serde_json::from_value::<prepared::Original>(value).map_err(|e| e.to_string()))
        .transpose()?;
    let process: ProcessResult = serde_json::from_value(value).map_err(|e| e.to_string())?;
    restore_launch(launch, |original| {
        let raw = read(&original)?;
        check_digest(&sha256(&raw), &original.sha256)
            .map_err(|()| format!("judge launch original digest mismatch: {}", original.path))?;
        crate::validate_launch_evidence_bytes(&raw, &process)
    })?;
    Ok(process)
}
