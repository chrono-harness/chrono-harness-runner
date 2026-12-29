//! Explicit maintenance, migration and consumer requests for the retention owner.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use crate::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::identifiers;
#[cfg(not(verus_keep_ghost))]
use crate::verified_identifiers as identifiers;

verus! {
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Deserialize), serde(deny_unknown_fields))]
pub(crate) struct Evidence {
    pub path: String,
    pub sha256: String,
}
#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(tag = "operation", rename_all = "kebab-case", deny_unknown_fields))]
pub(crate) enum Request<I, P, S, R> {
    Maintain {
        originals: Option<Vec<String>>,
        #[cfg_attr(not(verus_keep_ghost), serde(default))]
        expire_local_check_slots: Vec<String>,
    },
    MigratePolicy {
        previous_policy: Evidence,
        originals: Option<Vec<String>>,
    },
    ProtectConsumer {
        declaration: Evidence,
    },
    ReleaseConsumer {
        declaration: Evidence,
        receipt: Evidence,
        pointer: String,
    },
    ReleasePreserved {
        original: I,
        roles: Vec<String>,
        survivor_root: P,
        survivor_path: String,
        sha256: String,
        length: u64,
        archived_slot: Option<S>,
        current_consumers_released: bool,
        reason: String,
    },
    AcknowledgeDelivery {
        report: String,
        report_sha256: String,
        artifact_id: u64,
        artifact_digest: String,
    },
    RecoverReport {
        #[cfg_attr(not(verus_keep_ghost), serde(rename = "report"))]
        recovery: R,
    },
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum PolicyTarget { Missing, Regular, Other }

pub(crate) trait CreatePolicy {
    spec fn attempts(&self) -> Seq<Result<(), String>>;
    fn create(&mut self) -> (result: Result<(), String>)
        ensures final(self).attempts() == old(self).attempts().push(result);
}

/// Publishing the default is the sole effect and occurs once for an absent target.
pub(crate) fn initialize_policy<C: CreatePolicy>(target: PolicyTarget, create: &mut C)
    -> (result: Result<(), String>)
    ensures match target {
        PolicyTarget::Regular => final(create).attempts() == old(create).attempts() && result is Ok,
        PolicyTarget::Other => final(create).attempts() == old(create).attempts() && result is Err
            && result.unwrap_err()@ == "expected a regular host policy at .chrono-harness/retention.json"@,
        PolicyTarget::Missing => final(create).attempts() == old(create).attempts().push(result),
    },
{
    match target {
        PolicyTarget::Regular => Ok(()),
        PolicyTarget::Other => Err("expected a regular host policy at .chrono-harness/retention.json".to_string()),
        PolicyTarget::Missing => create.create(),
    }
}

pub(crate) fn published_policy(published: bool, regular_after_failure: bool) -> (installed: bool)
    ensures installed == (published || regular_after_failure),
{
    published || regular_after_failure
}

pub(crate) fn within_bound(length: u64, limit: u64) -> (fits: bool)
    ensures fits == (length <= limit),
{
    length <= limit
}

pub(crate) open spec fn probe_limit(limit: u64) -> u64 {
    if limit == u64::MAX { limit } else { (limit + 1) as u64 }
}

/// Inspect at most one extra byte, even for the largest representable budget.
pub(crate) fn read_limit(limit: u64) -> (out: u64)
    ensures out == probe_limit(limit),
{
    if limit == u64::MAX { limit } else { limit + 1 }
}

/// Reject non-files before reading and growth before decoding or hashing.
/// Append the caller's path only when the corresponding error is reported.
pub(crate) fn bounded_input<F>(regular: bool, length: u64, limit: u64,
    denied: (&str, &str), overflow: (&str, &str), read: F) -> (out: Result<Vec<u8>, String>)
    where F: FnOnce(u64) -> Result<Vec<u8>, String>,
    requires regular && length <= limit ==> read.requires((probe_limit(limit),)),
    ensures if !regular || length > limit { out is Err && out->Err_0@ == denied.0@ + denied.1@ }
        else {
            let max = probe_limit(limit);
            (out is Err && read.ensures((max,), Err(out->Err_0)))
            || exists|raw: Vec<u8>| #[trigger] read.ensures((max,), Ok(raw))
                && if raw.len() > limit { out is Err && out->Err_0@ == overflow.0@ + overflow.1@ }
                   else { out == Ok::<Vec<u8>, String>(raw) }
        },
        out is Ok ==> regular && length <= limit && out->Ok_0.len() <= limit,
{
    if !regular || !within_bound(length, limit) {
        let mut error = denied.0.to_owned();
        error.push_str(denied.1);
        return Err(error);
    }
    let raw = read(read_limit(limit))?;
    assert(read.ensures((probe_limit(limit),), Ok(raw)));
    if !within_bound(raw.len() as u64, limit) {
        let mut error = overflow.0.to_owned();
        error.push_str(overflow.1);
        return Err(error);
    }
    Ok(raw)
}

pub(crate) fn evidence_identity(bytes: Vec<u8>, actual: &str, expected: &str)
    -> (out: Result<Vec<u8>, &'static str>)
    ensures out == if actual@ == expected@ { Ok(bytes) }
        else { Err("migration producer/evidence identity differs") },
{
    if identifiers::equal_text(actual, expected) { Ok(bytes) }
    else { Err("migration producer/evidence identity differs") }
}

pub(crate) fn request_bytes<T, F>(bytes: &[u8], decode: F) -> (out: Result<T, String>)
    where F: FnOnce(&[u8]) -> Result<T, String>,
    requires bytes.len() <= 65536 ==> decode.requires((bytes,)),
    ensures if bytes.len() <= 65536 { decode.ensures((bytes,), out) }
        else { out is Err && out->Err_0@ == "retention request bound"@ },
{
    if within_bound(bytes.len() as u64, 65536) { decode(bytes) }
    else { Err("retention request bound".to_owned()) }
}

/// An original excludes itself and slash-separated descendants, never
/// siblings that merely share a textual prefix.
pub(crate) open spec fn inside(path: Seq<u8>, original: Seq<u8>) -> bool {
    original.len() <= path.len() && path.take(original.len() as int) == original
        && (path.len() == original.len() || path[original.len() as int] == b'/')
}

pub(crate) fn outside_paths(path: &[u8], originals: &[&[u8]]) -> (out: Result<(), &'static str>)
    ensures out == if forall|i: int| 0 <= i < originals.len() ==>
        !inside(path@, #[trigger] originals@[i]@) { Ok(()) }
        else { Err("consumer declaration/release evidence must remain outside disposable originals") },
{
    let mut i = 0;
    while i < originals.len()
        invariant i <= originals.len(), forall|j: int| 0 <= j < i ==>
            !inside(path@, #[trigger] originals@[j]@),
        decreases originals.len() - i,
    {
        let n = originals[i].len();
        if n <= path.len() {
            let (prefix, _) = path.split_at(n);
            if identifiers::equal_bytes(prefix, originals[i])
                && (n == path.len() || path[n] == b'/') {
                assert(inside(path@, originals@[i as int]@));
                return Err("consumer declaration/release evidence must remain outside disposable originals");
            }
        }
        i += 1;
    }
    Ok(())
}

pub(crate) fn admit_consumer(schema: &str, trimmed_purpose: &str, purpose_bytes: usize)
    -> (out: Result<(), &'static str>)
    ensures out == if schema@ == "chrono-retention-consumer/v1"@
        && trimmed_purpose@.len() > 0 && purpose_bytes <= 4096 { Ok(()) }
        else { Err("consumer schema/purpose missing or bounded capacity exceeded") },
{
    if identifiers::equal_text(schema, "chrono-retention-consumer/v1")
        && !trimmed_purpose.is_empty() && purpose_bytes <= 4096 { Ok(()) }
    else { Err("consumer schema/purpose missing or bounded capacity exceeded") }
}

pub(crate) open spec fn released(fields: usize, consumer: Option<&str>, declaration: Option<&str>,
    state: Option<&str>, expected: &str, digest: &str) -> bool {
    fields == 3 && consumer is Some && consumer->Some_0@ == expected@
        && declaration is Some && declaration->Some_0@ == digest@
        && state is Some && state->Some_0@ == "released"@
}

pub(crate) fn release_receipt<T, F>(fields: usize, consumer: Option<&str>, declaration: Option<&str>,
    state: Option<&str>, expected: &str, digest: &str, release: F) -> (out: Result<T, String>)
    where F: FnOnce() -> Result<T, String>,
    requires released(fields, consumer, declaration, state, expected, digest) ==> release.requires(()),
    ensures if released(fields, consumer, declaration, state, expected, digest) { release.ensures((), out) }
        else { out is Err && out->Err_0@ == "responsible consumer has not released this exact declaration"@ },
{
    if let (Some(name), Some(sha), Some(status)) = (consumer, declaration, state) {
        if fields == 3 && identifiers::equal_text(name, expected)
            && identifiers::equal_text(sha, digest) && identifiers::equal_text(status, "released") {
            return release();
        }
    }
    Err("responsible consumer has not released this exact declaration".to_owned())
}

/// Acquire the system lock only for maintenance, before inventory adoption.
pub(crate) fn machine_guard<I, P, S, R, G, F>(request: &Request<I,P,S,R>, acquire: F)
    -> (out: Result<Option<G>, String>)
    where F: FnOnce() -> Result<G, String>,
    requires request is Maintain ==> acquire.requires(()),
    ensures if request is Maintain {
        match out {
            Ok(guard) => guard is Some && acquire.ensures((), Ok(guard->Some_0)),
            Err(e) => acquire.ensures((), Err(e)),
        }
    } else { out == Ok::<Option<G>, String>(None) },
{
    if matches!(request, Request::Maintain { .. }) { Ok(Some(acquire()?)) }
    else { Ok(None) }
}

pub(crate) fn acquire_root<G, F>(inherited: bool, lock: F) -> (out: Result<G, String>)
    where F: FnOnce() -> Result<G, String>,
    requires !inherited ==> lock.requires(()),
    ensures if inherited { out is Err && out->Err_0@ ==
        "refusing nested system maintenance with an inherited root lock"@ }
        else { lock.ensures((), out) },
{
    if inherited { Err("refusing nested system maintenance with an inherited root lock".to_owned()) }
    else { lock() }
}

/// Selection and explicit slot expiry cannot be combined. An empty selection
/// is still an addressed round and must never turn into a global sweep.
pub(crate) fn maintenance<T, A, B, C>(originals: Option<Vec<String>>, slots: Vec<String>,
    selected: A, sweep: B, expire: C) -> (out: Result<T, String>)
    where A: FnOnce(Vec<String>) -> Result<T, String>, B: FnOnce() -> Result<T, String>,
        C: FnOnce(Vec<String>) -> Result<T, String>,
    requires originals is Some && slots.len() == 0 ==> selected.requires((originals->Some_0,)),
        originals is None && slots.len() == 0 ==> sweep.requires(()),
        originals is None && slots.len() > 0 ==> expire.requires((slots,)),
    ensures match originals {
        Some(paths) => if slots.len() == 0 { selected.ensures((paths,), out) }
            else { out is Err && out->Err_0@ == "a selected-original round cannot expire local report slots"@ },
        None => if slots.len() == 0 { sweep.ensures((), out) } else { expire.ensures((slots,), out) },
    },
{
    match originals {
        Some(paths) if slots.is_empty() => selected(paths),
        Some(_) => Err("a selected-original round cannot expire local report slots".to_owned()),
        None if slots.is_empty() => sweep(),
        None => expire(slots),
    }
}

/// Pass the exact decoded payload to the selected owner. In particular a
/// recovery supplies only its retained original and returns that owner's receipt.
pub(crate) fn dispatch<I, P, S, R, T, M, U, C, D, V, A, F>(request: Request<I,P,S,R>,
    maintain: M, migrate: U, protect: C, release: D, preserved: V, acknowledge: A, recover: F)
    -> (out: T)
    where M: FnOnce(Option<Vec<String>>, Vec<String>) -> T,
        U: FnOnce(Evidence, Option<Vec<String>>) -> T,
        C: FnOnce(Evidence) -> T, D: FnOnce(Evidence, Evidence, String) -> T,
        V: FnOnce(I, Vec<String>, P, String, String, u64, Option<S>, bool, String) -> T,
        A: FnOnce(String, String, u64, String) -> T, F: FnOnce(R) -> T,
    requires match request {
        Request::Maintain { originals, expire_local_check_slots } =>
            maintain.requires((originals, expire_local_check_slots)),
        Request::MigratePolicy { previous_policy, originals } =>
            migrate.requires((previous_policy, originals)),
        Request::ProtectConsumer { declaration } => protect.requires((declaration,)),
        Request::ReleaseConsumer { declaration, receipt, pointer } =>
            release.requires((declaration, receipt, pointer)),
        Request::ReleasePreserved { original, roles, survivor_root, survivor_path, sha256, length,
            archived_slot, current_consumers_released, reason } =>
            preserved.requires((original, roles, survivor_root, survivor_path, sha256, length,
                archived_slot, current_consumers_released, reason)),
        Request::AcknowledgeDelivery { report, report_sha256, artifact_id, artifact_digest } =>
            acknowledge.requires((report, report_sha256, artifact_id, artifact_digest)),
        Request::RecoverReport { recovery: original } => recover.requires((original,)),
    },
    ensures match request {
        Request::Maintain { originals, expire_local_check_slots } =>
            maintain.ensures((originals, expire_local_check_slots), out),
        Request::MigratePolicy { previous_policy, originals } =>
            migrate.ensures((previous_policy, originals), out),
        Request::ProtectConsumer { declaration } => protect.ensures((declaration,), out),
        Request::ReleaseConsumer { declaration, receipt, pointer } =>
            release.ensures((declaration, receipt, pointer), out),
        Request::ReleasePreserved { original, roles, survivor_root, survivor_path, sha256, length,
            archived_slot, current_consumers_released, reason } =>
            preserved.ensures((original, roles, survivor_root, survivor_path, sha256, length,
                archived_slot, current_consumers_released, reason), out),
        Request::AcknowledgeDelivery { report, report_sha256, artifact_id, artifact_digest } =>
            acknowledge.ensures((report, report_sha256, artifact_id, artifact_digest), out),
        Request::RecoverReport { recovery: original } => recover.ensures((original,), out),
    },
{
    match request {
        Request::Maintain { originals, expire_local_check_slots } =>
            maintain(originals, expire_local_check_slots),
        Request::MigratePolicy { previous_policy, originals } => migrate(previous_policy, originals),
        Request::ProtectConsumer { declaration } => protect(declaration),
        Request::ReleaseConsumer { declaration, receipt, pointer } =>
            release(declaration, receipt, pointer),
        Request::ReleasePreserved { original, roles, survivor_root, survivor_path, sha256, length,
            archived_slot, current_consumers_released, reason } =>
            preserved(original, roles, survivor_root, survivor_path, sha256, length,
                archived_slot, current_consumers_released, reason),
        Request::AcknowledgeDelivery { report, report_sha256, artifact_id, artifact_digest } =>
            acknowledge(report, report_sha256, artifact_id, artifact_digest),
        Request::RecoverReport { recovery: original } => recover(original),
    }
}

pub(crate) fn policy_target(metadata: Result<bool, (bool, String)>)
    -> (target: Result<PolicyTarget, String>)
    ensures target == match metadata {
        Ok(true) => Ok(PolicyTarget::Regular),
        Ok(false) => Ok(PolicyTarget::Other),
        Err((missing, error)) => if missing { Ok(PolicyTarget::Missing) } else { Err(error) },
    },
{
    match metadata {
        Ok(true) => Ok(PolicyTarget::Regular),
        Ok(false) => Ok(PolicyTarget::Other),
        Err((true, _)) => Ok(PolicyTarget::Missing),
        Err((false, error)) => Err(error),
    }
}

/// Only a fully written and flushed regular default may be published.
/// After a failed no-clobber publish, a concurrent regular winner suffices.
pub(crate) fn install_policy<T, F, P, W>(regular: bool, invalid: String, failed: String,
    stage: F, publish: P, winner: W) -> (out: Result<(), String>)
    where F: FnOnce() -> Result<T, String>, P: FnOnce(T) -> bool, W: FnOnce() -> bool,
    requires regular ==> stage.requires(()),
        forall|t: T| regular && #[trigger] stage.ensures((), Ok(t)) ==> publish.requires((t,)),
        forall|t: T| regular && stage.ensures((), Ok(t)) && #[trigger] publish.ensures((t,), false)
            ==> winner.requires(()),
    ensures if !regular { out == Err::<(), String>(invalid) }
        else { (out is Err && stage.ensures((), Err(out->Err_0)))
            || exists|t: T| #[trigger] stage.ensures((), Ok(t)) && (
                (publish.ensures((t,), true) && out is Ok)
                || (publish.ensures((t,), false)
                    && ((winner.ensures((), true) && out is Ok)
                        || (winner.ensures((), false) && out == Err::<(), String>(failed))))) },
{
    if !regular { return Err(invalid); }
    let temporary = stage()?;
    let published = publish(temporary);
    if published_policy(published, !published && winner()) { Ok(()) } else { Err(failed) }
}

pub(crate) fn delivery_path<'a>(scope: &str, collect: Option<&'a str>, top_level: Option<&'a str>,
    execution: Option<&'a str>, unit: Option<&'a str>, policy: Option<&'a str>)
    -> (path: Result<&'a str, &'static str>)
    ensures path == match if scope@ == "collect"@ && collect is Some { collect }
        else if scope@ == "collect"@ || scope@ == "all"@ { top_level }
        else if execution is Some { execution } else if unit is Some { unit } else { policy } {
        Some(p) => Ok(p), None => Err("delivered report slot not registered"),
    },
{
    let slot = if identifiers::equal_text(scope, "collect") {
        if collect.is_some() { collect } else { top_level }
    } else if identifiers::equal_text(scope, "all") { top_level }
    else if execution.is_some() { execution } else if unit.is_some() { unit } else { policy };
    match slot {
        Some(path) => Ok(path),
        None => Err("delivered report slot not registered"),
    }
}

/// A reference is authoritative even when it fails verification. Never fall
/// through to a different path advertised by the same document.
pub(crate) fn delivery_source<'a, T, R, F>(schema: Option<&str>, reference_schema: &str,
    retained: Option<&'a str>, report: Option<&'a str>, reference: R, read: F)
    -> (out: Result<T, String>)
    where R: FnOnce() -> Result<T, String>, F: FnOnce(&'a str) -> Result<T, String>,
    requires if schema is Some && schema->Some_0@ == reference_schema@ { reference.requires(()) }
        else if retained is Some { read.requires((retained->Some_0,)) }
        else { report is Some ==> read.requires((report->Some_0,)) },
    ensures if schema is Some && schema->Some_0@ == reference_schema@ { reference.ensures((), out) }
        else if retained is Some { read.ensures((retained->Some_0,), out) }
        else if report is Some { read.ensures((report->Some_0,), out) }
        else { out is Err && out->Err_0@ == "delivered original report address"@ },
{
    if let Some(tag) = schema {
        if identifiers::equal_text(tag, reference_schema) { return reference(); }
    }
    match retained {
        Some(path) => read(path),
        None => match report {
            Some(path) => read(path),
            None => Err("delivered original report address".to_owned()),
        },
    }
}

pub(crate) fn upload_identity<D>(artifact: Option<Result<u64, ()>>, digest: D)
    -> (out: Result<(u64, String), &'static str>)
    where D: FnOnce() -> Option<String>,
    requires artifact is Some && artifact->Some_0 is Ok ==> digest.requires(()),
    ensures match artifact {
        None => out == Err::<(u64,String),_>("upload action artifact id missing"),
        Some(Err(_)) => out == Err::<(u64,String),_>("upload action artifact id invalid"),
        Some(Ok(id)) => match out {
            Ok(pair) => pair.0 == id && digest.ensures((), Some(pair.1)),
            Err(e) => e@ == "upload action artifact digest missing"@ && digest.ensures((), None),
        },
    },
{
    let id = match artifact {
        None => return Err("upload action artifact id missing"),
        Some(Err(())) => return Err("upload action artifact id invalid"),
        Some(Ok(id)) => id,
    };
    match digest() {
        Some(value) => Ok((id, value)),
        None => Err("upload action artifact digest missing"),
    }
}

pub(crate) struct Response<T> {
    pub status: u8,
    pub value: Option<T>,
    pub error: Option<String>,
}

pub(crate) open spec fn result_of<T>(reply: Response<T>) -> Result<T, String> {
    if reply.value is Some { Ok(reply.value->Some_0) } else { Err(reply.error->Some_0) }
}

pub(crate) open spec fn report_reply<T>(reply: Response<T>) -> bool {
    (reply.value is Some && reply.error is None && reply.status == 0)
        || (reply.value is None && reply.error is Some && reply.status == 2)
}

pub(crate) fn invoke<'a, T, I, Q, D>(args: &[&'a str], install: I, request: Q, delivery: D)
    -> (out: Response<T>)
    where I: FnOnce(&'a str, &'a str) -> Result<(), String>,
        Q: FnOnce(&'a str, &'a str) -> Result<T, String>,
        D: FnOnce(&'a str, &'a str, &'a str, &'a str, &'a str) -> Result<T, String>,
    requires args.len() == 4 && args@[0]@ == "--host-root"@ && args@[2]@ == "--install-default"@
            ==> install.requires((args@[1], args@[3])),
        args.len() == 4 && args@[0]@ == "--host-root"@ && args@[2]@ == "--request"@
            ==> request.requires((args@[1], args@[3])),
        args.len() == 10 && args@[0]@ == "--host-root"@ && args@[2]@ == "--delivered-check"@
            && args@[4]@ == "--scope"@ && args@[6]@ == "--artifact-id-env"@
            && args@[8]@ == "--artifact-digest-env"@
            ==> delivery.requires((args@[1], args@[3], args@[5], args@[7], args@[9])),
    ensures if args.len() == 4 && args@[0]@ == "--host-root"@ && args@[2]@ == "--install-default"@ {
            out.value is None && match out.error {
                None => out.status == 0 && (exists|ok: ()| install.ensures((args@[1], args@[3]), Ok(ok))),
                Some(e) => out.status == 1 && install.ensures((args@[1], args@[3]), Err(e)),
            }
        } else if args.len() == 4 && args@[0]@ == "--host-root"@ && args@[2]@ == "--request"@ {
            report_reply(out) && request.ensures((args@[1], args@[3]), result_of(out))
        } else if args.len() == 10 && args@[0]@ == "--host-root"@ && args@[2]@ == "--delivered-check"@
            && args@[4]@ == "--scope"@ && args@[6]@ == "--artifact-id-env"@
            && args@[8]@ == "--artifact-digest-env"@ {
            report_reply(out) && delivery.ensures((args@[1], args@[3], args@[5], args@[7], args@[9]), result_of(out))
        } else { report_reply(out) && out.status == 2 &&
            out.error->Some_0@ == "use retention --host-root H --request P"@ },
{
    if args.len() == 4 && identifiers::equal_text(args[0], "--host-root")
        && identifiers::equal_text(args[2], "--install-default") {
        let result = install(args[1], args[3]);
        assert(install.ensures((args@[1], args@[3]), result));
        if let Err(e) = result {
            return Response { status: 1, value: None, error: Some(e) };
        }
        assert(install.ensures((args@[1], args@[3]), Ok(result->Ok_0)));
        return Response { status: 0, value: None, error: None };
    }
    let result = if args.len() == 4 && identifiers::equal_text(args[0], "--host-root")
        && identifiers::equal_text(args[2], "--request") {
        request(args[1], args[3])
    } else if args.len() == 10 && identifiers::equal_text(args[0], "--host-root")
        && identifiers::equal_text(args[2], "--delivered-check")
        && identifiers::equal_text(args[4], "--scope")
        && identifiers::equal_text(args[6], "--artifact-id-env")
        && identifiers::equal_text(args[8], "--artifact-digest-env") {
        delivery(args[1], args[3], args[5], args[7], args[9])
    } else {
        Err("use retention --host-root H --request P".to_owned())
    };
    match result {
        Ok(value) => Response { status: 0, value: Some(value), error: None },
        Err(e) => Response { status: 2, value: None, error: Some(e) },
    }
}

}

#[cfg(not(verus_keep_ghost))]
use super::retention::{Consumer, Inventory, OriginalIdentity, POLICY_PATH};
#[cfg(not(verus_keep_ghost))]
use crate::{CliOutput, decode, no_symlink_parents, sha256};
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{fs, io::Read, path::Path};

#[cfg(not(verus_keep_ghost))]
type NativeRequest = Request<
    OriginalIdentity,
    std::path::PathBuf,
    super::retention::ArchivedSlot,
    crate::prepared::Original,
>;
#[cfg(not(verus_keep_ghost))]
// verus-boundary 417521c5a273ab352fd5cbff601d3363dd78f71fe582a083108be0dc0a4ab79c Open the resolved path and pass the exact probe cap to File::take, forwarding native read errors.
pub(crate) fn read_file(path: &Path, max: u64) -> Result<Vec<u8>, String> {
    let mut bytes = Vec::new();
    fs::File::open(path)
        .map_err(|e| e.to_string())?
        .take(max)
        .read_to_end(&mut bytes)
        .map_err(|e| e.to_string())?;
    Ok(bytes)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3732f399b6231c2ca61304f405019551739470fb733df338ec8a5a61e45547b6 Observe path metadata, read the permitted bytes and compute SHA-256 for bounded_input and evidence_identity.
fn evidence(root: &Path, e: &Evidence) -> Result<Vec<u8>, String> {
    let path = no_symlink_parents(root, &e.path)?;
    let m = fs::symlink_metadata(&path).map_err(|e| e.to_string())?;
    let bytes = bounded_input(
        m.is_file(),
        m.len(),
        1024 * 1024,
        ("migration evidence must be a bounded regular file", ""),
        ("migration producer/evidence identity differs", ""),
        |max| read_file(&path, max),
    )?;
    let digest = sha256(&bytes);
    evidence_identity(bytes, &digest, &e.sha256).map_err(String::from)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary def30d0468fc3816d78fb29de7981599399b71be1c7cf4f3fd0abd68cd3ad79d Project the bounded original bytes and the strict JSON decoder result together.
pub(super) fn bounded_json(
    root: &Path,
    path: &str,
    limit: u64,
) -> Result<(Value, Vec<u8>), String> {
    let raw = bounded_bytes(root, path, limit)?;
    Ok((decode(&raw)?, raw))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 26e0515cbe8ca2250b42584c07791f2904a2bdcc0eb30df15adc33c76da06562 Open with native descriptor flags and supply metadata and the capped reader to bounded_input.
pub(super) fn bounded_bytes(root: &Path, path: &str, limit: u64) -> Result<Vec<u8>, String> {
    let path = no_symlink_parents(root, path)?;
    let mut options = fs::OpenOptions::new();
    options.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK);
    }
    let file = options
        .open(&path)
        .map_err(|e| format!("retention input {}: {e}", path.display()))?;
    let metadata = file.metadata().map_err(|e| e.to_string())?;
    bounded_input(
        metadata.is_file(),
        metadata.len(),
        limit,
        ("delivery input must be a bounded regular file", ""),
        ("delivery input byte bound", ""),
        |max| {
            let mut raw = Vec::new();
            file.take(max)
                .read_to_end(&mut raw)
                .map_err(|e| e.to_string())?;
            Ok(raw)
        },
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary f23cee355fb515fc26e96f15c1ad3f50bd4343931a0e607775eebaaf5f423986 Bind the system lock, inventory methods, JSON fields and recovery owner to machine_guard, dispatch, maintenance and release_receipt.
fn execute(root: &Path, request: NativeRequest) -> Result<Value, String> {
    // Coordinate with chrono-worktree before taking any per-host lock. Its
    // retained-artifacts-v1 child uses the session protocol, not this command.
    let _machine = machine_guard(&request, || {
        let directory = fs::File::open("/")
            .map_err(|e| format!("cannot open the system maintenance lock: {e}"))?;
        acquire_root(crate::process_fds::inherits_directory(&directory)?, || {
            directory
                .lock()
                .map_err(|e| format!("cannot lock system maintenance: {e}"))?;
            Ok(directory)
        })
    })?;
    let inventory = Inventory::adopted(root)?.ok_or("host has not adopted output retention")?;
    dispatch(
        request,
        |originals, slots| {
            maintenance(
                originals,
                slots,
                |paths| inventory.maintain_originals(&paths),
                || inventory.maintain_explicit(),
                |slots| inventory.maintain_local_check_slots(&slots),
            )
        },
        |policy, originals| {
            inventory.migrate_policy(&evidence(root, &policy)?, originals.as_deref())
        },
        |declaration| {
            let consumer = consumer(root, &declaration)?;
            inventory.protect_consumer(&consumer.consumer, &consumer.originals)?;
            Ok(
                json!({"schema":"chrono-retention-consumer-protection/v1","consumer":consumer.consumer,"purpose":consumer.purpose,"declaration_sha256":declaration.sha256,"original_count":consumer.originals.len(),"effects":"consumer-root-only","completion":"not-established"}),
            )
        },
        |declaration, receipt, pointer| {
            let consumer = consumer(root, &declaration)?;
            outside_originals(&receipt.path, &consumer.originals)?;
            let value: Value = decode(&evidence(root, &receipt)?)?;
            let object = value.pointer(&pointer).and_then(Value::as_object);
            let text = |key: &str| object?.get(key)?.as_str();
            release_receipt(
                object.map_or(0, |fields| fields.len()),
                text("consumer"),
                text("declaration_sha256"),
                text("state"),
                &consumer.consumer,
                &declaration.sha256,
                || {
                    inventory.release_consumer(
                        &consumer.consumer,
                        &consumer.originals,
                        &declaration.sha256,
                        &receipt.sha256,
                    )
                },
            )
        },
        |original, roles, root, path, sha, length, slot, released, reason| {
            inventory.release_preserved(
                &original,
                &roles,
                &root,
                &path,
                &sha,
                length,
                slot.as_ref(),
                released,
                &reason,
            )
        },
        |report, digest, id, artifact| {
            inventory.acknowledge_delivery(&report, &digest, id, &artifact)
        },
        |report| crate::scoped_report::recover(root, &report),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary e5fff149bc1ab9514b8c53302212bb2dee12d50e7c915452f4154373eb3b8ad3 Validate the relative address and project each inventory path to bytes for outside_paths.
fn outside_originals(path: &str, originals: &[OriginalIdentity]) -> Result<(), String> {
    crate::relative_path(path)?;
    let paths: Vec<_> = originals.iter().map(|o| o.path.as_bytes()).collect();
    outside_paths(path.as_bytes(), &paths).map_err(String::from)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 32ce07d102c3e33d6d40c86e312114a2b3e305fdf77584a4fe4ad457823c2020 Decode authenticated JSON and project trimmed text, byte length and original addresses for admission.
fn consumer(root: &Path, declaration: &Evidence) -> Result<Consumer, String> {
    let consumer: Consumer = decode(&evidence(root, declaration)?)?;
    admit_consumer(
        &consumer.schema,
        consumer.purpose.trim(),
        consumer.purpose.len(),
    )?;
    outside_originals(&declaration.path, &consumer.originals)?;
    Ok(consumer)
}
#[cfg(not(verus_keep_ghost))]
impl<F: FnMut() -> Result<(), String>> CreatePolicy for F {
    // verus-boundary d79d1f6eb12738ae6b3457c455c071542b9905ccdb0f8d3782e381ed20f5034d Invoke the host filesystem callback once and return its result as the CreatePolicy attempt.
    fn create(&mut self) -> Result<(), String> {
        self()
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 37a547814cf5b3a3472b0dcb4a6a6750d5dbac49621721a24326c3e397abdd25 Observe metadata and bind staging, flush, no-clobber publication and winner observation to the policy decisions.
fn install_default(host: &Path, source: &str) -> Result<(), String> {
    use std::{
        io::{self, Write},
        os::unix::fs::OpenOptionsExt,
    };

    let policy = host.join(POLICY_PATH);
    let target = policy_target(
        fs::symlink_metadata(&policy)
            .map(|entry| entry.is_file())
            .map_err(|e| (e.kind() == io::ErrorKind::NotFound, e.to_string())),
    )?;
    initialize_policy(target, &mut || {
        let source = no_symlink_parents(host, source)?;
        let mut input = fs::OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
            .open(&source)
            .map_err(|e| format!("{}: {e}", source.display()))?;
        install_policy(
            input.metadata().map_err(|e| e.to_string())?.is_file(),
            format!("expected a regular default policy at {}", source.display()),
            format!("cannot install {POLICY_PATH}"),
            || {
                let mut temporary = tempfile::Builder::new()
                    .prefix(".check-retention.")
                    .tempfile_in(host.join(".chrono-harness"))
                    .map_err(|e| e.to_string())?;
                io::copy(&mut input, &mut temporary)
                    .and_then(|_| temporary.flush())
                    .map_err(|e| e.to_string())?;
                Ok(temporary)
            },
            |temporary| temporary.persist_noclobber(&policy).is_ok(),
            || policy.is_file(),
        )
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary dc95e6e7eeccad16f1d8ab40206425df87cc9afc7898d033dd587ec5ed3716ac Connect invoke to host paths, bounded reads, JSON, artifact environment and native receipt rendering.
pub fn command(args: &[&str]) -> CliOutput {
    let reply = invoke(
        args,
        |root, source| install_default(Path::new(root), source),
        |host, request| {
            let root = fs::canonicalize(host).map_err(|e| e.to_string())?;
            let path = no_symlink_parents(&root, request)?;
            let mut bytes = Vec::new();
            fs::File::open(path)
                .map_err(|e| e.to_string())?
                .take(read_limit(65536))
                .read_to_end(&mut bytes)
                .map_err(|e| e.to_string())?;
            execute(&root, request_bytes(&bytes, decode)?)
        },
        |host, profile, scope, id_env, digest_env| {
            let root = fs::canonicalize(host).map_err(|e| e.to_string())?;
            let _activity = super::retention::read_scope(&root)?;
            let (config, _) = bounded_json(&root, profile, 1024 * 1024)?;
            let path = delivery_path(
                scope,
                config["execution_units"]["report_path"].as_str(),
                config["report_path"].as_str(),
                config["execution_units"]["units"][scope]["report_path"].as_str(),
                config["units"][scope]["report_path"].as_str(),
                config["policy"]["units"][scope]["report_path"].as_str(),
            )?;
            let (report, _) = bounded_json(&root, path, 64 * 1024 * 1024).map_err(|e| {
                format!("delivered check report unavailable at {path}: {e}; upload does not establish report production; delivery not acknowledged, original outcomes and roots preserved")
            })?;
            let (original, original_raw) = delivery_source(
                report["schema"].as_str(),
                crate::units::REPORT_REFERENCE,
                report["retained_report"].as_str(),
                report["report_path"].as_str(),
                || {
                    let reference = crate::units::ReportReference::deserialize(&report)
                        .map_err(|e| format!("delivery report reference: {e}"))?;
                    let raw = crate::prepared::read_original(&root, &reference.original, None)
                        .map_err(|e| format!("delivery original {} verification failed: {e}; delivery not acknowledged, original outcomes and roots preserved", reference.original.path))?;
                    Ok((reference.original.path, raw))
                },
                |original| {
                    let (_, raw) = bounded_json(&root, original, 64 * 1024 * 1024)?;
                    Ok((original.to_owned(), raw))
                },
            )?;
            let (artifact_id, artifact_digest) = upload_identity(
                std::env::var(id_env)
                    .ok()
                    .map(|id| id.parse().map_err(|_| ())),
                || std::env::var(digest_env).ok(),
            )?;
            execute(
                &root,
                Request::AcknowledgeDelivery {
                    report: original,
                    report_sha256: sha256(&original_raw),
                    artifact_id,
                    artifact_digest: artifact_digest.trim_start_matches("sha256:").into(),
                },
            )
        },
    );
    CliOutput {
        exit_code: reply.status,
        stdout: reply.value.map(|v| format!("{v}\n")).unwrap_or_default(),
        stderr: match (reply.status, reply.error) {
            (_, None) => String::new(),
            (1, Some(e)) => format!("{e}\n"),
            (_, Some(e)) => format!("E_RETENTION: {e}; policy {POLICY_PATH}\n"),
        },
    }
}
