//! Addressed retention metadata. The namespace contains declarations, not a
//! mutable inventory. Multi-record exclusion is limited to actual graph edges.
//! These synchronous mutations have no descendant owner. Their local leases
//! end on return even while an unrelated fork holds incidental fd copies.
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::super::scoped_report;
#[cfg(verus_keep_ghost)]
use super::super::{
    ObservationBinding, contains, current_value, matching_observation, next_observation,
    observation_accepted, observation_current, observation_epoch, observation_members,
    observation_owner, present, settle_observation_members,
};
#[cfg(verus_keep_ghost)]
use super::OriginalIdentity;
#[cfg(verus_keep_ghost)]
use super::identifiers;
#[cfg(not(verus_keep_ghost))]
use crate::scoped_report;
#[cfg(not(verus_keep_ghost))]
use crate::verified_identifiers as identifiers;
#[cfg(not(verus_keep_ghost))]
use crate::verified_release::{
    ObservationBinding, contains, matching_observation, next_observation, observation_epoch,
    observation_owner, settle_observation_members,
};
#[cfg(verus_keep_ghost)]
use std::collections::BTreeSet;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub open spec fn output_edge_matches(row: (&str, &[String]), source: Seq<char>,
    target: Seq<char>) -> bool
{
    row.0@ == source && exists|i: int| 0 <= i < row.1@.len()
        && (#[trigger] row.1@[i])@ == target
}

#[verifier::prophetic]
pub open spec fn output_reference_trace<'a, T, F>(outputs: &'a [T], observe: F,
    source: Seq<char>, target: Seq<char>, found: bool,
    trace: Seq<(&'a str, &'a [String])>) -> bool
    where F: Fn(&'a T) -> (&'a str, &'a [String]),
{
    trace.len() <= outputs.len()
        && (forall|i: int| 0 <= i < trace.len() ==>
            #[trigger] observe.ensures((&outputs@[i],), trace[i]))
        && if found {
            trace.len() > 0 && output_edge_matches(trace.last(), source, target)
                && forall|i: int| 0 <= i < trace.len() - 1 ==>
                    !output_edge_matches(#[trigger] trace[i], source, target)
        } else {
            trace.len() == outputs.len() && forall|i: int| 0 <= i < trace.len() ==>
                !output_edge_matches(#[trigger] trace[i], source, target)
        }
}

/// 借用实际记录；只有同一来源的完整引用匹配才提前返回，不分配投影库存。
pub fn objects_reference<'a, T, F>(outputs: &'a [T], source: &str, target: &str,
    observe: F) -> (found: bool)
    where F: Fn(&'a T) -> (&'a str, &'a [String]),
    requires forall|row: &'a T| observe.requires((row,)),
    ensures exists|trace: Seq<(&'a str, &'a [String])>| output_reference_trace(
        outputs, observe, source@, target@, found, trace),
{
    let ghost mut trace: Seq<(&'a str, &'a [String])> = Seq::empty();
    let mut index = 0;
    while index < outputs.len()
        invariant index <= outputs.len(), trace.len() == index,
            forall|row: &'a T| observe.requires((row,)),
            forall|i: int| 0 <= i < trace.len() ==>
                #[trigger] observe.ensures((&outputs@[i],), trace[i]),
            forall|i: int| 0 <= i < trace.len() ==>
                !output_edge_matches(#[trigger] trace[i], source@, target@),
        decreases outputs.len() - index,
    {
        let row = observe(&outputs[index]);
        proof { trace = trace.push(row); }
        if identifiers::equal_text(row.0, source) && contains(row.1, target) {
            assert(output_edge_matches(row, source@, target@));
            assert(output_reference_trace(outputs, observe, source@, target@, true, trace));
            return true;
        }
        index += 1;
    }
    assert(output_reference_trace(outputs, observe, source@, target@, false, trace));
    false
}

/// 选择父报告退役时，已观察的其他原件继续受保护。
pub fn preserve_frontier_original(id: &str, retiring: &str) -> (retain: bool)
    ensures retain == (id@ != retiring@),
{
    !identifiers::equal_text(id, retiring)
}

/// Only pending metadata edges of an already empty retiring report can advance
/// without physical path exclusion. Final address retirement still needs it.
pub fn metadata_only_retirement(retiring: bool, disposing: bool, sealed: bool,
    entries_empty: bool, pending_references: bool) -> (metadata_only: bool)
    ensures metadata_only == (retiring && disposing && sealed && entries_empty
        && pending_references),
{
    retiring && disposing && sealed && entries_empty && pending_references
}

/// 只有退役条件已满足且每个剩余引用均已载入时，才尝试共同持有物理路径。
pub fn metadata_path_ready(metadata_only: bool, references: &[String],
    loaded: &BTreeSet<String>) -> (ready: bool)
    requires vstd::laws_cmp::obeys_cmp::<String>(),
        vstd::std_specs::btree::btree_set_inv(loaded),
    ensures ready == (metadata_only && forall|i: int| 0 <= i < references@.len()
        ==> loaded.deep_view().contains(#[trigger] references@[i]@)),
{
    broadcast use vstd::std_specs::btree::lemma_btree_set_contains_ensures_if_obeys_cmp_deep_eq;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    if !metadata_only { return false; }
    let mut index = 0;
    while index < references.len()
        invariant
            vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
            vstd::std_specs::btree::btree_set_inv(loaded),
            0 <= index <= references@.len(),
            forall|i: int| 0 <= i < index
                ==> loaded.deep_view().contains(#[trigger] references@[i]@),
        decreases references@.len() - index,
    {
        if !loaded.contains(&references[index]) { return false; }
        index += 1;
    }
    true
}

pub(crate) fn registered_address<T, Check>(address: Result<String, String>, check: Check)
    -> (out: Result<String, String>)
    where Check: FnOnce(&String) -> Result<T, String>,
    requires address is Ok ==> check.requires((&address->Ok_0,)),
    ensures match address {
        Err(error) => out == Err::<String, String>(error),
        Ok(id) => match out {
            Err(error) => check.ensures((&id,), Err::<T, String>(error)),
            Ok(actual) => actual == id && exists|path: T| check.ensures((&id,), Ok::<T, String>(path)),
        },
    },
{
    let id = address?;
    check(&id)?;
    Ok(id)
}

pub(crate) open spec fn metadata_named(names: &[&str], name: &str) -> bool {
    exists|i: int| 0 <= i < names@.len() && (#[trigger] names@[i])@ == name@
}

fn metadata_name(names: &[&str], name: &str) -> (allowed: bool)
    ensures allowed == metadata_named(names, name),
{
    let mut i = 0;
    while i < names.len()
        invariant i <= names.len(), forall|j:int| 0 <= j < i ==> (#[trigger] names@[j])@ != name@,
        decreases names.len() - i,
    {
        if names[i] == name { return true; }
        i += 1;
    }
    false
}

/// Check a declared name before touching its native type or physical identity.
pub(crate) fn metadata_member<Regular, Identify>(names: &[&str], name: &str, regular: Regular, identify: Identify)
    -> (out: Result<String, String>)
    where Regular: FnOnce() -> Result<bool, String>, Identify: FnOnce() -> Result<String, String>,
    requires metadata_named(names, name) ==> regular.requires(()),
        metadata_named(names, name) && regular.ensures((), Ok::<bool, String>(true)) ==> identify.requires(()),
    ensures if !metadata_named(names, name) { out is Err && out->Err_0@ == "unknown metadata member; preserve directory"@ }
    else { exists|observed: Result<bool, String>| #[trigger] regular.ensures((), observed) && match observed {
        Err(error) => out == Err::<String, String>(error),
        Ok(false) => out is Err && out->Err_0@ == "unknown metadata member; preserve directory"@,
        Ok(true) => identify.ensures((), out),
    } },
{
    if !metadata_name(names, name) { return Err("unknown metadata member; preserve directory".to_owned()); }
    let observed = regular();
    assert(regular.ensures((), observed));
    if !observed? { return Err("unknown metadata member; preserve directory".to_owned()); }
    identify()
}

pub(crate) fn metadata_pending<Classify, Identify>(regular: Result<bool, String>, classify: Classify, identify: Identify)
    -> (out: Result<Option<String>, String>)
    where Classify: FnOnce() -> (bool, bool), Identify: FnOnce() -> Result<String, String>,
    requires regular == Ok::<bool, String>(true) ==> classify.requires(()),
        forall|name: (bool, bool)| regular == Ok::<bool, String>(true) && #[trigger] classify.ensures((), name) && name.0 ==> identify.requires(()),
    ensures match regular {
        Err(error) => out == Err::<Option<String>, String>(error),
        Ok(false) => out is Err && out->Err_0@ == "unknown metadata member; preserve directory"@,
        Ok(true) => exists|name: (bool, bool)| #[trigger] classify.ensures((), name) && if name.0 { match out {
            Err(error) => identify.ensures((), Err::<String, String>(error)),
            Ok(Some(id)) => identify.ensures((), Ok::<String, String>(id)),
            Ok(None) => false,
        } } else if name.1 { out == Ok::<_, String>(None) } else {
            out is Err && out->Err_0@ == "unknown metadata member; preserve directory"@
        },
    },
{
    if !regular? { return Err("unknown metadata member; preserve directory".to_owned()); }
    let name = classify();
    assert(classify.ensures((), name));
    let (pending, record) = name;
    if pending { return Ok(Some(identify()?)); }
    if record { Ok(None) } else { Err("unknown metadata member; preserve directory".to_owned()) }
}

pub(crate) fn empty_role_birth(ids: usize, attached: usize, summaries: usize, observation: bool)
    -> (out: Result<(), String>)
    ensures if ids == 0 && attached == 0 && summaries == 0 && !observation {
        out == Ok::<(), String>(())
    } else { out is Err && out->Err_0@ == "consumer pending record is not an empty birth; preserve metadata"@ },
{
    if ids != 0 || attached != 0 || summaries != 0 || observation {
        Err("consumer pending record is not an empty birth; preserve metadata".to_owned())
    } else { Ok(()) }
}

pub(crate) fn role_deadline(previous: u64, required: u64, observed: u64) -> (plan: (u64, bool))
    ensures plan.0 == if required < previous { required } else { previous },
        plan.1 == (required < previous && required > observed),
{
    if required < previous { (required, required > observed) } else { (previous, false) }
}

pub(crate) fn role_prunable(ids: usize, attached: usize) -> (ready: bool)
    ensures ready == (ids == 0 && attached == 0),
{
    ids == 0 && attached == 0
}

pub(crate) fn role_expired<Room>(deadline: u64, observed: u64, room: Room) -> (ready: bool)
    where Room: FnOnce() -> bool,
    requires deadline <= observed ==> room.requires(()),
    ensures if deadline <= observed { room.ensures((), ready) } else { !ready },
{
    deadline <= observed && room()
}

pub(crate) fn partition_root(ids: Vec<String>) -> (out: Option<Vec<String>>)
    ensures out == if ids@.len() == 0 { None } else { Some(ids) },
{
    if ids.is_empty() { None } else { Some(ids) }
}

pub(crate) fn partition_cursor<Find>(maintenance: bool, find: Find) -> (cursor: usize)
    where Find: FnOnce() -> Option<usize>,
    requires maintenance ==> find.requires(()),
    ensures if maintenance { exists|actual: Option<usize>| #[trigger] find.ensures((), actual)
        && cursor == match actual { Some(value) => value, None => 0 } } else { cursor == 0 },
{
    if !maintenance { return 0; }
    let actual = find();
    assert(find.ensures((), actual));
    match actual { Some(value) => value, None => 0 }
}

/// Charge a protected or failed visit only when the selected operation has
/// spent no nodes of the round budget itself.
pub(crate) open spec fn charged_role_visit(before: usize, visited: (Result<bool, String>, usize), out: (Result<bool, String>, usize)) -> bool {
    out.0 == visited.0 && out.1 as int == if visited.1 == before { before as int + 1 } else { visited.1 as int }
}

pub(crate) fn role_visit<Classify, Retiring, Registered>(available: bool, before: usize, classify: Classify,
    retiring: Retiring, registered: Registered) -> (out: (Result<bool, String>, usize))
    where Classify: FnOnce() -> bool,
        Retiring: FnOnce(usize) -> (Result<bool, String>, usize),
        Registered: FnOnce(usize) -> (Result<bool, String>, usize),
    requires available ==> before < usize::MAX && classify.requires(()),
        available && classify.ensures((), true) ==> retiring.requires((before,)),
        available && classify.ensures((), false) ==> registered.requires((before,)),
    ensures if !available { out == (Ok::<bool, String>(false), before) } else {
        (classify.ensures((), true) && exists|result: (Result<bool, String>, usize)|
            #[trigger] retiring.ensures((before,), result) && charged_role_visit(before, result, out))
        || (classify.ensures((), false) && exists|result: (Result<bool, String>, usize)|
            #[trigger] registered.ensures((before,), result) && charged_role_visit(before, result, out))
    },
{
    if !available { return (Ok(false), before); }
    let staged = classify();
    let result = if staged { retiring(before) } else { registered(before) };
    assert(if staged { retiring.ensures((before,), result) } else { registered.ensures((before,), result) });
    let count = if result.1 == before { before + 1 } else { result.1 };
    (result.0, count)
}

pub(crate) fn report_allocation(allocated: Option<u64>, measured: bool) -> (out: Option<u64>)
    ensures out == if measured { allocated } else { None },
{
    if measured { allocated } else { None }
}

pub(crate) fn migration_expiries(expires: u64, metadata: u64, deadline: Option<u64>, already_changed: bool,
    lifetime_changed: bool) -> (out: (u64, u64, bool))
    ensures out.0 == if deadline is Some && deadline->Some_0 < expires { deadline->Some_0 } else { expires },
        out.1 == if deadline is Some && deadline->Some_0 < metadata { deadline->Some_0 } else { metadata },
        out.2 == (already_changed || lifetime_changed || out.0 != expires || out.1 != metadata),
{
    let (next, next_metadata) = match deadline {
        Some(at) => (if at < expires { at } else { expires }, if at < metadata { at } else { metadata }),
        None => (expires, metadata),
    };
    (next, next_metadata, already_changed || lifetime_changed || next != expires || next_metadata != metadata)
}

pub(crate) fn rebind_if_changed<Save>(changed: bool, save: Save) -> (out: Result<(), String>)
    where Save: FnOnce() -> Result<(), String>,
    requires changed ==> save.requires(()),
    ensures if changed { save.ensures((), out) } else { out == Ok::<(), String>(()) },
{
    if changed { save() } else { Ok(()) }
}

pub(crate) fn local_slot_terminal<Exit>(producer: &str, tree: bool, phase: &str, sealed: bool, exit: Exit)
    -> (terminal: bool)
    where Exit: FnOnce() -> Option<u64>,
    requires producer@ == "check-original"@ && !tree && phase@ == "released"@ && sealed ==> exit.requires(()),
    ensures if producer@ == "check-original"@ && !tree && phase@ == "released"@ && sealed {
        exists|code: Option<u64>| #[trigger] exit.ensures((), code) && terminal == (code == Some(0u64))
    } else { !terminal },
{
    if producer != "check-original" || tree || phase != "released" || !sealed { return false; }
    let code = exit();
    assert(exit.ensures((), code));
    code == Some(0)
}

pub(crate) fn local_slot_ready<Other>(deadline: u64, observed: u64, terminal: bool, other: Other)
    -> (ready: bool)
    where Other: FnOnce() -> bool,
    requires other.requires(()),
    ensures exists|shared: bool| #[trigger] other.ensures((), shared)
        && ready == (deadline <= observed && terminal && !shared),
{
    let shared = other();
    scoped_report::local_slot_expired(deadline, observed, terminal, !shared)
}

/// Migration accepts the requested policy or its actual current binding only.
pub(crate) fn partition_policy<Current>(recorded: &str, requested: &str, current: Current) -> (out: Result<(), String>)
    where Current: FnOnce() -> String,
    requires recorded@ != requested@ ==> current.requires(()),
    ensures if recorded@ == requested@ { out == Ok::<(), String>(()) } else {
        exists|digest: String| #[trigger] current.ensures((), digest) && if digest@ == recorded@ {
            out == Ok::<(), String>(())
        } else { out is Err && out->Err_0@ == "retention policy migration required; original record preserved"@ }
    },
{
    if recorded == requested { return Ok(()); }
    let digest = current();
    assert(current.ensures((), digest));
    if recorded == digest.as_str() { Ok(()) }
    else { Err("retention policy migration required; original record preserved".to_owned()) }
}

pub(crate) enum PartitionRole {
    Attached,
    NotMember,
    Interrupted,
}

pub(crate) open spec fn partition_membership(member: Option<bool>) -> PartitionRole {
    match member {
        Some(true) => PartitionRole::Attached,
        Some(false) => PartitionRole::NotMember,
        None => PartitionRole::Interrupted,
    }
}

/// An excluded role's actual membership is authoritative, including absence
/// of the member. Only an unobserved role may be read from its native address.
pub(crate) fn partition_role<Read>(cached: Option<bool>, read: Read) -> (out: Result<PartitionRole, String>)
    where Read: FnOnce() -> Result<Option<bool>, String>,
    requires cached is None ==> read.requires(()),
    ensures if cached is Some { out == Ok::<PartitionRole, String>(partition_membership(cached)) } else {
        match out {
            Err(error) => read.ensures((), Err::<Option<bool>, String>(error)),
            Ok(actual) => exists|observed: Option<bool>| #[trigger] read.ensures((), Ok::<Option<bool>, String>(observed))
                && actual == partition_membership(observed),
        }
    },
{
    let member = match cached { Some(member) => Some(member), None => read()? };
    Ok(match member {
        Some(true) => PartitionRole::Attached,
        Some(false) => PartitionRole::NotMember,
        None => PartitionRole::Interrupted,
    })
}

pub(crate) fn partition_member<Known>(partial: bool, known: Known) -> (member: bool)
    where Known: FnOnce() -> bool,
    requires partial ==> known.requires(()),
    ensures if partial { known.ensures((), member) } else { member },
{
    !partial || known()
}

pub(crate) fn partition_path_member<Check>(record: Option<(String, Option<String>)>, check: Check)
    -> (out: Result<Option<String>, String>)
    where Check: FnOnce(&String) -> Result<bool, String>,
    requires record is Some ==> check.requires((&record->Some_0.0,)),
    ensures match record {
        None => out == Ok::<Option<String>, String>(None),
        Some((path, id)) => exists|checked: Result<bool, String>| #[trigger] check.ensures((&path,), checked)
            && match checked {
                Err(error) => out == Err::<Option<String>, String>(error),
                Ok(true) => out == Ok::<Option<String>, String>(id),
                Ok(false) => out is Err && out->Err_0@ == "retention path declaration address changed"@,
            },
    },
{
    let Some((path, id)) = record else { return Ok(None); };
    let checked = check(&path);
    assert(check.ensures((&path,), checked));
    if !checked? { return Err("retention path declaration address changed".to_owned()); }
    Ok(id)
}

pub(crate) fn report_inventory<Collect, T>(enabled: bool, collect: Collect) -> (out: Vec<T>)
    where Collect: FnOnce() -> Vec<T>,
    requires enabled ==> collect.requires(()),
    ensures if enabled { collect.ensures((), out) } else { out@.len() == 0 },
{
    if enabled { collect() } else { Vec::new() }
}

pub(crate) fn round_original<'a, Inspect>(selected: &'a str, independent: bool, single: bool,
    retiring: Option<&'a str>, inspect: Inspect) -> (out: Option<&'a str>)
    where Inspect: FnOnce(&'a str) -> bool,
    requires !independent && single && retiring is Some ==> inspect.requires((retiring->Some_0,)),
    ensures if independent { out == Some(selected) }
        else if single && retiring is Some {
            (out == retiring && inspect.ensures((retiring->Some_0,), true))
            || (out is None && inspect.ensures((retiring->Some_0,), false))
        } else { out is None },
{
    if independent { return Some(selected); }
    if single {
        if let Some(report) = retiring {
            if inspect(report) { return Some(report); }
        }
    }
    None
}

pub(crate) fn independent_round_output(references: usize, sealed: bool, overflow: bool,
    expires: u64, observed: u64, phase: &str) -> (out: bool)
    ensures out == (references == 0 && sealed && !overflow && expires <= observed
        && (phase@ == "released"@ || phase@ == "disposing"@)),
{
    references == 0 && sealed && !overflow && expires <= observed && (phase == "released" || phase == "disposing")
}

pub(crate) fn retiring_round_output(phase: &str, sealed: bool, entries: usize, overflow: bool,
    references: usize, expires: u64, observed: u64) -> (out: bool)
    ensures out == (phase@ == "disposing"@ && sealed && entries == 0 && !overflow && references != 0 && expires <= observed),
{
    phase == "disposing" && sealed && entries == 0 && !overflow && references != 0 && expires <= observed
}

pub(crate) fn round_selection<'a, T, Select, Global>(originals: Option<&'a [String]>, select: Select, global: Global)
    -> (out: Result<T, String>)
    where Select: FnOnce(&'a [String]) -> Result<T, String>, Global: FnOnce() -> Result<T, String>,
    requires originals is Some ==> select.requires((originals->Some_0,)), originals is None ==> global.requires(()),
    ensures match originals { Some(ids) => select.ensures((ids,), out), None => global.ensures((), out) },
{
    match originals { Some(ids) => select(ids), None => global() }
}

pub(crate) enum SweepAddress { Transaction, Object, Role }

pub(crate) fn sweep_address(namespace: &str) -> (out: SweepAddress)
    ensures out == if namespace@ == "transaction-gates"@ { SweepAddress::Transaction }
        else if namespace@ == "objects"@ { SweepAddress::Object } else { SweepAddress::Role },
{
    if namespace == "transaction-gates" { SweepAddress::Transaction }
    else if namespace == "objects" { SweepAddress::Object } else { SweepAddress::Role }
}

pub(crate) fn run_sweep_address<'a, A, T, Transaction, Object, Role>(kind: SweepAddress, address: &'a A,
    observing: bool, transaction: Transaction, object: Object, role: Role) -> (out: Result<T, String>)
    where Transaction: FnOnce(&'a A) -> Result<T, String>, Object: FnOnce(&'a A, bool) -> Result<T, String>,
        Role: FnOnce() -> Result<T, String>,
    requires kind is Transaction ==> transaction.requires((address,)),
        kind is Object ==> object.requires((address, observing)), kind is Role ==> role.requires(()),
    ensures match kind {
        SweepAddress::Transaction => transaction.ensures((address,), out),
        SweepAddress::Object => object.ensures((address, observing), out),
        SweepAddress::Role => role.ensures((), out),
    },
{
    match kind {
        SweepAddress::Transaction => transaction(address),
        SweepAddress::Object => object(address, observing),
        SweepAddress::Role => role(),
    }
}

pub(crate) fn role_initial<R, Recover>(record: Option<R>, recover: Recover) -> (out: Result<Option<R>, String>)
    where Recover: FnOnce() -> Result<Option<R>, String>,
    requires record is None ==> recover.requires(()),
    ensures match record { Some(value) => out == Ok::<Option<R>, String>(Some(value)), None => recover.ensures((), out) },
{
    match record { Some(value) => Ok(Some(value)), None => recover() }
}

pub(crate) fn role_observations<Load>(retained: bool, load: Load) -> (out: Result<(), String>)
    where Load: FnOnce() -> Result<(), String>,
    requires !retained ==> load.requires(()),
    ensures if retained { out == Ok::<(), String>(()) } else { load.ensures((), out) },
{
    if retained { Ok(()) } else { load() }
}
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::ownership::DirectoryLease;
#[cfg(not(verus_keep_ghost))]
use crate::verified_release as verified;
#[cfg(not(verus_keep_ghost))]
use manifest::seal_policy as declarations;

// A sweep observes independently bounded rounds. These counts describe actual
// observations, not a deduplicated inventory or a new source of deletion rights.
#[cfg(not(verus_keep_ghost))]
struct SweepReport {
    value: Value,
}
#[cfg(not(verus_keep_ghost))]
impl SweepReport {
    // verus-boundary a27b766eb5026335167e74e501e90f1a007dfd541b3b2881aabf21c492990564 Construct the native JSON sweep projection with the original policy bounds and initial counters.
    fn new(policy: &Policy) -> Self {
        Self {
            value: json!({
                "schema":"chrono-output-retention-sweep/v1",
                "scope":{"kind":"visited-declarations","complete":false},
                "remaining_outputs":null,"physical_bytes_reclaimed":null,
                "completed_work":"not-claimed","removed_logical_bytes":0,
                "limits_per_round":{"nodes":policy.max_nodes_per_round,
                    "metadata_bytes":policy.max_metadata_bytes_per_round,
                    "verified_bytes":policy.max_bytes_per_round,
                    "millis":policy.max_millis_per_round},
                "observed_work":{"attempted_rounds":0,"reported_rounds":0,
                    "failed_rounds":0,"nodes":0,"metadata_bytes":0,"verified_bytes":0},
                "round_maxima":{"nodes":0,"metadata_bytes":0,"verified_bytes":0},
                "observations":{"disposed":0,"protected":0,"accounting_errors":0},
                "samples":{"payload_byte_limit":65536,"payload_bytes":0,"omitted":0,"items":[]},
                "enumeration":{}
            }),
        }
    }
    // verus-boundary 619c83632612cb32c5670b2caba93c13c8565894c48982172d6390fdc780d44a Read and update a JSON counter using sweep_counter for format and checked addition.
    fn add(value: &mut Value, amount: u64) -> Result<(), String> {
        *value = json!(verified::sweep_counter(value.as_u64(), amount)?);
        Ok(())
    }
    // verus-boundary a6c9eaec176e4ab0bb5a0dd98471f54be223bccfad5e265a421723ecdc63adb9 Serialize a real observation and pass its byte length and sample counters to sweep_sample. Append or charge the omitted counter as selected.
    fn observation(
        &mut self,
        namespace: &str,
        address: Option<&str>,
        kind: &str,
        observation: Value,
    ) -> Result<(), String> {
        Self::add(&mut self.value["observations"][kind], 1)?;
        let sample = json!({"namespace":namespace,"address":address,
            "kind":kind,"observation":observation});
        let bytes = serde_json::to_vec(&sample)
            .map_err(|e| e.to_string())?
            .len() as u64;
        let samples = &mut self.value["samples"];
        let used = samples["payload_bytes"].as_u64();
        let limit = samples["payload_byte_limit"].as_u64();
        verified::sweep_sample(
            samples,
            used,
            bytes,
            limit,
            |samples, total| {
                samples["payload_bytes"] = json!(total);
                samples["items"]
                    .as_array_mut()
                    .ok_or("sweep samples")?
                    .push(sample);
                Ok(())
            },
            |samples| Self::add(&mut samples["omitted"], 1),
        )
    }
    // verus-boundary 23e8f8d6512eff45e56e55636a8c78eb7b86a7769a7ce16c57b4849ee9fdf466 Project the attempted counter and original round through sweep_round. Bind check_rows to ordered costs, retirements and observations, applying sweep_maximum to each measured field.
    fn round(
        &mut self,
        namespace: &str,
        address: &str,
        round: Result<Value, String>,
    ) -> Result<(), String> {
        let attempt = Self::add(&mut self.value["observed_work"]["attempted_rounds"], 1);
        verified::sweep_round(
            attempt.map(|()| self),
            round,
            |sweep, round| {
                Self::add(&mut sweep.value["observed_work"]["reported_rounds"], 1)?;
                let costs = ["nodes", "metadata_bytes", "verified_bytes"];
                let sweep = declarations::check_rows(&costs, sweep, |sweep, &field| {
                    let amount = round[field].as_u64().ok_or("sweep round cost")?;
                    Self::add(&mut sweep.value["observed_work"][field], amount)?;
                    let prev = sweep.value["round_maxima"][field].as_u64();
                    sweep.value["round_maxima"][field] =
                        json!(verified::sweep_maximum(prev, amount)?);
                    Ok(sweep)
                })?;
                Self::add(
                    &mut sweep.value["removed_logical_bytes"],
                    round["removed_logical_bytes"]
                        .as_u64()
                        .ok_or("sweep removed logical bytes")?,
                )?;
                let retired = round["retired_object_metadata"]
                    .as_array()
                    .map(Vec::as_slice)
                    .unwrap_or(&[]);
                let sweep = declarations::check_rows(retired, sweep, |sweep, id| {
                    sweep.observation(
                        namespace,
                        Some(address),
                        "disposed",
                        json!({"kind":"object-metadata","id":id,"original":"verified-absent"}),
                    )?;
                    Ok(sweep)
                })?;
                let kinds = ["disposed", "protected", "accounting_errors"];
                declarations::check_rows(&kinds, sweep, |sweep, &kind| {
                    let rows = round[kind].as_array().ok_or("sweep round observations")?;
                    declarations::check_rows(rows, sweep, |sweep, observation| {
                        sweep.observation(namespace, Some(address), kind, observation.clone())?;
                        Ok(sweep)
                    })
                })?;
                Ok(())
            },
            |sweep, error| {
                Self::add(&mut sweep.value["observed_work"]["failed_rounds"], 1)?;
                sweep.observation(
                    namespace,
                    Some(address),
                    "accounting_errors",
                    json!({"reason":error,"completion":"not-established"}),
                )
            },
        )
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Object {
    schema: String,
    directory_identity: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    volume_attachment: Option<String>,
    policy_sha256: String,
    id: String,
    path: String,
    output: Option<OutputRecord>,
    incoming: BTreeSet<String>,
    roles: BTreeSet<String>,
    #[serde(deserialize_with = "strict_summaries")]
    summaries: Vec<Value>,
    retired_leases: Vec<Node>,
    cursor: usize,
    metadata_expires: u64,
    prune_path: Option<String>,
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct Role {
    observation: Option<ObservationOrder>,
    schema: String,
    directory_identity: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    volume_attachment: Option<String>,
    role: String,
    ids: Vec<String>,
    attached: BTreeSet<String>,
    metadata_expires: u64,
    #[serde(deserialize_with = "strict_summaries")]
    summaries: Vec<Value>,
}
verus! {
/// One actual request qualified by its enrolled producer output.
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct ObservationToken {
    pub role: String,
    pub epoch: String,
    pub serial: u64,
    pub attempt: u64,
    pub original: OriginalIdentity,
}
impl ObservationToken {
    pub fn binding(&self) -> (out: ObservationBinding<'_>)
        ensures out.role@ == self.role@, out.epoch@ == self.epoch@,
            out.id@ == self.original.id@, out.path@ == self.original.path@,
            out.physical@ == self.original.identity@,
            out.serial == self.serial, out.attempt == self.attempt,
    {
        ObservationBinding {
            role: &self.role,
            epoch: &self.epoch,
            id: &self.original.id,
            path: &self.original.path,
            physical: &self.original.identity,
            serial: self.serial,
            attempt: self.attempt,
        }
    }
}
#[cfg_attr(not(verus_keep_ghost), derive(Clone, PartialEq, Serialize, Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
struct ObservationOrder {
    epoch: String,
    issued: u64,
    accepted: u64,
    current: Option<String>,
}

impl ObservationOrder {
    /// The caller may return a token or acknowledge settlement only after both
    /// the pending root update and the exclusion check allow saving this order.
    fn commit<T,S,W>(self, value: T, updated: Result<(),String>, stable: S, save: W)
        -> (out: Result<T,String>)
        where S: FnOnce() -> Result<(),String>, W: FnOnce(Self) -> Result<(),String>,
        requires updated is Ok ==> stable.requires(()),
            updated is Ok && stable.ensures((),Ok(())) ==> save.requires((self,)),
        ensures match updated {
            Err(e) => out == Err::<T,String>(e),
            Ok(()) => (out is Err && stable.ensures((),Err(out->Err_0)))
                || (stable.ensures((),Ok(())) && match out {
                    Ok(v) => v == value && save.ensures((self,),Ok(())),
                    Err(e) => save.ensures((self,),Err(e)),
                }),
        },
    {
        updated?;
        stable()?;
        save(self)?;
        Ok(value)
    }

    /// Keep the epoch and prior acceptance on retries. Only a new owner needs a digest.
    fn issue<F>(prior: Option<Self>, empty: bool, unattached: bool, role: String,
        original: OriginalIdentity, attempt: u64, digest: F)
        -> (out: Result<(Self, ObservationToken), String>)
        where F: FnOnce(&OriginalIdentity) -> Result<String,String>,
        requires prior is None && empty && unattached ==> digest.requires((&original,)),
        ensures match out {
            Ok((order, token)) => token.role == role && token.original == original
                && token.attempt == attempt && token.serial == order.issued
                && token.epoch == order.epoch && match prior {
                    Some(p) => order.issued == p.issued + 1 && order.epoch == p.epoch
                        && order.accepted == p.accepted && order.current == p.current,
                    None => empty && unattached && order.issued == 1 && order.accepted == 0
                        && order.current is None && digest.ensures((&original,), Ok(order.epoch)),
                },
            Err(e) => match prior {
                Some(p) => p.issued == u64::MAX && e@ == "observation sequence exhausted"@,
                None => if empty && unattached { digest.ensures((&original,), Err(e)) }
                    else { e@ == "ordinary consumer cannot become an observation owner"@ },
            },
        },
    {
        if !observation_owner(prior.is_some(), empty, unattached) {
            return Err("ordinary consumer cannot become an observation owner".to_string());
        }
        let mut order = match prior {
            Some(p) => p,
            None => Self { epoch: digest(&original)?, issued: 0, accepted: 0, current: None },
        };
        let Some(serial) = next_observation(order.issued) else {
            return Err("observation sequence exhausted".to_string());
        };
        order.issued = serial;
        let token = ObservationToken { role, epoch: order.epoch.clone(), serial, attempt, original };
        Ok((order, token))
    }

    /// Only the bound, actually observed serial can supersede the current member.
    fn settle(prior: Option<Self>, ids: &[String], unattached: bool, request: &ObservationToken,
        observed: Option<(&ObservationToken, bool)>)
        -> (out: Result<Option<(Self,Vec<String>)>, String>)
        ensures match prior {
            None => if ids.len() == 0 && unattached { out == Ok(None) }
                else { out is Err && out->Err_0@ == "observation owner is not registered"@ },
            Some(p) => {
                let fact = match observed { Some((o,active)) => Some((o.serial,active)), None => None };
                let matches = match observed {
                    None => true,
                    Some((o,_)) => o.role@ == request.role@ && o.epoch@ == request.epoch@
                        && o.original.id@ == request.original.id@ && o.original.path@ == request.original.path@
                        && o.original.identity@ == request.original.identity@
                        && 0 < o.serial <= request.serial && 0 < o.attempt <= request.attempt,
                };
                if !matches {
                    out is Err && out->Err_0@ == "observation does not belong to this returned request"@
                } else if !present(ids@,request.original.id@) { out == Ok(None) }
                else if p.epoch@ != request.epoch@ || request.serial > p.issued {
                    out is Err && out->Err_0@ == "observation epoch/sequence differs"@
                } else { match out {
                    Ok(Some((order,members))) => order.epoch == p.epoch && order.issued == p.issued
                        && order.accepted == observation_accepted(p.accepted,fact)
                        && current_value(order.current) == observation_current(request.original.id,p.current,p.accepted,fact)
                        && members@ == observation_members(ids@,request.original.id,p.current,p.accepted,fact),
                    _ => false,
                } }
            },
        },
    {
        let Some(mut order) = prior else {
            if observation_owner(false, ids.len() == 0, unattached) { return Ok(None); }
            return Err("observation owner is not registered".to_string());
        };
        let fact = match observed {
            Some((token,active)) => {
                if !matching_observation(&request.binding(), &token.binding()) {
                    return Err("observation does not belong to this returned request".to_string());
                }
                Some((token.serial,active))
            },
            None => None,
        };
        let id = &request.original.id;
        if !contains(ids,id.as_str()) { return Ok(None); }
        if !observation_epoch(true, identifiers::equal_text(order.epoch.as_str(), request.epoch.as_str()),
            request.serial, order.issued) {
            return Err("observation epoch/sequence differs".to_string());
        }
        let settled = settle_observation_members(ids, id, &order.current, order.accepted, fact);
        order.accepted = settled.accepted;
        order.current = settled.current;
        Ok(Some((order,settled.members)))
    }
}
}
#[derive(Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct Address {
    path: String,
    output: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    metadata_expires: Option<u64>,
}
#[cfg(not(verus_keep_ghost))]
use verified::PathAccess;
#[cfg(not(verus_keep_ghost))]
pub(super) struct Gate {
    leases: Vec<DirectoryLease>,
    pub(super) removal_writes: BTreeMap<String, manifest::Entry>,
    objects: RefCell<BTreeMap<String, Object>>,
    roles: RefCell<BTreeMap<String, Role>>,
    paths: BTreeMap<String, PathBuf>,
    exclusive_paths: BTreeSet<String>,
    maintenance: bool,
    partial_membership: bool,
    retiring_report: Option<String>,
    retained_dependencies: BTreeSet<String>,
    maintenance_targets: BTreeSet<String>,
    unvisited_relations: BTreeSet<String>,
}
#[cfg(not(verus_keep_ghost))]
impl Gate {
    // verus-boundary 1cd9622ad5adec41bbe36c49ab4b7a21b60f9f3189b4069a500b72a60a64b75b Read membership in the live exclusive lease set for slot_directory and the original owner checks.
    pub(super) fn excludes_path(&self, path: &str) -> bool {
        self.exclusive_paths.contains(path)
    }
    // verus-boundary 01fc2be7af96b35d805c345af52919a7e4e8a60710d805c3982ee156bf9c813f Borrow the optional report ID for text_is.
    pub(super) fn retiring_report(&self, id: &str) -> bool {
        declarations::text_is(self.retiring_report.as_deref(), id)
    }
    // verus-boundary de78fa46076dd54373ffe99b8d1f199c9681a3a4dd84450be08aee153932d889 Borrow the locked set of protected originals for check_references and maintenance without copying or mutating it.
    pub(super) fn retained_dependencies(&self) -> &BTreeSet<String> {
        &self.retained_dependencies
    }
    // verus-boundary 429d2dc0ff854f3b69314d1f7b874e6765deb429d5a35121ab0016d77c558a58 Supply retained dependency and maintenance target set lookups to maintain_member.
    pub(super) fn maintains_output(&self, id: &str) -> bool {
        declarations::maintain_member(self.retained_dependencies.contains(id), || {
            self.maintenance_targets.contains(id)
        })
    }
    // verus-boundary df090b321a7a842cf0e69a20349182c15867e08af38d99a3d9774d75495e7ba2 Project the exact loaded object's optional manifest and retired capabilities into retained_measurements in address order.
    fn measurements(&self, max_output_bytes: u64) -> BTreeMap<String, [Option<u64>; 8]> {
        self.objects
            .borrow()
            .iter()
            .map(|(id, record)| {
                (
                    id.clone(),
                    declarations::retained_measurements(
                        record
                            .output
                            .as_deref()
                            .map(|o| declarations::RetainedOutput {
                                manifest: &o.manifest,
                                phase: &o.phase,
                                length: o.length,
                                removed: o.removed_logical_bytes,
                                reserved: o.reserved_bytes,
                                limit: o.byte_limit,
                            }),
                        record.retired_leases.len(),
                        max_output_bytes,
                    ),
                )
            })
            .collect()
    }
    // verus-boundary d4918b154cd69bc018c9b8b8351fe363d35658b5f899039f8554c938da3a72ab Observe each native directory lease through check_rows in acquisition order.
    pub(super) fn stable(&self) -> Result<(), String> {
        declarations::check_rows(&self.leases, (), |(), lease| lease.stable())
    }
}
#[cfg(not(verus_keep_ghost))]
#[path = "read_access.rs"]
pub(super) mod read_access;

#[cfg(not(verus_keep_ghost))]
impl Inventory {
    /// Keep the consumer excluded, visiting only one member at a time. Install
    /// every requested member before releasing obsolete ones; failures retain
    /// conservative protection. No file descriptor set scales with membership.
    // verus-boundary e768ab7f39773b15f6e4190fcbae2f503e5191d0774fe8105905e170e66e9007 Supplies the role lease, BTree projections and per-address IO to requested_member, membership_plan, check_address and ordered reconcile.
    pub(super) fn partition_reference_paths(
        &self,
        consumer: &str,
        paths: &[String],
        prune_only: bool,
    ) -> Result<(), String> {
        use manifest::seal_policy::{
            check_address, check_rows, existing_root, membership_known, membership_plan,
            membership_update, reconcile, reference_output, remember_request, requested_member,
            role_request,
        };
        role_request(consumer.len())?;
        check_rows(paths, (), |(), path| crate::relative_path(path))?;
        let directory = self.role_directory(consumer)?;
        fs::create_dir_all(&directory).map_err(|error| error.to_string())?;
        let lease = DirectoryLease::acquire_local(&directory, true, Some(Duration::from_secs(5)))?
            .ok_or("retention consumer metadata is busy")?;
        self.stable(&lease)?;
        let current = self.read_role(consumer)?;
        let fresh = current.is_none();
        let role = current.unwrap_or(Role {
            observation: None,
            schema: "chrono-retained-role/v2".into(),
            directory_identity: identity(&directory)?,
            volume_attachment: self.volume_attachment.clone(),
            role: consumer.into(),
            ids: vec![],
            attached: BTreeSet::new(),
            metadata_expires: self.metadata_creation_expiry()?,
            summaries: vec![],
        });
        // Even failed admissions leave a typed, finitely retained declaration.
        membership_update(fresh, || {
            self.write_metadata(&directory.join("record.json"), &role)
        })?;
        // Publishers lock paths before the role, so neither pass may wait here.
        let resolve = |path: &String| {
            self.addressed_gate_scope(
                &[],
                std::slice::from_ref(path),
                &[],
                None,
                false,
                false,
                true,
            )
        };
        let known =
            |role: &Role, id: &str| membership_known(&role.ids, id, role.attached.contains(id));
        let (requested, next) = check_rows(
            paths,
            (BTreeMap::new(), BTreeSet::new()),
            |(requested, mut next), path| {
                let gate = resolve(path)?;
                let ledger = self.load(&gate)?;
                let output = reference_output(&ledger.outputs, path.as_bytes(), |o| {
                    (o.path.as_bytes(), o.tree)
                });
                let selected = requested_member(
                    output.map(|o| (o, o.phase.as_str(), known(&role, &o.id))),
                    prune_only,
                    |o| o.admit(now()?),
                )?;
                let id = selected.map(|o| o.id.clone());
                next.extend(id.iter().cloned());
                let requested = remember_request(requested, prune_only, |mut requests| {
                    requests.insert(path.clone(), id);
                    requests
                });
                Ok((requested, next))
            },
        )?;
        let related: BTreeSet<_> = role
            .ids
            .iter()
            .chain(role.attached.iter())
            .chain(next.iter())
            .collect();
        let size = related.len();
        let same = role
            .observation
            .is_some()
            .then(|| role.ids.iter().cloned().collect::<BTreeSet<_>>() == next);
        membership_plan(
            size,
            self.policy.max_related_outputs,
            same,
            role,
            |mut role| {
                let ordered_paths: Vec<_> = requested.into_iter().collect();
                reconcile(
                    &ordered_paths,
                    &mut role,
                    |role, (path, expected)| {
                        let gate = resolve(path)?;
                        let ledger = self.load(&gate)?;
                        let expected = expected.as_ref();
                        manifest::seal_policy::protect_known(expected, |id| {
                            membership_update(!known(role, id), || {
                                self.admit(&ledger, std::slice::from_ref(id))
                            })
                        })?;
                        let actual = reference_output(&ledger.outputs, path.as_bytes(), |o| {
                            (o.path.as_bytes(), o.tree)
                        });
                        check_address(
                            expected.map(String::as_str),
                            actual.map(|o| o.id.as_str()),
                            |id| self.save_membership_component(gate, &lease, role, Some(id)),
                        )?;
                        Ok(role)
                    },
                    |role| {
                        role.ids
                            .iter()
                            .chain(role.attached.iter())
                            .filter(|id| !next.contains(*id))
                            .cloned()
                            .collect::<BTreeSet<_>>()
                            .into_iter()
                            .collect()
                    },
                    |role, id| {
                        let gate = self.addressed_gate_scope(
                            std::slice::from_ref(id),
                            &[],
                            &[],
                            None,
                            false,
                            false,
                            true,
                        )?;
                        self.save_membership_component(gate, &lease, role, None)?;
                        Ok(role)
                    },
                    || self.stable(&lease),
                )?;
                let ordered: Vec<_> = next.into_iter().collect();
                membership_update(existing_root(Some(&role.ids), &ordered).is_err(), || {
                    role.ids = ordered;
                    self.write_metadata(&directory.join("record.json"), &role)
                })?;
                self.stable(&lease)
            },
            || self.stable(&lease),
        )
    }

    // verus-boundary 1494a2abcec017c7758f0ee1ef1dd0191544d97a7c9832843cbf2b0d703bd424 Projects the excluded component through membership_edit and persists the resulting ledger while holding the role lease.
    fn save_membership_component(
        &self,
        mut gate: Gate,
        lease: &DirectoryLease,
        role: &mut Role,
        keep: Option<&str>,
    ) -> Result<(), String> {
        self.stable(lease)?;
        // Reuse the existing component projection and conservative inbound /
        // root / obsolete-backreference publication order. Outward dependencies
        // and all members outside this exclusion stay unchanged.
        gate.partial_membership = true;
        gate.roles
            .borrow_mut()
            .insert(role.role.clone(), role.clone());
        let ledger = manifest::seal_policy::membership_edit(
            self.load(&gate)?,
            keep,
            |mut ledger, id| {
                self.reference_locked(&mut ledger, &role.role, &[id.into()])?;
                Ok(ledger)
            },
            |mut ledger| {
                ledger.roots.remove(&role.role);
                ledger
            },
        )?;
        self.save(&ledger, &gate)?;
        *role = gate
            .roles
            .borrow()
            .get(&role.role)
            .ok_or("consumer component disappeared")?
            .clone();
        self.stable(lease)
    }

    /// Reserve one request under only this object's existing consumer metadata.
    /// Membership protects the actual pending output, including unknown tasks.
    // verus-boundary ed0281a2c2996cf08ae40a5ec8e8557b6e3ceb77e35f2f831815eedece0a91cc Supply locked rows, physical identity, JSON digest and persistence to observation_role, first_match, observation_producer, issue, add_member and commit.
    pub fn reserve_observation(
        &self,
        role: &str,
        path: &str,
        attempt: u64,
    ) -> Result<ObservationToken, String> {
        if !verified::observation_role(role.trim(), role.len(), attempt) {
            return Err("invalid observation role/attempt".into());
        }
        let gate = self.addressed_gate_scope(
            &[],
            &[path.into()],
            &[role.into()],
            None,
            false,
            true,
            true,
        )?;
        let mut ledger = self.load(&gate)?;
        let index = declarations::first_match(&ledger.outputs, |o| o.path == path)
            .ok_or("observation producer is not enrolled")?;
        let output = &ledger.outputs[index];
        if !verified::observation_producer(
            output.tree,
            output.phase == "publishing",
            identity(&no_symlink_parents(&self.root, path)?)? == output.identity,
        ) {
            return Err("observation requires the actual publishing producer tree".into());
        }
        let original = OriginalIdentity {
            id: output.id.clone(),
            path: path.into(),
            identity: output.identity.clone(),
        };
        let (order, token, mut ids) = {
            let roles = gate.roles.borrow();
            let record = roles.get(role).ok_or("observation role is not excluded")?;
            let (order, token) = ObservationOrder::issue(
                record.observation.clone(),
                record.ids.is_empty(),
                record.attached.is_empty(),
                role.into(),
                original,
                attempt,
                |source| {
                    serde_json::to_vec(&(role, source, attempt))
                        .map(|bytes| sha256(&bytes))
                        .map_err(|e| e.to_string())
                },
            )?;
            (order, token, record.ids.clone())
        };
        declarations::add_member(&mut ids, token.original.id.clone());
        order.commit(
            token,
            self.reference_locked(&mut ledger, role, &ids),
            || self.stable(&gate),
            |next| self.partition_save_observation(&ledger, &gate, Some((role, next))),
        )
    }

    /// The domain owner has joined the command, sealed its result and handed off
    /// all inputs. Accept its last valid observation, independently of its exit.
    /// A missing result must never call this method.
    // verus-boundary f614dfdd049b78bdab4f75196db20469c3b71dff961fcb2629b5091630e74a16 Project the locked role and sealed output through observation_token, first_match, observation_result and settle. Bind protect_known and commit to the live root, gate and save.
    pub fn settle_observation(
        &self,
        request: &ObservationToken,
        observed: Option<(&ObservationToken, bool)>,
    ) -> Result<(), String> {
        if !verified::observation_token(
            request.role.trim(),
            request.role.len(),
            request.serial,
            request.attempt,
        ) {
            return Err("invalid observation token".into());
        }
        let gate = self.addressed_gate_scope(
            std::slice::from_ref(&request.original.id),
            std::slice::from_ref(&request.original.path),
            std::slice::from_ref(&request.role),
            None,
            false,
            true,
            true,
        )?;
        let mut ledger = self.load(&gate)?;
        let index = declarations::first_match(&ledger.outputs, |o| o.id == request.original.id)
            .ok_or("observation result is unavailable")?;
        let output = &ledger.outputs[index];
        if !verified::observation_result(
            output.tree,
            output.phase == "released",
            output.manifest.sealed,
            output.path == request.original.path && output.identity == request.original.identity,
            identity(&no_symlink_parents(&self.root, &output.path)?)? == output.identity,
        ) {
            return Err("observation result is unsealed or replaced".into());
        }
        let change = {
            let roles = gate.roles.borrow();
            let record = roles
                .get(&request.role)
                .ok_or("observation role is not excluded")?;
            ObservationOrder::settle(
                record.observation.clone(),
                &record.ids,
                record.attached.is_empty(),
                request,
                observed,
            )?
        };
        // A completed request cannot recreate an expired owner or affect a later epoch.
        declarations::protect_known(change, |(order, members)| {
            order.commit(
                (),
                self.reference_locked(&mut ledger, &request.role, &members),
                || self.stable(&gate),
                |next| self.partition_save_observation(&ledger, &gate, Some((&request.role, next))),
            )
        })
    }

    // verus-boundary 349925309c541d530d920b6d24b2bb166a54cf39aaad7b2a374c3dfb1f8d5769 Decode native directory entries into metadata_member before disposing the original name and identity rows through check_rows and charge_before.
    fn remove_metadata_directory(
        &self,
        directory: &Path,
        gate: &DirectoryLease,
        names: &[&str],
    ) -> Result<(), String> {
        let mut files = Vec::new();
        for entry in fs::read_dir(directory).map_err(|e| e.to_string())? {
            let entry = entry.map_err(|e| e.to_string())?;
            let name = entry
                .file_name()
                .into_string()
                .map_err(|_| "metadata entry UTF8")?;
            let id = metadata_member(
                names,
                &name,
                || Ok(entry.file_type().map_err(|e| e.to_string())?.is_file()),
                || identity(&entry.path()),
            )?;
            files.push((name, id));
        }
        declarations::charge_before(
            declarations::check_rows(&files, (), |(), (name, id)| {
                crate::artifact_disposal::dispose_entry(directory, name, id, || self.stable(gate))
            }),
            || {
                declarations::charge_before(self.stable(gate), || {
                    fs::remove_dir(directory).map_err(|e| e.to_string())
                })
            },
        )
    }

    // verus-boundary 915785f88303572da1d3dc031c01e0a67f3313a872ecc07c7227e27fcca978a4 Project ReadDir in iteration order to the first foreign OsStr or the first I/O error, without consuming later entries.
    fn other_member(directory: &Path, marker: &str) -> Result<bool, String> {
        for entry in fs::read_dir(directory).map_err(|e| e.to_string())? {
            if entry.map_err(|e| e.to_string())?.file_name() != marker {
                return Ok(true);
            }
        }
        Ok(false)
    }

    // verus-boundary 5eaad71f9e634becd683cd22a4e110937b58976f9d1c2a840a02bacaf4195058 Bind the on-disk address, output presence and lazy directory scan to path_occupied.
    fn path_metadata_occupied(&self, directory: &Path, path: &str) -> Result<bool, String> {
        let address =
            self.read_metadata::<Address>(&no_symlink_parents(directory, "address.json")?)?;
        verified::path_occupied(
            path,
            address
                .as_ref()
                .map(|a| (a.path.as_str(), a.output.is_some())),
            || Self::other_member(directory, "address.json"),
        )
    }

    // Only the owner can publish into this namespace. The name carries both
    // physical identities, including across interruption after unlinking the
    // marker. No replacement directory at the original address is touched.
    // verus-boundary e8a2a41eedddc588e302e0918935b31d2e99d32b365956d549c892c036feb607 Decode the native retiring name and marker under the directory lease. Bind identity reads to retirement_entry, location and digest checks to declaration_location and retired_mapping, and each dispose_entry to retire_metadata.
    fn finish_metadata_retirement(
        &self,
        pending: &Path,
        nodes: &mut usize,
    ) -> Result<bool, String> {
        let relative = pending
            .strip_prefix(&self.directory)
            .map_err(|e| e.to_string())?
            .to_str()
            .ok_or("path retirement address UTF8")?;
        no_symlink_parents(&self.directory, relative)?;
        let Some(gate) = DirectoryLease::acquire_local(pending, true, None)? else {
            return Ok(false);
        };
        let name = pending
            .file_name()
            .and_then(|s| s.to_str())
            .ok_or("invalid retiring path name")?;
        let mut fields = name
            .strip_prefix("retiring-")
            .ok_or("invalid path retirement address")?
            .split('_');
        let path_digest = fields.next().unwrap_or_default();
        let dir_id = fields
            .next()
            .ok_or("retiring path directory identity missing")?;
        let marker_id = fields
            .next()
            .ok_or("retiring path marker identity missing")?;
        let valid = fields.next().is_none()
            && path_digest.len() == 64
            && path_digest.bytes().all(|b| b.is_ascii_hexdigit())
            && marker_id
                .strip_suffix(":file")
                .or_else(|| marker_id.strip_suffix(":directory"))
                .and_then(|id| id.split_once(':'))
                .is_some_and(|(dev, ino)| dev.parse::<u64>().is_ok() && ino.parse::<u64>().is_ok());
        verified::retirement_entry(
            valid,
            || identity(pending),
            dir_id,
            "retiring path identity changed",
        )?;
        let parent = pending.parent().ok_or("retiring metadata parent")?;
        let transient = marker_id
            .ends_with(":directory")
            .then(|| format!("removal-{path_digest}"));
        let marker_name = verified::retirement_marker(
            parent == self.directory.join("paths"),
            parent == self.directory.join("roles"),
            transient.as_deref(),
        )?;
        let marker = pending.join(marker_name);
        let mut has_marker = false;
        for entry in fs::read_dir(pending).map_err(|e| e.to_string())? {
            let entry = entry.map_err(|e| e.to_string())?;
            verified::retirement_entry(
                entry.file_name() == marker_name,
                || identity(&marker),
                marker_id,
                "retiring metadata contains an unknown or replaced member",
            )?;
            has_marker = true;
        }
        if has_marker {
            let matches = if Some(marker_name) == transient.as_deref() {
                self.empty_removal_marker(pending, marker_name)?
            } else if marker_name == "record.json" {
                self.read_metadata::<Role>(&marker)?.is_some_and(|role| {
                    verified::retired_mapping(
                        role.schema != "chrono-retained-role/v2"
                            || declarations::declaration_location(
                                dir_id,
                                &role.directory_identity,
                                role.volume_attachment.as_deref(),
                                self.volume_attachment.as_deref(),
                            )
                            .is_err()
                            || !role.ids.is_empty()
                            || !role.attached.is_empty(),
                        || sha256(role.role.as_bytes()),
                        path_digest,
                    )
                })
            } else {
                self.read_metadata::<Address>(&marker)?
                    .is_some_and(|address| {
                        verified::retired_mapping(
                            address.output.is_some(),
                            || sha256(address.path.as_bytes()),
                            path_digest,
                        )
                    })
            };
            if !matches {
                return Err("retiring metadata mapping differs".into());
            }
            if verified::retire_metadata(nodes, self.metadata_step_available(*nodes), || {
                crate::artifact_disposal::dispose_entry(pending, marker_name, marker_id, || {
                    self.stable(&gate)
                })
            })?
            .is_none()
            {
                return Ok(false);
            }
        }
        Ok(
            verified::retire_metadata(nodes, self.metadata_step_available(*nodes), || {
                crate::artifact_disposal::dispose_entry(parent, name, dir_id, || self.stable(&gate))
            })?
            .is_some(),
        )
    }

    // verus-boundary abb9130cad7a51e9e848a1ae06fa9e9c1674a56e0b4f6162135a7d46bbe4550b Supply the live allowance and monotonic clock to metadata_step after the node check.
    fn metadata_step_available(&self, nodes: usize) -> bool {
        verified::metadata_step(
            nodes,
            self.policy.max_nodes_per_round,
            self.policy.max_millis_per_round,
            || self.metadata_room(),
            || self.round_began.get().unwrap().elapsed().as_millis(),
        )
    }

    // Only the external removal owner creates this empty directory. It carries
    // no output or reader identity. Hash the canonical partition path so a
    // copied marker cannot authorize reclaiming a different address.
    // verus-boundary 854fa4b9f1564417672c812197ee1e4010ae092899936073909ee8f8caa6ec6b Hash the checked relative directory bytes and format the native transient removal marker name.
    fn removal_marker(relative: &str) -> String {
        format!("removal-{}", sha256(relative.as_bytes()))
    }

    // verus-boundary f19f48b8df058e7e46d1f71be0858ecfec2457be8e3c521144b0b8295f300c8a Project symlink_metadata and the native NotFound error kind into removal_kind.
    fn removal_directory(path: &Path) -> Result<Option<bool>, String> {
        verified::removal_kind(
            fs::symlink_metadata(path)
                .map(|m| (m.is_dir(), m.file_type().is_symlink()))
                .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string())),
        )
    }

    // verus-boundary b3964c30cb51aec87460a7febe6004cca55098f56b3bc1ebcc06c6026fde1ba3 Supply the checked path, directory metadata and first read_dir observation to removal_marker_empty.
    fn empty_removal_marker(&self, directory: &Path, name: &str) -> Result<bool, String> {
        let marker = no_symlink_parents(directory, name)?;
        verified::removal_marker_empty(Self::removal_directory(&marker), || {
            Ok(fs::read_dir(marker)
                .map_err(|e| e.to_string())?
                .next()
                .is_some())
        })
    }

    // verus-boundary 2da7204aad832b1f0a9ff9750b359c6685fe6a5c8a54fedb135cc6c08e32714c Supply the exclusive lease, live address and marker observations to removable_scope and detach_path_metadata.
    fn stage_removal_scope(
        &self,
        directory: &Path,
        name: &str,
        nodes: &mut usize,
    ) -> Result<bool, String> {
        let Some(gate) = DirectoryLease::acquire_local(directory, true, None)? else {
            return Ok(false);
        };
        if !verified::removable_scope(
            directory
                .join("address.json")
                .try_exists()
                .map_err(|e| e.to_string())?,
            || self.empty_removal_marker(directory, name),
            || Self::other_member(directory, name),
        )? {
            return Ok(false);
        }
        Ok(self
            .detach_path_metadata(
                directory,
                name,
                name.strip_prefix("removal-").unwrap(),
                &gate,
                nodes,
            )?
            .is_some())
    }

    // verus-boundary aa809096a62514125bb9a45bf72d88c7b15fd4d1618471ca3df66547eeff94f1 Bind marker promotion, creation time and lock-protected rechecks to removal_marker_empty, path_expired, retirement_identity and detach_vacant.
    fn stage_empty_path(
        &self,
        directory: &Path,
        transient: &str,
        observed: u64,
        nodes: &mut usize,
    ) -> Result<bool, String> {
        if !self.metadata_step_available(*nodes) {
            return Ok(false);
        }
        let dir_id = identity(directory)?;
        let marker = directory.join("address.json");
        if !marker.try_exists().map_err(|e| e.to_string())? {
            return self.stage_removal_scope(directory, transient, nodes);
        }
        if self.empty_removal_marker(directory, transient)? {
            // A promotion interrupted after publishing its durable address can
            // leave the former empty marker. The live publisher's lease wins.
            let Some(gate) = DirectoryLease::acquire_local(directory, true, None)? else {
                return Ok(false);
            };
            let current: Address = self
                .read_metadata(&marker)?
                .ok_or("promoted address missing")?;
            if self.path_directory(&current.path)? != directory
                || !self.empty_removal_marker(directory, transient)?
            {
                return Err("promoted removal scope identity changed".into());
            }
            let id = identity(&directory.join(transient))?;
            crate::artifact_disposal::dispose_entry(directory, transient, &id, || {
                self.stable(&gate)
            })?;
            *nodes += 1;
            return Ok(false);
        }
        let marker_id = identity(&marker)?;
        let initial_address: Address = self
            .read_metadata(&marker)?
            .ok_or("path address declaration missing")?;
        if !verified::path_expired(
            self.path_directory(&initial_address.path)? == directory,
            initial_address.output.is_some(),
            initial_address.metadata_expires,
            observed,
            declarations::metadata_expiry(
                0,
                self.policy.metadata_keep_seconds,
                self.policy.max_lifetime_seconds,
            ),
            || {
                Ok(fs::symlink_metadata(directory)
                    .and_then(|entry| entry.created())
                    .map_err(|e| e.to_string())?
                    .duration_since(UNIX_EPOCH)
                    .map_err(|e| e.to_string())?
                    .as_secs())
            },
        )? {
            return Ok(false);
        }
        let Some(gate) = DirectoryLease::acquire_local(directory, true, None)? else {
            return Ok(false);
        };
        verified::retirement_identity(
            identity(directory),
            &dir_id,
            || identity(&marker),
            &marker_id,
            "path identity changed during exclusion",
        )?;
        Ok(self
            .detach_empty_path(directory, &initial_address.path, &gate, nodes)?
            .is_some())
    }

    // verus-boundary 781d67e05be4deab610e816595970394243fcb19223e6ee6ca67505f269b5815 Bind the current occupancy, metadata allowance and hashed address to detach_vacant.
    fn detach_empty_path(
        &self,
        directory: &Path,
        path: &str,
        gate: &DirectoryLease,
        nodes: &mut usize,
    ) -> Result<Option<PathBuf>, String> {
        let used = *nodes;
        verified::detach_vacant(
            self.path_metadata_occupied(directory, path),
            || self.metadata_step_available(used),
            || {
                self.detach_path_metadata(
                    directory,
                    "address.json",
                    &sha256(path.as_bytes()),
                    gate,
                    nodes,
                )
            },
        )
    }

    // verus-boundary ae7e4e3cee2ec32af4aa6acc75f9c2f6dd34879d302cba42aa7c944ac1ed6c32 Build the pending pathname and bind retire_metadata, charge_before and retirement_identity to lease checks, physical IDs and atomic publication.
    fn detach_path_metadata(
        &self,
        directory: &Path,
        marker_name: &str,
        digest: &str,
        gate: &DirectoryLease,
        nodes: &mut usize,
    ) -> Result<Option<PathBuf>, String> {
        let dir_id = identity(directory)?;
        let marker = directory.join(marker_name);
        let marker_id = identity(&marker)?;
        let pending_root = no_symlink_parents(&self.directory, "paths")?;
        let pending = pending_root.join(format!("retiring-{digest}_{dir_id}_{marker_id}"));
        let relative = directory
            .strip_prefix(&self.directory)
            .map_err(|e| e.to_string())?
            .to_str()
            .ok_or("path address UTF8")?;
        no_symlink_parents(&self.directory, relative)?;
        let available = self.metadata_step_available(*nodes);
        verified::retire_metadata(nodes, available, || {
            declarations::charge_before(self.stable(gate), || {
                declarations::charge_before(
                    verified::retirement_identity(
                        identity(directory),
                        &dir_id,
                        || identity(&marker),
                        &marker_id,
                        "empty path identity changed before retirement",
                    ),
                    || {
                        crate::artifact_disposal::publish_entry(directory, &pending)?;
                        Ok(pending)
                    },
                )
            })
        })
    }

    // Stream the registered hash tree bottom-up. Revalidate each mapping in
    // its own bounded round. A queued directory retains its marker until the
    // owner can finish it; the queue also covers a previous interrupted pass.
    // verus-boundary fe614b92eead2fbc1db7e45e4364fd049b86dd695f65eea1cc8c3007cbb9e869 Traverse native directories bottom up. Bind skip_path_entry and metadata_result to entries, checked relative names, marker digests and observer errors.
    fn sweep_path_metadata(
        &self,
        sweep: &mut SweepReport,
        observed: u64,
        observer: &mut Option<&mut dyn FnMut(&Value) -> Result<(), String>>,
    ) -> Result<(), String> {
        let root = no_symlink_parents(&self.directory, "paths")?;
        let mut record = |scope: &str,
                          path: &Path,
                          round: Result<(Value, bool), String>|
         -> Result<(), String> {
            let address = path
                .strip_prefix(&self.directory)
                .map_err(|e| e.to_string())?
                .to_string_lossy();
            if let Some(observer) = observer.as_deref_mut() {
                let row = match &round {
                    Ok((_, false)) => None,
                    Ok((round, true)) => Some(
                        json!({"kind":"round","namespace":scope,"address":address,"original":round}),
                    ),
                    Err(error) => Some(
                        json!({"kind":"round","namespace":scope,"address":address,"error":error}),
                    ),
                };
                if let Some(row) = row {
                    observer(&row)?;
                }
            }
            sweep.round(scope, &address, round.map(|(original, _)| original))
        };
        let mut stack = Vec::new();
        match fs::read_dir(&root) {
            Ok(entries) => stack.push((root.clone(), entries, None)),
            Err(error) => record("paths", &root, Err(error.to_string()))?,
        }
        while let Some((_, entries, removal)) = stack.last_mut() {
            match entries.next() {
                Some(Ok(entry)) => {
                    let child = entry.path();
                    let name = entry.file_name();
                    if name.to_str().is_some_and(|s| {
                        verified::skip_path_entry(s, removal.as_deref(), s.starts_with("retiring-"))
                    }) {
                        continue;
                    }
                    let child_directory = (|| {
                        let valid_name = name.to_str().is_some_and(|s| {
                            s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit())
                        });
                        if !valid_name || !entry.file_type().map_err(|e| e.to_string())?.is_dir() {
                            return Err("unknown path member; preserved".to_string());
                        }
                        let relative = child
                            .strip_prefix(&self.directory)
                            .map_err(|e| e.to_string())?
                            .to_str()
                            .ok_or("path directory UTF8")?;
                        let verified = no_symlink_parents(&self.directory, relative)?;
                        let entries = fs::read_dir(verified).map_err(|e| e.to_string())?;
                        Ok((entries, Self::removal_marker(relative)))
                    })();
                    match child_directory {
                        Ok((entries, marker)) => stack.push((child, entries, Some(marker))),
                        Err(error) => record("paths", &child, Err(error))?,
                    }
                }
                Some(Err(error)) => {
                    let (path, _, _) = stack.pop().unwrap();
                    record("paths", &path, Err(error.to_string()))?;
                }
                None => {
                    let (path, _, removal) = stack.pop().unwrap();
                    if let Some(marker) = removal {
                        record(
                            "paths",
                            &path,
                            self.metadata_round(true, |nodes| {
                                self.stage_empty_path(&path, &marker, observed, nodes)
                            }),
                        )?;
                    }
                }
            }
        }
        let entries = match fs::read_dir(&root) {
            Ok(entries) => entries,
            Err(error) => return record("retiring-paths", &root, Err(error.to_string())),
        };
        for entry in entries {
            match entry {
                Ok(entry) => {
                    if !entry
                        .file_name()
                        .to_str()
                        .is_some_and(|s| s.starts_with("retiring-"))
                    {
                        continue;
                    }
                    let path = entry.path();
                    record(
                        "retiring-paths",
                        &path,
                        self.metadata_round(false, |nodes| {
                            self.finish_metadata_retirement(&path, nodes)
                        }),
                    )?;
                }
                Err(error) => record("retiring-paths", &root, Err(error.to_string()))?,
            }
        }
        Ok(())
    }

    // verus-boundary a830f0b2878d6e0bb63b02421f7ad5ae54a4fa2b3524178d6b8c1ffc7373520d Bind the live object to unreferenced_object and metadata_step, recheck detach_vacant under exclusive lease, and deliver the actual path cursor to prune_checkpoint.
    fn prune_object(
        &self,
        id: &str,
        observed: u64,
        nodes: &mut usize,
        retired: &mut Vec<String>,
    ) -> Result<(), String> {
        let directory = self.object_directory(id)?;
        let Some(gate) = DirectoryLease::acquire_local(&directory, true, None)? else {
            return Ok(());
        };
        let mut record = self.read_object(id, &directory)?;
        if !verified::unreferenced_object(
            record.output.is_some(),
            record.incoming.len(),
            record.roles.len(),
            record.retired_leases.len(),
            || self.directory.join(id).exists(),
        ) {
            return Ok(());
        }
        let deadline =
            self.metadata_directory_deadline(&directory, record.metadata_expires, observed)?;
        if deadline > observed {
            if deadline < record.metadata_expires
                && *nodes < self.policy.max_nodes_per_round
                && self.metadata_room()
            {
                record.metadata_expires = deadline;
                self.stable(&gate)?;
                self.write_metadata(&directory.join("record.json"), &record)?;
                *nodes += 1;
            }
            return Ok(());
        }
        let previous_deadline = record.metadata_expires;
        record.metadata_expires = deadline;
        let mut advanced = false;
        while let Some(path) = record.prune_path.as_mut() {
            // A visit needs room for detach, marker removal and rmdir.
            if !self.metadata_step_available(nodes.saturating_add(3)) {
                break;
            }
            *nodes += 1;
            let path_directory = self.path_directory(path)?;
            match fs::symlink_metadata(&path_directory) {
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
                Err(e) => return Err(e.to_string()),
                Ok(_) => {
                    // A populated ancestor cannot be removed. Observe it under
                    // a shared lease so sibling publishers can keep using it.
                    // This only abandons pruning; it grants no removal right.
                    let Some(observation) =
                        DirectoryLease::acquire_local(&path_directory, false, None)?
                    else {
                        break;
                    };
                    let occupied = self.path_metadata_occupied(&path_directory, path)?;
                    self.stable(&observation)?;
                    drop(observation);
                    if occupied {
                        record.prune_path = None;
                        advanced = true;
                        break;
                    }
                    let Some(path_gate) =
                        DirectoryLease::acquire_local(&path_directory, true, None)?
                    else {
                        break;
                    };
                    // The shared observation may already be stale. Recheck the
                    // actual mapping and members under the original exclusion.
                    let Some(pending) =
                        self.detach_empty_path(&path_directory, path, &path_gate, nodes)?
                    else {
                        break;
                    };
                    drop(path_gate);
                    // The pending name now owns any work left by this pass or
                    // an interruption, even after the object cursor is retired.
                    self.finish_metadata_retirement(&pending, nodes)?;
                }
            }
            advanced = true;
            match path.rfind('/') {
                Some(end) => path.truncate(end),
                None => record.prune_path = None,
            }
        }
        verified::prune_checkpoint(
            record.prune_path.is_some(),
            *nodes,
            self.policy.max_nodes_per_round,
            advanced,
            record.metadata_expires != previous_deadline,
            || {
                self.remove_metadata_directory(
                    &directory,
                    &gate,
                    &["record.json", "record.pending"],
                )?;
                *nodes += 3;
                retired.push(id.to_owned());
                Ok(())
            },
            || self.write_metadata(&directory.join("record.json"), &record),
        )
    }
    // verus-boundary c00639d459945735261596e608e5ae71bc8a6a96cf60054d3e1454988cc8aa34 Bind the original node count and metadata allowance to role_visit and route the native directory name to the selected retirement operation.
    fn prune_role(
        &self,
        directory: &Path,
        observed: u64,
        nodes: &mut usize,
    ) -> Result<bool, String> {
        let (result, after) = role_visit(
            self.metadata_step_available(*nodes),
            *nodes,
            || {
                directory
                    .file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|n| n.starts_with("retiring-"))
            },
            |mut count| {
                (
                    self.finish_metadata_retirement(directory, &mut count),
                    count,
                )
            },
            |mut count| {
                (
                    self.prune_registered_role(directory, observed, &mut count),
                    count,
                )
            },
        );
        *nodes = after;
        result
    }

    // verus-boundary 3d307b32dd0be942cede2d19530bad19ac34218f15ebeaddc582516dcfbceea8 Bind the original directory lease and role records to role_initial, empty_role_birth, role_prunable, role_deadline, role_expired, metadata_pending and retire_metadata before the native staged rename.
    fn prune_registered_role(
        &self,
        directory: &Path,
        observed: u64,
        nodes: &mut usize,
    ) -> Result<bool, String> {
        let Some(gate) = DirectoryLease::acquire_local(directory, true, None)? else {
            return Ok(false);
        };
        let record_path = no_symlink_parents(directory, "record.json")?;
        let Some(initial): Option<Role> = role_initial(self.read_metadata(&record_path)?, || {
            let pending_path = no_symlink_parents(directory, "record.pending")?;
            let pending: Role = self
                .read_metadata(&pending_path)?
                .ok_or("unattached consumer birth; preserve metadata")?;
            self.validate_role(&pending.role, directory, &pending)?;
            // Only the initial declaration can precede record.json. A
            // replacement of an existing role leaves the old record in
            // place until rename, so nonempty residue is unresolved.
            empty_role_birth(
                pending.ids.len(),
                pending.attached.len(),
                pending.summaries.len(),
                pending.observation.is_some(),
            )?;
            let available = self.metadata_step_available(*nodes);
            if verified::retire_metadata(nodes, available, || {
                self.stable(&gate)?;
                // The original exclusion remains held through publication/pruning.
                fs::rename(&pending_path, &record_path).map_err(|error| error.to_string())
            })?
            .is_none()
            {
                return Ok(None);
            }
            if !self.metadata_step_available(*nodes) {
                return Ok(None);
            }
            Ok(Some(pending))
        })?
        else {
            return Ok(false);
        };
        self.validate_role(&initial.role, directory, &initial)?;
        if !role_prunable(initial.ids.len(), initial.attached.len()) {
            return Ok(false);
        }
        let mut role = initial;
        let deadline =
            self.metadata_directory_deadline(directory, role.metadata_expires, observed)?;
        let (deadline, checkpoint) = role_deadline(role.metadata_expires, deadline, observed);
        role.metadata_expires = deadline;
        rebind_if_changed(checkpoint, || {
            self.stable(&gate)?;
            self.write_metadata(&record_path, &role)?;
            *nodes += 1;
            Ok(())
        })?;
        if !role_expired(role.metadata_expires, observed, || {
            self.metadata_step_available(*nodes)
        }) {
            return Ok(false);
        }
        // A published record is authoritative over an interrupted replacement.
        // Check every name before removing even that unused partial file.
        let mut pending_id = None;
        for entry in fs::read_dir(directory).map_err(|e| e.to_string())? {
            let entry = entry.map_err(|e| e.to_string())?;
            let regular = entry
                .file_type()
                .map(|kind| kind.is_file())
                .map_err(|e| e.to_string());
            if let Some(id) = metadata_pending(
                regular,
                || {
                    let name = entry.file_name();
                    (name == "record.pending", name == "record.json")
                },
                || identity(&entry.path()),
            )? {
                pending_id = Some(id);
            }
        }
        declarations::protect_known(pending_id, |id| {
            crate::artifact_disposal::dispose_entry(directory, "record.pending", &id, || {
                self.stable(&gate)
            })?;
            *nodes += 1;
            Ok(())
        })?;
        let available = self.metadata_step_available(*nodes);
        let Some(pending) = verified::retire_metadata(nodes, available, || {
            let marker_id = identity(&record_path)?;
            let pending = directory.with_file_name(format!(
                "retiring-{}_{}_{}",
                sha256(role.role.as_bytes()),
                role.directory_identity,
                marker_id
            ));
            self.stable(&gate)?;
            crate::artifact_disposal::publish_entry(directory, &pending)?;
            Ok(pending)
        })?
        else {
            return Ok(false);
        };
        drop(gate);
        if !self.metadata_step_available(*nodes) {
            return Ok(false);
        }
        self.finish_metadata_retirement(&pending, nodes)
    }
    // verus-boundary 1d4fa8f48fc4d22e5fd253fb31074fcbb390134cf6b56c4cd5068dfc37b7f709 Stream the native roles namespace through metadata_step_available and prune_role, recording the path and original refusal of each visited role.
    fn prune_roles(&self, observed: u64, nodes: &mut usize) -> Result<Vec<Value>, String> {
        let mut errors = Vec::new();
        for entry in fs::read_dir(self.directory.join("roles")).map_err(|e| e.to_string())? {
            if !self.metadata_step_available(*nodes) {
                break;
            }
            let directory = entry.map_err(|e| e.to_string())?.path();
            if let Err(error) = self.prune_role(&directory, observed, nodes) {
                errors.push(json!({"scope":"consumer-metadata","path":directory,"reason":error}));
            }
        }
        Ok(errors)
    }

    // verus-boundary 20c53708b17d96ae01e53db6f92214d2f0ecf3af6fb82eaaa1e56a005cc34bc8 Render the metadata_result decision and path reporting flag with the original bounded I/O counters.
    fn metadata_round(
        &self,
        staging: bool,
        action: impl FnOnce(&mut usize) -> Result<bool, String>,
    ) -> Result<(Value, bool), String> {
        self.with_round_budget(|| {
            let mut nodes = 0;
            let attempt = action(&mut nodes);
            let mut round = json!({"nodes":nodes,"metadata_bytes":
                self.policy.max_metadata_bytes_per_round - self.round_metadata.get().unwrap_or(0),
                "verified_bytes":0,"removed_logical_bytes":0,
                "disposed":[],"protected":[],"accounting_errors":[]});
            let ((field, fact), report_path) = verified::metadata_result(
                attempt,
                staging,
                || ("retirement_pending", json!(true)),
                || ("disposed", json!([{"kind":"metadata","original":"verified-absent"}])),
                || ("protected", json!([{"kind":"metadata","reason":"preserved by existing owner guards or round budget"}])),
                |error| ("accounting_errors", json!([{"reason":error,"completion":"not-established"}])),
            );
            round[field] = fact;
            Ok((round, report_path))
        })
    }

    /// One streamed explicit pass. Each declared address gets one existing
    /// bounded round, without a global cursor, admission lock or retry loop.
    // verus-boundary 335cd0d31221e89720aefbc4ff0ab280ead2a06c825111180e48082a48660b97 Call the ordinary slot_request path with no selected slots and no observer.
    pub fn maintain_explicit(&self) -> Result<Value, String> {
        self.maintain_slots_reporting(&[], None)
    }
    /// Explicitly selected fixed pointers cease to be consumers at the original
    /// creation deadline. Merely changing a maintenance request never changes
    /// the policy digest already bound to existing originals.
    // verus-boundary 34f2b5e2bc33ff5cdad743b5549d69a500da44394fd765c5bae513f015d8db92 Forward the exact command slot slice to maintain_slots_reporting without a streaming observer.
    pub(crate) fn maintain_local_check_slots(&self, slots: &[String]) -> Result<Value, String> {
        self.maintain_slots_reporting(slots, None)
    }

    // verus-boundary acf0d254a62f7f3227ff22f2bee29351bfa15a1072bd25d1b6fcab2a69f8475b Bind slot_request and slot_sweep to check_rows over the actual paths, clock, per-slot leases and sweep observer. Render each slot_decision in the ordered JSON map.
    pub(crate) fn maintain_slots_reporting(
        &self,
        slots: &[String],
        observer: Option<&mut dyn FnMut(&Value) -> Result<(), String>>,
    ) -> Result<Value, String> {
        let selected = verified::slot_request(
            slots,
            self.policy.max_lifetime_seconds.is_some(),
            self.policy.max_related_outputs,
            self.policy.max_nodes_per_round,
            |slots| {
                declarations::check_rows(slots, (), |(), slot| crate::units::artifact_path(slot))
            },
        )?;
        verified::after_observation(now(), |observed| {
            verified::slot_sweep(
                selected,
                observed,
                |slots, at| {
                    declarations::check_rows(slots, BTreeMap::new(), |mut decisions, slot| {
                        let outcome =
                            self.with_round_budget(|| self.expire_local_check_slot(slot, at));
                        let (status, reason) = verified::slot_decision(outcome);
                        let mut decision = json!({"status":status});
                        if let Some(error) = reason {
                            decision["reason"] = json!(error);
                        }
                        decisions.insert(slot, decision);
                        Ok(decisions)
                    })
                },
                |at| self.maintain_explicit_reporting_at(at, observer),
                |mut sweep, decisions| {
                    sweep["local_check_slots"] = json!(decisions);
                    sweep
                },
            )
        })
    }

    fn expire_local_check_slot(&self, slot: &str, observed: u64) -> Result<&'static str, String> {
        let role = current_report_role(slot);
        if self.read_role(&role)?.is_none_or(|r| r.ids.is_empty()) {
            return Ok("unoccupied");
        }
        let publisher = self.address_gate_wait("slot", slot, None)?;
        // The publication gate excludes a concurrent slot replacement while the
        // addressed role, its report and its known inputs are checked together.
        let gate =
            self.addressed_gate(&[], &[], std::slice::from_ref(&role), None, false, false)?;
        let mut ledger = self.load(&gate)?;
        let ids = ledger.roots.get(&role).map(Vec::as_slice).unwrap_or(&[]);
        let [id] = ids else {
            return Ok("no-single-generation");
        };
        let index = ledger
            .outputs
            .iter()
            .position(|o| &o.id == id)
            .ok_or("current local report declaration missing")?;
        let output = &ledger.outputs[index];
        let Some(lifetime) = &output.lifetime else {
            return Ok("no-creation-deadline");
        };
        let terminal = local_slot_terminal(
            &output.producer,
            output.tree,
            &output.phase,
            output.manifest.sealed,
            || output.outcome["exit_code"].as_u64(),
        );
        if !local_slot_ready(lifetime.deadline, observed, terminal, || {
            ledger
                .roots
                .iter()
                .any(|(other, members)| other != &role && members.contains(id))
        }) {
            return Ok("retained");
        }
        let deadline = lifetime.deadline;
        let identities: Vec<_> = ledger
            .outputs
            .iter()
            .map(|o| OriginalIdentity {
                id: o.id.clone(),
                path: o.path.clone(),
                identity: o.identity.clone(),
            })
            .collect();
        let leases = self.original_leases(&ledger, &identities, true)?;
        let path = no_symlink_parents(&self.root, slot)?;
        let limit = self.policy.max_bytes_per_round.min(64 * 1024 * 1024);
        let (report, raw) = crate::retained_artifacts::retention_command::bounded_json(
            &self.root,
            &output.path,
            limit,
        )?;
        let digest = sha256(&raw);
        let request: crate::Request =
            serde_json::from_value(report["request"].clone()).map_err(|e| e.to_string())?;
        let inputs = crate::scoped_report::archived_inputs(&report["publication"], slot, 0)?;
        let inline = report["schema"] == "chrono-check-report/v1";
        let accepted = if inline {
            report.get("transport_failure").is_none()
                && matches!(
                    report["response"]["status"].as_str(),
                    Some("passed" | "not-required")
                )
        } else {
            report["schema"] == crate::scoped_report::SCHEMA
        };
        if output.sha256.as_ref() != Some(&digest)
            || output.length != Some(raw.len() as u64)
            || !accepted
            || report["retained_report"] != output.path
            || request.scope.is_some()
            || request.host_root != self.root
            || output.outcome["request_id"] != request.request_id
            || ledger
                .outputs
                .iter()
                .any(|o| o.phase != "released" || !o.manifest.sealed)
        {
            return Ok("different-publication");
        }
        let members: BTreeSet<_> = ledger
            .outputs
            .iter()
            .flat_map(|o| o.manifest.entries.iter().map(|entry| entry.path.as_str()))
            .collect();
        if inputs.iter().any(|p| !members.contains(p.as_str())) {
            return Ok("unresolved-inputs");
        }
        let owner = self.removal_gate_wait(&[slot.to_owned()], false, PathAccess::Transfer)?;
        match fs::symlink_metadata(&path) {
            Ok(_) => {
                let signature = identity(&path)?;
                let remaining = limit.saturating_sub(raw.len() as u64);
                let (_, pointer) = crate::retained_artifacts::retention_command::bounded_json(
                    &self.root,
                    slot,
                    if inline {
                        remaining
                    } else {
                        65536.min(remaining)
                    },
                )?;
                let same_publication = if inline {
                    pointer == raw
                } else {
                    let reference: crate::units::ReportReference = decode(&pointer)?;
                    reference.schema == crate::units::REPORT_REFERENCE
                        && reference.original.path == output.path
                        && reference.original.sha256 == digest
                };
                if !same_publication || identity(&path)? != signature {
                    return Ok("different-generation");
                }
                crate::artifact_disposal::source_safe(&self.root, slot)?;
                let intent = ArchivedSlot {
                    path: slot.into(),
                    identity: signature.clone(),
                };
                if let Some(previous) = &output.expiring_slot {
                    if previous != &intent {
                        return Ok("different-generation");
                    }
                } else {
                    // Persist only the identity, never another copy of the report.
                    ledger.outputs[index].expiring_slot = Some(intent);
                    self.save(&ledger, &gate)?;
                }
                crate::artifact_disposal::dispose_entry(&self.root, slot, &signature, || {
                    publisher.stable()?;
                    self.stable(&owner)?;
                    self.stable(&gate)
                })?;
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                if !output
                    .expiring_slot
                    .as_ref()
                    .is_some_and(|pending| pending.path == slot)
                {
                    return Ok("missing-generation");
                }
            }
            Err(e) => return Err(e.to_string()),
        }
        // If a prior attempt unlinked the pointer but failed before committing
        // the role change, the persisted exact generation authorizes the retry.
        fs::File::open(path.parent().ok_or("report slot parent")?)
            .and_then(|dir| dir.sync_all())
            .map_err(|e| e.to_string())?;
        self.expire_archived_slot_address(&owner, slot, deadline)?;
        for lease in &leases {
            lease.stable()?;
        }
        self.stable(&gate)?;
        // Keep the intent with the retired object until ordinary disposal: a crash
        // between the object and role writes must still recognize the missing slot.
        self.reference_locked(&mut ledger, &role, &[])?;
        self.save(&ledger, &gate)?;
        Ok("released")
    }

    /// Stream every declared member and its unabridged original round to the
    /// actual maintain report. The compact sweep's sample ceiling is unchanged.
    // verus-boundary 2b8359b05d37f1dcaf57a934a485c7d5c5e6be14b663eb26cbe61e1fe4c8b6fe Forward the live observer and an empty slot selection through the ordinary slot_request path.
    pub fn maintain_explicit_observed(
        &self,
        mut observer: impl FnMut(&Value) -> Result<(), String>,
    ) -> Result<Value, String> {
        self.maintain_slots_reporting(&[], Some(&mut observer))
    }

    // The explicit sweep already visits every declared object. Quota inputs
    // must cover that same namespace, rather than repeating a truncated global
    // scan for each producer. Only compact immutable fields survive each read;
    // each read and expiry update uses the existing single-address budget.
    // verus-boundary 9a12380f0f1450f6e935f4b04fb21eb6ac651bbd31f573d402796da8463ebd41 Supply directory entries, locked snapshots, producer groups and JSON output. Use first_match, terminal_eligible, quota_order and check_rows with ExplicitQuota::observe for each expiry and observer result.
    fn explicit_terminal_quotas(
        &self,
        observed: u64,
        observer: &mut Option<&mut dyn FnMut(&Value) -> Result<(), String>>,
    ) -> Result<Value, String> {
        let mut groups: BTreeMap<_, _> = self
            .policy
            .terminal_limits
            .iter()
            .map(|(producer, limits)| (producer, (limits, Vec::new())))
            .collect();
        if groups.is_empty() {
            return Ok(json!({}));
        }
        let mut errors = Vec::new();
        match fs::read_dir(self.directory.join("objects")) {
            Err(error) => errors.push(json!({"error":error.to_string()})),
            Ok(entries) => {
                for entry in entries {
                    let candidate = (|| {
                        let entry = entry.map_err(|error| error.to_string())?;
                        let id = entry
                            .file_name()
                            .into_string()
                            .map_err(|_| "quota address is not UTF8")?;
                        self.with_round_budget(|| {
                            let gate = self.addressed_gate_scope(
                                std::slice::from_ref(&id),
                                &[],
                                &[],
                                None,
                                false,
                                false,
                                true,
                            )?;
                            let ledger = self.load(&gate)?;
                            self.stable(&gate)?;
                            let row = declarations::first_match(&ledger.outputs, |o| o.id == id)
                                .map(|index| &ledger.outputs[index])
                                .filter(|o| {
                                    verified::terminal_eligible(
                                        o.phase == "released",
                                        o.manifest.sealed,
                                    )
                                });
                            if let Some(output) = row {
                                if let Some((_, group)) = groups.get_mut(&output.producer) {
                                    group.push(verified::QuotaMember {
                                        id,
                                        identity: output.identity.clone(),
                                        expires: output.expires,
                                        bytes: output.manifest.bytes,
                                    });
                                }
                            }
                            Ok(())
                        })
                    })();
                    if let Err(error) = candidate {
                        errors.push(json!({"error":error}));
                    }
                }
            }
        }
        let mut quotas = serde_json::Map::new();
        for (producer, (limits, mut candidates)) in groups {
            candidates.sort_by(|a, b| {
                verified::quota_order(a.expires, a.id.as_bytes(), b.expires, b.id.as_bytes())
            });
            let initial = verified::ExplicitQuota {
                count: 0,
                bytes: 0,
                expired: Vec::new(),
                expired_count: 0,
            };
            let cap = self.policy.max_nodes_per_round;
            let (quota, failures, _) = declarations::check_rows(
                &candidates,
                (initial, errors.clone(), &mut *observer),
                |(mut quota, mut failures, observer), member| {
                    let (decision, failure) = quota.observe(
                        member,
                        errors.is_empty(),
                        limits.max_count,
                        limits.max_bytes,
                        cap,
                        |id, identity| {
                            self.with_round_budget(|| {
                                self.expire_terminal_output(id, identity, observed)
                            })
                        },
                    )?;
                    if let Some(error) = failure {
                        failures.push(json!({"id":member.id,"error":error}));
                    }
                    if let Some(emit) = observer.as_deref_mut() {
                        emit(
                            &json!({"kind":"quota-member","producer":producer,"id":member.id,
                            "identity":member.identity,"observed_expires":member.expires,
                            "logical_bytes":member.bytes,"decision":decision,"disposal":"not-claimed"}),
                        )?;
                    }
                    Ok((quota, failures, observer))
                },
            )?;
            quotas.insert(
                producer.clone(),
                json!({"scope_complete":failures.is_empty(),"errors":failures,
                "expired":quota.expired,"expired_count":quota.expired_count,
                "expired_list_complete":quota.expired_count <= cap as u64}),
            );
        }
        Ok(Value::Object(quotas))
    }

    fn maintain_explicit_reporting_at(
        &self,
        observed: u64,
        mut observer: Option<&mut dyn FnMut(&Value) -> Result<(), String>>,
    ) -> Result<Value, String> {
        let began = Instant::now();
        let mut sweep = SweepReport::new(&self.policy);
        // Observe all declaration namespaces before any round can recreate a
        // missing sibling namespace. Keep the original IO error, not a later
        // empty directory manufactured by an ordinary owner operation.
        let declarations = ["transaction-gates", "objects", "roles"]
            .map(|namespace| (namespace, fs::read_dir(self.directory.join(namespace))));
        sweep.value["terminal_quotas"] = self.explicit_terminal_quotas(observed, &mut observer)?;
        for (namespace, entries) in declarations {
            sweep.value["enumeration"][namespace] = json!({"entries":0,"exhausted":false});
            let entries = match entries {
                Ok(entries) => entries,
                Err(error) => {
                    if let Some(observer) = observer.as_deref_mut() {
                        observer(&json!({"kind":"enumeration-error","namespace":namespace,
                            "error":error.to_string()}))?;
                    }
                    sweep.observation(
                        namespace,
                        None,
                        "accounting_errors",
                        json!({"reason":error.to_string()}),
                    )?;
                    continue;
                }
            };
            let mut exhausted = true;
            for entry in entries {
                let entry = match entry {
                    Ok(entry) => entry,
                    Err(error) => {
                        if let Some(observer) = observer.as_deref_mut() {
                            observer(&json!({"kind":"enumeration-error","namespace":namespace,
                                "error":error.to_string()}))?;
                        }
                        sweep.observation(
                            namespace,
                            None,
                            "accounting_errors",
                            json!({"reason":error.to_string()}),
                        )?;
                        exhausted = false;
                        break;
                    }
                };
                SweepReport::add(&mut sweep.value["enumeration"][namespace]["entries"], 1)?;
                let address = match entry.file_name().into_string() {
                    Ok(address) => address,
                    Err(_) => {
                        if let Some(observer) = observer.as_deref_mut() {
                            observer(&json!({"kind":"enumeration-error","namespace":namespace,
                                "error":"declaration address is not UTF8; preserve it"}))?;
                        }
                        sweep.observation(
                            namespace,
                            None,
                            "accounting_errors",
                            json!({"reason":"declaration address is not UTF8; preserve it"}),
                        )?;
                        continue;
                    }
                };
                // An earlier component in this sweep can retire a related
                // declaration which ReadDir has already buffered. Absence is
                // an observation, not permission to reconstruct its metadata
                // or a failure of the later component's original program.
                if matches!(fs::symlink_metadata(entry.path()),
                    Err(error) if error.kind() == std::io::ErrorKind::NotFound)
                {
                    let observation = json!({"reason":"declaration disappeared after enumeration; no effects attempted"});
                    if let Some(observer) = observer.as_deref_mut() {
                        observer(
                            &json!({"kind":"declaration-unavailable","namespace":namespace,
                            "address":address,"availability":"absent","action":"not-attempted"}),
                        )?;
                    }
                    sweep.observation(namespace, Some(&address), "protected", observation)?;
                    continue;
                }
                if let Some(observer) = observer.as_deref_mut() {
                    let mut declaration = json!({"kind":"declaration","namespace":namespace,
                        "address":address,"observed_unix_seconds":observed,
                        "policy_sha256":sha256(&self.policy_bytes),"owner_root":self.root,
                        "qualification":"owned by retention; reporting grants no disposal permission"});
                    declaration["state"] = json!("see original bounded round");
                    observer(&declaration)?;
                }
                let mut round = run_sweep_address(
                    sweep_address(namespace),
                    &address,
                    observer.is_some(),
                    |address| {
                        self.metadata_round(false, |nodes| {
                            *nodes = 1;
                            self.retire_transaction(address)
                        })
                        .map(|(round, _)| round)
                    },
                    // This address came from the declaration namespace, not
                    // an explicit caller selection. Let the same nonblocking
                    // reader refuse non-files, links and oversized metadata.
                    |address, observing| {
                        // The original address string stays owned by this round.
                        let ids = std::slice::from_ref(address);
                        if observing {
                            self.with_round_budget(|| {
                                self.partition_round_inventory(observed, Some(ids), true)
                            })
                        } else {
                            self.maintain_round(observed, Some(ids))
                        }
                    },
                    || {
                        self.metadata_round(false, |nodes| {
                            self.prune_role(&entry.path(), observed, nodes)
                        })
                        .map(|(round, _)| round)
                    },
                );
                if let Some(observer) = observer.as_deref_mut() {
                    if let Ok(round) = &mut round {
                        if let Some(declarations) = round
                            .as_object_mut()
                            .unwrap()
                            .remove("inventory_declarations")
                        {
                            for record in declarations.as_array().unwrap() {
                                observer(
                                    &json!({"kind":"declaration-state","namespace":namespace,
                                    "address":record["id"],"source_round":address,"record":record,
                                    "freshness":"state observed before original round; path measured after it"}),
                                )?;
                            }
                        }
                    }
                    observer(&match &round {
                        Ok(round) => json!({"kind":"round","namespace":namespace,
                            "address":address,"original":round}),
                        Err(error) => json!({"kind":"round","namespace":namespace,
                            "address":address,"error":error,"action":"not-established"}),
                    })?;
                }
                sweep.round(namespace, &address, round)?;
            }
            sweep.value["enumeration"][namespace]["exhausted"] = json!(exhausted);
        }
        self.sweep_path_metadata(&mut sweep, observed, &mut observer)?;
        // Iterators are not a fixed snapshot, and related components may overlap.
        // Never sum their retained inventories or infer a global remaining count.
        sweep.value["elapsed_millis"] = json!(u64::try_from(began.elapsed().as_millis()).ok());
        Ok(sweep.value)
    }

    // verus-boundary f5363da5924bf126f807f35d8bdf7e8766a4bd1914ddf2072ad99cf2b9246fdb Project the same record and manifest to measured_allocation, status_bytes and report_allocation in the native JSON observation.
    fn inventory_declaration(record: &Object, directory: &Path) -> Value {
        let output = record.output.as_ref().map(|o| {
            let (allocated, measured) = declarations::measured_allocation(&o.manifest);
            json!({"id":o.id,"producer":o.producer,"identity":o.identity,
                "phase":o.phase,"tree":o.tree,"expires":o.expires,"lifetime":o.lifetime,
                "outcome":o.outcome,"observed_return":o.observed_return,
                "references":o.references,"removed_logical_bytes":o.removed_logical_bytes,
                "sealed_measurement":{"sealed":o.manifest.sealed,
                    "logical_bytes":verified::status_bytes(o.manifest.sealed, o.manifest.bytes),
                    "allocated_bytes":report_allocation(allocated, measured),
                    "unit":"bytes","freshness":"historical-manifest; observation time unknown",
                    "scope":"manifest entries; may overlap other declarations"}})
        });
        json!({"id":record.id,"path":record.path,"output":output,
            "metadata_path":directory.join("record.json"),
            "incoming":record.incoming,"roles":record.roles,
            "retired_capabilities":record.retired_leases,"metadata_expires":record.metadata_expires})
    }
    // verus-boundary 4d163a8b9758f2d0b2ba1874b7d638c8b8402ec2336669cc372f91943c17905f Request a blocking transfer lease for the archived slot through removal_gate_wait.
    pub(super) fn removal_gate(&self, paths: &[String]) -> Result<Gate, String> {
        self.removal_gate_wait(paths, true, PathAccess::Transfer)
    }
    // verus-boundary 267fead9e47e830728bb9b7ccc74e8e0f892e3f44c262e2b954a799baf40950a Supply native path observations to check_rows and removal_access and seed the lease with removal_observations.
    pub(super) fn external_removal_gate(
        &self,
        paths: &[String],
        created: RemovalWrites,
    ) -> Result<Gate, String> {
        let access =
            declarations::check_rows(paths, PathAccess::RemoveDirectory, |prior, path| {
                let physical = no_symlink_parents(&self.root, path)?;
                verified::removal_access(prior, Self::removal_directory(&physical))
            })?;
        self.removal_gate_with_writes(
            paths,
            true,
            access,
            verified::removal_observations(access, created, RemovalWrites::new()),
        )
    }
    // verus-boundary 274c5aceab7ae1b33815681422f9ae4c1930f8c2f054ae422fe03a57cca9125f Acquire the native gate without session initialization writes.
    fn removal_gate_wait(
        &self,
        paths: &[String],
        wait: bool,
        access: PathAccess,
    ) -> Result<Gate, String> {
        self.removal_gate_with_writes(paths, wait, access, RemovalWrites::new())
    }
    // verus-boundary 800e84fe46a10e8806123380f47835c50b9f907f367cd73a409c293cc85dd060 Hold the acquired leases, index explicit targets with check_rows and supply both path_ids reads to removal_clear before constructing the native Gate.
    fn removal_gate_with_writes(
        &self,
        paths: &[String],
        wait: bool,
        access: PathAccess,
        mut removal_writes: RemovalWrites,
    ) -> Result<Gate, String> {
        let (leases, directories) = self.path_gates(paths, wait, access, &mut removal_writes)?;
        let targets = declarations::check_rows(paths, BTreeMap::new(), |mut targets, path| {
            targets.insert(path.clone(), self.path_directory(path)?);
            Ok(targets)
        })?;
        verified::removal_clear(
            self.path_ids(&directories, false)
                .map(|ids| !ids.is_empty()),
            || self.path_ids(&targets, true).map(|ids| !ids.is_empty()),
        )?;
        Ok(Gate {
            leases,
            removal_writes,
            objects: RefCell::new(BTreeMap::new()),
            roles: RefCell::new(BTreeMap::new()),
            paths: directories,
            exclusive_paths: paths.iter().cloned().collect(),
            maintenance: false,
            partial_membership: false,
            retiring_report: None,
            retained_dependencies: BTreeSet::new(),
            maintenance_targets: BTreeSet::new(),
            unvisited_relations: BTreeSet::new(),
        })
    }
    // verus-boundary 0f8f5eb9e23427466231d2eb926ac17a1630dbc1609e6ad38bcf9d759256a90f Bind slot_directory and slot_deadline to the leased mapping, decoded address and stable write through charge_before.
    pub(super) fn expire_archived_slot_address(
        &self,
        gate: &Gate,
        slot: &str,
        deadline: u64,
    ) -> Result<(), String> {
        let directory = verified::slot_directory(gate.paths.get(slot), gate.excludes_path(slot))?;
        let marker = directory.join("address.json");
        let current: Option<Address> = self.read_metadata(&marker)?;
        verified::slot_deadline(
            slot,
            current
                .as_ref()
                .map(|a| (a.path.as_str(), a.output.is_some(), a.metadata_expires)),
            deadline,
            |expires| {
                declarations::charge_before(self.stable(gate), || {
                    self.write_metadata(
                        &marker,
                        &Address {
                            path: slot.to_owned(),
                            output: None,
                            metadata_expires: Some(expires),
                        },
                    )
                })
            },
        )
    }
    // verus-boundary ebe72ad4a061759bf4c71dfc17e0994fdfe5c215baa198ddc30364efbba611ce Decode the existing native object directory addresses in iterator order through registered_address and object_directory.
    pub(super) fn partition_ids(&self) -> Result<Vec<String>, String> {
        let mut ids = Vec::new();
        for entry in fs::read_dir(self.directory.join("objects")).map_err(|e| e.to_string())? {
            let entry = entry.map_err(|e| e.to_string())?;
            let address = entry
                .file_name()
                .into_string()
                .map_err(|_| "output registration address UTF8".to_owned());
            ids.push(registered_address(address, |id| self.object_directory(id))?);
        }
        Ok(ids)
    }
    // verus-boundary 03bc3f912cd7e8c12fc9a5ecd965181292836277eda190447bce62a93df15d29 Forward the actual clock and selected original slice to partition_round_inventory with inventory reporting disabled; its remaining implementation obligations are tracked separately.
    pub(super) fn partition_round(
        &self,
        observed: u64,
        originals: Option<&[String]>,
    ) -> Result<Value, String> {
        self.partition_round_inventory(observed, originals, false)
    }
    fn partition_round_inventory(
        &self,
        observed: u64,
        originals: Option<&[String]>,
        report_inventory: bool,
    ) -> Result<Value, String> {
        let began = self
            .round_began
            .get()
            .ok_or("retention round has no owner deadline")?;
        let mut result = json!({"schema":"chrono-output-retention-round/v2","nodes":0,
            "metadata_inventory_entries":0,"metadata_graph_edges":0,"accounting_errors":[],
            "metadata_read_bound":MAX_STATE,"metadata_bytes":0,
            "max_metadata_bytes_per_round":self.policy.max_metadata_bytes_per_round,
            "directory_snapshot_entries_bound":self.policy.max_manifest_nodes,
            "removed_logical_bytes":0,"verified_bytes":0,"physical_bytes_reclaimed":null,
            "remaining_outputs":0,"remaining_capability_retirements":0,
            "known_retained_file_logical_bytes":0,"known_retained_allocated_bytes":0,
            "unmeasured_allocated_outputs":0,"unmeasured_tree_outputs":0,
            "reserved_logical_bytes":0,"overflow_outputs":0,
            "max_output_bytes":self.policy.max_output_bytes,"related_output_capacity":self.policy.max_related_outputs,
            "protected":[],"disposed":[],"scope":{"kind":"visited-components","complete":false},
            "legacy_unenrolled":"not-scanned; owner migration required","completed_work":"not-claimed"});
        let mut nodes = 0usize;
        if report_inventory {
            result["inventory_declarations"] = json!([]);
        }
        let mut complete = true;
        let global = crate::verified_release::global_maintenance(originals);
        if let Some(originals) = originals {
            result["scope"]["kind"] = json!("declared-components");
            result["scope"]["originals"] = json!(originals);
        }
        for key in round_selection(originals, |_| Ok(Vec::new()), || self.transaction_keys())? {
            if nodes >= self.policy.max_nodes_per_round
                || !self.metadata_room()
                || began.elapsed().as_millis() >= self.policy.max_millis_per_round as u128
            {
                complete = false;
                break;
            }
            nodes += 1;
            if let Err(error) = self.retire_transaction(&key) {
                result["accounting_errors"]
                    .as_array_mut()
                    .unwrap()
                    .push(json!({"transaction":key,"reason":error}));
            }
        }
        let mut seen = BTreeSet::new();
        let mut processed = BTreeSet::new();
        let mut unvisited_relations = BTreeSet::new();
        let mut measurements = BTreeMap::new();
        let mut retired_object_metadata = Vec::new();
        let addresses: Box<dyn Iterator<Item = Result<String, String>> + '_> = match originals {
            Some(originals) => Box::new(originals.iter().cloned().map(Ok)),
            None => Box::new(
                fs::read_dir(self.directory.join("objects"))
                    .map_err(|e| e.to_string())?
                    .map(|entry| {
                        entry
                            .map_err(|e| e.to_string())?
                            .file_name()
                            .into_string()
                            .map_err(|_| "output registration address UTF8".into())
                    }),
            ),
        };
        // The explicit sweep starts one round per declared address. Admission
        // covers its lookup and the first eligible independent member together.
        let single_address = matches!(originals, Some([_]));
        for id in addresses {
            let id = id?;
            if processed.contains(&id) {
                continue;
            }
            if nodes >= self.policy.max_nodes_per_round
                || !self.metadata_room()
                || !crate::verified_release::retirement_time_available(
                    single_address,
                    began.elapsed().as_millis(),
                    self.policy.max_millis_per_round,
                )
            {
                complete = false;
                break;
            }
            self.round_node_limit
                .set(Some(self.policy.max_nodes_per_round - nodes));
            self.round_verified_left.set(Some(
                self.policy
                    .max_bytes_per_round
                    .saturating_sub(result["verified_bytes"].as_u64().unwrap()),
            ));
            let attempted = (|| {
                let gate = self.addressed_gate(&[id.clone()], &[], &[], None, true, false)?;
                let owned: Vec<_> = gate.objects.borrow().keys().cloned().collect();
                // Reuse exactly the records already loaded by this bounded
                // component. No second metadata read, graph or round budget.
                let declarations = self::report_inventory(report_inventory, || {
                    gate.objects
                        .borrow()
                        .values()
                        .map(|record| {
                            Self::inventory_declaration(
                                record,
                                &self.directory.join("objects").join(&record.id),
                            )
                        })
                        .collect()
                });
                seen.extend(owned.iter().cloned());
                // 保留的叶原件只被观察，本轮尚未维护它自己的输出。
                processed.extend(
                    owned
                        .iter()
                        .filter(|id| !gate.retained_dependencies.contains(*id))
                        .cloned(),
                );
                let independent = single_address
                    && owned.len() == 1
                    && gate.objects.borrow().get(&id).is_some_and(|record| {
                        record.roles.is_empty()
                            && record.incoming.is_empty()
                            && record.output.as_ref().is_some_and(|output| {
                                independent_round_output(
                                    output.references.len(),
                                    output.manifest.sealed,
                                    output.overflow_disposal,
                                    output.expires,
                                    observed,
                                    &output.phase,
                                )
                            })
                    });
                // Address lookup also admits the first pending edge of the
                // selected retiring report once its physical members are gone.
                let admitted = round_original(
                    &id,
                    independent,
                    single_address,
                    gate.retiring_report.as_deref(),
                    |report| {
                        gate.objects.borrow().get(report).is_some_and(|record| {
                            record.output.as_ref().is_some_and(|output| {
                                retiring_round_output(
                                    &output.phase,
                                    output.manifest.sealed,
                                    output.manifest.entries.len(),
                                    output.overflow_disposal,
                                    output.references.len(),
                                    output.expires,
                                    observed,
                                )
                            })
                        })
                    },
                );
                self.maintain_locked(observed, &gate, admitted)
                    .map(|round| {
                        let observations = gate.measurements(self.policy.max_output_bytes);
                        (
                            round,
                            owned,
                            observations,
                            gate.unvisited_relations.clone(),
                            declarations,
                        )
                    })
            })();
            match attempted {
                Ok((round, owned, observations, unvisited, declarations)) => {
                    if report_inventory {
                        result["inventory_declarations"]
                            .as_array_mut()
                            .unwrap()
                            .extend(declarations);
                    }
                    measurements.extend(observations);
                    unvisited_relations.extend(unvisited);
                    nodes += round["nodes"].as_u64().ok_or("component round nodes")? as usize;
                    for key in [
                        "metadata_inventory_entries",
                        "metadata_graph_edges",
                        "removed_logical_bytes",
                        "verified_bytes",
                    ] {
                        result[key] = json!(
                            result[key].as_u64().unwrap()
                                + round[key].as_u64().ok_or("component round measurement")?
                        );
                    }
                    for key in ["accounting_errors", "protected", "disposed"] {
                        result[key].as_array_mut().unwrap().extend(
                            round[key]
                                .as_array()
                                .ok_or("component round observations")?
                                .iter()
                                .cloned(),
                        );
                    }
                    for id in owned {
                        if let Err(error) = self.prune_object(
                            &id,
                            observed,
                            &mut nodes,
                            &mut retired_object_metadata,
                        ) {
                            result["accounting_errors"]
                                .as_array_mut()
                                .unwrap()
                                .push(json!({"id":id,"reason":error}));
                        }
                    }
                }
                Err(error) => {
                    result["protected"]
                        .as_array_mut()
                        .unwrap()
                        .push(json!({"id":id,"reason":error}));
                    result["accounting_errors"]
                        .as_array_mut()
                        .unwrap()
                        .push(json!({"id":id,"reason":error}));
                    // A refused component has no established remaining count.
                    complete = false;
                }
            }
        }
        match round_selection(
            originals,
            |_| Ok(Vec::new()),
            || self.prune_roles(observed, &mut nodes),
        ) {
            Ok(errors) => result["accounting_errors"]
                .as_array_mut()
                .unwrap()
                .extend(errors),
            Err(error) => result["accounting_errors"]
                .as_array_mut()
                .unwrap()
                .push(json!({"scope":"consumer-metadata","reason":error})),
        }
        self.round_verified_left.set(None);
        for values in measurements.values() {
            for (key, value) in RETAINED_MEASUREMENT_FIELDS.iter().zip(values) {
                if result[*key].is_null() {
                    continue;
                }
                let added = value
                    .ok_or_else(|| "manifest allocation overflow".to_owned())
                    .and_then(|n| SweepReport::add(&mut result[*key], n));
                if let Err(error) = added {
                    result[*key] = Value::Null;
                    result["accounting_errors"]
                        .as_array_mut()
                        .unwrap()
                        .push(json!({"field":key,"reason":error,"completion":"not-established"}));
                    complete = false;
                }
            }
        }
        if !retired_object_metadata.is_empty() {
            result["retired_object_metadata"] = json!(retired_object_metadata);
        }
        complete &= unvisited_relations.iter().all(|id| seen.contains(id));
        result["nodes"] = json!(nodes);
        result["metadata_bytes"] = json!(
            self.policy.max_metadata_bytes_per_round - self.round_metadata.get().unwrap_or(0)
        );
        result["scope"]["complete"] = json!(complete);
        if !complete {
            result["remaining_outputs"] = Value::Null;
        }
        Ok(result)
    }
    // verus-boundary 8bf8f60d0e801038e88d3caf7b6703ef4b4a13c480cd041589aced6597157df6 Resolve the path checked by output_address under the native objects directory.
    pub(super) fn object_directory(&self, id: &str) -> Result<PathBuf, String> {
        declarations::output_address(id.as_bytes())?;
        no_symlink_parents(&self.directory, &format!("objects/{id}"))
    }
    // verus-boundary 53a12afd51f9f602be309042ed831442e65a1fac572d23ecbc22bc36e79067e0 Hash the role admitted by role_address and check its filesystem parents.
    fn role_directory(&self, role: &str) -> Result<PathBuf, String> {
        declarations::role_address(role.len())?;
        no_symlink_parents(
            &self.directory,
            &format!("roles/{}", sha256(role.as_bytes())),
        )
    }
    // verus-boundary 1f0cb9222931fec6a908b2d28c4dbee674b787ef081672cf057cf53d0acb53a7 Supply native file operations, charging and decoding to opened_record, with_open_record, physical_record, read_declaration and charge_before.
    fn read_metadata<T: for<'a> Deserialize<'a>>(&self, path: &Path) -> Result<Option<T>, String> {
        let mut options = fs::OpenOptions::new();
        options.read(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            // Refuse links and avoid blocking on a FIFO before fstat can reject it.
            options.custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK);
        }
        let opened = declarations::opened_record(
            options
                .open(path)
                .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string())),
        );
        declarations::with_open_record(opened, |file| {
            let metadata = file.metadata().map_err(|e| e.to_string())?;
            // Unix already excluded linked leaves when opening the file.
            #[cfg(unix)]
            let linked = || Ok(false);
            #[cfg(not(unix))]
            let linked = || {
                fs::symlink_metadata(path)
                    .map(|m| m.file_type().is_symlink())
                    .map_err(|e| e.to_string())
            };
            declarations::physical_record(metadata.is_file(), linked)?;
            let raw = declarations::read_declaration(metadata.len(), MAX_STATE, |bound| {
                let mut bytes = Vec::with_capacity(metadata.len() as usize);
                file.take(bound)
                    .read_to_end(&mut bytes)
                    .map_err(|e| e.to_string())?;
                Ok(bytes)
            })?;
            declarations::charge_before(self.charge_metadata(raw.len() as u64), || decode(&raw))
        })
    }
    // verus-boundary 0e0db51b5f608bee06f59f90f6341c5ff8688c085136f1f62ff0191c26c35fef Supply serialized bytes, native write and cache insertion to persist_declaration and save_written.
    fn persist_change<T: Serialize>(
        &self,
        path: &Path,
        value: &T,
        persisted: &mut BTreeMap<PathBuf, Vec<u8>>,
    ) -> Result<(), String> {
        let raw = serde_json::to_vec(value).map_err(|e| e.to_string())?;
        let written = declarations::persist_declaration(
            persisted.get(path).map(Vec::as_slice),
            &raw,
            MAX_STATE,
            |size| self.charge_metadata(size),
            || write(path, &raw),
        );
        declarations::save_written(written, || {
            persisted.insert(path.into(), raw);
        })
    }
    // verus-boundary 730fd10d76fddc3cebd6ee2f227622e5765ee74eb6972981df1e6f62ffb39cc5 Serialize the record and supply the charge and file write to persist_declaration.
    fn write_metadata<T: Serialize>(&self, path: &Path, value: &T) -> Result<(), String> {
        let raw = serde_json::to_vec(value).map_err(|e| e.to_string())?;
        declarations::persist_declaration(
            None,
            &raw,
            MAX_STATE,
            |size| self.charge_metadata(size),
            || write(path, &raw),
        )?;
        Ok(())
    }
    // verus-boundary c7ae7abff62bf9f60eb873b0fe01539bacac758ecbd2883f45cdf6fd64285c91 Supply decoded record fields, filesystem identity and path validation to require_object, object_header, declaration_location and object_fields.
    fn read_object(&self, id: &str, directory: &Path) -> Result<Object, String> {
        let record: Object = declarations::require_object(
            self.read_metadata(&directory.join("record.json"))?,
            || format!("retained output unavailable: {id}"),
        )?;
        let changed = |field: &str| format!("retained output declaration changed: {field} ({id})");
        declarations::object_header(&record.schema, &record.id, id).map_err(changed)?;
        declarations::declaration_location(
            &record.directory_identity,
            &identity(directory)?,
            record.volume_attachment.as_deref(),
            self.volume_attachment.as_deref(),
        )
        .map_err(changed)?;
        declarations::object_fields(
            record
                .output
                .as_ref()
                .map(|o| (o.id.as_str(), o.path.as_str())),
            id,
            &record.path,
            record.incoming.len(),
            record.roles.len(),
            record.summaries.len(),
            self.policy.max_related_outputs,
            self.policy.max_summaries,
        )
        .map_err(changed)?;
        crate::relative_path(&record.path)?;
        Ok(record)
    }
    // verus-boundary c6252e92e71abefc731e484dae9f9aead7db990918488648b134b556297dce78 Read the optional native role and pass validation to protect_known.
    fn read_role(&self, role: &str) -> Result<Option<Role>, String> {
        let directory = self.role_directory(role)?;
        let record: Option<Role> = self.read_metadata(&directory.join("record.json"))?;
        declarations::protect_known(record.as_ref(), |r| self.validate_role(role, &directory, r))?;
        Ok(record)
    }
    // verus-boundary c1c830d8a10c1b56fc1b30271999bd7d31386abc93f292b9aa88c1a48aa4f7c6 Supply directory identity and observation_order to role_fields and declaration_location.
    fn validate_role(&self, role: &str, directory: &Path, r: &Role) -> Result<(), String> {
        let changed = |field: &str| format!("retained consumer declaration changed: {field}");
        declarations::role_fields(
            self.role_directory(role)? == directory,
            &r.schema,
            &r.role,
            role,
            r.ids.len(),
            r.summaries.len(),
            self.policy.max_related_outputs,
            self.policy.max_summaries,
            || {
                declarations::optional_check(r.observation.as_ref(), |o| {
                    verified::observation_order(
                        o.epoch.len(),
                        o.issued,
                        o.accepted,
                        o.current.is_some(),
                        declarations::current_member(&r.ids, o.current.as_deref()),
                    )
                })
            },
        )
        .map_err(changed)?;
        declarations::declaration_location(
            &r.directory_identity,
            &identity(directory)?,
            r.volume_attachment.as_deref(),
            self.volume_attachment.as_deref(),
        )
        .map_err(changed)
    }
    // verus-boundary 27d6c023829371c339bd3799e30b870b8dff4a241d914c0fb4ca765218b6e549 Bind relative path validation through charge_before to the native paths directory and ordered slash-component digests.
    fn path_directory(&self, path: &str) -> Result<PathBuf, String> {
        declarations::charge_before(crate::relative_path(path), || {
            let directory = no_symlink_parents(&self.directory, "paths")?;
            Ok(path.split('/').fold(directory, |directory, component| {
                directory.join(sha256(component.as_bytes()))
            }))
        })
    }
    // verus-boundary e7127e309dc8234900ad10001a9b8a7c7f13ddd2b38d6f257b27a79b14105e1a Bind native mkdir and EEXIST directory observations to removal_birth and record only confirmed writes.
    pub(super) fn create_observed(
        root: &Path,
        directory: &Path,
        writes: &mut RemovalWrites,
    ) -> Result<(), String> {
        verified::removal_birth(
            fs::create_dir(directory)
                .map_err(|e| (e.kind() == std::io::ErrorKind::AlreadyExists, e.to_string())),
            || Self::removal_directory(directory),
            || Self::record_removal_write(root, writes, directory),
        )
    }
    // verus-boundary 85f8bb127fa2fe91080a6988181ee904123b6e0e88a39705cfd0e79eb60c1924 Bind the created entry and its direct parent to check_rows and the native sealed-entry observer.
    fn record_removal_write(
        root: &Path,
        writes: &mut RemovalWrites,
        created: &Path,
    ) -> Result<(), String> {
        let parent = created.parent().ok_or("missing removal metadata parent")?;
        declarations::check_rows(&[created, parent], writes, |entries, item| {
            let path = item
                .strip_prefix(root)
                .map_err(|e| e.to_string())?
                .to_str()
                .ok_or("non UTF-8 removal metadata path")?;
            let observed = manifest::observe(root, path)?;
            if let Some(previous) = entries.get(path) {
                if !manifest::sealed_member_matches(
                    previous.identity.as_bytes(),
                    observed.identity.as_bytes(),
                    previous.directory,
                    previous.stamp.as_bytes(),
                    observed.stamp.as_bytes(),
                    false,
                ) {
                    return Err("removal metadata replaced during acquisition".to_string());
                }
            }
            entries.insert(path.to_owned(), observed);
            Ok(entries)
        })
        .map(drop)
    }

    // Ancestors are shared and the actual target is exclusive. Sibling outputs
    // never acquire an exclusive common ancestor. A tree effect excludes exactly
    // its declared descendants, including new concurrent registrations.
    // verus-boundary bdfa57f388745cdc761cde70c75ffafee97c7a80364690b42377c4f2364960e4 Bind prefix creation to create_observed and record_removal_write. Supply the native relative directory for marker lookup under the path leases.
    fn path_gates(
        &self,
        paths: &[String],
        wait: bool,
        access: PathAccess,
        removal_writes: &mut BTreeMap<String, manifest::Entry>,
    ) -> Result<(Vec<DirectoryLease>, BTreeMap<String, PathBuf>), String> {
        let mut requests = BTreeMap::<String, bool>::new();
        for path in paths {
            crate::relative_path(path)?;
            let parts: Vec<_> = path.split('/').collect();
            for n in 1..=parts.len() {
                let prefix = parts[..n].join("/");
                let exclusive = n == parts.len();
                *requests.entry(prefix).or_default() |= exclusive;
            }
        }
        let mut leases = Vec::new();
        let mut directories = BTreeMap::new();
        let began = Instant::now();
        for (path, exclusive) in requests {
            // If an ancestor is already exclusive, a second flock of one of its
            // descendants adds no exclusion and could reverse another lock order.
            let directory = self.path_directory(&path)?;
            if access == PathAccess::Lookup {
                // A missing prefix is a point-in-time miss. A concurrent birth
                // may be observed by the next lookup. Never follow a descendant
                // of a prefix this lookup did not actually lock.
                if path
                    .rsplit_once('/')
                    .is_some_and(|(parent, _)| !directories.contains_key(parent))
                    || match fs::symlink_metadata(&directory) {
                        Ok(_) => false,
                        Err(error) if error.kind() == std::io::ErrorKind::NotFound => true,
                        Err(error) => return Err(error.to_string()),
                    }
                {
                    continue;
                }
            } else if access == PathAccess::RemoveDirectory {
                // Prefixes are visited in order. Only a successful mkdir
                // attributes a parent timestamp to this removal.
                Self::create_observed(&self.root, &directory, removal_writes)?;
            } else {
                fs::create_dir_all(&directory).map_err(|e| e.to_string())?;
            }
            let marker = directory.join("address.json");
            // Maintenance already holds the actual output declarations. It
            // needs each target's mapping, plus physical ancestor exclusion.
            // Ordinary publication also consumes ancestor mappings to detect
            // overlapping reservations and therefore keeps reading them all.
            let relative = directory
                .strip_prefix(&self.directory)
                .map_err(|e| e.to_string())?
                .to_str()
                .ok_or("path address UTF8")?;
            let transient_name = Self::removal_marker(relative);
            let transient = access == PathAccess::RemoveDirectory
                && !self.policy.producers.values().flatten().any(|scope| {
                    let scope = scope.trim_end_matches('/');
                    Path::new(scope).starts_with(&path) || Path::new(&path).starts_with(scope)
                });
            // Even a scope outside today's output policy must exclude historical
            // originals and new overlapping reservations under the same kernel lease.
            let read_address = access != PathAccess::Maintain || exclusive;
            // Birth needs only an absence observation here. Decode and validate
            // an existing declaration once, under the acquired path lease.
            let missing = access != PathAccess::Lookup
                && read_address
                && match fs::symlink_metadata(&marker) {
                    Ok(_) => false,
                    Err(error) if error.kind() == std::io::ErrorKind::NotFound => true,
                    Err(error) => return Err(error.to_string()),
                };
            if missing {
                let initial = DirectoryLease::acquire_local(
                    &directory,
                    true,
                    wait.then(|| Duration::from_secs(5).saturating_sub(began.elapsed())),
                )?
                .ok_or("retention path birth is busy")?;
                if self.read_metadata::<Address>(&marker)?.is_none() {
                    let has_transient = self.empty_removal_marker(&directory, &transient_name)?;
                    if transient {
                        if !has_transient {
                            fs::create_dir(directory.join(&transient_name))
                                .map_err(|e| e.to_string())?;
                            Self::record_removal_write(
                                &self.root,
                                removal_writes,
                                &directory.join(&transient_name),
                            )?;
                        }
                    } else {
                        self.write_metadata(
                            &marker,
                            &Address {
                                path: path.clone(),
                                output: None,
                                metadata_expires: Some(self.metadata_creation_expiry()?),
                            },
                        )?;
                        if has_transient {
                            let id = identity(&directory.join(&transient_name))?;
                            crate::artifact_disposal::dispose_entry(
                                &directory,
                                &transient_name,
                                &id,
                                || self.stable(&initial),
                            )?;
                        }
                        if access == PathAccess::RemoveDirectory {
                            Self::record_removal_write(&self.root, removal_writes, &marker)?;
                        }
                    }
                }
                initial.stable()?;
            }
            // External removal belongs to another owner and may explicitly
            // hand its capability to a native child. Metadata calls are local.
            let acquire = if matches!(access, PathAccess::Transfer | PathAccess::RemoveDirectory) {
                DirectoryLease::acquire
            } else {
                DirectoryLease::acquire_local
            };
            let lease = acquire(
                &directory,
                exclusive,
                wait.then(|| Duration::from_secs(5).saturating_sub(began.elapsed())),
            )?
            .ok_or_else(|| format!("retention path is busy: {path}"))?;
            if read_address {
                match self.read_metadata::<Address>(&marker)? {
                    Some(address) if address.path == path => (),
                    None if (transient || access == PathAccess::Lookup)
                        && self.empty_removal_marker(&directory, &transient_name)? =>
                    {
                        ()
                    }
                    _ => return Err("retention path declaration disappeared or changed".into()),
                }
            }
            directories.insert(path, directory);
            leases.push(lease);
        }
        Ok((leases, directories))
    }
    fn path_ids(
        &self,
        paths: &BTreeMap<String, PathBuf>,
        descendants: bool,
    ) -> Result<BTreeSet<String>, String> {
        let mut ids = BTreeSet::new();
        let mut pending: Vec<_> = paths.values().cloned().collect();
        let mut seen = BTreeSet::new();
        while let Some(directory) = pending.pop() {
            if !seen.insert(directory.clone()) {
                continue;
            }
            let record =
                self.read_metadata::<Address>(&no_symlink_parents(&directory, "address.json")?)?;
            if let Some(id) = partition_path_member(
                record.map(|address| (address.path, address.output)),
                |path| Ok(self.path_directory(path)? == directory),
            )? {
                ids.insert(id);
            }
            if descendants {
                for entry in fs::read_dir(&directory).map_err(|e| e.to_string())? {
                    let entry = entry.map_err(|e| e.to_string())?;
                    if entry.file_type().map_err(|e| e.to_string())?.is_dir() {
                        pending.push(entry.path());
                    }
                }
            }
        }
        Ok(ids)
    }
    // verus-boundary f93a556efc5285715ee3178dc1b3f7aa904065fe17d034bfd91808ffaef5c008 Forward native address requests to addressed_gate_scope with full dependency discovery in gate_discovery.
    pub(super) fn addressed_gate(
        &self,
        ids: &[String],
        paths: &[String],
        roles: &[String],
        birth: Option<(&str, &str)>,
        maintenance: bool,
        wait: bool,
    ) -> Result<Gate, String> {
        self.addressed_gate_scope(ids, paths, roles, birth, maintenance, wait, false)
    }
    /// Reading or updating one member's own fields preserves its durable
    /// dependencies; it does not need directory descriptors for their closure.
    // verus-boundary f56ec5ce39d406f23fe016b154eeb72652f32051aeb1bb90b216191c31ec03f9 Forward point access with no birth or roles to the member-only gate_discovery mode of addressed_gate_scope.
    pub(super) fn member_gate(&self, ids: &[String], paths: &[String]) -> Result<Gate, String> {
        self.addressed_gate_scope(ids, paths, &[], None, false, true, true)
    }
    // verus-boundary cf27454881947ef8fea26ef7a44b8166f7fa82137b6d1a67e07bcd4b71cfc5b7 Supply path, object and role leases to gate_discovery and metadata_path_ready. Project the borrowed output into original_finalized and original_expansion.
    pub(super) fn addressed_gate_scope(
        &self,
        ids: &[String],
        paths: &[String],
        roles: &[String],
        birth: Option<(&str, &str)>,
        maintenance: bool,
        wait: bool,
        membership_only: bool,
    ) -> Result<Gate, String> {
        let discovery =
            verified::gate_discovery(membership_only, maintenance, wait, birth.is_some());
        let discover_under_lease = discovery.object_excluded;
        let access = if birth.is_some() {
            PathAccess::Reserve
        } else {
            PathAccess::Lookup
        };
        let (mut leases, mut path_dirs) =
            self.path_gates(paths, wait, access, &mut BTreeMap::new())?;
        let mut exclusive_paths: BTreeSet<String> = paths
            .iter()
            .filter(|path| path_dirs.contains_key(*path))
            .cloned()
            .collect();
        let mut selected: BTreeSet<String> = ids.iter().cloned().collect();
        let occupied = self.path_ids(&path_dirs, false)?;
        if birth.is_some() && !occupied.is_empty() {
            return Err(
                "overlapping/already enrolled output or interrupted path reservation".into(),
            );
        }
        selected.extend(occupied);
        if maintenance || birth.is_some() {
            let targets = paths
                .iter()
                .map(|path| Ok((path.clone(), self.path_directory(path)?)))
                .collect::<Result<BTreeMap<_, _>, String>>()?;
            let descendants = self.path_ids(&targets, true)?;
            if birth.is_some() && !descendants.is_empty() {
                return Err(
                    "overlapping/already enrolled descendant or interrupted path reservation"
                        .into(),
                );
            }
            selected.extend(descendants);
        }
        let birth = birth.map(|(id, path)| (id.to_owned(), path.to_owned()));
        if let Some((id, _)) = &birth {
            selected.insert(id.clone());
        }
        let mut observed = BTreeMap::<String, Object>::new();
        let mut observed_roles = BTreeMap::<String, Option<Role>>::new();
        let mut wanted_roles: BTreeSet<String> = roles.iter().cloned().collect();
        let initial = (discover_under_lease && selected.len() == 1)
            .then(|| selected.iter().next().unwrap().clone());
        let mut deferred = verified::DeferredOriginal::new();
        let mut report_frontier = false;
        let mut retiring_report = None;
        let mut retained_dependencies = BTreeSet::new();
        let mut maintenance_targets = BTreeSet::new();
        let mut pending_dependencies = BTreeSet::new();
        // Nonblocking maintenance can hold each declaration while discovering
        // its edges. A busy metadata or path lease refuses the activity, so this
        // order never waits behind an ordinary publisher holding path locks.
        // Observation membership holds its known role before discovering its
        // members. Other waiting activities recheck their discovered closure
        // under the same path/role/object exclusion order below.
        loop {
            if selected.union(&retained_dependencies).count() > self.policy.max_related_outputs {
                return Err("related retention graph capacity; originals preserved".into());
            }
            let next_role = wanted_roles
                .iter()
                .find(|role| !observed_roles.contains_key(*role))
                .cloned();
            if let Some(role) = next_role {
                if discovery.role_excluded {
                    let directory = self.role_directory(&role)?;
                    fs::create_dir_all(&directory).map_err(|e| e.to_string())?;
                    leases.push(
                        DirectoryLease::acquire_local(
                            &directory,
                            true,
                            wait.then(|| Duration::from_secs(5)),
                        )?
                        .ok_or("retention consumer metadata is busy")?,
                    );
                }
                let record = self.read_role(&role)?;
                // Maintenance needs the consumer's membership of the actual
                // reference component, not every independent output sharing
                // that consumer. Keep its full declaration under exclusion;
                // load/save below project only the visited members.
                if !maintenance {
                    if let Some(record) = &record {
                        selected.extend(record.ids.iter().cloned());
                        selected.extend(record.attached.iter().cloned());
                    }
                }
                observed_roles.insert(role, record);
                continue;
            }
            if let Some(id) = deferred.take() {
                let record = observed
                    .get(&id)
                    .ok_or("deferred declaration was not read")?;
                let protected = verified::current_roles_protect(
                    &record
                        .roles
                        .iter()
                        .map(|role| {
                            observed_roles
                                .get(role)
                                .map(|current| current.as_ref().map(|r| r.ids.contains(&id)))
                        })
                        .collect::<Vec<_>>(),
                );
                let output = record.output.as_ref().unwrap();
                let finalized = verified::original_finalized(
                    record.retired_leases.len(),
                    Some((output.manifest.sealed, output.phase.as_str())),
                );
                match verified::original_expansion(
                    protected,
                    finalized || archived_interrupted_report(record, output),
                    initial.as_deref(),
                    &id,
                    record.incoming.len(),
                    record.roles.len(),
                ) {
                    verified::FinalizedExpansion::RetainOnly => {
                        retained_dependencies.insert(id.clone());
                        if !finalized {
                            maintenance_targets.insert(id.clone());
                        }
                    }
                    verified::FinalizedExpansion::RootFrontier => {
                        // The source and its current roots stay excluded. Check
                        // every direct original one at a time; the durable edge
                        // cannot change while this source is held. Their full
                        // width must not become simultaneous descriptors.
                        retained_dependencies.insert(id.clone());
                        let mut related: BTreeSet<_> =
                            selected.union(&retained_dependencies).cloned().collect();
                        related.extend(output.references.iter().cloned());
                        if related.len() > self.policy.max_related_outputs {
                            return Err(
                                "related retention graph capacity; originals preserved".into()
                            );
                        }
                        let policy_sha256 = sha256(&self.policy_bytes);
                        for target in &output.references {
                            if observed.contains_key(target) {
                                continue;
                            }
                            let directory = self.object_directory(target)?;
                            let _original = DirectoryLease::acquire_local(&directory, true, None)?
                                .ok_or_else(|| {
                                    format!("retention output metadata is busy: {target}")
                                })?;
                            let original = self.read_object(target, &directory)?;
                            if original.policy_sha256 != policy_sha256 {
                                return Err("retention policy migration required; original record preserved".into());
                            }
                        }
                        retained_dependencies.extend(output.references.iter().cloned());
                    }
                    verified::FinalizedExpansion::RetireFrontier => {
                        // Retire this consumer before releasing its originals.
                        // The source keeps all other edges durably.
                        retiring_report = Some(id.clone());
                        // 从叶进入时，反向路径上的原件已先于父报告被读到。
                        // 将它们与后续读到的原件一起保留，只退役选中的报告。
                        for previous in observed.keys() {
                            if preserve_frontier_original(previous.as_str(), id.as_str()) {
                                retained_dependencies.insert(previous.clone());
                            }
                        }
                        selected.extend(output.references.first().cloned());
                        report_frontier = true;
                    }
                    verified::FinalizedExpansion::Related => {
                        // Find current consumers before opening this original's
                        // inputs. An upstream root may preserve this whole
                        // boundary without holding its width simultaneously.
                        selected.extend(record.incoming.iter().cloned());
                        pending_dependencies.insert(id);
                    }
                }
                continue;
            }
            let next = selected
                .iter()
                .find(|id| {
                    !observed.contains_key(*id) && !birth.as_ref().is_some_and(|b| b.0 == **id)
                })
                .cloned();
            let Some(id) = next else {
                if let Some(id) = pending_dependencies.pop_first() {
                    if !retained_dependencies.contains(&id) {
                        let record = observed
                            .get(&id)
                            .ok_or("pending dependency declaration was not read")?;
                        selected.extend(record.output.as_ref().unwrap().references.iter().cloned());
                    }
                    continue;
                }
                break;
            };
            let directory = self.object_directory(&id)?;
            if discover_under_lease {
                leases.push(
                    DirectoryLease::acquire_local(&directory, true, None)?
                        .ok_or_else(|| format!("retention output metadata is busy: {id}"))?,
                );
            }
            let record = self.read_object(&id, &directory)?;
            if verified::preserve_discovered_original(
                discovery.retain_member,
                retained_dependencies.contains(&id),
                report_frontier,
            ) {
                // Observation members and actual root dependencies keep their
                // edges. A retiring consumer also preserves its originals until
                // their individual edges can be durably detached.
                retained_dependencies.insert(id.clone());
                observed.insert(id, record);
                continue;
            }
            if verified::defer_declared_original(discover_under_lease, record.output.is_some()) {
                wanted_roles.extend(record.roles.iter().cloned());
                observed.insert(id.clone(), record);
                deferred.defer(id);
                continue;
            }
            if let Some(output) = &record.output {
                selected.extend(output.references.iter().cloned());
            }
            if maintenance {
                selected.extend(record.incoming.iter().cloned());
                wanted_roles.extend(record.roles.iter().cloned());
            }
            observed.insert(id, record);
        }
        if maintenance {
            let target_paths: Vec<_> = observed
                .values()
                .filter(|r| {
                    verified::maintenance_path_required(
                        r.output.is_some(),
                        initial.as_ref() == Some(&r.id),
                        retained_dependencies.contains(&r.id),
                        retiring_report.is_some(),
                    ) && !r.output.as_ref().is_some_and(|output| {
                        metadata_only_retirement(
                            retiring_report.as_ref() == Some(&r.id),
                            output.phase == "disposing",
                            output.manifest.sealed,
                            output.manifest.entries.is_empty(),
                            !output.references.is_empty(),
                        )
                    })
                })
                .map(|r| r.path.clone())
                .collect();
            let access = if discover_under_lease {
                PathAccess::Maintain
            } else {
                PathAccess::Reserve
            };
            let (additional, dirs) =
                self.path_gates(&target_paths, wait, access, &mut BTreeMap::new())?;
            leases.extend(additional);
            path_dirs.extend(dirs);
            exclusive_paths.extend(target_paths);
            // Only the final metadata component can retire the report path.
            // Earlier components keep the original object/edge exclusion;
            // repeatedly locking an unused physical path consumes their budget.
            // When all remaining edges are loaded, retain the available path
            // now so their detachment and final retirement share one component.
            for record in observed.values().filter(|record| {
                record.output.as_ref().is_some_and(|output| {
                    metadata_path_ready(
                        metadata_only_retirement(
                            retiring_report.as_ref() == Some(&record.id),
                            output.phase == "disposing",
                            output.manifest.sealed,
                            output.manifest.entries.is_empty(),
                            !output.references.is_empty(),
                        ),
                        &output.references,
                        &retained_dependencies,
                    )
                })
            }) {
                match self.path_gates(
                    &[record.path.clone()],
                    false,
                    PathAccess::Maintain,
                    &mut BTreeMap::new(),
                ) {
                    Ok((additional, dirs)) => {
                        leases.extend(additional);
                        path_dirs.extend(dirs);
                        exclusive_paths.insert(record.path.clone());
                    }
                    Err(error)
                        if error.starts_with("retention path is busy: ")
                            || error == "retention path birth is busy" => {}
                    Err(error) => return Err(error),
                }
            }
        }
        let mut role_records = BTreeMap::new();
        for (role, expected) in observed_roles {
            let directory = self.role_directory(&role)?;
            let actual = if discovery.role_excluded {
                expected
            } else {
                fs::create_dir_all(&directory).map_err(|e| e.to_string())?;
                leases.push(
                    DirectoryLease::acquire_local(
                        &directory,
                        true,
                        wait.then(|| Duration::from_secs(5)),
                    )?
                    .ok_or("retention consumer metadata is busy")?,
                );
                let actual = self.read_role(&role)?;
                if actual
                    .as_ref()
                    .map(|r| (&r.ids, &r.attached, &r.observation))
                    != expected
                        .as_ref()
                        .map(|r| (&r.ids, &r.attached, &r.observation))
                {
                    return Err(
                        "addressed consumer changed during exclusion; retry this activity".into(),
                    );
                }
                actual
            };
            let fresh = actual.is_none();
            let record = actual.unwrap_or(Role {
                observation: None,
                schema: "chrono-retained-role/v2".into(),
                directory_identity: identity(&directory)?,
                volume_attachment: self.volume_attachment.clone(),
                role: role.clone(),
                ids: vec![],
                attached: BTreeSet::new(),
                metadata_expires: self.metadata_creation_expiry()?,
                summaries: vec![],
            });
            if fresh {
                self.write_metadata(&directory.join("record.json"), &record)?;
            }
            role_records.insert(role, record);
        }
        let mut records = BTreeMap::new();
        for id in selected {
            if discover_under_lease {
                records.insert(
                    id.clone(),
                    observed.remove(&id).ok_or("excluded output was not read")?,
                );
                continue;
            }
            let directory = self.object_directory(&id)?;
            let fresh = birth.as_ref().is_some_and(|b| b.0 == id);
            if fresh {
                fs::create_dir(&directory).map_err(|e| format!("retention output birth: {e}"))?;
            }
            if !discover_under_lease {
                leases.push(
                    DirectoryLease::acquire_local(
                        &directory,
                        true,
                        wait.then(|| Duration::from_secs(5)),
                    )?
                    .ok_or_else(|| format!("retention output metadata is busy: {id}"))?,
                );
            }
            let record = if let Some((_, path)) = birth.as_ref().filter(|b| b.0 == id) {
                Object {
                    schema: "chrono-retained-output/v2".into(),
                    directory_identity: identity(&directory)?,
                    volume_attachment: self.volume_attachment.clone(),
                    policy_sha256: sha256(&self.policy_bytes),
                    id: id.clone(),
                    path: path.clone(),
                    output: None,
                    incoming: BTreeSet::new(),
                    roles: BTreeSet::new(),
                    summaries: vec![],
                    retired_leases: vec![],
                    cursor: 0,
                    metadata_expires: self.metadata_creation_expiry()?,
                    prune_path: Some(path.clone()),
                }
            } else {
                self.read_object(&id, &directory)?
            };
            if fresh {
                self.write_metadata(&directory.join("record.json"), &record)?;
            }
            records.insert(id, record);
        }
        for record in records.values() {
            if !retained_dependencies.contains(&record.id)
                && ((retiring_report.as_ref() != Some(&record.id)
                    && record
                        .output
                        .as_ref()
                        .is_some_and(|o| o.references.iter().any(|id| !records.contains_key(id))))
                    || (maintenance
                        && (record.incoming.iter().any(|id| !records.contains_key(id))
                            || record
                                .roles
                                .iter()
                                .any(|role| !role_records.contains_key(role)))))
            {
                return Err(
                    "addressed retention graph changed during exclusion; retry this activity"
                        .into(),
                );
            }
        }
        let unvisited_relations = records
            .values()
            .filter(|record| {
                retained_dependencies.contains(&record.id)
                    || retiring_report.as_ref() == Some(&record.id)
            })
            .flat_map(|record| {
                record
                    .incoming
                    .iter()
                    .chain(record.output.iter().flat_map(|o| &o.references))
                    .filter(|related| !records.contains_key(*related))
                    .cloned()
            })
            .collect();
        Ok(Gate {
            leases,
            removal_writes: BTreeMap::new(),
            objects: RefCell::new(records),
            roles: RefCell::new(role_records),
            paths: path_dirs,
            exclusive_paths,
            maintenance,
            partial_membership: maintenance,
            retiring_report,
            retained_dependencies,
            maintenance_targets,
            unvisited_relations,
        })
    }
    // verus-boundary 19f398d5558a34c88bb4e34654d8445184479f1eda0ffd3b3693c62f79606d55 Read only the original excluded records, supply partition_policy, role_observations, partition_role, partition_member, partition_root and partition_cursor with the matching typed fields, and project native map entries into the ledger.
    pub(super) fn partition_load(
        &self,
        gate: &Gate,
        policy_digest: &str,
    ) -> Result<Ledger, String> {
        gate.stable()?;
        let objects = gate.objects.borrow();
        let roles = gate.roles.borrow();
        let mut ledger = Ledger {
            policy_sha256: policy_digest.into(),
            ..Ledger::default()
        };
        for record in objects.values() {
            // Ordinary reads pass the current digest. Explicit migration may
            // also encounter current records from an independent publication
            // or an interrupted migration; an unknown third binding still fails.
            partition_policy(&record.policy_sha256, policy_digest, || {
                sha256(&self.policy_bytes)
            })?;
            if let Some(output) = &record.output {
                ledger.outputs.push(output.clone());
            }
            ledger.summaries.extend(record.summaries.clone());
            ledger.retired_leases.extend(record.retired_leases.clone());
            // Frontier originals remain protected during retirement. Observation
            // members also keep their outputs and edges intact; their explicit
            // role below owns the only permitted membership transition.
            role_observations(gate.retained_dependencies.contains(&record.id), || {
                for role in &record.roles {
                    match partition_role(
                        roles
                            .get(role)
                            .map(|current| current.ids.contains(&record.id)),
                        || {
                            Ok(self
                                .read_role(role)?
                                .as_ref()
                                .map(|current| current.ids.contains(&record.id)))
                        },
                    )? {
                        PartitionRole::Attached => {
                            ledger
                                .roots
                                .entry(role.clone())
                                .or_default()
                                .push(record.id.clone());
                        }
                        PartitionRole::Interrupted => {
                            ledger
                                .roots
                                .entry(format!("interrupted-role:{}", sha256(role.as_bytes())))
                                .or_default()
                                .push(record.id.clone());
                        }
                        PartitionRole::NotMember => (),
                    }
                }
                Ok(())
            })?;
        }
        for role in roles.values() {
            ledger.summaries.extend(role.summaries.clone());
            let ids: Vec<_> = role
                .ids
                .iter()
                .filter(|id| {
                    partition_member(gate.partial_membership, || objects.contains_key(*id))
                })
                .cloned()
                .collect();
            match partition_root(ids) {
                None => {
                    ledger.roots.remove(&role.role);
                }
                Some(ids) => {
                    ledger.roots.insert(role.role.clone(), ids);
                }
            }
        }
        ledger.cursor = partition_cursor(gate.maintenance, || {
            objects
                .values()
                .find(|o| !gate.retained_dependencies.contains(&o.id))
                .map(|o| o.cursor)
        });
        Ok(ledger)
    }
    // verus-boundary 5bafc0bf3b2a5b3478f534a46d73aedbfbf7bdafa17fe5f6fe1d004399ec269e Bind the exact excluded record and supplied lifetime to migration_expiries and rebind_if_changed, retaining its current native metadata write and digest.
    pub(super) fn partition_rebind_policy(
        &self,
        gate: &Gate,
        lifetimes: &BTreeMap<String, Option<super::Lifetime>>,
    ) -> Result<(), String> {
        self.stable(gate)?;
        let digest = sha256(&self.policy_bytes);
        for record in gate.objects.borrow_mut().values_mut() {
            let mut changed = record.policy_sha256 != digest;
            if let Some(output) = record.output.as_mut() {
                let lifetime = lifetimes
                    .get(&output.id)
                    .ok_or("migration original lifetime missing")?
                    .clone();
                let (expires, metadata_expires, changed_output) = migration_expiries(
                    output.expires,
                    record.metadata_expires,
                    lifetime.as_ref().map(|window| window.deadline),
                    changed,
                    output.lifetime != lifetime,
                );
                changed = changed_output;
                output.lifetime = lifetime;
                output.expires = expires;
                record.metadata_expires = metadata_expires;
            }
            rebind_if_changed(changed, || {
                record.policy_sha256 = digest.clone();
                self.write_metadata(
                    &self.object_directory(&record.id)?.join("record.json"),
                    record,
                )
            })?;
        }
        Ok(())
    }
    // verus-boundary 5e7e72c5a18478de27ee294a17e75e0dd1d41e08c639064b01e40fedb1d3d5a7 Feed the current policy and native exclusion check to charge_before, then save the locked ledger without a role observation.
    pub(super) fn save(&self, ledger: &Ledger, gate: &Gate) -> Result<(), String> {
        declarations::charge_before(self.stable(gate), || {
            self.partition_save_observation(ledger, gate, None)
        })
    }
    fn partition_save_observation(
        &self,
        ledger: &Ledger,
        gate: &Gate,
        observation: Option<(&str, ObservationOrder)>,
    ) -> Result<(), String> {
        gate.stable()?;
        let mut objects = gate.objects.borrow_mut();
        let mut roles = gate.roles.borrow_mut();
        // Only output presence and outbound references are read from the old state.
        let before: BTreeMap<_, _> = objects
            .iter()
            .map(|(id, record)| {
                (
                    id.clone(),
                    record
                        .output
                        .as_ref()
                        .map(|output| output.references.clone()),
                )
            })
            .collect();
        // partition_load reads the first addressed declaration's cursor. Keep
        // that single owner rather than synchronously rewriting every related
        // original whenever bounded disposal advances the component cursor.
        let cursor_owner = gate
            .maintenance
            .then(|| {
                objects
                    .keys()
                    .find(|id| !gate.retained_dependencies.contains(*id))
                    .cloned()
            })
            .flatten();
        // Exact semantic snapshots already read under these directory leases.
        // Only a real durable transition needs another atomic write/fsync.
        let mut persisted = BTreeMap::new();
        for record in objects.values() {
            persisted.insert(
                self.object_directory(&record.id)?.join("record.json"),
                serde_json::to_vec(record).map_err(|e| e.to_string())?,
            );
        }
        for role in roles.values() {
            persisted.insert(
                self.role_directory(&role.role)?.join("record.json"),
                serde_json::to_vec(role).map_err(|e| e.to_string())?,
            );
        }

        for role in roles.values() {
            if !verified::observation_edit(
                role.observation.is_some(),
                observation
                    .as_ref()
                    .is_some_and(|(name, _)| *name == role.role),
                ledger.roots.get(&role.role).into_iter().flatten().eq(role
                    .ids
                    .iter()
                    .filter(|id| !gate.maintenance || objects.contains_key(*id))),
            ) {
                return Err("observation membership requires its domain transition".into());
            }
        }
        // Publish the path's reservation before any output/source attachment.
        // An interrupted birth remains discoverable by the next same-path user.
        for output in &ledger.outputs {
            if before.get(&output.id).is_some_and(Option::is_none) {
                let directory = gate
                    .paths
                    .get(&output.path)
                    .ok_or("publication requires addressed path exclusion")?;
                let marker = directory.join("address.json");
                let mut address = self
                    .read_metadata::<Address>(&marker)?
                    .ok_or("path declaration missing")?;
                if address.path != output.path {
                    return Err("path declaration address changed".into());
                }
                address.output = Some(output.id.clone());
                self.write_metadata(&marker, &address)?;
            }
        }
        for role in roles.values_mut() {
            role.attached.extend(role.ids.iter().cloned());
            role.attached
                .extend(ledger.roots.get(&role.role).into_iter().flatten().cloned());
            self.persist_change(
                &self.role_directory(&role.role)?.join("record.json"),
                role,
                &mut persisted,
            )?;
        }
        // Install all conservative inbound protection before publishing a source
        // edge or consumer-root change. An interruption can retain extra work;
        // it cannot expose a still-referenced original to disposal.
        for output in &ledger.outputs {
            let previous = before.get(&output.id).and_then(Option::as_ref);
            for target in output
                .references
                .iter()
                .filter(|id| previous.is_none_or(|references| !references.contains(id)))
            {
                let record = objects
                    .get_mut(target)
                    .ok_or("dependency target was not excluded")?;
                if record
                    .output
                    .as_ref()
                    .is_none_or(|o| o.phase == "disposing")
                {
                    return Err("dependency target unavailable/disposing".into());
                }
                record.incoming.insert(output.id.clone());
                self.persist_change(
                    &self.object_directory(target)?.join("record.json"),
                    record,
                    &mut persisted,
                )?;
            }
        }
        for role in roles.values() {
            for id in ledger.roots.get(&role.role).into_iter().flatten() {
                let record = objects
                    .get_mut(id)
                    .ok_or("consumer target was not excluded")?;
                if !ledger
                    .outputs
                    .iter()
                    .any(|o| o.id == *id && o.phase != "disposing")
                {
                    return Err("consumer target unavailable/disposing".into());
                }
                // The object pass below saves this backreference together with
                // the output, before publishing the role's authoritative ids.
                record.roles.insert(role.role.clone());
            }
        }
        for (id, record) in objects.iter_mut() {
            record.policy_sha256 = ledger.policy_sha256.clone();
            if let Some(output) = record
                .output
                .as_ref()
                .filter(|_| !ledger.outputs.iter().any(|o| o.id == *id))
            {
                let keep = self
                    .policy
                    .terminal_limits
                    .get(&output.producer)
                    .map_or(self.policy.metadata_keep_seconds, |limits| {
                        limits.metadata_keep_seconds
                    });
                let requested = now()?.saturating_add(keep);
                record.metadata_expires = if output.lifetime.is_some() {
                    super::bounded_expiry(output.bound_expiry(requested), record.metadata_expires)
                } else {
                    requested
                };
                record.prune_path = Some(record.path.clone());
            }
            record.output = ledger.outputs.iter().find(|o| o.id == *id).cloned();
            if let Some(output) = &record.output {
                // An adopted file can predate its metadata declaration.
                record.metadata_expires = output.bound_expiry(record.metadata_expires);
            }
            record.retired_leases = ledger
                .retired_leases
                .iter()
                .filter(|n| n.path == *id)
                .cloned()
                .collect();
            record.summaries = ledger
                .summaries
                .iter()
                .filter(|s| s["id"] == *id || s["report"] == record.path)
                .cloned()
                .collect();
            let excess = record
                .summaries
                .len()
                .saturating_sub(self.policy.max_summaries);
            record.summaries.drain(..excess);
            if cursor_owner.as_ref() == Some(id) {
                record.cursor = ledger.cursor;
            }
            self.persist_change(
                &self.object_directory(id)?.join("record.json"),
                record,
                &mut persisted,
            )?;
            if record.output.is_none()
                && (!self.directory.join(id).exists() || !record.retired_leases.is_empty())
            {
                if let Some(directory) = gate.paths.get(&record.path) {
                    let marker = directory.join("address.json");
                    let mut address = self
                        .read_metadata::<Address>(&marker)?
                        .ok_or("path declaration missing")?;
                    if address.output.as_deref() == Some(id.as_str()) {
                        address.output = None;
                        self.write_metadata(&marker, &address)?;
                    }
                }
            }
        }

        for role in roles.values_mut() {
            let mut next = ledger.roots.get(&role.role).cloned().unwrap_or_default();
            if gate.partial_membership {
                // The ledger contains only this reference component. Preserve
                // every unvisited member and the original membership order.
                let selected = next;
                next = role
                    .ids
                    .iter()
                    .filter(|id| !objects.contains_key(*id) || selected.contains(*id))
                    .cloned()
                    .collect();
                for id in selected {
                    if !next.contains(&id) {
                        next.push(id);
                    }
                }
            }
            if role.ids != next && self.policy.max_lifetime_seconds.is_none() {
                role.metadata_expires = now()?.saturating_add(self.policy.metadata_keep_seconds);
            }
            role.ids = next;
            // Sequence and roots change in the same atomic role replacement,
            // after the persisted-byte snapshot and conservative backreferences.
            if let Some((name, order)) = &observation {
                if *name == role.role {
                    role.observation = Some(order.clone());
                }
            }
            role.summaries = ledger
                .summaries
                .iter()
                .filter(|s| {
                    s["consumer"]
                        .as_str()
                        .is_some_and(|c| role.role == format!("consumer:{c}"))
                })
                .cloned()
                .collect();
            self.persist_change(
                &self.role_directory(&role.role)?.join("record.json"),
                role,
                &mut persisted,
            )?;
        }
        // Prune only after the new source declarations are durable.
        for record in objects.values_mut() {
            record.incoming.retain(|source| {
                !before.contains_key(source)
                    || objects_reference(&ledger.outputs, source, &record.id, |output| {
                        (output.id.as_str(), output.references.as_slice())
                    })
            });
            for role in roles.values() {
                if !role.ids.contains(&record.id) {
                    record.roles.remove(&role.role);
                }
            }
            self.persist_change(
                &self.object_directory(&record.id)?.join("record.json"),
                record,
                &mut persisted,
            )?;
        }
        for role in roles.values_mut() {
            if gate.partial_membership {
                // Unvisited attachments may be conservative protection from an
                // interrupted transition. Only reconcile the excluded members.
                role.attached.retain(|id| !objects.contains_key(id));
                role.attached.extend(role.ids.iter().cloned());
            } else {
                role.attached = role.ids.iter().cloned().collect();
            }
            self.persist_change(
                &self.role_directory(&role.role)?.join("record.json"),
                role,
                &mut persisted,
            )?;
        }
        Ok(())
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 945312b18712e11d778e753d2ee066d373f8d0a16a5deabeb925c97c138103f6 Project JSON fields from the original receipt into interrupted_report, first_match and release_matches.
fn archived_interrupted_report(record: &Object, output: &Output) -> bool {
    declarations::interrupted_report(
        output.tree,
        output.manifest.sealed,
        &output.phase,
        output.outcome["publication"].as_str(),
        output.outcome["completion"].as_str(),
        record.retired_leases.len(),
        record.incoming.len(),
        record.roles.len(),
        || {
            // Only the exact preserved original authorizes interrupted retirement.
            declarations::first_match(&record.summaries, |receipt| {
                let original = &receipt["original"];
                declarations::release_matches(
                    receipt["schema"].as_str(),
                    original["id"].as_str(),
                    original["path"].as_str(),
                    original["identity"].as_str(),
                    &record.id,
                    &output.path,
                    &output.identity,
                )
            })
            .is_some()
        },
    )
}
