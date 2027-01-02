//! 原件交接的请求边界、精确成员与局部释放；IO 仍归保留所有者。
#[cfg(not(verus_keep_ghost))]
pub use crate::retained_artifacts::retention::partition::{
    metadata_only_retirement, metadata_path_ready, objects_reference, preserve_frontier_original,
};
#[cfg(verus_keep_ghost)]
pub use accounting::partition::{
    metadata_only_retirement, metadata_path_ready, objects_reference, output_edge_matches,
    output_reference_trace, preserve_frontier_original,
};
#[cfg(verus_keep_ghost)]
#[path = "retention.rs"]
pub mod accounting;
#[cfg(verus_keep_ghost)]
#[path = "retention_command.rs"]
pub(crate) mod commands;
#[cfg(verus_keep_ghost)]
#[path = "../scoped_report.rs"]
pub mod scoped_report;
#[cfg(not(verus_keep_ghost))]
pub use crate::scoped_report::{archived_slot_ready, local_slot_expired};
#[cfg(all(verus_keep_ghost, not(feature = "linked-identifiers")))]
pub(crate) use crate::verified_status::identifiers;
#[cfg(verus_keep_ghost)]
pub use scoped_report::{archived_slot_ready, local_slot_expired};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(all(verus_keep_ghost, feature = "linked-identifiers"))]
pub(crate) extern crate chrono_identifiers as identifiers;
#[cfg(not(verus_keep_ghost))]
use crate::verified_identifiers as identifiers;

#[cfg(verus_keep_ghost)]
#[path = "../judge_evidence.rs"]
pub(crate) mod judge_evidence;
#[cfg(verus_keep_ghost)]
#[path = "../units.rs"]
pub(crate) mod units;
#[cfg(not(verus_keep_ghost))]
pub use crate::units::{
    Unit, collection_limit, disjoint_publications, nonempty_registration, overlapping_components,
    publication_mode, required, reserved_family,
};
#[cfg(verus_keep_ghost)]
pub use units::{
    Unit, collection_limit, disjoint_publications, nonempty_registration, overlapping_components,
    publication_mode, required, reserved_family,
};

#[cfg(verus_keep_ghost)]
#[path = "../prepared_artifacts.rs"]
pub(crate) mod prepared_artifacts;
#[cfg(not(verus_keep_ghost))]
pub use crate::prepared::bounded_original;
#[cfg(verus_keep_ghost)]
pub use prepared_artifacts::bounded_original;

#[cfg(verus_keep_ghost)]
#[path = "../prepared.rs"]
pub(crate) mod prepared;
#[cfg(not(verus_keep_ghost))]
pub use crate::prepared::{prepared_scope, receipt_count, verify_initial_binding};
#[cfg(verus_keep_ghost)]
pub use prepared::{prepared_scope, receipt_count, verify_initial_binding};

#[cfg(verus_keep_ghost)]
#[path = "../prepared_binding.rs"]
mod prepared_binding;
#[cfg(not(verus_keep_ghost))]
pub use crate::prepared::{prepared_endpoints, receipt_producer, source_selector_matches};
#[cfg(verus_keep_ghost)]
pub use prepared_binding::{prepared_endpoints, receipt_producer, source_selector_matches};

#[cfg(verus_keep_ghost)]
#[path = "../retained_artifacts.rs"]
pub(crate) mod blobs;
#[cfg(not(verus_keep_ghost))]
pub use crate::retained_artifacts::blob_matches;
#[cfg(verus_keep_ghost)]
pub use blobs::blob_matches;

#[cfg(verus_keep_ghost)]
#[path = "session/directory.rs"]
pub(crate) mod directory;
#[cfg(not(verus_keep_ghost))]
pub use crate::retained_artifacts::session::directory::{DirectoryExecution, directory_execution};
#[cfg(verus_keep_ghost)]
pub use directory::{DirectoryExecution, directory_execution};

#[cfg(verus_keep_ghost)]
#[path = "session/inventory.rs"]
mod inventory;
#[cfg(not(verus_keep_ghost))]
pub use crate::retained_artifacts::session::inventory::resume_sealed;
#[cfg(verus_keep_ghost)]
pub use inventory::resume_sealed;

#[cfg(verus_keep_ghost)]
#[path = "session/publication.rs"]
mod publication;
#[cfg(not(verus_keep_ghost))]
pub use crate::retained_artifacts::session::publication::{ReportSettlement, report_settlement};
#[cfg(verus_keep_ghost)]
pub use publication::{ReportSettlement, report_settlement};

verus! {

pub open spec fn retirement_rank(body: Seq<nat>, metadata: Seq<nat>) -> nat
    decreases body.len() + metadata.len(),
{
    if body.len() > 0 {
        body.first() + retirement_rank(body.drop_first(), metadata)
    } else if metadata.len() > 0 {
        metadata.first() + retirement_rank(body, metadata.drop_first())
    } else {
        0
    }
}

pub proof fn zero_rank_finishes_each_member(body: Seq<nat>, metadata: Seq<nat>)
    requires retirement_rank(body, metadata) == 0,
    ensures
        forall|i: int| 0 <= i < body.len() ==> #[trigger] body[i] == 0,
        forall|i: int| 0 <= i < metadata.len() ==> #[trigger] metadata[i] == 0,
    decreases body.len() + metadata.len(),
{
    reveal(retirement_rank);
    if body.len() > 0 {
        zero_rank_finishes_each_member(body.drop_first(), metadata);
        assert forall|i: int| 0 <= i < body.len() implies #[trigger] body[i] == 0 by {
            if i > 0 {
                assert(body[i] == body.drop_first()[i - 1]);
            }
        }
    } else if metadata.len() > 0 {
        zero_rank_finishes_each_member(body, metadata.drop_first());
        assert forall|i: int| 0 <= i < metadata.len() implies #[trigger] metadata[i] == 0 by {
            if i > 0 {
                assert(metadata[i] == metadata.drop_first()[i - 1]);
            }
        }
    }
}

/// 有效步骤必须由维护执行及其原结果建立。时间流逝不构成有效步骤。
pub open spec fn fair_retirement(rank: spec_fn(nat) -> nat, start: nat) -> bool {
    forall|step: nat| start <= step && #[trigger] rank(step) > 0 ==>
        exists|later: nat| step < later && #[trigger] rank(later) < rank(step)
}

pub proof fn retirement_reaches_zero(rank: spec_fn(nat) -> nat, start: nat) -> (finished: nat)
    requires fair_retirement(rank, start),
    ensures start <= finished, rank(finished) == 0,
    decreases rank(start),
{
    if rank(start) == 0 {
        start
    } else {
        assert(exists|later: nat| start < later && #[trigger] rank(later) < rank(start));
        let later = choose|later: nat| start < later && #[trigger] rank(later) < rank(start);
        assert forall|step: nat| later <= step && #[trigger] rank(step) > 0 implies
            exists|after: nat| step < after && #[trigger] rank(after) < rank(step) by {
            assert(start <= step);
        }
        retirement_reaches_zero(rank, later)
    }
}

pub proof fn retirement_stays_complete(
    rank: spec_fn(nat) -> nat, start: nat,
) -> (finished: nat)
    requires fair_retirement(rank, start),
        forall|a: nat, b: nat| start <= a <= b ==> #[trigger] rank(b) <= #[trigger] rank(a),
    ensures start <= finished,
        forall|later: nat| finished <= later ==> #[trigger] rank(later) == 0,
{
    let finished = retirement_reaches_zero(rank, start);
    assert forall|later: nat| finished <= later implies #[trigger] rank(later) == 0 by {
        assert(rank(later) <= rank(finished));
    }
    finished
}

/// Elapsed seconds start at the deadline of a fixed batch. A service bound
/// requires a real decrease in remaining work within each interval while
/// work remains. A scheduled wake alone does not establish this premise.
pub proof fn retirement_within_service_bound(
    remaining: spec_fn(nat) -> nat, deadline: nat, interval: nat,
)
    requires
        interval > 0,
        forall|a: nat, b: nat| deadline <= a <= b ==>
            #[trigger] remaining(b) <= #[trigger] remaining(a),
        forall|at: nat| deadline <= at && #[trigger] remaining(at) > 0 ==>
            remaining(at + interval) < remaining(at),
    ensures
        forall|later: nat| deadline + remaining(deadline) * interval <= later ==>
            #[trigger] remaining(later) == 0,
    decreases remaining(deadline),
{
    if remaining(deadline) > 0 {
        let next = deadline + interval;
        let after = remaining(next);
        assert(after < remaining(deadline));
        retirement_within_service_bound(remaining, next, interval);
        vstd::arithmetic::mul::lemma_mul_inequality(
            after as int + 1, remaining(deadline) as int, interval as int,
        );
        vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(
            interval as int, after as int, 1,
        );
        assert(next + after * interval <= deadline + remaining(deadline) * interval);
    }
}

/// Count the bytes retained at this observation across all creation ticks.
pub open spec fn temporary_bytes_by_age(cohorts: Seq<nat>) -> nat
    decreases cohorts.len(),
{
    if cohorts.len() == 0 { 0 } else {
        cohorts.first() + temporary_bytes_by_age(cohorts.drop_first())
    }
}

/// At one observation, entry i charges all live temporary bytes born i ticks
/// ago, including later growth, directories and custody metadata. The host
/// must establish both the per-cohort ceiling and actual retirement age.
pub proof fn rolling_storage_bound(cohorts: Seq<nat>, lifetime: nat, peak: nat)
    requires
        forall|i: int| 0 <= i < cohorts.len() ==> #[trigger] cohorts[i] <= peak,
        forall|i: int| lifetime <= i < cohorts.len() ==> #[trigger] cohorts[i] == 0,
    ensures temporary_bytes_by_age(cohorts) <= lifetime * peak,
    decreases cohorts.len(),
{
    if cohorts.len() > 0 {
        let rest = cohorts.drop_first();
        let remaining = if lifetime == 0 { 0nat } else { (lifetime - 1) as nat };
        assert forall|i: int| 0 <= i < rest.len() implies #[trigger] rest[i] <= peak by {
            assert(rest[i] == cohorts[i + 1]);
        }
        assert forall|i: int| remaining <= i < rest.len() implies #[trigger] rest[i] == 0 by {
            assert(lifetime <= i + 1);
            assert(rest[i] == cohorts[i + 1]);
        }
        rolling_storage_bound(rest, remaining, peak);
        assert(cohorts.first() == cohorts[0]);
        if lifetime > 0 {
            vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(
                peak as int, remaining as int, 1,
            );
            assert(lifetime * peak == remaining * peak + peak);
        }
    }
}

/// Fixed output generations are numbered with each retaining consumer before
/// its inputs. Debt includes both the original and its retirement metadata.
pub open spec fn parents_retired(edge: spec_fn(nat, nat) -> bool,
    debt: spec_fn(nat, nat) -> nat, id: nat, at: nat) -> bool {
    forall|parent: nat| #[trigger] edge(parent, id) ==> debt(parent, at) == 0
}

pub open spec fn retired_prefix(debt: spec_fn(nat, nat) -> nat, count: nat, at: nat) -> bool {
    forall|id: nat, later: nat| id < count && at <= later ==> #[trigger] debt(id, later) == 0
}

/// Once root handoffs are complete, local progress for eligible objects
/// suffices. The scheduler need not lower total debt at every timer tick.
pub proof fn finite_dependency_batch_retires(
    edge: spec_fn(nat, nat) -> bool, debt: spec_fn(nat, nat) -> nat, count: nat, start: nat,
) -> (finished: nat)
    requires
        forall|parent: nat, id: nat| id < count && #[trigger] edge(parent, id) ==> parent < id,
        forall|id: nat, a: nat, b: nat| id < count && start <= a <= b ==>
            #[trigger] debt(id, b) <= #[trigger] debt(id, a),
        forall|id: nat, at: nat| id < count && start <= at && debt(id, at) > 0
            && #[trigger] parents_retired(edge, debt, id, at) ==>
            exists|later: nat| at < later && #[trigger] debt(id, later) < debt(id, at),
    ensures start <= finished, retired_prefix(debt, count, finished),
    decreases count,
{
    if count == 0 {
        start
    } else {
        let id = (count - 1) as nat;
        let ready = finite_dependency_batch_retires(edge, debt, id, start);
        let local = |at: nat| debt(id, at);
        assert forall|at: nat| ready <= at && #[trigger] local(at) > 0 implies
            exists|later: nat| at < later && #[trigger] local(later) < local(at) by {
            assert forall|parent: nat| #[trigger] edge(parent, id) implies debt(parent, at) == 0 by {
                assert(parent < id);
            }
            assert(parents_retired(edge, debt, id, at));
            assert(exists|later: nat| at < later && #[trigger] debt(id, later) < debt(id, at));
            let later = choose|later: nat| at < later && #[trigger] debt(id, later) < debt(id, at);
            assert(at < later && local(later) < local(at));
        }
        let finished = retirement_stays_complete(local, ready);
        assert forall|member: nat, later: nat| member < count && finished <= later implies
            #[trigger] debt(member, later) == 0 by {
            if member == id { assert(local(later) == 0); }
        }
        finished
    }
}

/// 一个已到期且身份固定的路径代际。OS 改名、unlink、rmdir 的实际结果
/// 分别对应三个有效转换；占用、失败或中断可让状态停在任何一项。
pub ghost enum PathCustody { Indexed, Queued, EmptyDirectory, Absent }

pub open spec fn path_debt(state: PathCustody) -> nat {
    match state {
        PathCustody::Indexed => 3,
        PathCustody::Queued => 2,
        PathCustody::EmptyDirectory => 1,
        PathCustody::Absent => 0,
    }
}

pub open spec fn path_effect(before: PathCustody, after: PathCustody) -> bool {
    before == after || match before {
        PathCustody::Indexed => after == PathCustody::Queued,
        PathCustody::Queued => after == PathCustody::EmptyDirectory,
        PathCustody::EmptyDirectory => after == PathCustody::Absent,
        PathCustody::Absent => false,
    }
}

pub open spec fn path_tick(trace: spec_fn(nat) -> PathCustody, i: nat) -> bool {
    path_effect(trace(i), trace(i + 1))
}

pub open spec fn path_moves(trace: spec_fn(nat) -> PathCustody, i: nat) -> bool {
    trace(i) != PathCustody::Absent ==> exists|later: nat| i < later
        && #[trigger] trace(later) != trace(i)
}

proof fn path_interval(trace: spec_fn(nat) -> PathCustody, first: nat, last: nat)
    requires first <= last,
        forall|i: nat| first <= i < last ==> #[trigger] path_tick(trace, i),
    ensures path_debt(trace(last)) <= path_debt(trace(first)),
    decreases last - first,
{
    if first < last {
        let prior = (last - 1) as nat;
        path_interval(trace, first, prior);
        assert(path_tick(trace, prior));
    }
}

/// 相邻观察必须对应一个内核效果或停留。只有仍在保管的代际需要
/// 公平推进；由当前程序、租约、预算及文件系统独立建立这两个前提。
pub proof fn path_generation_retires(trace: spec_fn(nat) -> PathCustody, start: nat) -> (end: nat)
    requires
        forall|i: nat| start <= i ==> #[trigger] path_tick(trace, i),
        forall|i: nat| start <= i ==> #[trigger] path_moves(trace, i),
    ensures start <= end,
        forall|later: nat| end <= later ==> #[trigger] trace(later) == PathCustody::Absent,
    decreases path_debt(trace(start)),
{
    if trace(start) == PathCustody::Absent {
        assert forall|later: nat| start <= later implies #[trigger] trace(later) == PathCustody::Absent by {
            path_interval(trace, start, later);
        }
        start
    } else {
        assert(path_moves(trace, start));
        let later = choose|later: nat| start < later && #[trigger] trace(later) != trace(start);
        path_interval(trace, start, later);
        assert(path_debt(trace(later)) < path_debt(trace(start)));
        path_generation_retires(trace, later)
    }
}

pub fn archived_report_binding(tree: bool, run_member: bool, self_contained: bool, sealed_file: bool) -> (valid: bool)
    ensures valid == ((tree && run_member && self_contained) || (!tree && sealed_file)),
{
    if tree { run_member && self_contained } else { sealed_file }
}

/// 不同地址及相同字节不能证明独立保管；硬链接仍有同一物理身份。
pub fn independent_original(source: &str, survivor: &str) -> (independent: bool)
    ensures independent == (source@ != survivor@),
{
    !identifiers::equal_text(source, survivor)
}

/// 已接纳的单个成员可以完成，后续成员须在原时间片内开始。
pub fn retirement_time_available(admitted: bool, elapsed_millis: u128, max_millis: u64) -> (allowed: bool)
    ensures allowed == (admitted || elapsed_millis < max_millis as u128),
{
    admitted || elapsed_millis < max_millis as u128
}

/// 退役尚未准入时，只报告预算停止，不声称已尝试或完成处置。
pub fn retirement_deferral(metadata_room: bool, nodes: usize, node_limit: usize,
    elapsed_millis: u128, max_millis: u64, admitted: bool) -> (reason: Option<&'static str>)
    ensures
        reason.is_none() == (metadata_room && nodes < node_limit
            && (admitted || elapsed_millis < max_millis as u128)),
        match reason {
            Some(text) => text@ == "retirement round budget exhausted; original not attempted"@,
            None => true,
        },
{
    if !metadata_room || nodes >= node_limit || !retirement_time_available(admitted, elapsed_millis, max_millis) {
        Some("retirement round budget exhausted; original not attempted")
    } else {
        None
    }
}


/// 中间树游标必须落盘；耗尽的游标交给现役终态／引用脱离保存。
/// 选择和原结果转交归此函数，保存回调仍由保留声明的所有者执行。
pub fn checkpoint_disposal<S, E, F>(state: S, tree: bool, remaining: usize, persist: &F)
    -> (out: (S, Result<(), E>))
    where F: Fn(S) -> (S, Result<(), E>),
    requires persist.requires((state,)),
    ensures if tree && remaining > 0 {
        persist.ensures((state,), out)
    } else {
        out.0 == state && out.1 == Ok::<(), E>(())
    },
{
    if tree && remaining > 0 {
        let out = persist(state);
        assert(persist.ensures((state,), out));
        out
    } else {
        (state, Ok(()))
    }
}

/// 根已缺失时仍按原持久阶段解释，不把省略的末项游标当作未执行删除。
pub fn absent_disposal_fact(phase: &str) -> (fact: &'static str)
    ensures fact@ == if phase@ == "disposing"@ {
        "absent-after-partial-disposal"@
    } else {
        "already-absent-before-disposal"@
    },
{
    if identifiers::equal_text(phase, "disposing") {
        "absent-after-partial-disposal"
    } else {
        "already-absent-before-disposal"
    }
}

/// Decode only a recognized namespace with a complete digest. The returned
/// flag selects the path-bound declaration used during removal recovery.
pub(crate) fn transaction_key(kind: &str, digest: Option<&str>) -> (out: Result<bool,String>)
    ensures out.is_ok() == ((kind@ == "writer"@ || kind@ == "slot"@ || kind@ == "removal"@)
        && digest is Some && identifiers::digest_format(vstd::utf8::encode_utf8(digest->Some_0@))),
        out is Ok ==> out->Ok_0 == (kind@ == "removal"@),
        out is Err ==> out->Err_0@ == "retention transaction binding changed; preserve capability"@,
{
    let removal = kind == "removal";
    if removal || kind == "writer" || kind == "slot" {
        if let Some(value) = digest {
            if identifiers::valid_digest_text(value) { return Ok(removal); }
        }
    }
    Err("retention transaction binding changed; preserve capability".to_string())
}

/// Charge the bytes actually read, including the overflow probe. A failed
/// charge takes precedence over the size error and the decoder.
pub(crate) fn transaction_bytes<T,F>(charge: Result<(),String>, bytes: usize, decode: F)
    -> (out: Result<T,String>)
    where F: FnOnce() -> Result<T,String>,
    requires charge is Ok && bytes <= 16384 ==> decode.requires(()),
    ensures match charge {
        Err(e) => out == Err::<T,String>(e),
        Ok(()) => if bytes > 16384 {
            out is Err && out->Err_0@ == "retention transaction declaration byte capacity"@
        } else { decode.ensures((),out) },
    },
{
    charge?;
    if bytes > 16384 {
        return Err("retention transaction declaration byte capacity".to_string());
    }
    decode()
}

/// Path syntax and the mount binding precede the directory probe. A malformed
/// declaration must not authorize recovery under another transaction's name.
pub(crate) fn transaction_header(paths: Result<(),String>, attached: bool, schema: &str, actual: &str, key: &str)
    -> (out: Result<(),String>)
    ensures if paths is Err { out == paths } else if !attached {
        out is Err && out->Err_0@ == "retention transaction volume_attachment changed; preserve capability"@
    } else if schema@ != "chrono-output-transaction/v1"@ || actual@ != key@ {
        out is Err && out->Err_0@ == "retention transaction binding changed; preserve capability"@
    } else { out is Ok },
{
    paths?;
    if !attached {
        return Err("retention transaction volume_attachment changed; preserve capability".to_string());
    }
    if schema != "chrono-output-transaction/v1" || actual != key {
        return Err("retention transaction binding changed; preserve capability".to_string());
    }
    Ok(())
}

pub(crate) fn transaction_path(syntax: Result<(),String>, bytes: usize) -> (out: Result<(),String>)
    ensures match syntax {
        Err(e) => out == Err::<(),String>(e),
        Ok(()) => if bytes > 4096 {
            out is Err && out->Err_0@ == "removal path identity capacity"@
        } else { out is Ok },
    },
{
    syntax?;
    if bytes > 4096 { return Err("removal path identity capacity".to_string()); }
    Ok(())
}

/// Only reserving permits an empty lease. Only removals have a nonempty list
/// of paths, and only those records need a digest of the serialized list.
pub(crate) fn transaction_binding<F>(same_directory: bool, phase: &str, lease_bytes: usize,
    removal: bool, paths: usize, limit: usize, path_matches: F) -> (out: Result<(),String>)
    where F: FnOnce() -> Result<bool,String>,
    requires removal && 0 < paths <= limit ==> path_matches.requires(()),
    ensures ({
        let valid = same_directory && lease_bytes <= 256
            && (if lease_bytes == 0 { phase@ == "reserving"@ }
                else { phase@ == "active"@ || phase@ == "retiring"@ })
            && removal == (paths > 0) && paths <= limit;
        let rejected = out is Err && out->Err_0@ == "retention transaction binding changed; preserve capability"@;
        if !valid { rejected } else if !removal { out is Ok } else {
            match out {
                Ok(()) => path_matches.ensures((),Ok::<bool,String>(true)),
                Err(e) => path_matches.ensures((),Err::<bool,String>(e))
                    || (rejected && path_matches.ensures((),Ok::<bool,String>(false))),
            }
        }
    }),
{
    if !same_directory || lease_bytes > 256
        || !(phase == "reserving" || phase == "active" || phase == "retiring")
        || (phase == "reserving") != (lease_bytes == 0)
        || removal == (paths == 0) || paths > limit || (removal && !path_matches()?)
    {
        return Err("retention transaction binding changed; preserve capability".to_string());
    }
    Ok(())
}

/// An unregistered capability is evidence of an interrupted publication.
/// Never invent a declaration for it or revive one already retiring.
pub(crate) fn transaction_admission<F>(phase: Option<&str>, present: F) -> (out: Result<(),String>)
    where F: FnOnce() -> bool,
    requires phase is None ==> present.requires(()),
    ensures match phase {
        Some(p) => if p@ == "retiring"@ {
            out is Err && out->Err_0@ == "addressed transaction retirement incomplete; resume maintenance"@
        } else { out is Ok },
        None => match out {
            Ok(()) => present.ensures((),false),
            Err(e) => present.ensures((),true)
                && e@ == "unregistered retention transaction capability; preserve it"@,
        },
    },
{
    if let Some(p) = phase {
        if p == "retiring" {
            return Err("addressed transaction retirement incomplete; resume maintenance".to_string());
        }
    } else if present() {
        return Err("unregistered retention transaction capability; preserve it".to_string());
    }
    Ok(())
}

pub(crate) fn transaction_name(key: &str) -> (name: String)
    ensures name@ == "transaction-"@ + key@ + ".json"@,
{
    let mut name = "transaction-".to_string();
    name.push_str(key);
    name.push_str(".json");
    name
}

pub open spec fn recovery_text(text: Option<&str>) -> Option<Seq<char>> {
    match text { Some(value) => Some(value@), None => None }
}

/// Addressed metadata already excludes reservation changes. Existing
/// capabilities still require actual exclusion; migration never creates one.
pub struct MigrationCustody<'a> {
    pub admitted: bool,
    pub acquire: bool,
    pub expected: Option<&'a str>,
}

pub fn migration_custody<'a>(phase: &str, lease_id: &'a str, missing: bool)
    -> (custody: MigrationCustody<'a>)
    ensures custody.admitted == (phase@ == "reserving"@ || lease_id@.len() > 0),
        custody.acquire == (lease_id@.len() > 0 || !missing),
        recovery_text(custody.expected) == if lease_id@.len() == 0 {
            None
        } else { Some(lease_id@) },
{
    let attached = !lease_id.is_empty();
    MigrationCustody {
        admitted: attached || identifiers::equal_text(phase, "reserving"),
        acquire: attached || !missing,
        expected: if attached { Some(lease_id) } else { None },
    }
}

fn same_recovery_text(left: Option<&str>, right: Option<&str>) -> (same: bool)
    ensures same == (recovery_text(left) == recovery_text(right)),
{
    match (left, right) {
        (Some(a), Some(b)) => identifiers::equal_text(a, b),
        (None, None) => true,
        _ => false,
    }
}

pub enum PublicationReadScope<T> {
    Inputs(T),
    Output(T),
    RootInputs,
    MissingOutput,
}

pub fn publication_read_scope<T>(path: Option<T>, inputs: bool) -> (scope: PublicationReadScope<T>)
    ensures match path {
        Some(p) => if inputs { scope == PublicationReadScope::Inputs(p) }
                   else { scope == PublicationReadScope::Output(p) },
        None => if inputs { scope == PublicationReadScope::<T>::RootInputs }
                else { scope == PublicationReadScope::<T>::MissingOutput },
    },
{
    match path {
        Some(p) => if inputs { PublicationReadScope::Inputs(p) }
                   else { PublicationReadScope::Output(p) },
        None => if inputs { PublicationReadScope::RootInputs }
                else { PublicationReadScope::MissingOutput },
    }
}

pub fn report_publication(schema: &str, exit_code: u8) -> (valid: bool)
    ensures valid == (schema@ == "chrono-report-publication/v1"@ && exit_code <= 2),
{
    identifiers::equal_text(schema, "chrono-report-publication/v1") && exit_code <= 2
}

/// 0 rejects the address/format; 1 and 2 are the two current scoped wire
/// representations; 3 is the current full report. No historical decoder runs.
pub fn recovered_report_kind(schema: Option<&str>, version: Option<u64>,
    retained_path: Option<&str>, full_path: Option<&str>, original: &str) -> (kind: u8)
    ensures kind == if recovery_text(schema) == Some("chrono-check-report/v1"@)
            && recovery_text(retained_path) == Some(original@) { 1u8 }
        else if recovery_text(schema) == Some("chrono-check-report/v2"@)
            && recovery_text(retained_path) == Some(original@) { 2u8 }
        else if schema.is_none() && version == Some(1u64)
            && recovery_text(full_path) == Some(original@) { 3u8 }
        else { 0u8 },
{
    match schema {
        Some(value) => {
            if identifiers::equal_text(value, "chrono-check-report/v1")
                && same_recovery_text(retained_path, Some(original)) { 1 }
            else if identifiers::equal_text(value, "chrono-check-report/v2")
                && same_recovery_text(retained_path, Some(original)) { 2 }
            else { 0 }
        },
        None => {
            if version == Some(1) && same_recovery_text(full_path, Some(original)) { 3 }
            else { 0 }
        },
    }
}

pub fn report_outcome(records: usize, request: Option<&str>, exit_code: Option<u64>,
    expected_request: &str, expected_exit: u8) -> (matches: bool)
    ensures matches == (records == 1 && recovery_text(request) == Some(expected_request@)
        && exit_code == Some(expected_exit as u64)),
{
    records == 1 && same_recovery_text(request, Some(expected_request))
        && exit_code == Some(expected_exit as u64)
}

pub struct ReportSlot {
    pub allowed: bool,
    pub already_published: bool,
}

/// A retry may reuse its exact bytes or replace only the originally observed
/// slot. A removed/replaced slot is not authority to overwrite newer results.
pub fn report_slot(current: Option<&str>, previous: Option<&str>, desired: &str) -> (plan: ReportSlot)
    ensures plan.already_published == (recovery_text(current) == Some(desired@)),
        plan.allowed == (recovery_text(current) == Some(desired@)
            || recovery_text(current) == recovery_text(previous)),
{
    let already_published = same_recovery_text(current, Some(desired));
    ReportSlot { already_published,
        allowed: already_published || same_recovery_text(current, previous) }
}

pub fn domain_recovery(declared: bool, attached: bool) -> (protect: bool)
    ensures protect == (declared && attached),
{ declared && attached }

pub open spec fn role_observation_protects(observation: Option<Option<bool>>) -> bool {
    match observation { None => false, Some(None) => true, Some(Some(member)) => member }
}

/// 已读角色的缺失声明保留原件；现存声明只有实际成员才构成保留根。
pub fn current_roles_protect(observations: &[Option<Option<bool>>]) -> (protect: bool)
    ensures protect == (exists|i: int| 0 <= i < observations.len()
        && role_observation_protects(observations[i])),
{
    let mut i = 0;
    while i < observations.len()
        invariant i <= observations.len(),
            forall|j: int| 0 <= j < i ==> !role_observation_protects(observations[j]),
        decreases observations.len() - i,
    {
        let protect = match observations[i] {
            None => false,
            Some(None) => true,
            Some(Some(member)) => member,
        };
        if protect { return true; }
        i += 1;
    }
    false
}

pub open spec fn finalized_observation(retired: usize, output: Option<(bool, &str)>) -> bool {
    retired == 0 && match output {
        None => false,
        Some((sealed, phase)) => sealed && (phase@ == "released"@ || phase@ == "disposing"@),
    }
}

pub fn original_finalized(retired: usize, output: Option<(bool, &str)>) -> (finalized: bool)
    ensures finalized == finalized_observation(retired, output),
{
    retired == 0 && match output {
        None => false,
        Some((sealed, phase)) => sealed && (identifiers::equal_text(phase, "released")
            || identifiers::equal_text(phase, "disposing")),
    }
}

pub fn defer_declared_original(discover_under_lease: bool, declared: bool) -> (defer: bool)
    ensures defer == (discover_under_lease && declared),
{ discover_under_lease && declared }

pub fn preserve_discovered_original(member: bool, retained: bool, retiring_frontier: bool)
    -> (preserve: bool)
    ensures preserve == (member || retained || retiring_frontier),
{ member || retained || retiring_frontier }

pub struct DeferredOriginal {
    pending: Option<String>,
}

impl DeferredOriginal {
    pub closed spec fn pending_id(&self) -> Option<String> { self.pending }

    pub fn new() -> (out: Self)
        ensures out.pending_id().is_none(),
    { Self { pending: None } }

    pub fn defer(&mut self, id: String)
        ensures final(self).pending_id() == Some(id),
    { self.pending = Some(id); }

    pub fn take(&mut self) -> (id: Option<String>)
        ensures id == old(self).pending_id(), final(self).pending_id().is_none(),
    {
        let mut id = None;
        core::mem::swap(&mut id, &mut self.pending);
        id
    }
}

pub enum FinalizedExpansion {
    RetainOnly,
    RootFrontier,
    RetireFrontier,
    Related,
}

/// 保留根不要求发布已完成；只有封存且无根的原件才可选择退役。
pub fn original_expansion(rooted: bool, finalized: bool, initial: Option<&str>, id: &str,
    incoming: usize, roles: usize) -> (out: FinalizedExpansion)
    ensures match out {
        FinalizedExpansion::RetainOnly => rooted && recovery_text(initial) == Some(id@),
        FinalizedExpansion::RootFrontier => rooted && recovery_text(initial) != Some(id@),
        FinalizedExpansion::RetireFrontier => !rooted && finalized && incoming == 0 && roles == 0,
        FinalizedExpansion::Related => !rooted && (!finalized || incoming != 0 || roles != 0),
    },
{
    let initial = same_recovery_text(initial, Some(id));
    if rooted {
        if initial { FinalizedExpansion::RetainOnly } else { FinalizedExpansion::RootFrontier }
    } else if finalized && incoming == 0 && roles == 0 { FinalizedExpansion::RetireFrontier }
    else { FinalizedExpansion::Related }
}

/// 原件仍有登记时才排除其物理路径；已移除记录不进入内容维护。
pub fn maintenance_path_required(present: bool, initial: bool, retained: bool,
    retiring_report: bool) -> (required: bool)
    ensures required == (present && (!retained || (initial && !retiring_report))),
{ present && (!retained || (initial && !retiring_report)) }

pub fn producer_keep(default_keep: u64, limit: Option<u64>) -> (seconds: u64)
    ensures seconds == match limit { Some(value) => value, None => default_keep },
{
    match limit { Some(value) => value, None => default_keep }
}

pub fn requested_expiry(now: u64, base: u64, batch: bool, diagnostic_keep: u64) -> (expires: u64)
    ensures ({
        let keep = if batch && diagnostic_keep > base { diagnostic_keep } else { base };
        expires as int == if now as int + keep as int > u64::MAX as int {
            u64::MAX as int
        } else { now as int + keep as int }
    }),
{
    let keep = if batch && base < diagnostic_keep { diagnostic_keep } else { base };
    now.saturating_add(keep)
}

/// Standalone fallback is still valid only while the policy remains absent.
pub(crate) fn policy_current<T,R,M>(path: Result<T,String>, from_disk: bool,
    expected: &[u8], read: R, missing: M) -> (out: Result<bool,String>)
    where R: FnOnce(T) -> Result<Vec<u8>,String>, M: FnOnce(T) -> bool,
    requires path is Ok ==> read.requires((path->Ok_0,)) && missing.requires((path->Ok_0,)),
    ensures match path {
        Err(e) => out == Err::<bool,String>(e),
        Ok(p) => if from_disk {
            match out {
                Err(e) => read.ensures((p,),Err(e)),
                Ok(same) => exists|bytes: Vec<u8>| #[trigger] read.ensures((p,),Ok(bytes))
                    && same == (bytes@ == expected@),
            }
        } else { out is Ok && missing.ensures((p,),out->Ok_0) },
    },
{
    let p = path?;
    if !from_disk { return Ok(missing(p)); }
    let observed = read(p);
    assert(read.ensures((p,),observed));
    let bytes = observed?;
    Ok(identifiers::equal_bytes(&bytes,expected))
}

/// Verify exclusion before probing the attachment. A changed volume must
/// never be accepted just because the policy still has the same bytes.
pub(crate) fn stable_read<V,P>(held: Result<(),String>, pinned: bool, volume: V, policy: P)
    -> (out: Result<(),String>)
    where V: FnOnce() -> Result<bool,String>, P: FnOnce() -> Result<bool,String>,
    requires volume.requires(()), policy.requires(()),
    ensures match held {
        Err(e) => out == Err::<(),String>(e),
        Ok(()) => (pinned && (
            (out is Err && volume.ensures((), Err(out->Err_0))) ||
            (volume.ensures((), Ok(false)) && out is Err
                && out->Err_0@ == "retention volume attachment changed; preserve outputs"@)
        )) || ((!pinned || volume.ensures((), Ok(true))) && match out {
            Ok(()) => policy.ensures((), Ok(true)),
            Err(e) => policy.ensures((), Err(e)) || (policy.ensures((), Ok(false))
                && e@ == "output retention policy changed; preserve outputs"@),
        }),
    },
{
    held?;
    if pinned && !volume()? {
        return Err("retention volume attachment changed; preserve outputs".to_string());
    }
    if !policy()? {
        return Err("output retention policy changed; preserve outputs".to_string());
    }
    Ok(())
}

/// Path syntax precedes scope. An exact lookup failure never authorizes a scan.
pub(crate) fn status_source<'a,T,C,R,S>(path: Option<&'a str>, check: C, exact: R, scan: S)
    -> (out: Result<T,String>)
    where C: FnOnce(&'a str) -> Result<bool,String>,
        R: FnOnce(&'a str) -> Result<T,String>, S: FnOnce() -> Result<T,String>,
    requires path is Some ==> check.requires((path->Some_0,)) && exact.requires((path->Some_0,)),
        path is None ==> scan.requires(()),
    ensures match path {
        None => scan.ensures((),out),
        Some(p) => (out is Err && check.ensures((p,),Err(out->Err_0)))
            || (check.ensures((p,),Ok(false)) && out is Err
                && out->Err_0@ == "status path is outside producer scope"@)
            || (check.ensures((p,),Ok(true)) && exact.ensures((p,),out)),
    },
{
    let Some(p) = path else { return scan(); };
    if !check(p)? { return Err("status path is outside producer scope".to_string()); }
    exact(p)
}

pub(crate) fn status_member(owner: &str, path: &str, producer: &str, requested: &str)
    -> (include: bool)
    ensures include == (owner@ == producer@ && path@ == requested@),
{
    identifiers::equal_text(owner,producer) && identifiers::equal_text(path,requested)
}

pub(crate) fn status_bytes(sealed: bool, length: u64) -> (out: Option<u64>)
    ensures out == if sealed { Some(length) } else { None },
{
    if sealed { Some(length) } else { None }
}

pub(crate) fn availability(exact: bool, records: usize) -> (out: &'static str)
    ensures out@ == if exact && records == 0 { "unavailable-or-retired"@ } else { "observed"@ },
{
    if exact && records == 0 { "unavailable-or-retired" } else { "observed" }
}

/// Keep the first observation failure. In particular, a failed clock or
/// declaration check cannot start a maintenance round.
pub(crate) fn after_observation<A,T,F>(observed: Result<A,String>, apply: F)
    -> (out: Result<T,String>)
    where F: FnOnce(A) -> Result<T,String>,
    requires observed is Ok ==> apply.requires((observed->Ok_0,)),
    ensures match observed {
        Err(e) => out == Err::<T,String>(e),
        Ok(value) => apply.ensures((value,),out),
    },
{
    apply(observed?)
}

pub(crate) fn registered_round<T,F>(registered: bool, observed: u64, run: F)
    -> (out: Result<T,String>)
    where F: FnOnce(u64) -> Result<T,String>,
    requires registered ==> run.requires((observed,)),
    ensures if registered { run.ensures((observed,),out) }
        else { out is Err && out->Err_0@ == "unregistered retained producer"@ },
{
    if !registered { return Err("unregistered retained producer".to_string()); }
    run(observed)
}

/// The global round consumes quota expiry writes before discovery. Do not
/// publish quota results in place of a failed round.
pub(crate) fn quota_round<Q,T,F>(quotas: Q, observed: u64, run: F)
    -> (out: Result<(T,Q),String>)
    where F: FnOnce(u64,Option<&[String]>) -> Result<T,String>,
    requires run.requires((observed,None)),
    ensures match out {
        Err(e) => run.ensures((observed,None),Err(e)),
        Ok(pair) => pair.1 == quotas && run.ensures((observed,None),Ok(pair.0)),
    },
{
    Ok((run(observed,None)?,quotas))
}

pub(crate) fn declared_originals<F>(ids: &[String], maximum: usize, inspect: F)
    -> (out: Result<(),String>)
    where F: FnOnce() -> Result<(),String>,
    requires inspect.requires(()),
    ensures if 0 < ids.len() <= maximum && unique(ids@) { inspect.ensures((),out) }
        else { out is Err && out->Err_0@ == "explicit originals are empty, duplicated or over capacity"@ },
{
    if !unique_selection(ids,maximum) {
        return Err("explicit originals are empty, duplicated or over capacity".to_string());
    }
    inspect()
}

/// An addressed pass always receives the validated IDs, even when a test
/// supplies a fixed elapsed time. It never runs global quota discovery.
pub(crate) fn addressed_round<'a,T,F>(ids: &'a [String], observed: u64,
    validated: Result<(),String>, run: F) -> (out: Result<T,String>)
    where F: FnOnce(u64,Option<&'a [String]>) -> Result<T,String>,
    requires validated is Ok ==> run.requires((observed,Some(ids))),
    ensures match validated {
        Err(e) => out == Err::<T,String>(e),
        Ok(()) => run.ensures((observed,Some(ids)),out),
    },
{
    validated?;
    run(observed,Some(ids))
}

pub(crate) fn original_file(metadata: Result<bool,String>) -> (out: Result<(),String>)
    ensures match metadata {
        Err(e) => out == Err::<(),String>(e),
        Ok(true) => out is Ok,
        Ok(false) => out is Err && out->Err_0@ == "explicit original declaration is unavailable"@,
    },
{
    if !metadata? { return Err("explicit original declaration is unavailable".to_string()); }
    Ok(())
}

pub(crate) fn expiry_target<F>(index: Option<usize>, apply: F) -> (out: Result<bool,String>)
    where F: FnOnce(usize) -> Result<bool,String>,
    requires index is Some ==> apply.requires((index->Some_0,)),
    ensures match index {
        None => out == Ok::<bool,String>(false),
        Some(i) => apply.ensures((i,),out),
    },
{
    match index { None => Ok(false), Some(i) => apply(i) }
}

pub fn terminal_eligible(released: bool, sealed: bool) -> (eligible: bool)
    ensures eligible == (released && sealed),
{ released && sealed }

pub fn resumed_seal(sealing: bool, sealed: bool, interrupted: bool) -> (released: bool)
    ensures released == (sealing && sealed && !interrupted),
{ sealing && sealed && !interrupted }

/// Checked without overflowing count or byte addition.
pub fn terminal_budget(count: u64, bytes: u64, next: u64, max_count: u64, max_bytes: u64) -> (keep: bool)
    ensures keep == (count < max_count && bytes as int + next as int <= max_bytes as int),
{
    count < max_count && bytes <= max_bytes && next <= max_bytes - bytes
}

pub enum QuotaStep {
    Preserve,
    Keep(u64, u64),
    Expire,
}

/// A partial explicit sweep cannot charge or expire a member. The ordinary
/// bounded pass may keep charging even when its expiry list is full.
pub fn quota_step(known: bool, may_expire: bool, count: u64, bytes: u64, next: u64,
    max_count: u64, max_bytes: u64) -> (step: QuotaStep)
    ensures
        if !known { step is Preserve }
        else if count < max_count && bytes as int + next as int <= max_bytes as int {
            match step {
                QuotaStep::Keep(n, b) => n == count + 1 && b == bytes + next,
                _ => false,
            }
        } else if may_expire { step is Expire }
        else { step is Preserve },
{
    if !known { return QuotaStep::Preserve; }
    if terminal_budget(count, bytes, next, max_count, max_bytes) {
        QuotaStep::Keep(count + 1, bytes + next)
    } else if may_expire {
        QuotaStep::Expire
    } else {
        QuotaStep::Preserve
    }
}

pub(crate) struct QuotaMember {
    pub id: String,
    pub identity: String,
    pub expires: u64,
    pub bytes: u64,
}

pub(crate) struct ExplicitQuota {
    pub count: u64,
    pub bytes: u64,
    pub expired: Vec<String>,
    pub expired_count: u64,
}

impl ExplicitQuota {
    /// The reporting limit truncates only the sample. Failed writes neither charge
    /// a member nor consume a sample slot. A missing declaration inhibits all writes.
    pub(crate) fn observe<'a,F>(&mut self, member: &'a QuotaMember, complete: bool,
        max_count: u64, max_bytes: u64, sample_limit: usize, expire: F)
        -> (out: Result<(&'static str,Option<String>),String>)
        where F: FnOnce(&'a String,&'a String) -> Result<bool,String>,
        requires complete && (old(self).count >= max_count
            || old(self).bytes as int + member.bytes > max_bytes)
            ==> expire.requires((&member.id,&member.identity)),
        ensures if !complete {
            *final(self) == *old(self) && out == Ok(("unknown-scope-preserved",None))
        } else if old(self).count < max_count && old(self).bytes as int + member.bytes <= max_bytes {
            final(self).count == old(self).count + 1 && final(self).bytes == old(self).bytes + member.bytes
                && final(self).expired == old(self).expired && final(self).expired_count == old(self).expired_count
                && out == Ok(("within-quota",None))
        } else {
            exists|effect:Result<bool,String>| #[trigger] expire.ensures((&member.id,&member.identity),effect)
                && match effect {
                    Ok(true) => if old(self).expired_count == u64::MAX {
                        *final(self) == *old(self) && out is Err
                            && out->Err_0@ == "sweep counter overflow; completion not established"@
                    } else {
                        out == Ok(("expired",None)) && final(self).count == old(self).count
                            && final(self).bytes == old(self).bytes
                            && final(self).expired_count == old(self).expired_count + 1
                            && final(self).expired@ == if old(self).expired.len() < sample_limit {
                                old(self).expired@.push(member.id)
                            } else { old(self).expired@ }
                    },
                    Ok(false) => *final(self) == *old(self) && out is Ok
                        && out->Ok_0.0@ == "changed-preserved"@ && out->Ok_0.1 is Some
                        && out->Ok_0.1->Some_0@ == "quota member changed; preserve it"@,
                    Err(e) => *final(self) == *old(self) && out == Ok(("failed-preserved", Some(e))),
                }
        },
    {
        match quota_step(complete,true,self.count,self.bytes,member.bytes,max_count,max_bytes) {
            QuotaStep::Preserve => Ok(("unknown-scope-preserved",None)),
            QuotaStep::Keep(n,b) => {
                self.count = n;
                self.bytes = b;
                Ok(("within-quota",None))
            },
            QuotaStep::Expire => {
                let effect = expire(&member.id,&member.identity);
                assert(expire.ensures((&member.id,&member.identity),effect));
                match effect {
                    Ok(true) => {
                        self.expired_count = sweep_counter(Some(self.expired_count),1)?;
                        if self.expired.len() < sample_limit { self.expired.push(member.id.clone()); }
                        Ok(("expired",None))
                    },
                    Ok(false) => Ok(("changed-preserved",Some("quota member changed; preserve it".to_string()))),
                    Err(e) => Ok(("failed-preserved",Some(e))),
                }
            },
        }
    }
}

/// Prefer later expiry. Equal deadlines use the larger raw identifier first.
pub(crate) fn quota_order(a: u64, left: &[u8], b: u64, right: &[u8])
    -> (order: std::cmp::Ordering)
    ensures match order {
        std::cmp::Ordering::Less => a > b || (a == b && identifiers::byte_lt(right@,left@)),
        std::cmp::Ordering::Equal => a == b && left@ == right@,
        std::cmp::Ordering::Greater => a < b || (a == b && identifiers::byte_lt(left@,right@)),
    },
{
    if a > b { return std::cmp::Ordering::Less; }
    if a < b { return std::cmp::Ordering::Greater; }
    let by_id = identifiers::compare_bytes(right,left);
    if by_id < 0 { std::cmp::Ordering::Less }
    else if by_id > 0 { std::cmp::Ordering::Greater }
    else { std::cmp::Ordering::Equal }
}

/// A quota sweep observes entries in iterator order. The first timed-out
/// item belongs to the incomplete scope and cannot be charged or expired.
#[verifier::prophetic]
pub open spec fn quota_prefix<I,T,S,N,C,F>(initial: I, start: S, iter: I, state: S, count: nat,
    maximum: u64, next: N, clock: C, apply: F) -> bool
    where N: Fn(I) -> (I,Option<T>), C: Fn() -> u128, F: Fn(S,T) -> S,
    decreases count,
{
    if count == 0 { iter == initial && state == start }
    else {
        exists|before:I, prior:S, entry:T, elapsed:u128|
            #[trigger] next.ensures((before,),(iter,Some(entry)))
            && #[trigger] apply.ensures((prior,entry),state)
            && #[trigger] clock.ensures((),elapsed) && elapsed < maximum
            && quota_prefix(initial,start,before,prior,(count-1) as nat,maximum,next,clock,apply)
    }
}

#[verifier::prophetic]
pub open spec fn quota_end<I,T,S,N,C,F>(initial:I, length:usize, start:S, maximum:u64,
    next:N, clock:C, apply:F, iter:I, n:usize, result:(S,Option<T>)) -> bool
    where N: Fn(I) -> (I,Option<T>), C: Fn() -> u128, F: Fn(S,T) -> S,
{
    &&& n <= length
    &&& quota_prefix(initial,start,iter,result.0,n as nat,maximum,next,clock,apply)
    &&& match result.1 {
        None => n == length || exists|after:I| #[trigger] next.ensures((iter,),(after,None)),
        Some(t) => n < length && (exists|after:I| #[trigger] next.ensures((iter,),(after,Some(t))))
            && exists|e:u128| #[trigger] clock.ensures((),e) && e >= maximum,
    }
}

pub(crate) fn quota_sweep<I,T,S,N,C,F>(initial: I, length: usize, start: S,
    maximum: u64, next: N, clock: C, apply: F) -> (out: (S,Option<T>))
    where N: Fn(I) -> (I,Option<T>), C: Fn() -> u128, F: Fn(S,T) -> S,
    requires forall|i:I| next.requires((i,)), clock.requires(()),
        forall|s:S,t:T| apply.requires((s,t)),
    ensures exists|iter:I, n:usize| #[trigger]
        quota_end(initial,length,start,maximum,next,clock,apply,iter,n,out),
{
    let mut iter = initial;
    let mut state = start;
    let mut n = 0;
    while n < length
        invariant n <= length,
            quota_prefix(initial,start,iter,state,n as nat,maximum,next,clock,apply),
            forall|i:I| next.requires((i,)), clock.requires(()),
            forall|s:S,t:T| apply.requires((s,t)),
        decreases length - n,
    {
        let row = next(iter);
        assert(next.ensures((iter,),row));
        let Some(entry) = row.1 else {
            assert(next.ensures((iter,),(row.0,None)));
            assert(quota_end(initial,length,start,maximum,next,clock,apply,iter,n,(state,None)));
            return (state,None);
        };
        let elapsed = clock();
        assert(clock.ensures((),elapsed));
        if elapsed >= maximum as u128 {
            assert(next.ensures((iter,),(row.0,Some(entry))));
            assert(quota_end(initial,length,start,maximum,next,clock,apply,iter,n,(state,Some(entry))));
            return (state,Some(entry));
        }
        let updated = apply(state,entry);
        assert(apply.ensures((state,entry),updated));
        assert(quota_prefix(initial,start,row.0,updated,(n+1) as nat,maximum,next,clock,apply)) by {
            reveal_with_fuel(quota_prefix,2);
            assert(next.ensures((iter,),(row.0,Some(entry))));
        }
        state = updated;
        iter = row.0;
        n += 1;
    }
    assert(quota_end(initial,length,start,maximum,next,clock,apply,iter,n,(state,None)));
    (state,None)
}

pub(crate) fn quota_coverage<T,L,F>(complete: bool, limits: Option<L>, apply: F)
    -> (out: (bool,Vec<T>,Vec<(T,String)>))
    where F: FnOnce(L) -> (bool,Vec<T>,Vec<(T,String)>),
    requires limits is Some ==> apply.requires((limits->Some_0,)),
    ensures match limits {
        None => out.0 == complete && out.1.len() == 0 && out.2.len() == 0,
        Some(l) => exists|result:(bool,Vec<T>,Vec<(T,String)>)|
            #[trigger] apply.ensures((l,),result)
            && out == (complete && !result.0,result.1,result.2),
    },
{
    let Some(l) = limits else { return (complete,Vec::new(),Vec::new()); };
    let result = apply(l);
    assert(apply.ensures((l,),result));
    (complete && !result.0,result.1,result.2)
}

pub(crate) fn quota_result<T,F>(result: Result<T,String>, incomplete: F) -> (out: T)
    where F: FnOnce(String) -> T,
    requires result is Err ==> incomplete.requires((result->Err_0,)),
    ensures match result {
        Ok(value) => out == value,
        Err(e) => incomplete.ensures((e,),out),
    },
{
    match result { Ok(value) => value, Err(e) => incomplete(e) }
}

pub(crate) fn quota_cutoff<S,T,F>(state:S, cutoff:Option<T>, report:F) -> (out:S)
    where F: FnOnce(S,T) -> S,
    requires cutoff is Some ==> report.requires((state,cutoff->Some_0)),
    ensures match cutoff { None => out == state, Some(t) => report.ensures((state,t),out) },
{
    match cutoff { None => state, Some(t) => report(state,t) }
}

/// The ordinary sweep can charge a later small entry even after the list
/// of successful expiries is full. Failed writes don't spend a slot.
pub(crate) fn charge_terminal<S,F>(count: u64, bytes: u64, state: S, phase: &str,
    sealed: bool, size: u64, max_count: u64, max_bytes: u64, expired: usize, cap: usize,
    expire: F) -> (out: (u64,u64,S))
    where F: FnOnce(S) -> S,
    requires expire.requires((state,)),
    ensures if phase@ != "released"@ || !sealed { out == (count,bytes,state) }
        else if count < max_count && bytes as int + size as int <= max_bytes as int {
            out.0 == count+1 && out.1 == bytes+size && out.2 == state
        } else if expired < cap {
            out.0 == count && out.1 == bytes && expire.ensures((state,),out.2)
        } else { out == (count,bytes,state) },
{
    let eligible = terminal_eligible(identifiers::equal_text(phase,"released"),sealed);
    match quota_step(eligible,expired < cap,count,bytes,size,max_count,max_bytes) {
        QuotaStep::Preserve => (count,bytes,state),
        QuotaStep::Keep(n,b) => (n,b,state),
        QuotaStep::Expire => (count,bytes,expire(state)),
    }
}

pub(crate) fn record_expiry<T,E>(result: Result<bool,E>, id: T, mut expired: Vec<T>,
    mut errors: Vec<(T,E)>) -> (out: (Vec<T>,Vec<(T,E)>))
    ensures match result {
        Ok(true) => out.0@ == expired@.push(id) && out.1 == errors,
        Ok(false) => out == (expired,errors),
        Err(e) => out.0 == expired && out.1@ == errors@.push((id,e)),
    },
{
    match result {
        Ok(true) => expired.push(id),
        Ok(false) => (),
        Err(e) => errors.push((id,e)),
    }
    (expired,errors)
}

pub enum Expiry {
    Changed,
    AlreadyExpired,
    Shorten(u64),
}

/// Recheck the current record under exclusion before shortening its lifetime.
pub fn terminal_expiry(phase: &str, sealed: bool, identity: &str, expected: &str,
    expires: u64, observed: u64) -> (plan: Expiry)
    ensures plan == if phase@ != "released"@ || !sealed || identity@ != expected@ {
        Expiry::Changed
    } else if expires <= observed { Expiry::AlreadyExpired }
    else { Expiry::Shorten(observed) },
{
    if !terminal_eligible(identifiers::equal_text(phase, "released"), sealed)
        || !identifiers::equal_text(identity, expected) {
        Expiry::Changed
    } else if expires > observed {
        Expiry::Shorten(observed)
    } else {
        Expiry::AlreadyExpired
    }
}

pub fn commit_expiry<E, F>(plan: Expiry, save: F) -> (out: Result<bool, E>)
    where F: FnOnce(u64) -> Result<(), E>,
    requires forall|at: u64| save.requires((at,)),
    ensures match plan {
        Expiry::Changed => out == Ok::<bool, E>(false),
        Expiry::AlreadyExpired => out == Ok::<bool, E>(true),
        Expiry::Shorten(at) => match out {
            Ok(applied) => applied && save.ensures((at,), Ok::<(), E>(())),
            Err(e) => save.ensures((at,), Err::<(), E>(e)),
        },
    },
{
    match plan {
        Expiry::Changed => Ok(false),
        Expiry::AlreadyExpired => Ok(true),
        Expiry::Shorten(at) => { save(at)?; Ok(true) },
    }
}

pub open spec fn present(values: Seq<String>, value: Seq<char>) -> bool {
    exists|at: int| 0 <= at < values.len() && (#[trigger] values[at])@ == value
}

pub fn contains(values: &[String], value: &str) -> (found: bool)
    ensures found == present(values@, value@),
{
    let mut at = 0;
    while at < values.len()
        invariant at <= values.len(),
            forall|before: int| 0 <= before < at ==> values@[before]@ != value@,
        decreases values.len() - at,
    {
        if identifiers::equal_text(values[at].as_str(), value) { return true; }
        at += 1;
    }
    false
}

pub open spec fn unique(values: Seq<String>) -> bool {
    forall|a: int, b: int| 0 <= a < b < values.len()
        ==> (#[trigger] values[a])@ != (#[trigger] values[b])@
}

pub fn unique_selection(values: &[String], maximum: usize) -> (valid: bool)
    ensures valid == (0 < values.len() <= maximum && unique(values@)),
{
    if values.len() == 0 || values.len() > maximum { return false; }
    let mut at = 0;
    while at < values.len()
        invariant at <= values.len(), unique(values@.take(at as int)),
        decreases values.len() - at,
    {
        let mut before = 0;
        while before < at
            invariant before <= at, at < values.len(), unique(values@.take(at as int)),
                forall|i: int| 0 <= i < before ==> values@[i]@ != values@[at as int]@,
            decreases at - before,
        {
            if identifiers::equal_text(values[before].as_str(), values[at].as_str()) {
                return false;
            }
            before += 1;
        }
        assert(unique(values@.take(at as int + 1)));
        at += 1;
    }
    assert(values@.take(at as int) =~= values@);
    true
}

pub open spec fn bounded_roles(values: Seq<String>) -> bool {
    forall|at: int| 0 <= at < values.len()
        ==> 0 < vstd::utf8::encode_utf8((#[trigger] values[at])@).len() <= 256
}

/// trim 和字节长度由标准字符串接口提供，不替换原 Unicode 空白语义。
pub fn valid_request(
    roles: &[String], maximum: usize, trimmed_reason: &str, reason_bytes: usize,
    released: bool, length: u64, max_length: u64,
) -> (valid: bool)
    ensures valid == (released && 0 < trimmed_reason@.len() && reason_bytes <= 4096
        && length <= max_length && 0 < roles.len() <= maximum
        && unique(roles@) && bounded_roles(roles@)),
{
    if !released || trimmed_reason.is_empty() || reason_bytes > 4096
        || length > max_length || !unique_selection(roles, maximum) { return false; }
    let mut at = 0;
    while at < roles.len()
        invariant at <= roles.len(),
            forall|i: int| 0 <= i < at
                ==> 0 < vstd::utf8::encode_utf8((#[trigger] roles@[i])@).len() <= 256,
        decreases roles.len() - at,
    {
        let bytes = roles[at].as_str().as_bytes();
        if bytes.len() == 0 || bytes.len() > 256 { return false; }
        at += 1;
    }
    true
}

pub fn same_members(left: &[String], right: &[String]) -> (same: bool)
    ensures same == (forall|value: Seq<char>| present(left@, value) == present(right@, value)),
{
    let mut at = 0;
    while at < left.len()
        invariant at <= left.len(),
            forall|i: int| 0 <= i < at ==> present(right@, left@[i]@),
        decreases left.len() - at,
    {
        if !contains(right, left[at].as_str()) { return false; }
        at += 1;
    }
    let mut at = 0;
    while at < right.len()
        invariant at <= right.len(),
            forall|i: int| 0 <= i < left.len() ==> present(right@, left@[i]@),
            forall|i: int| 0 <= i < at ==> present(left@, right@[i]@),
        decreases right.len() - at,
    {
        if !contains(left, right[at].as_str()) { return false; }
        at += 1;
    }
    true
}

pub open spec fn removed(values: Seq<String>, id: Seq<char>) -> Seq<String>
    decreases values.len(),
{
    if values.len() == 0 { Seq::empty() }
    else if values.last()@ == id { removed(values.drop_last(), id) }
    else { removed(values.drop_last(), id).push(values.last()) }
}

pub fn without(values: &[String], id: &str) -> (out: Vec<String>)
    ensures out@ == removed(values@, id@),
{
    let mut out = Vec::new();
    let mut at = 0;
    while at < values.len()
        invariant at <= values.len(), out@ == removed(values@.take(at as int), id@),
        decreases values.len() - at,
    {
        if !identifiers::equal_text(values[at].as_str(), id) { out.push(values[at].clone()); }
        proof {
            let next = values@.take(at as int + 1);
            assert(next.drop_last() =~= values@.take(at as int));
            assert(next.last() == values@[at as int]);
            reveal_with_fuel(removed, 1);
        }
        at += 1;
    }
    assert(values@.take(at as int) =~= values@);
    out
}

pub open spec fn pending_retirement_values(records: Seq<(String, bool)>) -> Seq<String>
    decreases records.len(),
{
    if records.len() == 0 { Seq::empty() }
    else if records.last().1 { pending_retirement_values(records.drop_last()) }
    else { pending_retirement_values(records.drop_last()).push(records.last().0) }
}

/// 只根据记录终态选择待恢复项；字节已删除不等于记录已退役。
pub fn pending_retirements(records: &[(String, bool)]) -> (out: Vec<String>)
    ensures out@ == pending_retirement_values(records@),
{
    let mut out = Vec::new();
    let mut at = 0;
    while at < records.len()
        invariant at <= records.len(),
            out@ == pending_retirement_values(records@.take(at as int)),
        decreases records.len() - at,
    {
        if !records[at].1 { out.push(records[at].0.clone()); }
        proof {
            let next = records@.take(at as int + 1);
            assert(next.drop_last() =~= records@.take(at as int));
            assert(next.last() == records@[at as int]);
            reveal_with_fuel(pending_retirement_values, 1);
        }
        at += 1;
    }
    assert(records@.take(at as int) =~= records@);
    out
}

/// 发现阶段的排除和成员保全决策；实际租约及声明 IO 由调用方执行。
pub struct GateDiscovery {
    pub object_excluded: bool,
    pub role_excluded: bool,
    pub retain_member: bool,
}

pub fn gate_discovery(membership_only: bool, maintenance: bool, wait: bool, birth: bool)
    -> (plan: GateDiscovery)
    ensures
        plan.object_excluded == (maintenance && !wait && !birth),
        plan.role_excluded == (membership_only || (maintenance && !wait && !birth)),
        plan.retain_member == membership_only,
{
    let object_excluded = maintenance && !wait && !birth;
    GateDiscovery {
        object_excluded,
        role_excluded: membership_only || object_excluded,
        retain_member: membership_only,
    }
}

/// 所选原件的请求不进入全库事务、输出或消费者枚举。
pub fn global_maintenance(originals: Option<&[String]>) -> (global: bool)
    ensures global == originals.is_none(),
{
    match originals { None => true, Some(_) => false }
}

/// A host without retention has no removal capability. A validation failure
/// takes precedence even on such a host.
pub(crate) fn removal_owner<I,G,F>(adopted: Result<Option<I>,String>, acquire: F)
    -> (out: Result<Option<G>,String>)
    where F: FnOnce(I) -> Result<G,String>,
    requires forall|i:I| acquire.requires((i,)),
    ensures match adopted {
        Err(e) => out == Err::<Option<G>,String>(e),
        Ok(None) => out == Ok::<Option<G>,String>(None),
        Ok(Some(i)) => match out {
            Ok(Some(g)) => acquire.ensures((i,),Ok::<G,String>(g)),
            Ok(None) => false,
            Err(e) => acquire.ensures((i,),Err::<G,String>(e)),
        },
    },
{
    let Some(inventory) = adopted? else { return Ok(None); };
    Ok(Some(acquire(inventory)?))
}

/// The capacity applies to distinct, validated addresses before taking leases.
pub(crate) fn removal_capacity(n: usize, maximum: usize) -> (out: Result<(),String>)
    ensures (out is Ok) == (0 < n <= maximum),
        out is Err ==> out->Err_0@ == "external removal scope is empty or exceeds capacity"@,
{
    if n == 0 || n > maximum {
        return Err("external removal scope is empty or exceeds capacity".to_string());
    }
    Ok(())
}

/// Only the operation that created an address can attribute its writes.
/// EEXIST still requires a physical directory, including after a race.
pub(crate) fn removal_birth<R,W>(created:Result<(),(bool,String)>, read:R, observe:W)
    -> (out:Result<(),String>)
    where R:FnOnce()->Result<Option<bool>,String>, W:FnOnce()->Result<(),String>,
    requires created.is_ok() ==> observe.requires(()),
        created.is_err() && created->Err_0.0 ==> read.requires(()),
    ensures match created {
        Ok(()) => observe.ensures((),out),
        Err((false,e)) => out==Err::<(),String>(e),
        Err((true,e)) => exists|physical:Result<Option<bool>,String>| #[trigger] read.ensures((),physical) &&
            out == match physical {
                Err(error) => Err::<(),String>(error),
                Ok(Some(true)) => Ok(()),
                _ => Err(e),
            },
    },
{
    match created {
        Ok(()) => observe(),
        Err((false,e)) => Err(e),
        Err((true,e)) => {
            let physical=read();
            assert(read.ensures((),physical));
            if let Some(true) = physical? { Ok(()) } else { Err(e) }
        },
    }
}

/// Only NotFound means absence. A link cannot supply a directory capability.
pub(crate) fn removal_kind(metadata: Result<(bool,bool),(bool,String)>)
    -> (out: Result<Option<bool>,String>)
    ensures match metadata {
        Ok((directory,link)) => out == Ok::<Option<bool>,String>(Some(directory && !link)),
        Err((missing,e)) => if missing { out == Ok::<Option<bool>,String>(None) }
            else { out == Err::<Option<bool>,String>(e) },
    },
{
    match metadata {
        Ok((directory,link)) => Ok(Some(directory && !link)),
        Err((true,_)) => Ok(None),
        Err((false,e)) => Err(e),
    }
}

#[derive(Clone, Copy, PartialEq)]
pub(crate) enum PathAccess {
    Lookup,
    Reserve,
    Maintain,
    Transfer,
    RemoveDirectory,
}

/// Only physical directories participate in the idle-time write protocol.
pub(crate) fn removal_observations<T>(mode: PathAccess, created: T, empty: T) -> (out: T)
    ensures out == if mode is RemoveDirectory { created } else { empty },
{
    match mode {
        PathAccess::RemoveDirectory => created,
        _ => empty,
    }
}

/// Fold every target, including errors after a prior downgrade to Transfer.
pub(crate) fn removal_access(prior: PathAccess, kind: Result<Option<bool>,String>)
    -> (out: Result<PathAccess,String>)
    ensures match kind {
        Err(e) => out == Err::<PathAccess,String>(e),
        Ok(k) => out == Ok::<PathAccess,String>(if prior is RemoveDirectory && k == Some(true) {
            PathAccess::RemoveDirectory
        } else { PathAccess::Transfer }),
    },
{
    let current = kind?;
    match (prior,current) {
        (PathAccess::RemoveDirectory,Some(true)) => Ok(PathAccess::RemoveDirectory),
        _ => Ok(PathAccess::Transfer),
    }
}

/// Descendant observation is mandatory even when a prefix is occupied.
/// Report overlap only after both reads succeeded.
pub(crate) fn removal_clear<F>(prefix: Result<bool,String>, descendants: F)
    -> (out: Result<(),String>)
    where F: FnOnce() -> Result<bool,String>,
    requires prefix is Ok ==> descendants.requires(()),
    ensures match prefix {
        Err(e) => out == Err::<(),String>(e),
        Ok(occupied) => match out {
            Ok(()) => !occupied && descendants.ensures((),Ok::<bool,String>(false)),
            Err(e) => descendants.ensures((),Err::<bool,String>(e))
                || (e@ == "final-original publication overlaps fixture effect; retain until its owner retires it"@
                    && exists|sub:bool| #[trigger] descendants.ensures((),Ok::<bool,String>(sub))
                        && (occupied || sub)),
        },
    },
{
    let occupied = prefix?;
    let sub = descendants()?;
    if occupied || sub {
        return Err("final-original publication overlaps fixture effect; retain until its owner retires it".to_string());
    }
    Ok(())
}

pub(crate) fn removal_marker_empty<F>(kind: Result<Option<bool>,String>, entry: F)
    -> (out: Result<bool,String>)
    where F: FnOnce() -> Result<bool,String>,
    requires entry.requires(()),
    ensures match kind {
        Err(e) => out == Err::<bool,String>(e),
        Ok(None) => out == Ok::<bool,String>(false),
        Ok(Some(false)) => out is Err && out->Err_0@ == "removal scope marker has an unknown type"@,
        Ok(Some(true)) => match out {
            Ok(empty) => empty && entry.ensures((),Ok::<bool,String>(false)),
            Err(e) => entry.ensures((),Err::<bool,String>(e))
                || (entry.ensures((),Ok::<bool,String>(true))
                    && e@ == "removal scope marker contains unknown data"@),
        },
    },
{
    match kind? {
        None => Ok(false),
        Some(false) => Err("removal scope marker has an unknown type".to_string()),
        Some(true) => {
            if entry()? { return Err("removal scope marker contains unknown data".to_string()); }
            Ok(true)
        },
    }
}

pub(crate) fn slot_directory<T>(mapped: Option<T>, exclusive: bool) -> (out: Result<T,String>)
    ensures if mapped is Some && exclusive { out == Ok::<T,String>(mapped->Some_0) }
        else { out is Err && out->Err_0@ == "archived slot requires its exclusive path lease"@ },
{
    match mapped {
        Some(path) if exclusive => Ok(path),
        _ => Err("archived slot requires its exclusive path lease".to_string()),
    }
}

/// A retired slot can shorten the address lifetime, never renew it.
pub(crate) fn slot_deadline<F>(slot: &str, record: Option<(&str,bool,Option<u64>)>,
    deadline: u64, save: F) -> (out: Result<(),String>)
    where F: FnOnce(u64) -> Result<(),String>,
    requires save.requires((deadline,)),
    ensures match record {
        None => out is Err && out->Err_0@ == "archived slot address is missing"@,
        Some((path,occupied,expires)) => if path@ != slot@ || occupied {
            out is Err && out->Err_0@ == "archived slot address changed"@
        } else if expires is Some && expires->Some_0 <= deadline {
            out is Ok
        } else { save.ensures((deadline,),out) },
    },
{
    let Some((path,occupied,expires)) = record else {
        return Err("archived slot address is missing".to_string());
    };
    if path != slot || occupied { return Err("archived slot address changed".to_string()); }
    if let Some(old) = expires {
        if old <= deadline { return Ok(()); }
    }
    save(deadline)
}

/// A pending publication or any unrecognised member still owns this path.
pub(crate) fn path_occupied<F>(path: &str, record: Option<(&str,bool)>, other: F)
    -> (out: Result<bool,String>)
    where F: FnOnce() -> Result<bool,String>,
    requires other.requires(()),
    ensures match record {
        None => out is Err && out->Err_0@ == "path metadata declaration missing"@,
        Some((actual,busy)) => if actual@ != path@ {
            out is Err && out->Err_0@ == "path metadata identity differs"@
        } else if busy { out == Ok::<bool,String>(true) } else { other.ensures((),out) },
    },
{
    let Some((actual,busy)) = record else {
        return Err("path metadata declaration missing".to_string());
    };
    if actual != path { return Err("path metadata identity differs".to_string()); }
    Ok(busy || other()?)
}

/// Recheck the missing address after exclusion. A promotion takes priority
/// over the removal marker, even if that marker could not be inspected.
pub(crate) fn removable_scope<E,M>(promoted: bool, empty: E, other: M)
    -> (out: Result<bool,String>)
    where E: FnOnce() -> Result<bool,String>, M: FnOnce() -> Result<bool,String>,
    requires empty.requires(()), other.requires(()),
    ensures if promoted { out == Ok::<bool,String>(false) } else {
        match out {
            Ok(ready) => empty.ensures((),Ok::<bool,String>(true))
                && other.ensures((),Ok::<bool,String>(!ready)),
            Err(e) => empty.ensures((),Err::<bool,String>(e))
                || (empty.ensures((),Ok::<bool,String>(false))
                    && e@ == "path address declaration missing"@)
                || (empty.ensures((),Ok::<bool,String>(true))
                    && other.ensures((),Err::<bool,String>(e))),
        }
    },
{
    if promoted { return Ok(false); }
    if !empty()? { return Err("path address declaration missing".to_string()); }
    Ok(!other()?)
}

/// The original deadline wins. Older declarations need a birth time only
/// when their bounded retention period is nonzero.
pub(crate) fn path_expired<C>(mapped: bool, active: bool, deadline: Option<u64>,
    observed: u64, window: u64, created: C) -> (out: Result<bool,String>)
    where C: FnOnce() -> Result<u64,String>,
    requires created.requires(()),
    ensures ({
        if !mapped { out is Err && out->Err_0@ == "path declaration address changed"@ }
        else if active { out == Ok::<bool,String>(false) }
        else if deadline is Some { out == Ok::<bool,String>(deadline->Some_0 <= observed) }
        else if window == 0 { out == Ok::<bool,String>(true) }
        else { match out {
            Err(e) => created.ensures((),Err::<u64,String>(e)),
            Ok(expired) => exists|t:u64| #[trigger] created.ensures((),Ok::<u64,String>(t))
                && expired == (observed == u64::MAX || t as int + window <= observed),
        } }
    }),
{
    if !mapped { return Err("path declaration address changed".to_string()); }
    if active { return Ok(false); }
    if let Some(end) = deadline { return Ok(end <= observed); }
    Ok(window == 0 || created()?.saturating_add(window) <= observed)
}

/// A lease and an unchanged inode do not establish that the mapping is vacant.
pub(crate) fn retired_mapping<H>(active: bool, digest: H, expected: &str) -> (valid: bool)
    where H: FnOnce() -> String,
    requires !active ==> digest.requires(()),
    ensures if active { !valid } else {
        exists|id:String| #[trigger] digest.ensures((),id) && valid == (id@ == expected@)
    },
{
    !active && digest().as_str() == expected
}

pub(crate) fn retirement_marker<'a>(paths: bool, roles: bool, transient: Option<&'a str>)
    -> (out: Result<&'a str,String>)
    ensures if paths {
        match transient {
            Some(name) => out == Ok::<&str,String>(name),
            None => out is Ok && out->Ok_0@ == "address.json"@,
        }
    } else if roles { out is Ok && out->Ok_0@ == "record.json"@ }
    else { out is Err && out->Err_0@ == "unknown metadata retirement namespace"@ },
{
    if paths { Ok(transient.unwrap_or("address.json")) }
    else if roles { Ok("record.json") }
    else { Err("unknown metadata retirement namespace".to_string()) }
}

/// Check the expected physical identity only for a well-formed entry.
pub(crate) fn retirement_entry<I>(valid: bool, observed: I, expected: &str, mismatch: &str)
    -> (out: Result<(),String>)
    where I: FnOnce() -> Result<String,String>,
    requires valid ==> observed.requires(()),
    ensures if !valid { out is Err && out->Err_0@ == mismatch@ }
        else { exists|v:Result<String,String>| #[trigger] observed.ensures((),v) && match v {
            Err(e) => out == Err::<(),String>(e),
            Ok(id) => if id@ == expected@ { out is Ok }
                else { out is Err && out->Err_0@ == mismatch@ },
        } },
{
    if !valid || observed()?.as_str() != expected { return Err(mismatch.to_string()); }
    Ok(())
}

/// A pending publication is never a subtree. Only the root has a second
/// pass for retiring directories. Elsewhere only this parent's marker is special.
pub(crate) fn skip_path_entry(name: &str, removal: Option<&str>, retiring: bool) -> (skip: bool)
    ensures skip == (name@ == "address.json"@ || name@ == "address.pending"@
        || match removal { Some(marker) => name@ == marker@, None => retiring }),
{
    name == "address.json" || name == "address.pending"
        || match removal { Some(marker) => name == marker, None => retiring }
}

/// Even if a previous visit saw no owners, a new reference prevents pruning.
pub(crate) fn unreferenced_object<F>(output: bool, incoming: usize, roles: usize,
    leases: usize, body_present: F) -> (ready: bool)
    where F: FnOnce() -> bool,
    requires body_present.requires(()),
    ensures if output || incoming != 0 || roles != 0 || leases != 0 { !ready }
        else { body_present.ensures((),!ready) },
{
    !output && incoming == 0 && roles == 0 && leases == 0 && !body_present()
}

/// Directory retirement can spend three nodes. A paused cursor is saved
/// only after progress or a change to the stored expiration.
pub(crate) fn prune_checkpoint<R,S>(pending: bool, nodes: usize, limit: usize,
    advanced: bool, deadline_changed: bool, remove: R, save: S) -> (out: Result<(),String>)
    where R: FnOnce() -> Result<(),String>, S: FnOnce() -> Result<(),String>,
    requires remove.requires(()), save.requires(()),
    ensures if !pending && nodes as int + 3 <= limit { remove.ensures((),out) }
        else if advanced || deadline_changed { save.ensures((),out) }
        else { out is Ok },
{
    if !pending && limit.saturating_sub(nodes) >= 3 { remove() }
    else if advanced || deadline_changed { save() }
    else { Ok(()) }
}

pub(crate) fn detach_vacant<T,B,D>(occupied: Result<bool,String>, available: B, detach: D)
    -> (out: Result<Option<T>,String>)
    where B: FnOnce() -> bool, D: FnOnce() -> Result<Option<T>,String>,
    requires available.requires(()), detach.requires(()),
    ensures match occupied {
        Err(e) => out == Err::<Option<T>,String>(e),
        Ok(true) => out == Ok::<Option<T>,String>(None),
        Ok(false) => (available.ensures((),false) && out == Ok::<Option<T>,String>(None))
            || (available.ensures((),true) && detach.ensures((),out)),
    },
{
    if occupied? || !available() { return Ok(None); }
    detach()
}

pub(crate) fn retirement_identity<M>(directory: Result<String,String>, expected: &str,
    marker: M, expected_marker: &str, changed: &str) -> (out: Result<(),String>)
    where M: FnOnce() -> Result<String,String>,
    requires marker.requires(()),
    ensures match directory {
        Err(e) => out == Err::<(),String>(e),
        Ok(dir) => if dir@ != expected@ {
            out is Err && out->Err_0@ == changed@
        } else {
            exists|v:Result<String,String>| #[trigger] marker.ensures((),v) && match v {
                Err(e) => out == Err::<(),String>(e),
                Ok(id) => if id@ == expected_marker@ { out is Ok }
                    else { out is Err && out->Err_0@ == changed@ },
            }
        },
    },
{
    retirement_entry(directory?.as_str() == expected, marker, expected_marker, changed)
}

/// Charge exactly one node after the rename or removal succeeds.
pub(crate) fn retire_metadata<T,F>(nodes: &mut usize, available: bool, publish: F)
    -> (out: Result<Option<T>,String>)
    where F: FnOnce() -> Result<T,String>,
    requires publish.requires(()),
    ensures if !available || *old(nodes) == usize::MAX {
            out == Ok::<Option<T>,String>(None) && *final(nodes) == *old(nodes)
        } else {
            match out {
                Err(e) => publish.ensures((),Err::<T,String>(e)) && *final(nodes) == *old(nodes),
                Ok(None) => false,
                Ok(Some(path)) => publish.ensures((),Ok::<T,String>(path))
                    && *final(nodes) == *old(nodes) as int + 1,
            }
        },
{
    if !available || *nodes == usize::MAX { return Ok(None); }
    let path = publish()?;
    *nodes += 1;
    Ok(Some(path))
}

/// An empty request is an ordinary sweep, even without a lifetime policy.
/// Check every selected path before consulting the clock or touching a slot.
pub(crate) fn slot_request<'a,V>(slots: &'a [String], finite: bool, related: usize, nodes: usize,
    validate: V) -> (out: Result<Option<&'a [String]>,String>)
    where V: FnOnce(&'a [String]) -> Result<(),String>,
    requires validate.requires((slots,)),
    ensures if slots.len() == 0 { out == Ok::<Option<&'a [String]>,String>(None) }
        else if !finite || slots.len() > related || slots.len() > nodes || !unique(slots@) {
            out is Err && out->Err_0@ == "expiring local check slots require a finite creation deadline and a bounded, unique selection"@
        } else {
            match out {
                Ok(chosen) => chosen == Some(slots) && validate.ensures((slots,),Ok::<(),String>(())),
                Err(e) => validate.ensures((slots,),Err::<(),String>(e)),
            }
        },
{
    if slots.is_empty() { return Ok(None); }
    if !finite || !unique_selection(slots,related) || slots.len() > nodes {
        return Err("expiring local check slots require a finite creation deadline and a bounded, unique selection".to_string());
    }
    validate(slots)?;
    Ok(Some(slots))
}

/// A busy slot is a reported decision. It cannot abort other slots or
/// establish that this generation was released.
pub(crate) fn slot_decision(attempt: Result<&'static str,String>)
    -> (out: (&'static str,Option<String>))
    ensures match attempt {
        Ok(status) => out == (status,None::<String>),
        Err(e) => out.0@ == "not-established"@ && out.1 == Some(e),
    },
{
    match attempt {
        Ok(status) => (status,None),
        Err(e) => ("not-established",Some(e)),
    }
}

/// Expiry and the following sweep use one time observation. Only a successful
/// sweep can publish slot decisions, and an ordinary sweep has no slot field.
pub(crate) fn slot_sweep<'a,D,T,E,S,A>(selected: Option<&'a [String]>, observed: u64, expire: E, sweep: S, attach: A)
    -> (out: Result<T,String>)
    where E: FnOnce(&'a [String],u64) -> Result<D,String>, S: FnOnce(u64) -> Result<T,String>,
        A: FnOnce(T,D) -> T,
    requires selected is Some ==> expire.requires((selected->Some_0,observed)), sweep.requires((observed,)),
        forall|t:T,d:D| attach.requires((t,d)),
    ensures if selected is None { sweep.ensures((observed,),out) } else {
        match out {
            Err(e) => expire.ensures((selected->Some_0,observed),Err::<D,String>(e))
                || ((exists|d:D| #[trigger] expire.ensures((selected->Some_0,observed),Ok::<D,String>(d)))
                    && sweep.ensures((observed,),Err::<T,String>(e))),
            Ok(report) => exists|d:D,t:T| #[trigger] expire.ensures((selected->Some_0,observed),Ok::<D,String>(d))
                && #[trigger] sweep.ensures((observed,),Ok::<T,String>(t))
                && attach.ensures((t,d),report),
        }
    },
{
    let Some(slots) = selected else { return sweep(observed); };
    let decisions = expire(slots,observed)?;
    let report = sweep(observed)?;
    Ok(attach(report,decisions))
}

/// Once the node or metadata allowance is exhausted, no deadline observation
/// is needed. Equality with the deadline already denies a metadata step.
pub(crate) fn metadata_step<R,C>(nodes: usize, limit: usize, millis: u64,
    room: R, elapsed: C) -> (ok: bool)
    where R: FnOnce() -> bool, C: FnOnce() -> u128,
    requires room.requires(()), elapsed.requires(()),
    ensures if nodes >= limit { !ok }
        else { (room.ensures((),false) && !ok)
            || (room.ensures((),true) && exists|t:u128|
                #[trigger] elapsed.ensures((),t) && ok == (t < millis)) },
{
    nodes < limit && room() && retirement_time_available(false,elapsed(),millis)
}

/// A rename transfers custody. Only the final removal discharges it.
pub(crate) fn metadata_result<T,D,P,F,Q>(attempt: Result<bool,String>, staging: bool,
    pending: Q, disposed: D, protected: P, failed: F) -> (out: (T,bool))
    where Q: FnOnce() -> T, D: FnOnce() -> T, P: FnOnce() -> T, F: FnOnce(String) -> T,
    requires pending.requires(()), disposed.requires(()), protected.requires(()),
        forall|e:String| failed.requires((e,)),
    ensures out.1 == (attempt != Ok::<bool,String>(false)),
        match attempt {
        Ok(true) => if staging { pending.ensures((),out.0) } else { disposed.ensures((),out.0) },
        Ok(false) => protected.ensures((),out.0),
        Err(e) => failed.ensures((e,),out.0),
    },
{
    match attempt {
        Ok(true) => (if staging { pending() } else { disposed() }, true),
        Ok(false) => (protected(), false),
        Err(e) => (failed(e), true),
    }
}

pub(crate) fn sweep_counter(current: Option<u64>, amount: u64) -> (out: Result<u64,String>)
    ensures match current {
        None => out is Err && out->Err_0@ == "sweep counter format"@,
        Some(n) => if n as int + amount <= u64::MAX {
            out is Ok && out->Ok_0 == n as int + amount
        } else { out is Err && out->Err_0@ == "sweep counter overflow; completion not established"@ },
    },
{
    let Some(n) = current else { return Err("sweep counter format".to_string()); };
    if amount > u64::MAX - n {
        return Err("sweep counter overflow; completion not established".to_string());
    }
    Ok(n + amount)
}

/// Charge a whole serialized sample or count one omission. A missing
/// counter takes precedence over a missing limit.
pub(crate) fn sweep_sample<S,A,O>(state: S, used: Option<u64>, bytes: u64, limit: Option<u64>,
    append: A, omit: O) -> (out: Result<(),String>)
    where A: FnOnce(S,u64) -> Result<(),String>, O: FnOnce(S) -> Result<(),String>,
    requires forall|n:u64| append.requires((state,n)), omit.requires((state,)),
    ensures match (used,limit) {
        (None,_) => out is Err && out->Err_0@ == "sweep sample bytes"@,
        (Some(_),None) => out is Err && out->Err_0@ == "sweep sample limit"@,
        (Some(n),Some(max)) => if n as int + bytes <= max {
            append.ensures((state, (n+bytes) as u64),out)
        } else { omit.ensures((state,),out) },
    },
{
    let Some(n) = used else { return Err("sweep sample bytes".to_string()); };
    let Some(max) = limit else { return Err("sweep sample limit".to_string()); };
    if observation_bytes_fit(n,bytes,max) { append(state,n + bytes) } else { omit(state) }
}

/// The attempted counter is charged before the outcome is inspected.
/// Failed rounds never supply successful work measurements.
pub(crate) fn sweep_round<S,T,R,F>(attempt: Result<S,String>, round: Result<T,String>,
    reported: R, failed: F) -> (out: Result<(),String>)
    where R: FnOnce(S,T) -> Result<(),String>, F: FnOnce(S,String) -> Result<(),String>,
    requires forall|s:S,t:T| reported.requires((s,t)), forall|s:S,e:String| failed.requires((s,e)),
    ensures match attempt {
        Err(e) => out == Err::<(),String>(e),
        Ok(s) => match round {
            Ok(t) => reported.ensures((s,t),out),
            Err(e) => failed.ensures((s,e),out),
        },
    },
{
    let state = attempt?;
    match round {
        Ok(t) => reported(state,t),
        Err(e) => failed(state,e),
    }
}

pub(crate) fn sweep_maximum(previous: Option<u64>, amount: u64) -> (out: Result<u64,String>)
    ensures match previous {
        None => out is Err && out->Err_0@ == "sweep round maximum"@,
        Some(n) => out == Ok::<u64,String>(if n >= amount { n } else { amount }),
    },
{
    let Some(n) = previous else { return Err("sweep round maximum".to_string()); };
    Ok(if amount > n { amount } else { n })
}

/// The explicit sweep retains bounded observation bytes, without overflowing
/// when an individual observation cannot fit its remaining report capacity.
pub fn observation_bytes_fit(used: u64, next: u64, maximum: u64) -> (fits: bool)
    ensures fits == (used as int + next as int <= maximum as int),
{
    used <= maximum && next <= maximum - used
}


pub fn observation_role(trimmed_role: &str, role_bytes: usize, attempt: u64) -> (ok: bool)
    ensures ok == (0 < trimmed_role@.len() && role_bytes <= 256 && attempt > 0),
{ !trimmed_role.is_empty() && role_bytes <= 256 && attempt > 0 }

pub fn observation_token(trimmed_role: &str, role_bytes: usize, serial: u64, attempt: u64) -> (ok: bool)
    ensures ok == (0 < trimmed_role@.len() && role_bytes <= 256 && serial > 0 && attempt > 0),
{ observation_role(trimmed_role, role_bytes, attempt) && serial > 0 }

pub fn observation_producer(tree: bool, publishing: bool, physical: bool) -> (ok: bool)
    ensures ok == (tree && publishing && physical),
{ tree && publishing && physical }

pub fn observation_owner(ordered: bool, empty: bool, unattached: bool) -> (ok: bool)
    ensures ok == (ordered || (empty && unattached)),
{ ordered || (empty && unattached) }

pub fn next_observation(issued: u64) -> (next: Option<u64>)
    ensures next == if issued < u64::MAX { Some((issued + 1) as u64) } else { None },
{
    if issued == u64::MAX { None } else { Some(issued + 1) }
}

pub fn observation_order(epoch_bytes: usize, issued: u64, accepted: u64,
    has_current: bool, current_member: bool) -> (ok: bool)
    ensures ok == (epoch_bytes == 64 && issued > 0 && accepted <= issued && (!has_current || current_member)),
{ epoch_bytes == 64 && issued > 0 && accepted <= issued && (!has_current || current_member) }

pub fn observation_result(tree: bool, released: bool, sealed: bool,
    address: bool, physical: bool) -> (ok: bool)
    ensures ok == (tree && released && sealed && address && physical),
{ tree && released && sealed && address && physical }

pub struct ObservationBinding<'a> {
    pub role: &'a str, pub epoch: &'a str, pub id: &'a str,
    pub path: &'a str, pub physical: &'a str, pub serial: u64, pub attempt: u64,
}

pub fn matching_observation(request: &ObservationBinding, observed: &ObservationBinding) -> (ok: bool)
    ensures ok == (request.role@ == observed.role@ && request.epoch@ == observed.epoch@
        && request.id@ == observed.id@ && request.path@ == observed.path@
        && request.physical@ == observed.physical@ && 0 < observed.serial <= request.serial
        && 0 < observed.attempt <= request.attempt),
{
    identifiers::equal_text(request.role, observed.role)
        && identifiers::equal_text(request.epoch, observed.epoch)
        && identifiers::equal_text(request.id, observed.id)
        && identifiers::equal_text(request.path, observed.path)
        && identifiers::equal_text(request.physical, observed.physical)
        && observed.serial > 0 && observed.serial <= request.serial
        && observed.attempt > 0 && observed.attempt <= request.attempt
}

pub fn observation_epoch(member: bool, same_epoch: bool, serial: u64, issued: u64) -> (ok: bool)
    ensures ok == (!member || (same_epoch && serial <= issued)),
{ !member || (same_epoch && serial <= issued) }

pub fn observation_edit(ordered: bool, owns_update: bool, same_members: bool) -> (ok: bool)
    ensures ok == (!ordered || owns_update || same_members),
{ !ordered || owns_update || same_members }

pub fn unknown_pr_operation(unreturned: bool, unresolved_create: bool) -> (unknown: bool)
    ensures unknown == (unreturned || unresolved_create),
{ unreturned || unresolved_create }

/// Native wait failure has neither an exit code nor a terminal signal.
/// Returning a receipt alone does not establish either terminal result.
pub fn process_exit_known(exit_code: i32, signal: Option<i32>) -> (known: bool)
    ensures known == match signal {
        None => exit_code >= 0,
        Some(value) => exit_code == -1 && value > 0,
    },
{
    match signal {
        None => exit_code >= 0,
        Some(value) => exit_code == -1 && value > 0,
    }
}

/// A direct exit does not settle a launch whose owned work has not joined.
pub fn process_completion_known(exit_code: i32, signal: Option<i32>, owned_work_joined: bool) -> (known: bool)
    ensures known == (owned_work_joined && match signal {
        None => exit_code >= 0,
        Some(value) => exit_code == -1 && value > 0,
    }),
{
    owned_work_joined && process_exit_known(exit_code, signal)
}

pub fn settled_pr_command(unreturned: bool, unresolved_create: bool, originals_complete: bool) -> (ok: bool)
    ensures ok == (!unreturned && !unresolved_create && originals_complete),
{ !unreturned && !unresolved_create && originals_complete }

pub fn continued_pr_handoff(complete: bool, no_error: bool, observed: bool, matching_head: bool) -> (ok: bool)
    ensures ok == (complete && no_error && observed && matching_head),
{ complete && no_error && observed && matching_head }

pub fn open_pr(state: &str) -> (active: bool)
    ensures active == (state@ == "OPEN"@),
{ proof { reveal_strlit("OPEN"); } identifiers::equal_text(state, "OPEN") }

pub fn observed_pr(state: &str, active: bool) -> (ok: bool)
    ensures ok == ((state@ == "OPEN"@ && active)
        || ((state@ == "CLOSED"@ || state@ == "MERGED"@) && !active)),
{
    proof {
        reveal_strlit("OPEN"); reveal_strlit("CLOSED"); reveal_strlit("MERGED");
        assert("OPEN"@[0] != "CLOSED"@[0] && "OPEN"@[0] != "MERGED"@[0]);
    }
    if open_pr(state) { active }
    else { !active && (identifiers::equal_text(state, "CLOSED") || identifiers::equal_text(state, "MERGED")) }
}

pub fn creating_pr(command: &str, action: &str) -> (create: bool)
    ensures create == (command@ == "pr"@ && action@ == "create"@),
{ proof { reveal_strlit("pr"); reveal_strlit("create"); }
    identifiers::equal_text(command, "pr") && identifiers::equal_text(action, "create") }

pub fn continued_observation(request: &ObservationBinding, role: &str, path: &str) -> (ok: bool)
    ensures ok == (request.role@ == role@ && request.path@ == path@
        && request.serial > 0 && request.attempt > 0),
{ identifiers::equal_text(request.role, role) && identifiers::equal_text(request.path, path)
    && request.serial > 0 && request.attempt > 0 }

pub fn object_state(schema: &str, unresolved_create: bool) -> (ok: bool)
    ensures ok == (schema@ == "chrono-pr-object-state/v1"@ && !unresolved_create),
{ identifiers::equal_text(schema, "chrono-pr-object-state/v1") && !unresolved_create }

pub open spec fn current_value(current: Option<String>) -> Option<Seq<char>> {
    match current { Some(id) => Some(id@), None => None }
}
pub open spec fn pending_removed(values: Seq<String>, id: String, current: Option<String>) -> Seq<String> {
    if current_value(current) == Some(id@) { values } else { removed(values, id@) }
}
pub open spec fn old_current_removed(values: Seq<String>, current: Option<String>) -> Seq<String> {
    match current { Some(id) => removed(values, id@), None => values }
}
pub open spec fn observation_members(values: Seq<String>, id: String, current: Option<String>, accepted: u64, observed: Option<(u64,bool)>) -> Seq<String> {
    let pending = pending_removed(values, id, current);
    match observed {
        Some((serial,active)) if serial > accepted => {
            let next = old_current_removed(pending,current);
            if active {
                if present(next,id@) { next } else { next.push(id) }
            } else { removed(next,id@) }
        },
        _ => pending,
    }
}
pub open spec fn observation_accepted(accepted: u64, observed: Option<(u64,bool)>) -> u64 {
    match observed { Some((serial,_)) if serial > accepted => serial, _ => accepted }
}
pub open spec fn observation_current(id: String, current: Option<String>, accepted: u64, observed: Option<(u64,bool)>) -> Option<Seq<char>> {
    match observed {
        Some((serial,active)) if serial > accepted => if active { Some(id@) } else { None },
        _ => current_value(current),
    }
}
pub struct ObservationSettlement {
    pub members: Vec<String>, pub accepted: u64, pub current: Option<String>,
}
/// The one production member transition. It preserves every unrelated pending
/// output; only the returned command and the superseded current observation move.
pub fn settle_observation_members(values: &[String], id: &String, current: &Option<String>, accepted: u64, observed: Option<(u64,bool)>) -> (out: ObservationSettlement)
    ensures out.members@ == observation_members(values@,*id,*current,accepted,observed),
        out.accepted == observation_accepted(accepted,observed), out.accepted >= accepted,
        current_value(out.current) == observation_current(*id,*current,accepted,observed),
{
    let own_current = match current {
        Some(value) => identifiers::equal_text(value.as_str(),id.as_str()), None => false,
    };
    let mut next = Vec::new();
    if own_current {
        let mut at = 0;
        while at < values.len()
            invariant at <= values.len(), next@ == values@.take(at as int),
            decreases values.len() - at,
        {
            next.push(values[at].clone());
            assert(values@.take(at as int + 1) =~= values@.take(at as int).push(values@[at as int]));
            at += 1;
        }
        assert(values@.take(at as int) =~= values@);
    } else { next = without(values,id.as_str()); }
    match observed {
        Some((serial,active)) if serial > accepted => {
            match current { Some(value) => { next = without(&next,value.as_str()); }, None => {} }
            if active {
                if !contains(&next,id.as_str()) { next.push(id.clone()); }
                ObservationSettlement { members: next, accepted: serial, current: Some(id.clone()) }
            } else {
                next = without(&next,id.as_str());
                ObservationSettlement { members: next, accepted: serial, current: None }
            }
        },
        _ => {
            let kept = match current { Some(value) => Some(value.clone()), None => None };
            ObservationSettlement { members: next, accepted, current: kept }
        },
    }
}

}
