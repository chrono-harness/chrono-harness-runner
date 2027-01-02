//! Typed scoped check selection and explicit report inputs. No test discovery.
#[cfg(verus_keep_ghost)]
use super::identifiers;
#[cfg(not(verus_keep_ghost))]
use crate::verified_identifiers as identifiers;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub const PROFILE: &'static str = "chrono-ci-check/v3";

/// The outer option is field presence. The inner option is JSON string decoding.
pub fn publication_mode(schema: &str, field: Option<Option<&str>>)
    -> (result: Result<bool, &'static str>)
    ensures
        match field {
            None => result == Ok::<bool, &str>(false),
            Some(Some(mode)) if schema@ == "chrono-ci-check/v3"@ && mode@ == "retained-reference/v2"@
                => result == Ok::<bool, &str>(true),
            _ => result == Err::<bool, &str>("report_publication requires scoped v3 retained-reference/v2"),
        },
{
    match field {
        None => Ok(false),
        Some(Some(mode)) if identifiers::equal_text(schema, PROFILE)
            && identifiers::equal_text(mode, "retained-reference/v2") => Ok(true),
        _ => Err("report_publication requires scoped v3 retained-reference/v2"),
    }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::{CheckConfig, relative_path};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::{btree_map_inv, btree_map_wf, btree_set_inv};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::cmp::OrdSpec;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(not(verus_keep_ghost))]
pub const PROTOCOL: &str = "chrono-ci-judge/v2";
#[cfg(not(verus_keep_ghost))]
pub const REPORT_REFERENCE: &str = "chrono-check-reference/v1";

/// A fixed publication slot names one immutable original; it carries no verdict.
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReportReference {
    pub schema: String,
    pub original: crate::prepared::Original,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0431f176435e62aaca2594edb4c59fab877473f21c1983acfeca6816d126ce7f Decode the optional JSON string for publication_mode and own its error text.
pub fn reference_publication(config: &CheckConfig) -> Result<bool, String> {
    publication_mode(
        &config.schema,
        config
            .policy
            .get("report_publication")
            .map(serde_json::Value::as_str),
    )
    .map_err(String::from)
}

#[cfg(not(verus_keep_ghost))]
pub use crate::verified_status::scopes::Scope;

#[cfg_attr(
    not(verus_keep_ghost),
    derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)
)]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct Unit {
    pub tests: Vec<String>,
    pub report_path: String,
}

#[cfg(verus_keep_ghost)]
verus! {
impl DeepView for Unit {
    type V = (Seq<Seq<char>>, Seq<char>);
    open spec fn deep_view(&self) -> Self::V {
        (self.tests.deep_view(), self.report_path@)
    }
}
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Manifest {
    pub schema: String,
    pub reports: Vec<ReportInput>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReportInput {
    pub unit: String,
    pub path: String,
    pub sha256: String,
    pub runner_sha256: String,
    pub judge_sha256: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub artifacts: Option<crate::prepared::ArtifactTransport>,
}

/// Full collection derives executable pins from the bound candidate registry,
/// never from caller claims copied out of a report.
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FullManifest {
    pub schema: String,
    pub reports: Vec<FullReportInput>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FullReportInput {
    pub unit: String,
    pub path: String,
    pub sha256: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub runner_sha256: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub judge_sha256: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub artifacts: Option<crate::prepared::ArtifactTransport>,
}

verus! {
pub open spec fn intersects(tests: Seq<String>, selected: Set<Seq<char>>) -> bool {
    exists|i: int| 0 <= i < tests.len() && selected.contains(#[trigger] tests[i]@)
}

fn unit_is_required(tests: &[String], selected: &BTreeSet<String>) -> (found: bool)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_set_inv(selected),
    ensures found == intersects(tests@, selected.deep_view()),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    let mut i = 0;
    while i < tests.len()
        invariant i <= tests.len(), vstd::laws_cmp::obeys_cmp::<String>(),
            btree_set_inv(selected), vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
            forall|j: int| 0 <= j < i ==> !selected.deep_view().contains(#[trigger] tests@[j]@),
        decreases tests.len() - i,
    {
        if selected.contains::<String>(&tests[i]) { return true; }
        i += 1;
    }
    false
}

/// BTreeMap supplies the registered order. A shared selected test can require several units.
pub fn required(units: &BTreeMap<String, Unit>, selected: &BTreeSet<String>) -> (out: Vec<String>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_wf(units), btree_set_inv(selected),
    ensures
        forall|id: String| #[trigger] out@.contains(id) == (units@.contains_key(id)
            && intersects(units@[id].tests@, selected.deep_view())),
        forall|i: int, j: int| #![trigger out@[i], out@[j]] 0 <= i < j < out.len()
            ==> (out@[i]).cmp_spec(&(out@[j])) is Less,
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let mut iter = units.iter();
    let ghost items = iter.remaining();
    let ghost rows = items.unref();
    let ghost mut consumed = 0int;
    let ghost keys = rows.map(|i: int, row: (String, Unit)| row.0);
    proof {
        assert(keys =~= items.map_values(|row: (&String, &Unit)| *row.0));
        vstd::std_specs::btree::axiom_increasing_seq_meaning(keys);
    }
    let mut out: Vec<String> = Vec::new();
    let ghost mut positions: Seq<int> = Seq::empty();
    loop
        invariant
            vstd::laws_cmp::obeys_cmp::<String>(), btree_set_inv(selected),
            iter.remaining() == items.skip(consumed), rows == items.unref(),
            0 <= consumed <= rows.len(),
            rows.to_set() == units@.kv_pairs(), keys == rows.map(|i: int, row: (String, Unit)| row.0),
            forall|i: int, j: int| #![trigger keys[i], keys[j]] 0 <= i < j < rows.len() ==> (keys[i]).cmp_spec(&(keys[j])) is Less,
            positions.len() == out.len(),
            forall|j: int| 0 <= j < out.len() ==> 0 <= #[trigger] positions[j] < consumed
                && out@[j] == rows[positions[j]].0 && intersects(rows[positions[j]].1.tests@,selected.deep_view()),
            forall|i: int, j: int| #![trigger positions[i], positions[j]] 0 <= i < j < positions.len() ==> positions[i] < positions[j],
            forall|i: int| 0 <= i < consumed && intersects((#[trigger] rows[i]).1.tests@, selected.deep_view())
                ==> out@.contains(rows[i].0),
        decreases rows.len() - consumed,
    {
        let ghost pos = consumed;
        match iter.next() {
            Some((id, unit)) => {
                proof {
                    items.lemma_seq_skip_skip(consumed);
                    consumed = consumed + 1;
                    assert(iter.remaining() =~= items.skip(consumed));
                }
                let ghost earlier = out@;
                if unit_is_required(&unit.tests, selected) {
                    let ghost before = positions;

                    out.push(id.clone());
                    proof {
                        positions = positions.push(pos);
                        assert(*id == rows[pos].0 && *unit == rows[pos].1);
                        assert forall|j: int| 0 <= j < out.len() implies
                            0 <= #[trigger] positions[j] < consumed && out@[j] == rows[positions[j]].0
                            && intersects(rows[positions[j]].1.tests@,selected.deep_view()) by {
                            if j < before.len() { assert(positions[j] == before[j] && out@[j] == earlier[j]); }
                        }
                        assert forall|i: int, j: int| #![trigger positions[i], positions[j]]
                            0 <= i < j < positions.len() implies positions[i] < positions[j] by {
                            assert(positions[i] == before[i]);
                            if j < before.len() { assert(positions[j] == before[j]); }
                        }
                    }
                }
                assert forall|i:int| 0 <= i < consumed && intersects((#[trigger] rows[i]).1.tests@, selected.deep_view())
                    implies out@.contains(rows[i].0) by {
                    if i < pos {
                        assert(earlier.contains(rows[i].0));
                        let at = choose|at:int| 0 <= at < earlier.len() && earlier[at] == rows[i].0;
                        assert(out@[at] == earlier[at]);
                    } else {
                        assert(i == pos && rows[i].0 == *id && rows[i].1 == *unit);
                        assert(intersects(unit.tests@, selected.deep_view()));
                        assert(earlier.len() < out.len() && out@[earlier.len() as int] == rows[i].0);
                    }
                }
            }
            None => {
                assert forall|id: String| #[trigger] out@.contains(id) ==
                    (units@.contains_key(id) && intersects(units@[id].tests@, selected.deep_view())) by {
                    if out@.contains(id) {
                        let j = choose|j: int| 0 <= j < out.len() && out@[j] == id;
                        let row = rows[positions[j]];
                        assert(rows.to_set().contains(row));
                    } else if units@.contains_key(id) {
                        let row = (id, units@[id]);
                        assert(rows.to_set().contains(row));
                        let j = choose|j: int| 0 <= j < rows.len() && rows[j] == row;
                    }
                }
                assert forall|i: int, j: int| #![trigger out@[i], out@[j]] 0 <= i < j < out.len() implies
                    (out@[i]).cmp_spec(&(out@[j])) is Less by {
                    assert(out@[i] == keys[positions[i]]);
                    assert(out@[j] == keys[positions[j]]);
                }
                return out;
            }
        }
    }
}

pub fn collection_limit(value: Option<u64>) -> (valid: bool)
    ensures valid == (value is Some && 1 <= value->Some_0 <= 67108864),
{
    match value { Some(bytes) => bytes > 0 && bytes <= 64 * 1024 * 1024, None => false }
}

pub(crate) open spec fn supports_execution_units(version: Option<u64>) -> bool {
    version == Some(3u64) || version == Some(4u64) || version == Some(5u64)
}

fn full_unit_schema(version: Option<u64>) -> (enabled: bool)
    ensures enabled == supports_execution_units(version),
{
    matches!(version, Some(3 | 4 | 5))
}

fn full_unit_limits<F: Fn(&str) -> Option<u64>>(read: F) -> (out: Result<(), &'static str>)
    requires
        read.requires(("manifest_bytes",)),
        read.requires(("report_bytes",)),
    ensures exists|manifest: Option<u64>|
        #[trigger] read.ensures(("manifest_bytes",), manifest)
        && if !(manifest is Some && 1 <= manifest->Some_0 <= 67108864) {
            out == Err::<(), &str>("invalid execution_units limit manifest_bytes")
        } else {
            exists|report: Option<u64>| #[trigger] read.ensures(("report_bytes",), report)
                && if !(report is Some && 1 <= report->Some_0 <= 67108864) {
                    out == Err::<(), &str>("invalid execution_units limit report_bytes")
                } else { out == Ok::<(), &str>(()) }
        },
{
    let manifest = read("manifest_bytes");
    assert(read.ensures(("manifest_bytes",), manifest));
    if !collection_limit(manifest) {
        return Err("invalid execution_units limit manifest_bytes");
    }
    let report = read("report_bytes");
    assert(read.ensures(("report_bytes",), report));
    if !collection_limit(report) {
        Err("invalid execution_units limit report_bytes")
    } else {
        Ok(())
    }
}

pub(crate) struct FullUnitRegistration<'a, Shared, Limits> {
    pub units: BTreeMap<String, Unit>,
    pub shared: Shared,
    pub report: &'a str,
    pub limits: Limits,
}

#[verifier::prophetic]
pub(crate) open spec fn unit_registration_contents<'a, O, S, L, Units, Shared, Report, Path, Limits, Bounds, Rows>(
    object: &'a O, units: Units, shared: Shared, report: Report, path: Path,
    limits: Limits, bounds: Bounds, rows: Rows, out: Result<Option<FullUnitRegistration<'a, S, L>>, String>,
) -> bool
    where Units: FnOnce(&'a O) -> Result<(BTreeMap<String, Unit>, usize), String>,
        Shared: FnOnce(&'a O) -> Result<S, String>,
        Report: FnOnce(&'a O) -> Option<&'a str>,
        Path: FnOnce(&'a str) -> Result<(), String>,
        Limits: FnOnce(&'a O) -> Result<L, String>,
        Bounds: FnOnce(&L) -> Result<(), String>,
        Rows: FnOnce(&BTreeMap<String, Unit>) -> Result<(), String>,
{
    exists|decoded: Result<(BTreeMap<String, Unit>, usize), String>| #[trigger] units.ensures((object,), decoded)
        && match decoded {
            Err(error) => out matches Err(actual) && actual == error,
            Ok((units, count)) => if count == 0 {
                out matches Err(error) && error@ == "execution_units.units must be nonempty"@
            } else {
                exists|shared_value: Result<S, String>| #[trigger] shared.ensures((object,), shared_value)
                    && match shared_value {
                        Err(error) => out matches Err(actual) && actual == error,
                        Ok(shared) => exists|offered: Option<&'a str>| #[trigger] report.ensures((object,), offered)
                            && match offered {
                                None => out matches Err(error) && error@ == "execution_units.report_path missing"@,
                                Some(report) => (out matches Err(error) && path.ensures((report,), Err(error)))
                                    || (path.ensures((report,), Ok(()))
                                        && exists|decoded: Result<L, String>| #[trigger] limits.ensures((object,), decoded)
                                            && match decoded {
                                                Err(error) => out matches Err(actual) && actual == error,
                                                Ok(limits) => (out matches Err(error) && bounds.ensures((&limits,), Err(error)))
                                                    || (bounds.ensures((&limits,), Ok(()))
                                                        && match out {
                                                            Err(error) => rows.ensures((&units,), Err(error)),
                                                            Ok(Some(actual)) => actual.units == units && actual.shared == shared
                                                                && actual.report == report && actual.limits == limits
                                                                && rows.ensures((&units,), Ok(())),
                                                            Ok(None) => false,
                                                        }),
                                            }),
                            },
                    }
            },
        }
}

/// Decode each section only after the preceding policy has admitted the original
/// declaration. Keep the decoded maps for the caller without another lookup.
pub(crate) fn admit_full_execution_units<'a, B: 'a, O: 'a, S, L, Lookup, Paths, Object, Units, Shared, Report, Path, Limits, Bounds, Rows>(
    version: Option<u64>, lookup: Lookup, paths: Paths, object: Object,
    units: Units, shared: Shared, report: Report, path: Path, limits: Limits, bounds: Bounds, rows: Rows,
) -> (out: Result<Option<FullUnitRegistration<'a, S, L>>, String>)
    where Lookup: FnOnce() -> Option<&'a B>, Paths: FnOnce() -> Result<(), String>,
        Object: FnOnce(&'a B) -> Option<&'a O>,
        Units: FnOnce(&'a O) -> Result<(BTreeMap<String, Unit>, usize), String>,
        Shared: FnOnce(&'a O) -> Result<S, String>, Report: FnOnce(&'a O) -> Option<&'a str>,
        Path: FnOnce(&'a str) -> Result<(), String>, Limits: FnOnce(&'a O) -> Result<L, String>,
        Bounds: FnOnce(&L) -> Result<(), String>, Rows: FnOnce(&BTreeMap<String, Unit>) -> Result<(), String>,
    requires supports_execution_units(version) ==> lookup.requires(()),
        (supports_execution_units(version) && (exists|b: &'a B| #[trigger] lookup.ensures((), Some(b))))
            ==> paths.requires(()),
        forall|b: &'a B| supports_execution_units(version) && #[trigger] lookup.ensures((), Some(b))
            && paths.ensures((), Ok::<(), String>(())) ==> object.requires((b,)),
        forall|b: &'a B, o: &'a O| supports_execution_units(version) && #[trigger] lookup.ensures((), Some(b))
            && paths.ensures((), Ok::<(), String>(())) && #[trigger] object.ensures((b,), Some(o))
            ==> units.requires((o,)) && shared.requires((o,)) && report.requires((o,)) && limits.requires((o,)),
        supports_execution_units(version) && (exists|b: &'a B| #[trigger] lookup.ensures((), Some(b)))
            && paths.ensures((), Ok::<(), String>(())) ==> (
            (forall|p: &'a str| path.requires((p,))) && (forall|l: &L| bounds.requires((l,)))
            && (forall|u: &BTreeMap<String, Unit>| rows.requires((u,)))),
    ensures if !supports_execution_units(version) {
        out == Ok::<Option<FullUnitRegistration<'a, S, L>>, String>(None)
    } else {
        exists|offered: Option<&'a B>| #[trigger] lookup.ensures((), offered) && match offered {
            None => out == Ok::<Option<FullUnitRegistration<'a, S, L>>, String>(None),
            Some(block) => (out matches Err(error) && paths.ensures((), Err(error)))
                || (paths.ensures((), Ok(())) && exists|decoded: Option<&'a O>|
                    #[trigger] object.ensures((block,), decoded) && match decoded {
                        None => out matches Err(error) && error@ == "execution_units must be an object"@,
                        Some(object) => unit_registration_contents(object, units, shared, report, path, limits, bounds, rows, out),
                    }),
        }
    },
{
    if !full_unit_schema(version) { return Ok(None); }
    let offered = lookup();
    assert(lookup.ensures((), offered));
    let Some(block) = offered else { return Ok(None); };
    let checked = paths();
    assert(paths.ensures((), checked));
    checked?;
    let decoded = object(block);
    assert(object.ensures((block,), decoded));
    let Some(object) = decoded else { return Err("execution_units must be an object".to_string()); };
    let decoded = units(object);
    assert(units.ensures((object,), decoded));
    let (units_map, count) = decoded?;
    if !nonempty_registration(count) { return Err("execution_units.units must be nonempty".to_string()); }
    let decoded = shared(object);
    assert(shared.ensures((object,), decoded));
    let shared_value = decoded?;
    let offered = report(object);
    assert(report.ensures((object,), offered));
    let Some(report_path) = offered else { return Err("execution_units.report_path missing".to_string()); };
    path(report_path)?;
    let decoded = limits(object);
    assert(limits.ensures((object,), decoded));
    let limits_value = decoded?;
    bounds(&limits_value)?;
    rows(&units_map)?;
    Ok(Some(FullUnitRegistration { units: units_map, shared: shared_value, report: report_path, limits: limits_value }))
}

/// Both the configured collection and each registered unit must have at least one member.
pub fn nonempty_registration(count: usize) -> (ok: bool)
    ensures ok == (count > 0),
{ count > 0 }

/// The standard library supplies normalized path components. A common textual
/// prefix inside one component does not establish directory ancestry.
pub open spec fn component_overlap(a: Seq<&[u8]>, b: Seq<&[u8]>) -> bool {
    forall|i: int| 0 <= i < a.len() && i < b.len() ==> (#[trigger] a[i])@ == (#[trigger] b[i])@
}

pub fn overlapping_components(a: &[&[u8]], b: &[&[u8]]) -> (overlap: bool)
    ensures overlap == component_overlap(a@, b@),
{
    let mut i = 0;
    while i < a.len() && i < b.len()
        invariant i <= a.len(), i <= b.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] a@[j])@ == (#[trigger] b@[j])@,
        decreases a.len() - i,
    {
        if !identifiers::equal_bytes(a[i], b[i]) { return false; }
        i += 1;
    }
    true
}

pub open spec fn disjoint_before(path: Seq<&[u8]>, others: Seq<Vec<&[u8]>>, end: int) -> bool {
    forall|i: int| 0 <= i < end ==> !component_overlap(path, (#[trigger] others[i])@)
}

fn disjoint_from(path: &[&[u8]], others: &[Vec<&[u8]>], end: usize) -> (ok: bool)
    requires end <= others.len(),
    ensures ok == disjoint_before(path@, others@, end as int),
{
    let mut i = 0;
    while i < end
        invariant i <= end, end <= others.len(), disjoint_before(path@, others@, i as int),
        decreases end - i,
    {
        if overlapping_components(path, &others[i]) { return false; }
        i += 1;
    }
    true
}

pub fn disjoint_publications(outputs: &[Vec<&[u8]>], reserved: &[Vec<&[u8]>]) -> (ok: bool)
    ensures ok == (forall|i: int| 0 <= i < outputs.len() ==>
        disjoint_before((#[trigger] outputs@[i])@, outputs@, i)
        && disjoint_before(outputs@[i]@, reserved@, reserved.len() as int)),
{
    let mut i = 0;
    while i < outputs.len()
        invariant i <= outputs.len(),
            forall|j: int| 0 <= j < i ==> disjoint_before((#[trigger] outputs@[j])@, outputs@, j)
                && disjoint_before(outputs@[j]@, reserved@, reserved.len() as int),
        decreases outputs.len() - i,
    {
        if !disjoint_from(&outputs[i], reserved, reserved.len())
            || !disjoint_from(&outputs[i], outputs, i) { return false; }
        i += 1;
    }
    true
}

pub open spec fn byte_prefix(path: Seq<u8>, prefix: Seq<u8>) -> bool {
    prefix.len() <= path.len() && path.take(prefix.len() as int) == prefix
}

pub(crate) fn literal_prefix(path: &[u8], prefix: &[u8]) -> (matches: bool)
    ensures matches == byte_prefix(path@, prefix@),
{
    if path.len() < prefix.len() { return false; }
    let (start, _) = path.split_at(prefix.len());
    identifiers::equal_bytes(start, prefix)
}

pub open spec fn family_prefix(path: Seq<u8>) -> bool {
    (byte_prefix(path, vstd::utf8::encode_utf8(".chrono-harness/state/run-"@))
        || byte_prefix(path, vstd::utf8::encode_utf8(".chrono-harness/state/import-"@))
        || byte_prefix(path, vstd::utf8::encode_utf8(".chrono-harness/state/base-"@)))
}

pub fn reserved_family(path: &[u8]) -> (reserved: bool)
    ensures reserved == family_prefix(path@),
{
    literal_prefix(path, ".chrono-harness/state/run-".as_bytes())
        || literal_prefix(path, ".chrono-harness/state/import-".as_bytes())
        || literal_prefix(path, ".chrono-harness/state/base-".as_bytes())
}

pub fn admit_id(value: &str) -> (out: Result<(), &str>)
    ensures match out {
        Ok(()) => identifiers::identifier(value.spec_bytes()),
        Err(bad) => !identifiers::identifier(value.spec_bytes()) && bad@ == value@,
    },
{
    if identifiers::valid_id(value.as_bytes()) { Ok(()) } else { Err(value) }
}

pub open spec fn state_prefix(path: &str) -> bool {
    byte_prefix(path.spec_bytes(), vstd::utf8::encode_utf8(".chrono-harness/state/"@))
}

pub open spec fn artifact_result(path: &str, relative: Result<(), String>,
    out: Result<(), String>) -> bool
{
    if relative is Err || state_prefix(path) { out == relative }
    else { out is Err && out->Err_0@ ==
        "unit reports and collection manifests must reside in .chrono-harness/state/"@ }
}

/// Preserve the relative-path error even if the state prefix is also absent.
pub fn admit_artifact(path: &str, relative: Result<(), String>) -> (out: Result<(), String>)
    ensures artifact_result(path, relative, out),
{
    if relative.is_err() { return relative; }
    if !literal_prefix(path.as_bytes(), ".chrono-harness/state/".as_bytes()) {
        return Err("unit reports and collection manifests must reside in .chrono-harness/state/".to_string());
    }
    relative
}

pub(crate) open spec fn directory_ending(path: &str) -> bool {
    path.spec_bytes().len() > 0 && path.spec_bytes().last() == 47
}

/// The path error wins over a missing final separator, even for an empty path.
pub(crate) fn artifact_directory(path: &str, admitted: Result<(), String>, error: &str)
    -> (out: Result<(), String>)
    ensures if admitted is Err || directory_ending(path) { out == admitted }
        else { out is Err && out->Err_0@ == error@ },
{
    admitted?;
    let bytes = path.as_bytes();
    if bytes.len() == 0 || bytes[bytes.len()-1] != 47 { return Err(error.to_string()); }
    Ok(())
}

pub(crate) open spec fn upload_error(path: &str, admitted: Result<(), String>) -> Option<Seq<char>> {
    if admitted is Err { Some(admitted->Err_0@) }
    else if directory_ending(path) { None }
    else { Some("artifact directory must end /"@) }
}

#[verifier::prophetic]
pub(crate) open spec fn member_result<F: FnOnce(&str) -> Result<(), String>>(
    path: &str, source: &str, destination: &str, validate: F, out: Result<String, String>,
) -> bool {
    if !byte_prefix(path.spec_bytes(), source.spec_bytes()) {
        out is Err && out->Err_0@ == "original evidence outside selected native upload root"@
    } else {
        exists|tail: &str, result: Result<(), String>|
            tail.spec_bytes() == path.spec_bytes().skip(source.spec_bytes().len() as int)
            && #[trigger] validate.ensures((tail,), result)
            && match result {
                Err(e) => out == Err::<String, String>(e),
                Ok(()) => out is Ok && out->Ok_0@ == destination@ + tail@,
            }
    }
}

/// Validate the logical address first. A local read never consults either root.
pub(crate) fn mapped_path<A, F>(path: &str, mapping: Option<(&str, &str)>, artifact: A, relative: F)
    -> (out: Result<String, String>)
    where A: Fn(&str) -> Result<(), String>, F: FnOnce(&str) -> Result<(), String>,
    requires forall|s: &str| artifact.requires((s,)), forall|s: &str| relative.requires((s,)),
    ensures exists|p: Result<(), String>| #[trigger] artifact.ensures((path,), p)
        && match p {
            Err(e) => out == Err::<String, String>(e),
            Ok(()) => match mapping {
                None => out is Ok && out->Ok_0@ == path@,
                Some((src, dst)) => exists|a: Result<(), String>| #[trigger] artifact.ensures((src,), a)
                    && match upload_error(src, a) {
                        Some(e) => out is Err && out->Err_0@ == e,
                        None => exists|b: Result<(), String>| #[trigger] artifact.ensures((dst,), b)
                            && match upload_error(dst, b) {
                                Some(e) => out is Err && out->Err_0@ == e,
                                None => member_result(path, src, dst, relative, out),
                            },
                    },
            },
        },
{
    let p = artifact(path);
    assert(artifact.ensures((path,), p));
    p?;
    let Some((src, dst)) = mapping else { return Ok(path.to_string()); };
    let a = artifact(src);
    assert(artifact.ensures((src,), a));
    artifact_directory(src, a, "artifact directory must end /")?;
    let b = artifact(dst);
    assert(artifact.ensures((dst,), b));
    artifact_directory(dst, b, "artifact directory must end /")?;
    move_member(path, src, dst, relative)
}

/// Split only at the final slash of the exact source prefix. The relative
/// member has its own admission rule, independent of the two upload roots.
fn move_member<F>(path: &str, source: &str, destination: &str, validate: F)
    -> (out: Result<String, String>)
    where F: FnOnce(&str) -> Result<(), String>,
    requires directory_ending(source), forall|s: &str| validate.requires((s,)),
    ensures member_result(path, source, destination, validate, out),
{
    let bytes = path.as_bytes();
    let prefix = source.as_bytes();
    if !literal_prefix(bytes, prefix) {
        return Err("original evidence outside selected native upload root".to_string());
    }
    let slash = prefix.len() - 1;
    proof {
        assert(prefix@[slash as int] == 47);
        assert(bytes@.take(prefix@.len() as int)[slash as int] == bytes@[slash as int]);
        assert(bytes@[slash as int] == 47);
        vstd::utf8::encode_utf8_valid_utf8(path@);
        vstd::utf8::is_char_boundary_iff_not_is_continuation_byte(bytes@, slash as int);
        assert(!vstd::utf8::is_continuation_byte(bytes@[slash as int]));
    }
    let (_, rest) = path.split_at(slash);
    proof {
        vstd::utf8::encode_utf8_valid_utf8(rest@);
        assert(rest.spec_bytes()[0] == 47);
        assert(vstd::utf8::length_of_first_scalar(rest.spec_bytes()) == 1);
        reveal_with_fuel(vstd::utf8::is_char_boundary, 2);
        assert(vstd::utf8::is_char_boundary(rest.spec_bytes(), 1));
    }
    let (_, tail) = rest.split_at(1);
    assert(tail.spec_bytes() =~= bytes@.skip(source.spec_bytes().len() as int));
    let result = validate(tail);
    assert(validate.ensures((tail,), result));
    result?;
    let mut moved = destination.to_string();
    moved.push_str(tail);
    Ok(moved)
}

#[verifier::prophetic]
pub open spec fn projected<'a, F>(split: F, value: String, parts: Vec<&'a [u8]>) -> bool
    where F: Fn(&'a str) -> Vec<&'a [u8]>,
{
    exists|s: &'a str| s@ == value@ && #[trigger] split.ensures((s,), parts)
}

#[verifier::prophetic]
pub open spec fn collection_result<'a, F>(manifest: &'a str, report: &'a str,
    units: &'a [String], split: F, paths: Seq<Vec<&'a [u8]>>, out: Result<(), String>) -> bool
    where F: Fn(&'a str) -> Vec<&'a [u8]>,
{
    paths.len() == units.len() + 2
        && split.ensures((manifest,), paths[0]) && split.ensures((report,), paths[1])
        && (forall|i: int| 0 <= i < units.len() ==>
            #[trigger] projected(split, units@[i], paths[i + 2]))
        && if forall|i: int| 0 <= i < paths.len() ==>
            disjoint_before((#[trigger] paths[i])@, paths, i)
        { out is Ok } else { out is Err && out->Err_0@ == "collection manifest overlaps publication path"@ }
}

pub fn admit_collection<'a, R, F>(manifest: &'a str, report: &'a str, units: &'a [String],
    relative: R, split: F) -> (out: Result<(), String>)
    where R: Fn(&'a str) -> Result<(), String>, F: Fn(&'a str) -> Vec<&'a [u8]>,
    requires relative.requires((manifest,)), relative.requires((report,)),
        forall|s: &'a str| split.requires((s,)),
    ensures exists|m: Result<(), String>, checked_m: Result<(), String>|
        relative.ensures((manifest,), m) && #[trigger] artifact_result(manifest, m, checked_m)
        && if checked_m is Err { out == checked_m }
        else { exists|r: Result<(), String>, checked_r: Result<(), String>|
            relative.ensures((report,), r) && #[trigger] artifact_result(report, r, checked_r)
            && if checked_r is Err { out == checked_r }
            else { exists|paths: Seq<Vec<&'a [u8]>>|
                collection_result(manifest, report, units, split, paths, out) } },
{
    let m = relative(manifest);
    let checked_m = admit_artifact(manifest, m);
    if checked_m.is_err() { return checked_m; }
    let r = relative(report);
    let checked_r = admit_artifact(report, r);
    if checked_r.is_err() { return checked_r; }
    let mut paths = vec![split(manifest), split(report)];
    let mut i = 0;
    while i < units.len()
        invariant i <= units.len(), paths.len() == i + 2,
            forall|s: &'a str| split.requires((s,)),
            split.ensures((manifest,), paths@[0]), split.ensures((report,), paths@[1]),
            forall|j: int| 0 <= j < i ==>
                #[trigger] projected(split, units@[j], paths@[j + 2]),
        decreases units.len() - i,
    {
        let path = units[i].as_str();
        let parts = split(path);
        assert(projected(split, units@[i as int], parts));
        let ghost prior = paths@;
        paths.push(parts);
        assert forall|j: int| 0 <= j <= i implies
            #[trigger] projected(split, units@[j], paths@[j + 2]) by {
            if j < i {
                assert(projected(split, units@[j], prior[j + 2]));
            }
        }
        i += 1;
    }
    let empty: &[Vec<&[u8]>] = &[];
    let ok = disjoint_publications(&paths, empty);
    assert(ok == (forall|j: int| 0 <= j < paths.len() ==>
        disjoint_before((#[trigger] paths@[j])@, paths@, j)));
    let out = if !ok {
        Err("collection manifest overlaps publication path".to_string())
    } else { Ok(()) };
    assert(collection_result(manifest, report, units, split, paths@, out));
    out
}

/// Preserve every adjacent --context pair, including repeated options.
pub(crate) open spec fn reserved_through<'a>(
    evidence: Option<&'a str>, args: Seq<Option<&'a str>>, end: int,
) -> Seq<&'a str>
    decreases end,
{
    if end <= 1 || end > args.len() {
        let fixed = seq![".chrono-harness/state/report.json", ".chrono-harness/state/integration.json",
            ".chrono-harness/state/context.json", ".chrono-harness/state/inputs.json"];
        match evidence { Some(path) => fixed.push(path), None => fixed }
    } else {
        let prior = reserved_through(evidence, args, end - 1);
        match (args[end - 2], args[end - 1]) {
            (Some(flag), Some(path)) if flag@ == "--context"@ => prior.push(path),
            _ => prior,
        }
    }
}

pub(crate) fn reserved_inputs<'a>(evidence: Option<&'a str>, args: &[Option<&'a str>])
    -> (paths: Vec<&'a str>)
    ensures paths@ == reserved_through(evidence, args@, args.len() as int),
{
    let mut paths = vec![".chrono-harness/state/report.json", ".chrono-harness/state/integration.json",
        ".chrono-harness/state/context.json", ".chrono-harness/state/inputs.json"];
    if let Some(path) = evidence { paths.push(path); }
    if args.is_empty() { return paths; }
    let mut i = 1usize;
    while i < args.len()
        invariant 1 <= i <= args.len(), paths@ == reserved_through(evidence, args@, i as int),
        decreases args.len() - i,
    {
        if let (Some(flag), Some(path)) = (args[i-1], args[i]) {
            if identifiers::equal_text(flag, "--context") { paths.push(path); }
        }
        i += 1;
    }
    paths
}

/// The outer option describes the unit map. The inner one requires a path on every unit.
pub(crate) fn report_outputs<'a>(collection: Option<&'a str>, units: Option<Option<Vec<&'a str>>>)
    -> (out: Result<Vec<&'a str>, &'static str>)
    ensures match (collection, units) {
        (None, _) => out == Err::<Vec<&str>, &str>("collection report path"),
        (_, None) => out == Err::<Vec<&str>, &str>("unit definitions"),
        (_, Some(None)) => out == Err::<Vec<&str>, &str>("unit report path"),
        (Some(path), Some(Some(paths))) => out matches Ok(list) && list@ == seq![path] + paths@,
    },
{
    let Some(path) = collection else { return Err("collection report path"); };
    let Some(units) = units else { return Err("unit definitions"); };
    let Some(mut paths) = units else { return Err("unit report path"); };
    let ghost original = paths@;
    paths.insert(0, path);
    assert(paths@ =~= seq![path] + original);
    Ok(paths)
}

#[verifier::prophetic]
pub(crate) open spec fn parts_of<'a,F: Fn(&'a str) -> Vec<&'a [u8]>>(
    names: Seq<&'a str>, split: F, parts: Seq<Vec<&'a [u8]>>,
) -> bool {
    parts.len() == names.len() &&
    forall|i:int| 0 <= i < names.len() ==> #[trigger] split.ensures((names[i],), parts[i])
}

fn report_components<'a,F: Fn(&'a str) -> Vec<&'a [u8]>>(names: &[&'a str], split: &F)
    -> (parts: Vec<Vec<&'a [u8]>>)
    requires forall|s:&'a str| split.requires((s,)),
    ensures parts_of(names@, *split, parts@),
{
    let mut parts = Vec::with_capacity(names.len());
    let mut i = 0usize;
    while i < names.len()
        invariant i <= names.len(), parts.len() == i,
            forall|s:&'a str| split.requires((s,)),
            forall|j:int| 0 <= j < i ==> #[trigger] split.ensures((names@[j],), parts@[j]),
        decreases names.len() - i,
    {
        let part = split(names[i]);
        let ghost prior = parts@;
        parts.push(part);
        assert forall|j:int| 0 <= j <= i implies #[trigger] split.ensures((names@[j],), parts@[j]) by {
            if j < i { assert(split.ensures((names@[j],), prior[j])); }
        }
        i += 1;
    }
    parts
}

pub(crate) open spec fn protected_name(path: &str) -> bool {
    family_prefix(path.spec_bytes())
}

/// Only output names are subject to family exclusion. Reserved inputs may overlap each other.
pub(crate) fn admit_publications<'a,F: Fn(&'a str) -> Vec<&'a [u8]>>(
    names: &[&'a str], reserved: &[&'a str], split: F,
) -> (ok: bool)
    requires forall|s:&'a str| split.requires((s,)),
    ensures if exists|i:int| 0 <= i < names.len() && #[trigger] protected_name(names@[i]) {
        !ok
    } else {
        exists|outputs:Seq<Vec<&'a [u8]>>, inputs:Seq<Vec<&'a [u8]>>|
            #[trigger] parts_of(names@, split, outputs) && #[trigger] parts_of(reserved@, split, inputs)
            && (ok == (forall|j:int| 0 <= j < outputs.len() ==>
                disjoint_before((#[trigger] outputs[j])@, outputs, j)
                && disjoint_before(outputs[j]@, inputs, inputs.len() as int)))
    },
{
    let mut i = 0usize;
    while i < names.len()
        invariant i <= names.len(),
            forall|j:int| 0 <= j < i ==> !#[trigger] protected_name(names@[j]),
        decreases names.len() - i,
    {
        if reserved_family(names[i].as_bytes()) {
            assert(protected_name(names@[i as int]));
            return false;
        }
        i += 1;
    }
    let inputs = report_components(reserved, &split);
    let outputs = report_components(names, &split);
    disjoint_publications(&outputs, &inputs)
}

}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c16303a23b2cec6b08403b1535eedccb1191cdaa74594c0dcd0672348e986cc9 Borrow the platform path components and their native byte encoding.
fn components(path: &str) -> Vec<&[u8]> {
    std::path::Path::new(path)
        .components()
        .map(|part| part.as_os_str().as_encoded_bytes())
        .collect()
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary baabd91f705e0194b63404b3026e558da2b8bdc7edfc34cb33986e1c55971969 Supply both native component lists to overlapping_components.
pub fn overlap(a: &str, b: &str) -> bool {
    overlapping_components(&components(a), &components(b))
}

/// Validate a caller-supplied collection manifest against every registered
/// publication destination. This is the single path owner used by the scoped
/// adapter, full runner and offline collector.
#[cfg(not(verus_keep_ghost))]
// verus-boundary bd48ed0ff4f8623984448bf40effd0b845fed6d7883c8067994c30dc35c3a81c Bind relative_path and native component projection to admit_collection.
pub fn validate_collection_paths(
    manifest: &str,
    report_path: &str,
    unit_paths: &[String],
) -> Result<(), String> {
    admit_collection(manifest, report_path, unit_paths, relative_path, components)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary e4808e262993146ff50b265f51b675bed65ad2814eff8018d8080b9ed28e0fb9 Decode optional JSON fields for report_outputs and reserved_inputs, then supply platform components to admit_publications.
pub fn report_paths(profile: &serde_json::Value, evidence: Option<&str>) -> Result<(), String> {
    let Some(block) = profile.get("execution_units") else {
        return Ok(());
    };
    let units = block["units"].as_object().map(|units| {
        units
            .values()
            .map(|unit| unit["report_path"].as_str())
            .collect()
    });
    let outputs = report_outputs(block["report_path"].as_str(), units)?;
    let args: Vec<_> = profile["canonical_check"]["argv"]
        .as_array()
        .into_iter()
        .flatten()
        .map(serde_json::Value::as_str)
        .collect();
    let reserved = reserved_inputs(evidence, &args);
    if !admit_publications(&outputs, &reserved, components) {
        return Err("execution report paths overlap reserved evidence or another report".into());
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 146324d5b1c647874723bfbf8e7c828de6bf261b5ae6be7fa1ca656bcf21edc9 Supply the actual version, JSON sections and decoded map length to admit_full_execution_units, with the existing path, limit and row validators. Serialize the admitted maps and original limit object.
pub fn full_execution_units(
    profile: &serde_json::Value,
) -> Result<Option<serde_json::Value>, String> {
    let selected = admit_full_execution_units(
        profile
            .get("schema_version")
            .and_then(serde_json::Value::as_u64),
        || profile.get("execution_units"),
        || report_paths(profile, None),
        serde_json::Value::as_object,
        |object| {
            let units = object
                .get("units")
                .cloned()
                .ok_or("execution_units.units missing")?;
            let units: BTreeMap<String, Unit> = serde_json::from_value(units)
                .map_err(|e| format!("invalid execution_units.units: {e}"))?;
            let count = units.len();
            Ok((units, count))
        },
        |object| {
            let shared = object
                .get("shared_operations")
                .cloned()
                .ok_or("execution_units.shared_operations missing")?;
            serde_json::from_value::<BTreeMap<String, Vec<String>>>(shared)
                .map_err(|e| format!("invalid execution_units.shared_operations: {e}"))
        },
        |object| {
            object
                .get("report_path")
                .and_then(serde_json::Value::as_str)
        },
        artifact_path,
        |object| {
            let raw = object
                .get("collection_limits")
                .ok_or("execution_units.collection_limits missing")?;
            let limits: BTreeMap<String, u64> = serde_json::from_value(raw.clone())
                .map_err(|e| format!("invalid execution_units.collection_limits: {e}"))?;
            Ok((raw, limits))
        },
        |(_, limits)| full_unit_limits(|key| limits.get(key).copied()).map_err(String::from),
        |units| {
            admit_full_unit_rows(units, relative_path).map_err(|(unit_id, failure)| match failure {
                FullUnitError::InvalidId => invalid_id(unit_id),
                FullUnitError::NoTests => format!("execution unit has no tests: {unit_id}"),
                FullUnitError::ReportPath(error) => error,
            })
        },
    )?;
    Ok(selected.map(|units| {
        serde_json::json!({
            "units": units.units,
            "shared_operations": units.shared,
            "collection_limits": units.limits.0,
            "report_path": units.report,
        })
    }))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d9d913d7ca0c966b698cd922c4cf3c30bc1745a956b2494c74b11fa202e17981 Format the rejected ID returned by admit_id.
pub fn id(s: &str) -> Result<(), String> {
    admit_id(s).map_err(invalid_id)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 7ff5117757e54286ee697e2001615f087b9bbf0288da4e51af3311d9ea924315 Render a rejected CI unit ID with Rust debug escaping.
pub(crate) fn invalid_id(s: &str) -> String {
    format!("invalid CI unit ID: {s:?}")
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d2d8eeef5458c5a7ab14658c09bde3a5e11a542da13f583a39a75c63a4f379e6 Supply the formatted relative_path verdict for this path to admit_artifact.
pub fn artifact_path(path: &str) -> Result<(), String> {
    admit_artifact(path, relative_path(path))
}

verus! {

pub(crate) enum FullUnitError {
    InvalidId,
    NoTests,
    ReportPath(String),
}

pub(crate) open spec fn full_unit_id(id: String) -> bool {
    identifiers::identifier(vstd::utf8::encode_utf8(id@))
}

#[verifier::prophetic]
pub(crate) open spec fn full_unit_row_result<'a, R: Fn(&'a str) -> Result<(), String>>(
    id: String, unit: Unit, relative: R, out: Result<(), FullUnitError>,
) -> bool {
    if !full_unit_id(id) {
        out matches Err(FullUnitError::InvalidId)
    } else if unit.tests@.len() == 0 {
        out matches Err(FullUnitError::NoTests)
    } else {
        exists|path: &'a str, checked: Result<(), String>, admitted: Result<(), String>|
            path@ == unit.report_path@ && relative.ensures((path,), checked)
            && #[trigger] artifact_result(path, checked, admitted)
            && match admitted {
                Ok(()) => out is Ok,
                Err(error) => out matches Err(FullUnitError::ReportPath(reported)) && reported == error,
            }
    }
}

pub(crate) fn admit_full_unit_row<'a, R: Fn(&'a str) -> Result<(), String>>(
    id: &String, unit: &'a Unit, relative: &R,
) -> (out: Result<(), FullUnitError>)
    requires full_unit_id(*id) && unit.tests@.len() != 0
        ==> forall|path: &'a str| path@ == unit.report_path@ ==> #[trigger] relative.requires((path,)),
    ensures full_unit_row_result(*id, *unit, *relative, out),
{
    if admit_id(id.as_str()).is_err() {
        return Err(FullUnitError::InvalidId);
    }
    if !nonempty_registration(unit.tests.len()) {
        return Err(FullUnitError::NoTests);
    }
    let path = unit.report_path.as_str();
    assert(path@ == unit.report_path@);
    let checked = relative(path);
    assert(relative.ensures((path,), checked));
    let admitted = admit_artifact(path, checked);
    assert(artifact_result(path, checked, admitted));
    match admitted {
        Ok(()) => Ok(()),
        Err(error) => Err(FullUnitError::ReportPath(error)),
    }
}

#[verifier::prophetic]
spec fn full_unit_rows_result<'a, R: Fn(&'a str) -> Result<(), String>>(
    rows: Seq<(String, Unit)>, relative: R, out: Result<(), (&'a String, FullUnitError)>,
) -> bool {
    match out {
        Ok(()) => forall|i: int| 0 <= i < rows.len() ==>
            full_unit_row_result((#[trigger] rows[i]).0, rows[i].1, relative, Ok(())),
        Err((id, failure)) => exists|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).0 == *id
            && full_unit_row_result(rows[i].0, rows[i].1, relative, Err(failure))
            && (forall|j: int| 0 <= j < i ==>
                full_unit_row_result((#[trigger] rows[j]).0, rows[j].1, relative, Ok(()))),
    }
}

/// Validate the decoded registrations in ascending key order, without looking past a rejection.
fn admit_full_unit_rows<'a, R: Fn(&'a str) -> Result<(), String>>(
    units: &'a BTreeMap<String, Unit>, relative: R,
) -> (out: Result<(), (&'a String, FullUnitError)>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_wf(units),
        forall|path: &'a str| relative.requires((path,)),
    ensures exists|rows: Seq<(String, Unit)>|
        rows.to_set() == units@.kv_pairs()
        && (forall|i: int, j: int| #![trigger rows[i], rows[j]]
            0 <= i < j < rows.len() ==> rows[i].0.cmp_spec(&rows[j].0) is Less)
        && #[trigger] full_unit_rows_result(rows, relative, out),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let mut iter = units.iter();
    let ghost items = iter.remaining();
    let ghost rows = items.unref();
    let ghost keys = rows.map(|i: int, row: (String, Unit)| row.0);
    proof {
        assert(keys =~= items.map_values(|row: (&String, &Unit)| *row.0));
        vstd::std_specs::btree::axiom_increasing_seq_meaning(keys);
        assert forall|i: int, j: int| #![trigger rows[i], rows[j]]
            0 <= i < j < rows.len() implies rows[i].0.cmp_spec(&rows[j].0) is Less by {
            assert(keys[i].cmp_spec(&keys[j]) is Less);
        }
    }
    let ghost mut consumed = 0int;
    loop
        invariant
            iter.remaining() == items.skip(consumed), rows == items.unref(),
            0 <= consumed <= rows.len(), rows.to_set() == units@.kv_pairs(),
            forall|i: int, j: int| #![trigger rows[i], rows[j]]
                0 <= i < j < rows.len() ==> rows[i].0.cmp_spec(&rows[j].0) is Less,
            forall|path: &'a str| relative.requires((path,)),
            forall|i: int| 0 <= i < consumed ==>
                full_unit_row_result((#[trigger] rows[i]).0, rows[i].1, relative, Ok(())),
        decreases rows.len() - consumed,
    {
        let Some((id, unit)) = iter.next() else {
            assert(consumed == rows.len());
            assert(full_unit_rows_result(rows, relative, Ok(())));
            return Ok(());
        };
        assert(*id == rows[consumed].0 && *unit == rows[consumed].1);
        match admit_full_unit_row(id, unit, &relative) {
            Ok(()) => {}
            Err(error) => {
                let out = Err((id, error));
                assert(full_unit_row_result(rows[consumed].0, rows[consumed].1, relative, Err(error)));
                assert(full_unit_rows_result(rows, relative, out));
                return out;
            }
        }
        proof {
            items.lemma_seq_skip_skip(consumed);
            let prior = consumed;
            consumed = prior + 1;
            assert(iter.remaining() =~= items.skip(consumed));
            assert forall|i: int| 0 <= i < consumed implies
                full_unit_row_result((#[trigger] rows[i]).0, rows[i].1, relative, Ok(())) by {
                if i < prior {
                    assert(full_unit_row_result(rows[i].0, rows[i].1, relative, Ok(())));
                } else {
                    assert(i == prior);
                }
            }
        }
    }
}

fn admit_report_schema(schema: &str) -> (out: Result<(), String>)
    ensures if schema@ == PROFILE@ { out is Ok } else {
        out is Err && out->Err_0@ == "unit/collect selection requires chrono-ci-check/v3"@
    },
{
    if identifiers::equal_text(schema, PROFILE) {
        Ok(())
    } else {
        Err("unit/collect selection requires chrono-ci-check/v3".to_string())
    }
}

/// Decode the complete unit map before selecting a report from it.
fn unit_scope_report<D, I, R>(schema: &str, unit: &String, decode: D, invalid: I, relative: R)
    -> (out: Result<String, String>)
    where
        D: FnOnce() -> Result<BTreeMap<String, Unit>, String>,
        I: FnOnce(&String) -> String,
        R: FnOnce(&str) -> Result<(), String>,
    requires
        vstd::laws_cmp::obeys_cmp::<String>(),
        invalid.requires((unit,)),
        decode.requires(()),
        forall|units: BTreeMap<String, Unit>|
            #[trigger] decode.ensures((), Ok(units)) ==> btree_map_inv(&units),
        forall|path: &str| relative.requires((path,)),
    ensures if schema@ != PROFILE@ {
        out is Err && out->Err_0@ == "unit/collect selection requires chrono-ci-check/v3"@
    } else if !identifiers::identifier(vstd::utf8::encode_utf8(unit@)) {
        out is Err && invalid.ensures((unit,), out->Err_0)
    } else {
        exists|decoded: Result<BTreeMap<String, Unit>, String>|
            #[trigger] decode.ensures((), decoded) && match decoded {
                Err(error) => out == Err::<String, String>(error),
                Ok(units) => if !units.deep_view().contains_key(unit@) {
                    out is Err && out->Err_0@ == "unregistered CI unit"@
                } else {
                    let path = units.deep_view()[unit@].1;
                    exists|text: &str, checked: Result<(), String>, admitted: Result<(), String>|
                        text@ == path && relative.ensures((text,), checked)
                        && #[trigger] artifact_result(text, checked, admitted)
                        && match admitted {
                            Err(error) => out == Err::<String, String>(error),
                            Ok(()) => out is Ok && out->Ok_0@ == path,
                        }
                },
            }
    },
{
    admit_report_schema(schema)?;
    broadcast use vstd::std_specs::btree::lemma_btree_map_get_ensures_if_obeys_cmp_deep_eq;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    if admit_id(unit.as_str()).is_err() {
        return Err(invalid(unit));
    }
    let decoded = decode();
    assert(decode.ensures((), decoded));
    let units = decoded?;
    let Some(row) = units.get::<String>(unit) else {
        return Err("unregistered CI unit".to_string());
    };
    let path = row.report_path.as_str();
    assert(path@ == units.deep_view()[unit@].1);
    let checked = relative(path);
    assert(relative.ensures((path,), checked));
    let admitted = admit_artifact(path, checked);
    assert(artifact_result(path, checked, admitted));
    admitted?;
    Ok(row.report_path.clone())
}

/// Stop at the first invalid field. Validate the manifest only after the entire stream succeeds.
fn collect_scope_report<'a, I, D, N, C>(
    schema: &str, manifest: &'a str, report: &'a str, read: D, next: N, check: C,
    #[cfg(verus_keep_ghost)] Ghost(remaining): Ghost<spec_fn(I) -> Seq<Option<&'a str>>>,
) -> (out: Result<String, String>)
    where
        D: FnOnce() -> Option<(I, usize)>,
        N: Fn(I) -> (I, Option<&'a str>),
        C: FnOnce(&'a str, &'a str, Vec<String>) -> Result<(), String>,
    requires
        read.requires(()),
        forall|start: I, len: usize| #[trigger] read.ensures((), Some((start, len)))
            ==> remaining(start).len() == len,
        forall|cursor: I| remaining(cursor).len() > 0 ==> #[trigger] next.requires((cursor,)),
        forall|cursor: I, tail: I, path: Option<&'a str>|
            #[trigger] next.ensures((cursor,), (tail, path)) && remaining(cursor).len() > 0
            ==> path == remaining(cursor)[0] && remaining(tail) == remaining(cursor).skip(1),
        forall|paths: Vec<String>| check.requires((manifest, report, paths)),
    ensures if schema@ != PROFILE@ {
        out is Err && out->Err_0@ == "unit/collect selection requires chrono-ci-check/v3"@
    } else { exists|observed: Option<(I, usize)>|
        #[trigger] read.ensures((), observed) && match observed {
            None => out is Err && out->Err_0@ == "unit definitions"@,
            Some((start, len)) => {
                let fields = remaining(start);
                if exists|i: int| 0 <= i < len && (#[trigger] fields[i]) is None {
                    out is Err && out->Err_0@ == "unit report path"@
                } else {
                    exists|paths: Vec<String>, checked: Result<(), String>|
                        paths.len() == len
                        && (forall|i: int| 0 <= i < paths.len() ==> (#[trigger] paths@[i])@
                            == fields[i]->Some_0@)
                        && #[trigger] check.ensures((manifest, report, paths), checked)
                        && match checked {
                            Err(error) => out == Err::<String, String>(error),
                            Ok(()) => out is Ok && out->Ok_0@ == report@,
                        }
                }
            },
        } },
{
    admit_report_schema(schema)?;
    let observed = read();
    assert(read.ensures((), observed));
    let Some((mut cursor, len)) = observed else {
        return Err("unit definitions".to_string());
    };
    let ghost start = cursor;
    let ghost fields = remaining(start);
    let mut paths: Vec<String> = Vec::new();
    let mut i = 0;
    while i < len
        invariant
            schema@ == PROFILE@, i <= len, paths.len() == i,
            read.ensures((), Some((start, len))), fields == remaining(start), fields.len() == len,
            remaining(cursor) == fields.skip(i as int),
            forall|state: I| remaining(state).len() > 0 ==> #[trigger] next.requires((state,)),
            forall|state: I, tail: I, path: Option<&'a str>|
                #[trigger] next.ensures((state,), (tail, path)) && remaining(state).len() > 0
                ==> path == remaining(state)[0] && remaining(tail) == remaining(state).skip(1),
            forall|paths: Vec<String>| check.requires((manifest, report, paths)),
            forall|j: int| 0 <= j < i ==> (#[trigger] fields[j]) is Some,
            forall|j: int| 0 <= j < i ==> (#[trigger] paths@[j])@ == fields[j]->Some_0@,
        decreases len - i,
    {
        let before = cursor;
        let (tail, field) = next(before);
        assert(next.ensures((before,), (tail, field)));
        assert(field == fields[i as int]);
        let Some(path) = field else {
            return Err("unit report path".to_string());
        };
        let ghost previous = paths@;
        paths.push(path.to_string());
        assert forall|j: int| 0 <= j <= i implies
            (#[trigger] paths@[j])@ == fields[j]->Some_0@ by {
            if j < i {
                assert(paths@[j] == previous[j]);
            }
        }
        proof {
            fields.lemma_seq_skip_skip(i as int);
        }
        cursor = tail;
        i += 1;
    }
    let checked = check(manifest, report, paths);
    assert(check.ensures((manifest, report, paths), checked));
    checked?;
    Ok(report.to_string())
}

}

#[cfg(not(verus_keep_ghost))]
impl Scope {
    // verus-boundary 3915267d64e20b8a62651b6d3c81deee96fbdec9e3481a4d8922772b8d4008b2 Decode the integer schema version in the JSON profile for profile_argv.
    pub fn contract_argv(&self, profile: &serde_json::Value) -> Vec<String> {
        self.profile_argv(profile["schema_version"].as_i64())
    }

    // verus-boundary 5d19f6b2757cc466ea241d4743e7b05330a528489fe404b874e6cc554d37ac31 Bind the verified Scope branches to full JSON unit decoding or ordered borrowed paths, and supply the native path checks.
    pub fn report_path(&self, c: &CheckConfig) -> Result<String, String> {
        self.dispatch_report_path(
            |unit| {
                unit_scope_report(
                    &c.schema,
                    unit,
                    || serde_json::from_value(c.policy["units"].clone()).map_err(|e| e.to_string()),
                    |bad| invalid_id(bad),
                    relative_path,
                )
            },
            |manifest| {
                collect_scope_report(
                    &c.schema,
                    manifest,
                    &c.report_path,
                    || {
                        c.policy["units"]
                            .as_object()
                            .map(|units| (units.values(), units.len()))
                    },
                    |mut rows| {
                        let path = rows.next().and_then(|row| row["report_path"].as_str());
                        (rows, path)
                    },
                    |manifest, report, paths| validate_collection_paths(manifest, report, &paths),
                )
            },
        )
    }
}

/// Read a state artifact under its lease, probing one extra byte when representable.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 34477c2119118cbb0a1a145140a492b87857e7a3150c1000b92ec05bd303a1db Hold the state reader lease and pass the resolved file metadata, caller's limit and path to bounded_input.
pub fn read_bounded(root: &std::path::Path, path: &str, limit: u64) -> Result<Vec<u8>, String> {
    use crate::retained_artifacts::retention_command::{bounded_input, read_file};
    artifact_path(path)?;
    let _input = crate::retained_artifacts::retention::read_guard(root, path)?;
    let resolved = crate::no_symlink_parents(root, path)?;
    let meta = std::fs::symlink_metadata(&resolved).map_err(|e| e.to_string())?;
    bounded_input(
        meta.is_file(),
        meta.len(),
        limit,
        ("bounded collection input rejected: ", path),
        ("bounded collection input exceeds limit: ", path),
        |max| read_file(&resolved, max),
    )
}
