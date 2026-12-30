//! Compare the two authenticated endpoint identities before any coverage work.
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
#[path = "../../runner/src/source_coverage.rs"]
mod policy;
#[cfg(not(verus_keep_ghost))]
use chrono_harness::source_coverage as policy;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, vpanic as panic};

#[cfg(verus_keep_ghost)]
use policy::{canonical_request, wire_contract};

#[cfg(verus_keep_ghost)]
verus! {
fn adoption_excludes_previous_and_historical_inputs() {
    let prior = policy::adoption_gate(true, true, true, Some(true));
    let unbound = policy::adoption_gate(false, true, false, Some(true));
    let loose = policy::adoption_gate(false, true, true, None);
    let valid = policy::adoption_gate(false, true, true, Some(true));
    assert(prior.is_err() && unbound.is_err() && loose.is_err() && valid.is_ok());
    let skip = || -> Result<bool, u8> requires false, { panic!() };
    let old = policy::new_registry(true, true, true, true, skip);
    assert(old == Ok::<bool,u8>(false));
    let siblings = || -> (out: Result<bool,u8>) ensures out == Ok::<bool,u8>(true), { Ok(true) };
    let conflict = policy::new_registry(true, false, true, true, siblings);
    assert(conflict == Ok::<bool,u8>(false));
}

fn receipt_rejects_crossed_and_truncated_evidence() {
    use policy::native_source::*;
    let upper = object_size(true, 33554432);
    let excess = object_size(true, 33554433);
    let empty = object_size(true, 0);
    assert(upper && !excess && !empty);
    let truncated = execution_bounds(Some(1), 1, Some(16), 16, 17, 0, false, false);
    let signaled = execution_bounds(Some(1), 1, Some(16), 16, 0, 0, true, false);
    assert(!truncated && !signaled);
    let no_calls = python_report(1, 0, true, true);
    let many = python_report(2, 1, true, true);
    let one = python_report(1, 1, true, true);
    assert(!no_calls && !many && one);
    let crossed = compilation(Language::Python, Some(7u8), false, false);
    let missing = compilation(Language::Import, Some(7u8), true, false);
    let valid = compilation(Language::Import, Some(7u8), true, true);
    assert(crossed.is_err() && missing.is_err() && valid == Ok::<Option<u8>,&str>(Some(7)));
    let skip = || -> bool requires false, { panic!() };
    let changed = object_matches(3, 4, skip);
    assert(!changed);
}

fn endpoint_substitutions_are_single_pass_and_flags_select_their_values() {
    use wire_contract::{InvocationBase, binding_args, invocation_path};
    let empty = binding_args(&[], "left", "right");
    assert(empty.len() == 0);
    let template = vec!["runner".to_string(), "--config".to_string(), "{base}".to_string(),
        "--context".to_string(), "{candidate}".to_string(), "x{base}".to_string()];
    let args = binding_args(template.as_slice(), "{candidate}", "--config");
    assert(args.len() == 6 && args@[0]@ == "runner"@ && args@[2]@ == "{candidate}"@
        && args@[4]@ == "--config"@ && args@[5]@ == "x{base}"@);
    let program = invocation_path(0, args.as_slice());
    let flag = invocation_path(1, args.as_slice());
    let config = invocation_path(2, args.as_slice());
    let context = invocation_path(4, args.as_slice());
    let expanded = invocation_path(5, args.as_slice());
    assert(program == Some(InvocationBase::Cwd) && flag.is_none());
    assert(config == Some(InvocationBase::Cwd) && context == Some(InvocationBase::Root));
    assert(expanded == Some(InvocationBase::Cwd));
}

fn transport_preserves_failure_and_skips_unneeded_operations() {
    use wire_contract::*;
    let no_probe = || -> Result<u8,u8> requires false, { panic!() };
    let local = version_probe(false, no_probe);
    assert(local == Ok::<Option<u8>,u8>(None));
    let validate = || -> (v: Result<(),u8>) ensures v == Err::<(),u8>(19), { Err(19) };
    let skip_admission = |v: Result<(),u8>| -> Result<u8,u8> requires false, { panic!() };
    let skip = || -> Result<u8,u8> requires false, { panic!() };
    let sealed = || -> Result<u8,u8> requires false, { panic!() };
    let rejected = evaluate(Delivery::Inherited, validate, skip_admission, skip, sealed);
    assert(rejected == Err::<u8,u8>(19));
    let bad = installation_receipt(true, false, true, true, true, true, true, true,
        true, true, true, true);
    assert(!bad);
    let decoder = || -> Result<u8,u8> requires false, { panic!() };
    let detail = |e: u8| -> u8 { e };
    let prior = response_result(Some(5), decoder, detail);
    assert(prior == Err::<u8,u8>(5));
}

fn incomplete_native_execution_cannot_pass() {
    let case_1 = policy::native_source::complete_execution(0, false, true, true, true);
    assert(case_1);
    let case_2 = policy::native_source::complete_execution(1, false, true, true, true);
    assert(!case_2);
    let case_3 = policy::native_source::complete_execution(0, true, true, true, true);
    assert(!case_3);
    let case_4 = policy::native_source::complete_execution(0, false, false, true, true);
    assert(!case_4);
    let case_5 = policy::native_source::complete_execution(0, false, true, false, true);
    assert(!case_5);
    let case_6 = policy::native_source::complete_execution(0, false, true, true, false);
    assert(!case_6);
}

fn v1_projection_edges_and_retained_identity(recorded: &String, matching: String, other: String, error: String)
    requires recorded@ == matching@, recorded@ != other@,
{
    let lower = canonical_request::direct_integer(-9_007_199_254_740_992);
    let upper = canonical_request::direct_integer(9_007_199_254_740_992);
    let below = canonical_request::direct_integer(-9_007_199_254_740_993);
    let above = canonical_request::direct_integer(9_007_199_254_740_993);
    assert(lower && upper && !below && !above);
    let same = wire_contract::check_request_identity(recorded, Ok(matching));
    assert(same.is_ok());
    let different = wire_contract::check_request_identity(recorded, Ok(other));
    assert(different.is_err());
    let ghost expected = error@;
    let failure = wire_contract::check_request_identity(recorded, Err(error));
    match failure { Err(text) => assert(text@ == expected), Ok(()) => assert(false) }
}

fn empty_paths_skip_the_whole_read() {
    let paths = Vec::<String>::new();
    let never = || -> Result<u8, u8> requires false, { panic!() };
    let empty = policy::source_endpoints::with_selected_paths(&paths, 41, never);
    assert(empty == Ok::<u8, u8>(41));

    let paths = vec!["src/lib.rs".to_string()];
    let fail = || -> (result: Result<u8, u8>) ensures result == Err::<u8, u8>(73), { Err(73) };
    let error = policy::source_endpoints::with_selected_paths(&paths, 41, fail);
    assert(error == Err::<u8, u8>(73));
}

fn reads_keep_the_previous_and_candidate_observations() {
    let read = |id: u8| -> (result: Result<u8, u8>)
        requires id == 1 || id == 2,
        ensures result == Ok::<u8, u8>(if id == 1 { 17 } else { 42 }),
    { Ok(if id == 1 { 17 } else { 42 }) };
    let both = policy::source_endpoints::read_endpoints(Some(1), 2, read);
    assert(both == Ok::<(Option<u8>, u8), u8>((Some(17), 42)));

    let only_candidate = |id: u8| -> (result: Result<u8, u8>)
        requires id == 2,
        ensures result == Ok::<u8, u8>(42),
    { Ok(42) };
    let initial = policy::source_endpoints::read_endpoints(None, 2, only_candidate);
    assert(initial == Ok::<(Option<u8>, u8), u8>((None, 42)));
}

fn earlier_read_failure_skips_the_candidate_and_each_error_is_forwarded() {
    let previous_fails = |id: u8| -> (result: Result<u8, u8>)
        requires id == 1,
        ensures result == Err::<u8, u8>(53),
    { Err(53) };
    let first = policy::source_endpoints::read_endpoints(Some(1), 2, previous_fails);
    assert(first == Err::<(Option<u8>, u8), u8>(53));

    let candidate_fails = |id: u8| -> (result: Result<u8, u8>)
        requires id == 1 || id == 2,
        ensures result == if id == 1 { Ok::<u8, u8>(17) } else { Err::<u8, u8>(67) },
    { if id == 1 { Ok(17) } else { Err(67) } };
    let second = policy::source_endpoints::read_endpoints(Some(1), 2, candidate_fails);
    assert(second == Err::<(Option<u8>, u8), u8>(67));
}

fn ineligible_prefetch_skips_acquisition_and_short_circuits_reuse() {
    proof {
        broadcast use {vstd::string::axiom_str_literal_len, vstd::string::axiom_str_literal_get_char};
        reveal_strlit("a"); reveal_strlit("b");
        assert("a"@[0] != "b"@[0]);
        assert("a"@ != "b"@);
    }
    let absent = policy::source_endpoints::prefetch_if_reusable(None, "b", never_reuse, never_prefetch);
    assert(absent == Ok::<(), u8>(()));

    let previous_miss = |oid: &str| -> (yes: bool)
        requires oid@ == "a"@,
        ensures !yes,
    { false };
    let previous = policy::source_endpoints::prefetch_if_reusable(
        Some(("a", 17)), "b", previous_miss, never_prefetch,
    );
    assert(previous == Ok::<(), u8>(()));

    let candidate_miss = |oid: &str| -> (yes: bool)
        ensures yes == (oid@ == "a"@),
    { oid.to_owned() == "a".to_owned() };
    let candidate = policy::source_endpoints::prefetch_if_reusable(
        Some(("a", 17)), "b", candidate_miss, never_prefetch,
    );
    assert(candidate == Ok::<(), u8>(()));
}

fn never_reuse(_oid: &str) -> bool
    requires false,
{
    panic!()
}

fn never_prefetch(_base: u8) -> Result<(), u8>
    requires false,
{
    panic!()
}

fn eligible_prefetch_uses_the_observed_previous_endpoint_and_preserves_the_error() {
    let reuse = |_oid: &str| -> (yes: bool) ensures yes, { true };
    let original_failure = |base: u8| -> (out: Result<(), u8>)
        requires base == 17,
        ensures out == Err::<(), u8>(89),
    { Err(89) };
    let result = policy::source_endpoints::prefetch_if_reusable(
        Some(("a", 17)), "b", reuse, original_failure,
    );
    assert(result == Err::<(), u8>(89));
}
}

verus! {
fn expect(value: bool) requires value, { if !value { panic!(); } }

fn compare(previous: Option<&String>, candidate: &String, base: &String, head: &String) {
    let reply = policy::bind_request_endpoints(previous, candidate, base, head, || -> (value: u8) ensures value == 73u8 { 73u8 });
    let ok = matches!(reply, Ok(73));
    match previous {
        None => expect(!ok),
        Some(p) => expect(ok == (*p == *base && *head == *candidate)),
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn both_identities_are_required_before_reading() {
    let base = "a".to_string();
    let head = "b".to_string();
    compare(None, &head, &base, &head);
    compare(Some(&head), &head, &base, &head);
    compare(Some(&base), &base, &base, &head);
    compare(Some(&head), &base, &base, &head);
    compare(Some(&base), &head, &base, &head);
}
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn a_rejected_request_never_invokes_the_reader() {
    let base = String::from("base");
    let head = String::from("head");
    for (previous, candidate) in [
        (None, &head),
        (Some(&head), &head),
        (Some(&base), &base),
        (Some(&head), &base),
    ] {
        let result = policy::bind_request_endpoints(previous, candidate, &base, &head, || {
            panic!("rejected endpoints reached the reader")
        });
        assert_eq!(
            result,
            Err::<(), _>("E_GIT_FACTS: source coverage endpoints differ from request")
        );
    }
    let mut calls = 0;
    let result = policy::bind_request_endpoints(Some(&base), &head, &base, &head, || {
        calls += 1;
        Err::<(), _>("original reader failure")
    });
    assert_eq!(calls, 1);
    assert_eq!(result, Ok(Err("original reader failure")));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn adoption_only_recognizes_exact_unclassified_regular_blobs() {
    let eligible = |classified, rust, mode: &str, oid: &str| {
        policy::existing_at_adoption(classified, rust, "blob", "100644", "a", "blob", mode, oid)
    };
    assert!(eligible(false, false, "100644", "a"));
    assert!(!eligible(true, false, "100644", "a"));
    assert!(!eligible(false, true, "100644", "a"));
    assert!(!eligible(false, false, "100755", "a"));
    assert!(!eligible(false, false, "100644", "b"));
    for mode in ["120000", "160000", "040000"] {
        assert!(!policy::existing_at_adoption(
            false, false, "blob", mode, "a", "blob", mode, "a",
        ));
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn coverage_authenticates_persisted_wire_bytes_before_reading_git() {
    use chrono_harness::wire;
    use serde_json::{Value, json, value::RawValue};

    // This request ID was computed independently using RFC 8785's ECMAScript number
    // spelling and UTF-16 key order. Its observations retain the original JSON text.
    let stored = include_str!("fixtures/sealed-wire-request.json");
    let request: wire::Request = serde_json::from_str(stored).unwrap();
    request.validate().unwrap();
    let raw: &RawValue = serde_json::from_str(stored).unwrap();
    let canonical = request.canonical().unwrap();
    assert_eq!(wire::canonical(&raw).unwrap(), canonical);
    assert_eq!(wire::canonical(&request).unwrap(), canonical);

    let outer = json!({
        "previous": null,
        "candidate": {"commit": "b".repeat(40), "filemap": {}, "projects": {}, "artifacts": []},
        "affected": [], "scopes": [], "invocations": [],
        "git": {"mode": "request", "request": serde_json::from_str::<Value>(stored).unwrap()}
    });
    // With no outer base, the endpoint check must reject the authenticated request
    // before Git can be read. An incompatible request ID fails earlier in validation.
    let bytes = serde_json::to_vec(&outer).unwrap();
    assert_eq!(
        policy::serve(std::path::Path::new("."), bytes.as_slice(), Vec::new()).unwrap_err(),
        "E_GIT_FACTS: source coverage endpoints differ from request"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn raw_observation_objects_retain_their_wire_type() {
    use chrono_harness::wire;
    use serde_json::value::RawValue;

    let object: &RawValue =
        serde_json::from_str(r#"{"$serde_json::private::Number":"4.50"}"#).unwrap();
    let number: &RawValue = serde_json::from_str("4.50").unwrap();
    assert_eq!(
        wire::canonical(&[object]).unwrap(),
        br#"[{"$serde_json::private::Number":"4.50"}]"#
    );
    assert_eq!(wire::canonical(&[number]).unwrap(), b"[4.5]");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn generic_identity_preserves_typed_numbers_keys_and_errors() {
    use chrono_harness::wire::canonical;
    use serde::Serialize;
    use std::collections::BTreeMap;

    #[derive(Serialize)]
    enum Event {
        Limit(u128),
    }
    assert_eq!(
        canonical(&BTreeMap::from([(u64::MAX, Event::Limit(u128::MAX))])).unwrap(),
        br#"{"18446744073709552000":{"Limit":3.402823669209385e+38}}"#
    );
    assert_eq!(
        canonical(&[0.1_f32, f32::NAN]).unwrap(),
        b"[0.10000000149011612,null]"
    );
    assert!(canonical(&f64::INFINITY).is_err());
    assert!(canonical(&i128::MAX).is_err());
    assert_eq!(
        canonical(&Some(i128::MIN)).unwrap(),
        b"-1.7014118346046923e+38"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn native_python_evidence_uses_the_committed_source_and_requires_a_real_call() {
    use serde_json::Value;
    use std::{fs, process::Command};

    let directory = tempfile::tempdir().unwrap();
    let root = directory.path();
    let git = |args: &[&str]| {
        let output = Command::new("git")
            .args(args)
            .current_dir(root)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
    };
    let source = root.join("measured.py");
    let fixture = root.join("check_measured.py");
    let code = b"def answer():\n    return 42\n";
    let check = b"from unittest import TestCase\nfrom measured import answer\nclass Check(TestCase):\n    def test_answer(self): self.assertEqual(answer(), 42)\n";
    fs::write(&source, code).unwrap();
    fs::write(&fixture, check).unwrap();
    git(&["init", "--quiet"]);
    let commit = || {
        git(&["add", "measured.py", "check_measured.py"]);
        git(&[
            "-c",
            "user.name=Test",
            "-c",
            "user.email=test@example.invalid",
            "commit",
            "--quiet",
            "-m",
            "source",
        ]);
    };
    commit();
    let execute = || {
        Command::new(env!("CARGO_BIN_EXE_chrono-harness-test-cli"))
            .args([
                "native-source-v1",
                "python-unittest",
                "measured.py",
                "check_measured.py",
            ])
            .current_dir(root)
            .output()
            .unwrap()
    };
    fs::write(&source, b"def answer(): return 0\n").unwrap();
    let positive = execute();
    assert!(
        positive.status.success(),
        "{}",
        String::from_utf8_lossy(&positive.stderr)
    );
    let receipt: Value = serde_json::from_slice(&positive.stdout).unwrap();
    assert_eq!(receipt["source_sha256"], chrono_harness::sha256(code));
    assert_eq!(receipt["consumer_sha256"], chrono_harness::sha256(check));
    assert!(
        receipt["process"]["stdout"]
            .as_str()
            .unwrap()
            .contains("answer")
    );
    commit();
    assert!(!execute().status.success());
    fs::write(&source, code).unwrap();
    commit();
    assert!(execute().status.success());
    fs::write(&fixture,b"from unittest import TestCase\nclass Check(TestCase):\n    def test_no_call(self): pass\n").unwrap();
    commit();
    assert!(!execute().status.success());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn historical_registration_never_reads_siblings() {
    assert_eq!(
        policy::new_registry(true, true, true, true, || panic!()),
        Ok::<_, u8>(false)
    );
    assert_eq!(
        policy::new_registry(true, false, true, false, || panic!()),
        Ok::<_, u8>(true)
    );
    assert_eq!(
        policy::new_registry(true, false, true, true, || Err(17)),
        Err(17)
    );
    assert!(!policy::new_registration(false, "blob", "120000"));
    assert!(policy::new_registration(false, "blob", "100755"));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn adoption_requires_both_bindings_and_suppresses_only_initial_continuity() {
    assert!(!policy::adoption_policy(
        "chrono-ci-check/v3",
        "a",
        "a",
        "c",
        "other",
        "c"
    ));
    assert!(policy::adoption_policy(
        "chrono-ci-check/v3",
        "a",
        "a",
        "c",
        "c",
        "c"
    ));
    assert!(policy::continuity_inputs(true, || panic!()).is_empty());
    assert_eq!(
        policy::continuity_inputs(false, || vec!["a.rs".into()]),
        ["a.rs"]
    );
}
