//! Host contract for the deployed runner self-check workflow.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "../../../.chrono-harness/runner-check/src/policy.rs"]
mod checkout_policy;
#[cfg(verus_keep_ghost)]
use checkout_policy as policy;
#[cfg(verus_keep_ghost)]
#[path = "../../../.chrono-harness/runner-check/src/native.rs"]
mod native;
#[cfg(any(verus_keep_ghost, test))]
#[path = "../../../.chrono-harness/native-commands/src/main.rs"]
mod native_commands;
#[cfg(verus_keep_ghost)]
#[path = "../../../.chrono-harness/runner-check/src/roots.rs"]
mod roots;
#[cfg(verus_keep_ghost)]
#[path = "../../../.chrono-harness/runner-check/src/github.rs"]
mod runner_check_github;
#[cfg(verus_keep_ghost)]
#[path = "../../../.chrono-harness/runner-check/src/legacy.rs"]
mod runner_check_legacy;
#[cfg(verus_keep_ghost)]
#[path = "../../../.chrono-harness/runner-check/src/main.rs"]
mod runner_check_main;

#[cfg(not(verus_keep_ghost))]
#[path = "support/cargo_archive_case.rs"]
mod cargo_archive_case;

verus! {
fn deployed_workflow() -> &'static str { include_str!("../../../.github/workflows/check.yml") }

// The type-level lengths let strict Verus bind binary inputs through rustc dep-info.
fn byte_count<const BYTES: usize>() -> (size: usize)
    ensures size == BYTES,
{ BYTES }

fn deployed_cargo_sizes() -> [usize; 10] {
    [
        byte_count::<{ include_bytes!("../../../check.sh").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/runner-check/sources.json").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/maintenance/chrono-native-maintain-macos-aarch64").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/maintenance/chrono-native-maintain-linux-x86_64").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/runner-check/bin/macos-aarch64").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/runner-check/bin/linux-x86_64").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/runner-check/bin/linux-aarch64").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/native-commands/bin/macos-aarch64").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/native-commands/bin/linux-x86_64").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/native-commands/bin/linux-aarch64").len() }>(),
    ]
}

// The OS and process adapters execute natively. Keep their exact compiler inputs
// alongside the shared decision functions and the native command-boundary tests.
fn checkout_sources() -> [usize; 16] {
    [
        byte_count::<{ include_bytes!("../../../.chrono-harness/runner-check/src/main.rs").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/runner-check/src/github.rs").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/runner-check/src/native.rs").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/runner-check/src/roots.rs").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/runner-check/src/policy.rs").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/native-check.py").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/native-check.sh").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/maintain-linked.sh").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/ci/tests/maintain-linked.sh").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/test-native-check.py").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/runner-check/src/legacy.rs").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/native-commands/src/main.rs").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/native-commands/src/cases.rs").len() }>(),
        byte_count::<{ include_bytes!("../../../crates/runner-tests/tests/support/cargo_archive_case.rs").len() }>(),
        byte_count::<{ include_bytes!("../../../crates/runner-tests/tests/runner_check.rs").len() }>(),
        byte_count::<{ include_bytes!("../../../crates/runner-tests/tests/support/native_check_command.rs").len() }>(),
    ]
}

#[cfg(verus_keep_ghost)]
fn a_single_unknown_argument_does_not_start_the_native_pipeline(first: &str)
    requires first@ != "--native"@, first@ != "--maintain"@,
{
    let kind = checkout_policy::invocation(1, first, "");
    assert(kind is Usage);
}

#[cfg(verus_keep_ghost)]
fn byte_comparisons_reject_prefixes_and_use_the_first_complete_marker() {
    let names = vec![vec![255u8, 65u8]];
    let prefix = checkout_policy::requested_root(&names, &[255u8]);
    let exact = checkout_policy::requested_root(&names, &[255u8, 65u8]);
    let other = checkout_policy::same_bytes(&[65u8, 255u8], &[65u8, 254u8]);
    assert(!prefix && exact && !other);
    let head = checkout_policy::same_bytes(&[254u8, 65u8], &[255u8, 65u8]);
    let empty = checkout_policy::same_bytes(&[], &[]);
    assert(!head && empty);
    let version = vec![255u8, 45,97,108,112,104,97,46, 45,97,108,112,104,97,46];
    let first = checkout_policy::stable_version_end(&version);
    assert(version@.subrange(1, 8) =~= seq![45u8,97u8,108u8,112u8,104u8,97u8,46u8]);
    assert(!checkout_policy::alpha_at(version@, 0)) by {
        assert(version@.subrange(0, 7)[0] == 255u8);
    }
    assert(checkout_policy::alpha_at(version@, 1));
    assert(first == 1);
    let incomplete = checkout_policy::stable_version_end(&[45u8,97,108,112,104,97]);
    assert(incomplete == 6);
}

#[cfg(verus_keep_ghost)]
fn only_a_requested_first_source_is_an_original(first: String, dep: String, a: Vec<u8>, b: Vec<u8>)
    requires a@ == vstd::utf8::encode_utf8(first@), b@ == vstd::utf8::encode_utf8(dep@), a@ != b@,
{
    let mut proof = roots::Proof {
        package: "pkg".to_owned(), manifest: "Cargo.toml".to_owned(), sources: Vec::new(),
    };
    let empty = proof.selection(&[]);
    assert(empty is None);
    proof.sources.push(first);
    proof.sources.push(dep);
    let mut requests = vec![b];
    let skipped = proof.selection(&requests);
    assert(skipped is Some && !skipped->Some_0.1);
    requests.push(a);
    let selected = proof.selection(&requests);
    assert(requests@[1]@ == vstd::utf8::encode_utf8(proof.sources@[0]@));
    assert(selected is Some && selected->Some_0.1);
}

#[cfg(verus_keep_ghost)]
fn capture_preserves_cr_and_interior_lf_but_rejects_failed_output() {
    let captured = policy::captured(Ok::<(), u8>(()), vec![255u8, 10, 13, 10, 10]);
    assert(captured is Ok);
    assert(captured->Ok_0@ =~= seq![255u8, 10u8, 13u8]);
    let failed = policy::captured(Err(37u8), vec![65u8, 10]);
    assert(failed == Err::<Vec<u8>, u8>(37));
}

#[cfg(verus_keep_ghost)]
fn empty_setting_differs_from_a_missing_required_variable() {
    let present = policy::required_value(Some(0u8), || -> (e: u8) requires false, { 1u8 });
    let empty = policy::nonempty_value(Some(0u8), |v: &u8| -> (b: bool)
        ensures b == (*v == 0), { *v == 0 });
    let absent = policy::required_value(empty, || -> (e: u8) ensures e == 9, { 9u8 });
    assert(present == Ok::<u8, u8>(0) && absent == Err::<u8, u8>(9));
    let roots = native::proof_arguments(vec![1u8, 4, 4],
        |v: &u8| -> (b: bool) ensures b == (*v == 1), { *v == 1 });
    assert(roots.0 && roots.1@ =~= seq![4u8, 4u8]);
    let tools = native::test_tools(|name: &'static str| -> (r: Result<u8, u8>)
        requires name@ == "chrono-test-git"@,
        ensures r == Err::<u8, u8>(12), { Err(12u8) });
    assert(tools == Err::<(u8, u8), u8>(12));
}

#[cfg(verus_keep_ghost)]
fn failed_output_setup_never_starts_a_command_or_terminates_a_record() {
    let open = native::record_command(1u8, true, 62,
        |_: u8| -> (r: Result<u8, u8>) ensures r == Err::<u8, u8>(9), { Err(9u8) },
        |_: u8, _: usize| -> (r: Result<(), u8>) requires false, { Ok(()) });
    assert(open == Err::<(), u8>(9));
    let ordinary = native::record_command(7u8, false, 68,
        |_: u8| -> (r: Result<u8, u8>) requires false, { Ok(2u8) },
        |command: u8, line: usize| -> (r: Result<(), u8>)
            requires command == 7 && line == 68, ensures r is Ok, { Ok(()) });
    assert(ordinary is Ok);
    let failed = native::collect(true,
        |_: &'static str, _: bool, _: usize| -> (r: Result<(), u8>)
            ensures r == Err::<(), u8>(37), { Err(37u8) },
        || -> (r: Result<(), u8>) requires false, { Ok(()) });
    assert(failed == Err::<(), u8>(37));
    let field: &[u8] = &[10u8];
    let unopened = native::write_fields(Err::<u8, u8>(23), &[field],
        |_: &u8, _: &[u8]| -> (r: Result<(), u8>) requires false, { Ok(()) });
    assert(unopened == Err::<(), u8>(23));
    let fail = |_: &u8, _: &[u8]| -> (r: Result<(), u8>)
        ensures r == Err::<(), u8>(31), { Err(31u8) };
    let parts: &[&[u8]] = &[field];
    let failed_write = native::write_fields(Ok::<u8, u8>(1), parts, fail);
    assert(!fail.ensures((&1u8, parts@[0]), Ok::<(), u8>(())));
    assert(failed_write is Err);
    assert(failed_write == Err::<(), u8>(31));
}

#[cfg(verus_keep_ghost)]
fn path_search_uses_first_eligible_entry_and_skips_explicit_names() {
    let rows = [0u8, 7u8, 8u8];
    let visit = |n: &u8| -> (v: Option<u8>)
        ensures v == if *n == 0 { None } else { Some(*n) },
        { if *n == 0 { None } else { Some(*n) } };
    let selected = policy::first_result(&rows, visit);
    proof {
        assert(!visit.ensures((&rows@[1],), None));
        if selected is Some {
            let i = choose|i: int| 0 <= i < rows.len() &&
                #[trigger] visit.ensures((&rows@[i],), selected) &&
                forall|j: int| 0 <= j < i ==> #[trigger] visit.ensures((&rows@[j],), None);
            assert(i == 1);
        }
    }
    assert(selected == Some(7u8));
    let direct = policy::resolve_program(&[255u8, 47, 65],
        || -> (r: Option<u8>) ensures r == Some(3u8), { Some(3u8) },
        || -> (r: Option<u8>) requires false, { None });
    assert(direct == Some(3u8));
    let directory = policy::executable(Some((false, 0o755)));
    let inert = policy::executable(Some((true, 0o644)));
    let other = policy::executable(Some((true, 0o001)));
    assert((0o644u32 & 0o111u32) == 0u32) by(bit_vector);
    assert((0o001u32 & 0o111u32) == 1u32) by(bit_vector);
    assert(!directory && !inert && other);
}

#[cfg(verus_keep_ghost)]
fn launch_diagnostics_skip_path_for_missing_or_explicit_programs() {
    use native::CheckFailure;
    let skip = || -> (r: Option<u8>) requires false, { None };
    let render = |_: Option<u8>, _: &'static str| {};
    let missing = native::launch_failure(1u8, true, false, &[97u8], skip, render);
    let explicit = native::launch_failure(2u8, false, true, &[47u8, 97], skip, render);
    let denied = native::launch_failure(3u8, false, true, &[97u8],
        || -> (r: Option<u8>) ensures r == Some(4u8), { Some(4u8) }, render);
    let other = native::launch_failure(5u8, false, false, &[97u8], skip, render);
    assert(missing == CheckFailure::<u8>::Child(127));
    assert(explicit == CheckFailure::<u8>::Child(126) && denied == explicit);
    assert(other == CheckFailure::Io(5u8));
}

#[cfg(verus_keep_ghost)]
fn first_group_error_prevents_finish_and_empty_requests_skip_packing() {
    let rows = [0u8, 7u8, 8u8];
    let skip = || -> (r: Result<(), u8>) requires false, { Ok(()) };
    let check = |value: &u8| -> (r: Result<(), u8>)
            requires *value != 8,
            ensures r == if *value == 0 { Ok(()) } else { Err(*value) },
            { if *value == 0 { Ok(()) } else { Err(*value) } };
    let slice: &[u8] = &rows;
    assert(!check.ensures((&slice@[1],), Ok::<(), u8>(())));
    assert forall|i: int| 0 <= i < slice.len() && native::passed_before(slice, check, i)
        implies #[trigger] check.requires((&slice@[i],)) by {
        assert(i <= 1);
    }
    assert(!native::passed_before(slice, check, 3));
    let failed = native::check_group(slice, check, skip);
    proof {
        let i = choose|i: int| 0 <= i < slice.len()
            && native::passed_before(slice, check, i)
            && #[trigger] check.ensures((&slice@[i],), Err::<(), u8>(failed->Err_0));
        assert(i <= 1);
        assert(check.requires((&slice@[i],)));
    }
    assert(failed == Err::<(), u8>(7));
    let empty = native::pack_requested(0, skip);
    let requested = native::pack_requested(1,
        || -> (r: Result<(), u8>) ensures r == Err::<(), u8>(19), { Err(19u8) });
    assert(empty is Ok && requested == Err::<(), u8>(19));
}

#[cfg(verus_keep_ghost)]
fn native_preflight_keeps_the_first_failure() {
    let fixture = || -> (r: Result<(), u8>) ensures r == Err::<(), u8>(14), { Err(14u8) };
    let fmt = || -> (r: Result<(), u8>) ensures r == Err::<(), u8>(15), { Err(15u8) };
    let build = || -> (r: Result<(), u8>) ensures r == Err::<(), u8>(16), { Err(16u8) };
    let ok = || -> (r: Result<(), u8>) ensures r is Ok, { Ok(()) };
    let skip = || -> (r: Result<(), u8>) requires false, { Ok(()) };
    let first = native::preflight(true, fixture, skip, skip);
    let second = native::preflight(true, ok, fmt, skip);
    let current = native::preflight(false, skip, fmt, skip);
    let last = native::preflight(false, skip, ok, build);
    let all = native::preflight(true, ok, ok, ok);
    assert(first == Err::<(), u8>(14));
    assert(second == Err::<(), u8>(15) && current == second);
    assert(last == Err::<(), u8>(16) && all is Ok);
}

#[cfg(verus_keep_ghost)]
fn mock_path_needs_a_new_directory_and_both_named_links() {
    let skip = |_: &'static str| -> (r: Result<(), u8>) requires false, { Ok(()) };
    let inactive = || -> (r: u8) requires false, { 0u8 };
    let exists = native::install_mocks(Err(17u8), skip, skip, inactive);
    assert(exists == Err::<u8, u8>(17));
    let first = native::install_mocks(Ok(()),
        |name: &'static str| -> (r: Result<(), u8>)
            requires name@ == "git"@, ensures r == Err::<(), u8>(18), { Err(18u8) },
        skip, inactive);
    assert(first == Err::<u8, u8>(18));
    let git = |name: &'static str| -> (r: Result<(), u8>)
        requires name@ == "git"@, ensures r is Ok, { Ok(()) };
    let second = native::install_mocks(Ok(()), git,
        |name: &'static str| -> (r: Result<(), u8>)
            requires name@ == "chrono-diagnostics"@, ensures r == Err::<(), u8>(19), { Err(19u8) },
        inactive);
    assert(second == Err::<u8, u8>(19));
    let active = native::install_mocks(Ok(()), git,
        |name: &'static str| -> (r: Result<(), u8>)
            requires name@ == "chrono-diagnostics"@, ensures r is Ok, { Ok(()) },
        || -> (path: u8) ensures path == 20, { 20u8 });
    assert(active == Ok::<u8, u8>(20));
}

#[cfg(verus_keep_ghost)]
fn native_stages_stop_at_the_first_error_and_keep_the_installed_environment() {
    let skip = |_: u8| -> (r: Result<u8, u8>) requires false, { Ok(0u8) };
    let no_test = |_: &u8| -> (r: Result<(), u8>) requires false, { Ok(()) };
    let no_verify = |_: u8| -> (r: Result<(), u8>) requires false, { Ok(()) };
    let preflight = native::run(Err(16u8),
        || -> (r: Result<u8, u8>) requires false, { Ok(0u8) }, skip, skip, no_test, no_verify);
    assert(preflight == Err::<(), u8>(16));
    let missing = native::run(Ok(()),
        || -> (r: Result<u8, u8>) ensures r == Err::<u8, u8>(1), { Err(1u8) },
        skip, skip, no_test, no_verify);
    assert(missing == Err::<(), u8>(1));
    let tools = || -> (r: Result<u8, u8>) ensures r == Ok::<u8, u8>(2), { Ok(2u8) };
    let build_failed = native::run(Ok(()), tools,
        |t: u8| -> (r: Result<u8, u8>) requires t == 2, ensures r == Err::<u8, u8>(20), { Err(20u8) },
        skip, no_test, no_verify);
    assert(build_failed == Err::<(), u8>(20));
    let build = |t: u8| -> (r: Result<u8, u8>)
        requires t == 2, ensures r == Ok::<u8, u8>(3), { Ok(3u8) };
    let install_failed = native::run(Ok(()), tools, build,
        |b: u8| -> (r: Result<u8, u8>) requires b == 3, ensures r == Err::<u8, u8>(21), { Err(21u8) },
        no_test, no_verify);
    assert(install_failed == Err::<(), u8>(21));
    let install = |b: u8| -> (r: Result<u8, u8>)
        requires b == 3, ensures r == Ok::<u8, u8>(4), { Ok(4u8) };
    let test_failed = native::run(Ok(()), tools, build, install,
        |c: &u8| -> (r: Result<(), u8>) requires *c == 4, ensures r == Err::<(), u8>(25), { Err(25u8) },
        no_verify);
    assert(test_failed == Err::<(), u8>(25));
    let tests = |c: &u8| -> (r: Result<(), u8>) requires *c == 4, ensures r is Ok, { Ok(()) };
    let verify_failed = native::run(Ok(()), tools, build, install, tests,
        |c: u8| -> (r: Result<(), u8>) requires c == 4, ensures r == Err::<(), u8>(52), { Err(52u8) });
    assert(verify_failed == Err::<(), u8>(52));
    let passed = native::run(Ok(()), tools, build, install, tests,
        |c: u8| -> (r: Result<(), u8>) requires c == 4, ensures r is Ok, { Ok(()) });
    assert(passed is Ok);
}

#[cfg(verus_keep_ghost)]
fn failed_selection_and_verifier_commands_cannot_supply_proof_inputs() {
    let rejected = native::check_library(Err(32u8), vec![65u8, 10],
        |_: Vec<u8>| -> (r: Result<(), u8>) requires false, { Ok(()) });
    assert(rejected == Err::<(), u8>(32));
    let missing = native::run_verifier(Err(1u8),
        |_: &u8| -> (r: Result<(), u8>) requires false, { Ok(()) });
    assert(missing == Err::<u8, u8>(1));
    let failed = native::run_verifier(Ok(7u8),
        |tool: &u8| -> (r: Result<(), u8>) requires *tool == 7,
            ensures r == Err::<(), u8>(52), { Err(52u8) });
    assert(failed == Err::<u8, u8>(52));
    let tool = native::run_verifier(Ok::<u8, u8>(7u8),
        |tool: &u8| -> (r: Result<(), u8>) requires *tool == 7, ensures r is Ok, { Ok(()) });
    assert(tool == Ok::<u8, u8>(7));
}

#[cfg(verus_keep_ghost)]
fn collection_requires_the_read_registry_and_the_selected_verifier() {
    let skip = |_: u8, _: u8| -> (r: Result<(), u8>) requires false, { Ok(()) };
    let unreadable = native::verify_sources(Err(11u8),
        |_: &u8| -> (r: Result<u8, u8>) requires false, { Ok(0u8) }, skip);
    assert(unreadable == Err::<(), u8>(11));
    let failed = native::verify_sources(Ok(5u8),
        |s: &u8| -> (r: Result<u8, u8>) requires *s == 5,
            ensures r == Err::<u8, u8>(33), { Err(33u8) }, skip);
    assert(failed == Err::<(), u8>(33));
    let collected = native::verify_sources(Ok(5u8),
        |s: &u8| -> (r: Result<u8, u8>) requires *s == 5,
            ensures r == Ok::<u8, u8>(7), { Ok(7u8) },
        |s: u8, v: u8| -> (r: Result<(), u8>) requires s == 5 && v == 7,
            ensures r == Err::<(), u8>(62), { Err(62u8) });
    assert(collected == Err::<(), u8>(62));
}

#[cfg(verus_keep_ghost)]
fn native_launch_and_progress_preserve_the_first_error() {
    let skip = |_: u8| -> (r: Result<u8, u8>) requires false, { Ok(0u8) };
    let reject = |value: u8| -> (r: Result<u8, u8>)
        ensures r == Err::<u8, u8>(value), { Err(value) };
    let spawn = native::wait_after_spawn(Err(37u8), skip);
    let wait = native::wait_after_spawn(Ok(9u8), reject);
    let ordinary = policy::route_progress(false, 4u8, skip);
    let redirected = policy::route_progress(true, 5u8, reject);
    assert(spawn == Err::<u8, u8>(37) && wait == Err::<u8, u8>(9));
    assert(ordinary == Ok::<u8, u8>(4) && redirected == Err::<u8, u8>(5));
}

#[cfg(verus_keep_ghost)]
fn native_completion_distinguishes_child_status_and_io() {
    use native::CheckFailure;
    let silent = |_: u8| requires false, {};
    let ok = native::native_status(Ok(()), silent);
    let child = native::native_status(Err(CheckFailure::Child(37)), silent);
    let io = native::native_status(Err(CheckFailure::Io(17u8)), |e: u8| requires e == 17, {});
    assert(ok == 0 && child == 37 && io == 1);
    let missing = runner_check_main::exec_failure_code(true);
    let denied = runner_check_main::exec_failure_code(false);
    assert(missing == 127 && denied == 126);
}

#[cfg(verus_keep_ghost)]
fn original_collection_stops_at_the_first_failure() {
    let append = || -> (r: Result<(), u8>) ensures r == Err::<(), u8>(19), { Err(19u8) };
    let failed = native::collect(true,
        |_: &'static str, _: bool, _: usize| -> (r: Result<(), u8>)
            ensures r == Err::<(), u8>(37), { Err(37u8) }, append);
    assert(failed == Err::<(), u8>(37));
    let success = |_: &'static str, _: bool, _: usize| -> (r: Result<(), u8>)
        ensures r is Ok, { Ok(()) };
    let write_failed = native::collect(true, success, append);
    assert(write_failed == Err::<(), u8>(19));
    let ordinary = native::collect(false, success, append);
    assert(ordinary is Ok);
}

#[cfg(verus_keep_ghost)]
fn native_dispatch_preserves_arguments_and_rejects_incomplete_maintenance() {
    use native_commands::{Action, dispatch};
    let list = dispatch::<u8>("--legacy-list", None, None);
    assert(list == Action::<u8>::List);
    let extra = dispatch("--legacy-list", Some(5u8), None);
    assert(extra == Action::<u8>::Usage);
    let case = dispatch("--legacy-case", Some(7u8), None);
    assert(case == Action::Case(7u8));
    let dev = dispatch("development", Some(4u8), Some(9u8));
    assert(dev == Action::Development(4u8));
    let invalid = dispatch("maintain", Some(3u8), None);
    assert(invalid == Action::<u8>::Usage);
    let valid = dispatch("maintain", Some(3u8), Some(8u8));
    assert(valid == Action::Maintain(3u8, 8u8));
}

#[cfg(verus_keep_ghost)]
fn native_execution_short_circuits_and_preserves_status() {
    use native_commands::{Action, entry, execute};
    let intercepted = entry(Some(37u8), || -> (n: u8) requires false, { 0u8 });
    assert(intercepted == 37);
    let ordinary = entry(None, || -> (n: u8) ensures n == 19, { 19u8 });
    assert(ordinary == 19);

    let list = || requires false, { };
    let case = |_: u8| -> (n: u8) requires false, { 0u8 };
    let unread = |_: &'static str| -> (v: Option<u8>) requires false, { None };
    let skip = |_: u8, _: &'static str, _: &'static str, _: &'static str, _: Option<u8>|
        -> (r: Result<(), u8>) requires false, { Ok(()) };
    let failed = |root: &u8| -> (e: Option<u8>)
        requires *root == 4, ensures e == Some(9u8), { Some(9u8) };
    let maintain = |root: u8, seconds: u8, program: &'static str| -> (r: Result<u8, u8>)
        requires root == 7 && seconds == 60 && program@ == "git"@,
        ensures r == Ok::<u8, u8>(37), { Ok(37u8) };
    let report = |_: &'static str, _: u8| { };
    let code = |v: u8| -> (n: u8) ensures n == v, { v };
    let denied = execute(Action::Development(4u8), list, case, failed, unread, skip, maintain, report, code);
    assert(denied == 1);
    let kept = execute(Action::Maintain(7u8, 60u8), list, case, failed, unread, skip, maintain, report, code);
    assert(kept == 37);
}

#[cfg(verus_keep_ghost)]
fn archive_frames_keep_selection_and_path_errors_distinct() {
    use runner_check_legacy::archive_frame;
    let selection = archive_frame("Cargo proof root selection differs from its registration", false);
    assert(selection == Some((102usize, 8usize)));
    let path = archive_frame("{}", true);
    assert(path == Some((97usize, 8usize)));
    let other = archive_frame("{}", false);
    assert(other is None);
}

#[cfg(verus_keep_ghost)]
fn unmanaged_bootstrap_paths_stop_before_following_the_target() {
    use runner_check_main::{native_dispatch, LinkError};
    let yes = || -> (b: bool) ensures b, { true };
    let no = || -> (b: bool) ensures !b, { false };
    let skip = || -> (b: bool) requires false, { false };
    let missing = native_dispatch(None::<(u8, bool)>, skip, skip, skip);
    let relative = native_dispatch(Some((3u8, false)), skip, skip, skip);
    let parent = native_dispatch(Some((4u8, true)), yes, skip, skip);
    let ordinary = native_dispatch(Some((4u8, true)), no, yes, no);
    let vacant = native_dispatch(Some((4u8, true)), no, no, skip);
    let managed = native_dispatch(Some((5u8, true)), no, yes, yes);
    assert(missing == Err::<u8, LinkError>(LinkError::Missing));
    assert(relative == Err::<u8, LinkError>(LinkError::Relative));
    assert(parent == Err::<u8, LinkError>(LinkError::Unmanaged) && parent == ordinary);
    assert(vacant == Ok::<u8, LinkError>(4) && managed == Ok::<u8, LinkError>(5));
}

#[cfg(verus_keep_ghost)]
fn only_the_matching_or_published_link_can_start() {
    use runner_check_main::activate_link;
    let same = |a: &u8, b: &u8| -> (v: bool) ensures v == (*a == *b), { *a == *b };
    let no_publish = |_: u8| -> (r: Result<(), u8>) requires false, { Ok(()) };
    let no_launch = || -> (r: u8) requires false, { 0u8 };
    let launch = || -> (r: u8) ensures r == 37, { 37u8 };
    let reused = activate_link(4u8, Some(4u8), same,
        |_: u8| -> (r: Result<u8, u8>) requires false, { Ok(1u8) }, no_publish, launch);
    assert(reused == Ok::<u8, u8>(37));
    let unavailable = activate_link(4u8, None,
        |_: &u8, _: &u8| -> (b: bool) requires false, { false },
        |path: u8| -> (r: Result<u8, u8>) requires path == 4,
            ensures r == Err::<u8, u8>(9), { Err(9u8) }, no_publish, no_launch);
    assert(unavailable == Err::<u8, u8>(9));
    let stage = |path: u8| -> (r: Result<u8, u8>) requires path == 4,
        ensures r == Ok::<u8, u8>(8), { Ok(8u8) };
    let denied = activate_link(4u8, Some(2u8), same, stage,
        |link: u8| -> (r: Result<(), u8>) requires link == 8,
            ensures r == Err::<(), u8>(10), { Err(10u8) }, no_launch);
    assert(denied == Err::<u8, u8>(10));
    let replaced = activate_link(4u8, Some(2u8), same, stage,
        |link: u8| -> (r: Result<(), u8>) requires link == 8, ensures r is Ok, { Ok(()) }, launch);
    assert(replaced == Ok::<u8, u8>(37));
}

#[cfg(verus_keep_ghost)]
fn scoped_lookup_and_link_errors_keep_the_platform_result() {
    use runner_check_main::{scoped, scoped_tool};
    let explicit = scoped(Some(8u8), || -> (v: Option<u8>) requires false, { None }, 1u8);
    let missing = scoped(None, || -> (v: Option<u8>) ensures v is None, { None }, 1u8);
    let found = scoped(None, || -> (v: Option<u8>) ensures v == Some(7u8), { Some(7u8) }, 1u8);
    assert(explicit == Ok::<u8, u8>(8) && missing == Err::<u8, u8>(1));
    assert(found == Ok::<u8, u8>(7));
    let empty = scoped_tool(None,
        || -> (r: Result<(), u8>) ensures r == Err::<(), u8>(37), { Err(37u8) },
        |_: u8| -> (r: Result<(), u8>) requires false, { Ok(()) });
    let ordinary = scoped_tool(Some(8u8),
        || -> (r: Result<(), u8>) requires false, { Ok(()) },
        |v: u8| -> (r: Result<(), u8>) requires v == 8, ensures r is Ok, { Ok(()) });
    assert(empty == Err::<(), u8>(37) && ordinary is Ok);
}

#[cfg(verus_keep_ghost)]
fn checkout_keeps_revisions_and_the_complete_proof_request() {
    use runner_check_main::{run, checkout, Entry, Checkout};
    let invalid = run("--github-job", vec![1u8, 2]);
    assert(invalid is InvalidJob);
    let valid = run("--github-job", vec![7u8]);
    assert(valid == Entry::Github(7u8));
    let args: &[u8] = &[0u8, 1, 2, 255];
    let scoped = checkout(args, "--scoped", "");
    let proofs = checkout(args, "--cargo-verus-roots", "");
    let private = checkout(&[1u8], "--in-native-scratch", "");
    assert(scoped == Checkout::Scoped(&1u8, &2u8, &255u8));
    assert(proofs == Checkout::Native(args));
    assert(private is Usage);
}

#[cfg(verus_keep_ghost)]
fn maintenance_keeps_the_first_status_and_development_keeps_the_line() {
    use runner_check_main::{maintain, development_line, complete};
    let skip = || -> (r: u8) requires false, { 0u8 };
    let failed = maintain(Err(37u8), || -> (b: bool) requires false, { true }, skip, 0u8);
    let offline = maintain(Ok::<(), u8>(()), || -> (b: bool) ensures !b, { false }, skip, 0u8);
    let linked = maintain(Ok::<(), u8>(()), || -> (b: bool) ensures b, { true },
        || -> (r: u8) ensures r == 127, { 127u8 }, 0u8);
    assert(failed == Err::<u8, u8>(37) && offline == Ok::<u8, u8>(0));
    let result = complete(linked, |_: u8| -> (r: u8) requires false, { 1u8 });
    assert(result == 127);
    let base = development_line(true, true);
    let default_line = development_line(true, false);
    let denied = development_line(false, true);
    assert(base == Some(9usize) && default_line == Some(11usize) && denied is None);
}

#[cfg(verus_keep_ghost)]
fn child_exits_override_signals_and_preserve_failures() {
    use runner_check_main::child_code;
    let normal = child_code(Some(0), Some(9));
    let failed = child_code(Some(37), None);
    let killed = child_code(None, Some(9));
    let unknown = child_code(None, None);
    assert(normal == 0 && failed == 37 && killed == 137 && unknown == 128);
}

#[cfg(verus_keep_ghost)]
fn report_errors_precede_decoding_and_replay() {
    use runner_check_github::{print_report, scoped_reports};
    let skip = || -> (r: Result<(bool,bool),u8>) requires false, { Err(1u8) };
    let failed = print_report(Err(37u8),
        || -> (r: Result<(),u8>) requires false, { Ok(()) }, skip);
    assert(failed == Err::<(bool,bool),u8>(37));
    let jq = print_report(Ok(()),
        || -> (r: Result<(),u8>) ensures r == Err::<(),u8>(8), { Err(8u8) }, skip);
    assert(jq == Err::<(bool,bool),u8>(8));
    let json = print_report(Ok(()),
        || -> (r: Result<(),u8>) ensures r is Ok, { Ok(()) },
        || -> (r: Result<(bool,bool),u8>) ensures r == Err::<(bool,bool),u8>(9), { Err(9u8) });
    assert(json == Err::<(bool,bool),u8>(9));
    let run = |runner: &u8, base: &u8, checkout: &u8| -> (r: Result<(bool,bool), u8>)
        requires *base == 5 && *checkout == 6 && (*runner == 1 || *runner == 2),
        ensures r == if *runner == 1 { Ok((true, true)) } else { Err(11u8) },
    { if *runner == 1 { Ok((true, true)) } else { Err(11u8) } };
    let replay = scoped_reports(&5u8, &6u8, &1u8, &2u8, run);
    assert(replay == Err::<(bool,bool),u8>(11));
}

#[cfg(verus_keep_ghost)]
fn merge_base_requires_both_parents_and_the_exact_head() {
    use runner_check_github::check_base;
    let skip = || -> (r: Result<Vec<u8>,u8>) requires false, { Err(1u8) };
    let first = check_base(Err::<u8,u8>(17), skip, skip, 1);
    assert(first == Err::<u8,u8>(17));
    let second = check_base(Ok(3u8), || -> (r: Result<Vec<u8>,u8>)
        ensures r == Err::<Vec<u8>,u8>(18), { Err(18u8) }, skip, 1);
    assert(second == Err::<u8,u8>(18));
    let parent = || -> (r: Result<Vec<u8>,u8>)
        ensures r is Ok && r->Ok_0@ =~= seq![65u8,255u8], { Ok(vec![65u8,255]) };
    let mismatch = check_base(Ok(3u8), parent, || -> (r: Result<Vec<u8>,u8>)
        ensures r is Ok && r->Ok_0.len() == 1, { Ok(vec![65u8]) }, 1);
    assert(seq![65u8,255u8].len() == 2);
    let valid = check_base(Ok(3u8), parent, parent, 1);
    assert(mismatch == Err::<u8,u8>(1) && valid == Ok::<u8,u8>(3));
}

#[cfg(verus_keep_ghost)]
fn rejected_release_inputs_cannot_reach_staging_or_publication() {
    use runner_check_github::{observe_binary, release_build, release_source, release_publish};
    let rejected = release_source(Err(17u8), |_: &'static str, _: &'static str, _: u8| -> (r: Result<(),u8>)
        requires false, { Ok(()) });
    assert(rejected == Err::<(),u8>(17));
    let version = observe_binary(Err::<u8,u8>(8),
        || -> (r: Result<u8,u8>) requires false, { Ok(1u8) });
    assert(version == Err::<(u8,u8),u8>(8));
    let identity = || -> (r: Result<(u8,u8),u8>) ensures r == Ok::<(u8,u8),u8>((3,4)), { Ok((3u8,4u8)) };
    let observe = |b: &u8| -> (r: Result<u8,u8>) requires *b == 3, ensures r == Ok::<u8,u8>(5), { Ok(5u8) };
    let rejected = release_build(Ok(()), identity, observe,
        |v: u8, o: &u8| -> (r: Result<(),u8>) requires v == 4 && *o == 5,
            ensures r == Err::<(),u8>(37), { Err(37u8) },
        |_: u8, _: u8| -> (r: Result<(),u8>) requires false, { Ok(()) });
    assert(rejected == Err::<(),u8>(37));
    let staged = release_build(Ok(()), identity, observe,
        |_: u8, _: &u8| -> (r: Result<(),u8>) ensures r is Ok, { Ok(()) },
        |b: u8, o: u8| -> (r: Result<(),u8>) requires b == 3 && o == 5, ensures r is Ok, { Ok(()) });
    assert(staged is Ok);
    let checksum = release_publish(
        |_: [&'static str; 3], _: &'static str| -> (r: Result<(),u8>) ensures r == Err::<(),u8>(9), { Err(9u8) },
        |_: [&'static str; 3], _: &'static str| -> (r: Result<(),u8>) requires false, { Ok(()) });
    assert(checksum == Err::<(),u8>(9));
}

#[cfg(verus_keep_ghost)]
fn archive_writer_requires_valid_arguments_and_keeps_the_original_error() {
    use runner_check_legacy::{write_archive, run_case, PackError};
    let skip = |_: &u8, _: Vec<String>| -> (r: Result<(),u8>) requires false, { Ok(()) };
    let quiet = |_: usize| requires false, {};
    let silent = |_: u8| -> (r: u8) requires false, { 0u8 };
    let empty = write_archive(Err(PackError::MissingRecords), skip, quiet, silent);
    let invalid = write_archive(Err(PackError::InvalidRoot(2)), skip,
        |i: usize| requires i == 2, {}, silent);
    assert(empty == 2 && invalid == 1);
    let failed = write_archive(Ok((&3u8, Vec::new())),
        |path: &u8, roots: Vec<String>| -> (r: Result<(),u8>) requires *path == 3 && roots.len() == 0,
            ensures r == Err::<(),u8>(11), { Err(11u8) }, quiet,
        |error: u8| -> (code: u8) requires error == 11, ensures code == 65, { 65u8 });
    assert(failed == 65);
    let missing = run_case(None, || requires false, {});
    assert(missing == 2);
}

#[cfg(verus_keep_ghost)]
fn only_the_requested_replay_supplies_the_final_receipt_flag() {
    use runner_check_github::final_report;
    let failed = || -> (r: Result<(bool, bool), u8>)
        ensures r == Err::<(bool, bool), u8>(37), { Err(37u8) };
    let first = final_report(Err(19u8), failed);
    assert(first == Err::<(bool, bool), u8>(19));
    let skipped = final_report(Ok((false, true)), failed);
    assert(skipped == Ok::<(bool, bool), u8>((false, true)));
    let second = final_report(Ok((true, true)), failed);
    assert(second == Err::<(bool, bool), u8>(37));
    let replaced = final_report(Ok((true, true)),
        || -> (r: Result<(bool, bool), u8>)
            ensures r == Ok::<(bool, bool), u8>((true, false)), { Ok((true, false)) });
    assert(replaced == Ok::<(bool, bool), u8>((true, false)));
}

#[cfg(verus_keep_ghost)]
fn receipt_publication_respects_first_errors_and_diff_status() {
    use runner_check_github::retain_receipts;
    let unavailable = || -> (r: Result<bool, u8>) ensures r == Err::<bool, u8>(23), { Err(23u8) };
    let denied = || -> (r: Result<(), u8>) ensures r == Err::<(), u8>(31), { Err(31u8) };
    let stopped = retain_receipts(Err(37u8), unavailable, denied);
    assert(stopped == Err::<(), u8>(37));
    let immediate = retain_receipts(Ok((false, true)), unavailable, denied);
    assert(immediate == Err::<(), u8>(31));
    let launch = retain_receipts(Ok((false, false)), unavailable, denied);
    assert(launch == Err::<(), u8>(23));
    let quiet = retain_receipts(Ok((false, false)),
        || -> (r: Result<bool, u8>) ensures r == Ok::<bool, u8>(true), { Ok(true) }, denied);
    assert(quiet is Ok);
    let changed = retain_receipts(Ok((false, false)),
        || -> (r: Result<bool, u8>) ensures r == Ok::<bool, u8>(false), { Ok(false) }, denied);
    assert(changed == Err::<(), u8>(31));
}

#[cfg(verus_keep_ghost)]
fn sealed_receipts_survive_a_failed_aggregate_without_replaying_runner() {
    proof {
        reveal_strlit("passed");
        reveal_strlit("failed");
        assert("passed"@[0] != "failed"@[0]);
    }
    let rows = vec![
        ("runner.verify".to_owned(), "failed".to_owned()),
        ("verify.sealed-member".to_owned(), "passed".to_owned()),
    ];
    let (replay, retain) = checkout_policy::report_actions("failed", &rows);
    assert(!replay);
    assert(checkout_policy::receipt_id(rows@[1].0@));
    assert(retain);
    let failed = vec![("verify.sealed-member".to_owned(), "failed".to_owned())];
    let (retry, archive) = checkout_policy::report_actions("passed", &failed);
    assert(!retry && !archive);
}

fn matches_cargo_adapter(index: usize, digest: &String) -> (accepted: bool)
    ensures accepted == ((index == 0 && digest@ == "ba3218d1cb5d4c6dddbd6ea25568e163b52cf95fb4bb602685b35541cdfea6c1"@)
        || (index == 1 && digest@ == "0953e7912d70dce375e9c9a10fe48d9931da915f53ae5c446ca8e859943431b7"@)
        || (index == 2 && digest@ == "a84456685a2fdab19d67a46c738803851b5d9bd7189e761cd1fcd71323028edf"@)
        || (index == 3 && digest@ == "639a26e8f3ce0a924f204330b2d1dfc086a6ca5d069d8c03bfc59567cab52c76"@)
        || (index == 4 && digest@ == "5f129e159cb309ac8a4bbea4f956715193cdaf0f034ed97a0c06265d914d8bd9"@)
        || (index == 5 && digest@ == "1c697a838a3c4c2aa7b0899a509bd86a3e6c6bd3144806499e7e069590680779"@)
        || (index == 6 && digest@ == "58d959b7155d7c23771690f10631ff223a767ff761b303911815e18c9dcd878a"@)
        || (index == 7 && digest@ == "0adca168e791bbdbb82586a44558da3f79b11639383582701e29bc96ac5dfdd9"@)
        || (index == 8 && digest@ == "2003300e2c68a173d69bb71f2824267bb8c0551ba1936a1dc3f9357010db7885"@)
        || (index == 9 && digest@ == "381807acadc1d477e689c2620014d7a13153bd68f61bd021038dc414491010cc"@)),
{
    match index {
        0 => *digest == "ba3218d1cb5d4c6dddbd6ea25568e163b52cf95fb4bb602685b35541cdfea6c1".to_string(),
        1 => *digest == "0953e7912d70dce375e9c9a10fe48d9931da915f53ae5c446ca8e859943431b7".to_string(),
        2 => *digest == "a84456685a2fdab19d67a46c738803851b5d9bd7189e761cd1fcd71323028edf".to_string(),
        3 => *digest == "639a26e8f3ce0a924f204330b2d1dfc086a6ca5d069d8c03bfc59567cab52c76".to_string(),
        4 => *digest == "5f129e159cb309ac8a4bbea4f956715193cdaf0f034ed97a0c06265d914d8bd9".to_string(),
        5 => *digest == "1c697a838a3c4c2aa7b0899a509bd86a3e6c6bd3144806499e7e069590680779".to_string(),
        6 => *digest == "58d959b7155d7c23771690f10631ff223a767ff761b303911815e18c9dcd878a".to_string(),
        7 => *digest == "0adca168e791bbdbb82586a44558da3f79b11639383582701e29bc96ac5dfdd9".to_string(),
        8 => *digest == "2003300e2c68a173d69bb71f2824267bb8c0551ba1936a1dc3f9357010db7885".to_string(),
        9 => *digest == "381807acadc1d477e689c2620014d7a13153bd68f61bd021038dc414491010cc".to_string(),
        _ => false,
    }
}

fn is_hex(byte: u8) -> (valid: bool)
    ensures valid == ((48 <= byte <= 57) || (97 <= byte <= 102)),
{
    (48u8 <= byte && byte <= 57u8) || (97u8 <= byte && byte <= 102u8)
}

fn full_commit(pin: &[u8]) -> (valid: bool)
    ensures valid == (pin.len() == 40
        && (forall|i: int| 0 <= i < pin.len() ==> (48 <= #[trigger] pin@[i] <= 57 || 97 <= pin@[i] <= 102))
        && (exists|i: int| 0 <= i < pin.len() && #[trigger] pin@[i] != 48)),
{
    if pin.len() != 40 { return false; }
    let mut i = 0usize;
    let mut nonzero = false;
    while i < pin.len()
        invariant i <= pin.len(), pin.len() == 40,
            forall|j: int| 0 <= j < i ==> (48 <= #[trigger] pin@[j] <= 57 || 97 <= pin@[j] <= 102),
            nonzero == (exists|j: int| 0 <= j < i && #[trigger] pin@[j] != 48),
        decreases pin.len() - i,
    {
        if !is_hex(pin[i]) { return false; }
        nonzero = nonzero || pin[i] != 48u8;
        i += 1;
    }
    nonzero
}

// SHA-256 of the reviewed YAML and shell with each action's commit replaced by @COMMIT.
fn matches_deployed_contract(digest: &String) -> (matches: bool)
    ensures matches == (digest@ == "ee656018eb528b1246f7819954766e5693233d5d9bf79cf245ae6009df11734d"@),
{
    *digest == "ee656018eb528b1246f7819954766e5693233d5d9bf79cf245ae6009df11734d".to_string()
}
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn native_entry_uses_only_the_selected_command() {
    use native_commands::{dispatch, entry, execute};
    use std::cell::Cell;

    assert_eq!(entry(Some(37u8), || panic!("read arguments for git")), 37);
    let listed = Cell::new(false);
    let run = |command, name| {
        entry(None, || {
            execute(
                dispatch(command, name, None),
                || listed.set(true),
                |name| {
                    assert_eq!(name, "fixture");
                    37u8
                },
                |_| -> Option<()> { panic!("entered a directory") },
                |_| panic!("read the environment"),
                |_, _, _, _, _| panic!("started development"),
                |_, _, _| panic!("started maintenance"),
                |_, _| panic!("reported an error"),
                |n| n,
            )
        })
    };
    assert_eq!(run("--legacy-list", None), 0);
    assert!(listed.replace(false));
    assert_eq!(run("--legacy-case", Some("fixture")), 37);
    assert_eq!(run("--legacy-list", Some("extra")), 2);
    assert_eq!(run("", None), 2);
    assert!(!listed.get());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn native_development_stops_before_launch_and_reports_the_first_error() {
    use native_commands::{dispatch, execute};
    use std::cell::Cell;
    use std::ffi::OsString;
    use std::os::unix::ffi::OsStringExt;

    let root = OsString::from_vec(vec![b'/', 0xff]);
    for (denied, value, result, expected, message) in [
        (true, None, Ok(()), 1, Some("development check: chdir")),
        (false, None, Err("exec"), 1, Some("development check: exec")),
        (false, Some(OsString::new()), Ok(()), 0, None),
        (false, Some(OsString::from_vec(vec![0xfe])), Ok(()), 0, None),
    ] {
        let entered = Cell::new(false);
        let read = Cell::new(false);
        let mut launched = false;
        let mut diagnostic = None;
        let status = execute(
            dispatch("development", Some(root.clone()), None),
            || panic!(),
            |_| panic!(),
            |path| {
                assert_eq!(path, &root);
                entered.set(true);
                denied.then_some("chdir")
            },
            |key| {
                assert!(entered.get() && !denied);
                assert_eq!(key, "CHRONO_CHECK_BASE");
                read.set(true);
                value.clone()
            },
            |path, script, target, runner, base| {
                assert!(read.get() && !denied);
                assert_eq!(path, root);
                assert_eq!(
                    (script, target, runner),
                    ("check.sh", "refs/remotes/origin/dev", "chrono-harness")
                );
                assert_eq!(base, value);
                launched = true;
                result
            },
            |_, _, _| panic!(),
            |prefix, error| diagnostic = Some(format!("{prefix}{error}")),
            |n| n,
        );
        assert!(entered.get());
        assert_eq!(launched, !denied);
        assert_eq!((status, diagnostic.as_deref()), (expected, message));
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn native_maintenance_preserves_the_code_or_reports_the_original_error() {
    use native_commands::{dispatch, execute};
    use std::ffi::OsString;
    use std::os::unix::ffi::OsStringExt;
    let root = OsString::from_vec(vec![b'/', 0xfe]);
    let seconds = OsString::from("60");
    for (result, expected, message) in [
        (Ok(2), 2, None),
        (Ok(37), 37, None),
        (Ok(0), 0, None),
        (Err("busy"), 1, Some("busy")),
    ] {
        let mut diagnostic = None;
        let status = execute(
            dispatch("maintain", Some(root.clone()), Some(seconds.clone())),
            || panic!(),
            |_| panic!(),
            |_| panic!(),
            |_| panic!("read the environment"),
            |_, _, _, _, _| panic!(),
            |path, keep, program| {
                assert_eq!(path, root);
                assert_eq!(keep, seconds);
                assert_eq!(program, "git");
                result
            },
            |prefix, error| diagnostic = Some(format!("{prefix}{error}")),
            |n| n,
        );
        assert_eq!((status, diagnostic.as_deref()), (expected, message));
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn native_dispatch_keeps_non_utf8_arguments_and_requires_maintenance_seconds() {
    use native_commands::{Action, dispatch};
    use std::ffi::OsString;
    use std::os::unix::ffi::OsStringExt;

    let root = OsString::from_vec(vec![b'/', 0xff]);
    assert!(matches!(
        dispatch("maintain", Some(root.clone()), None),
        Action::Usage
    ));
    let seconds = OsString::from("60");
    match dispatch("maintain", Some(root.clone()), Some(seconds.clone())) {
        Action::Maintain(path, keep) => assert_eq!((path, keep), (root, seconds)),
        _ => panic!("maintenance arguments were lost"),
    }
}

#[cfg(not(verus_keep_ghost))]
fn deployed_cargo_adapters() -> [&'static [u8]; 10] {
    [
        include_bytes!("../../../check.sh"),
        include_bytes!("../../../.chrono-harness/runner-check/sources.json"),
        include_bytes!("../../../.chrono-harness/maintenance/chrono-native-maintain-macos-aarch64"),
        include_bytes!("../../../.chrono-harness/maintenance/chrono-native-maintain-linux-x86_64"),
        include_bytes!("../../../.chrono-harness/runner-check/bin/macos-aarch64"),
        include_bytes!("../../../.chrono-harness/runner-check/bin/linux-x86_64"),
        include_bytes!("../../../.chrono-harness/runner-check/bin/linux-aarch64"),
        include_bytes!("../../../.chrono-harness/native-commands/bin/macos-aarch64"),
        include_bytes!("../../../.chrono-harness/native-commands/bin/linux-x86_64"),
        include_bytes!("../../../.chrono-harness/native-commands/bin/linux-aarch64"),
    ]
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::*;
    use sha2::{Digest, Sha256};

    fn accepts(workflow: &str) -> bool {
        let mut hash = Sha256::new();
        for line in workflow.split_inclusive('\n') {
            if let Some(reference) = line.strip_prefix("      - uses: ") {
                let Some((name, pin)) = reference.trim_end_matches('\n').split_once('@') else {
                    return false;
                };
                if !line.ends_with('\n') || !full_commit(pin.as_bytes()) {
                    return false;
                }
                hash.update(b"      - uses: ");
                hash.update(name.as_bytes());
                hash.update(b"@COMMIT\n");
            } else {
                hash.update(line.as_bytes());
            }
        }
        let digest = hash
            .finalize()
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect();
        matches_deployed_contract(&digest)
    }

    #[test]
    fn cargo_operation_uses_its_reviewed_collectors_in_order() {
        assert!(checkout_sources().iter().all(|bytes| *bytes > 0));
        let adapters = deployed_cargo_adapters();
        assert_eq!(deployed_cargo_sizes(), adapters.map(|bytes| bytes.len()));
        let digests: Vec<_> = adapters
            .iter()
            .map(|bytes| chrono_harness::sha256(bytes))
            .collect();
        for (i, digest) in digests.iter().enumerate() {
            assert!(matches_cargo_adapter(i, digest));
            assert!(!matches_cargo_adapter((i + 1) % digests.len(), digest));
        }
    }

    #[test]
    fn packs_original_compiler_stream_after_all_roots_pass() {
        super::cargo_archive_case::packs_original_compiler_stream_after_all_roots_pass();
    }

    #[test]
    fn deployed_workflow_allows_only_full_commits_on_its_selected_actions() {
        let workflow = deployed_workflow();
        assert!(accepts(workflow));
        for line in workflow
            .lines()
            .filter(|line| line.starts_with("      - uses: "))
        {
            let (source, _) = line.split_once('@').unwrap();
            for (pin, expected) in [
                ("0123456789abcdef0123456789abcdef01234567", true),
                ("0123456", false),
                ("v4", false),
                ("0000000000000000000000000000000000000000", false),
                ("g123456789abcdef0123456789abcdef01234567", false),
            ] {
                assert_eq!(
                    accepts(&workflow.replacen(line, &format!("{source}@{pin}"), 1)),
                    expected
                );
            }
        }
        assert!(!accepts(
            &workflow.replace("actions/checkout@", "other/checkout@")
        ));
    }

    #[test]
    fn deployed_workflow_binds_event_revisions_check_order_and_receipts() {
        let workflow = deployed_workflow();
        for (before, after) in [
            ("mise_env: test-git-pair", "mise_env: default"),
            ("http:verus http:chrono-test-git-pair", "http:verus"),
            ("--github-job check", "--github-job release-build"),
            ("steps.released-runner.outputs.executable", "github.sha"),
            ("github.event.pull_request.head.sha", "github.sha"),
            ("github.event.before", "github.sha"),
            (
                "failure() || env.RUNNER_CHECK_RECEIPTS",
                "success() || env.RUNNER_CHECK_RECEIPTS",
            ),
            (
                "            .chrono-harness/state/*.operation-*/stderr\n",
                "",
            ),
        ] {
            let changed = workflow.replacen(before, after, 1);
            assert_ne!(changed, workflow, "{before}");
            assert!(!accepts(&changed), "{before}");
        }
    }
}
