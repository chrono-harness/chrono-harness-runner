//! 命令替身的封闭派发域；IO 行为仍由独立 Rust 边界预期核验。
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
#[path = "support/cli_child.rs"]
mod cli_child;
#[cfg(verus_keep_ghost)]
#[path = "support/prepared_producer.rs"]
mod prepared_producer;
#[cfg(verus_keep_ghost)]
extern crate chrono_identifiers as identifiers;
#[cfg(verus_keep_ghost)]
#[path = "support/debug_events.rs"]
mod debug_events;
#[cfg(verus_keep_ghost)]
#[path = "support/git_fixture.rs"]
mod git_fixture;
#[path = "support/isolated_capability.rs"]
mod isolation;
#[cfg(verus_keep_ghost)]
#[path = "support/native_executable.rs"]
mod native_executable;
#[cfg(verus_keep_ghost)]
#[path = "support/process_lifecycle.rs"]
mod process_lifecycle;
#[cfg(verus_keep_ghost)]
#[path = "protocol_v1.rs"]
mod protocol;
#[cfg(verus_keep_ghost)]
#[path = "retention.rs"]
mod retention;
#[cfg(verus_keep_ghost)]
#[path = "support/retention_state.rs"]
mod retention_state;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::{StringSliceAdditionalSpecFns, is_ascii};
#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;
verus! {

#[cfg(verus_keep_ghost)]
fn bounded_fixture_recovery_preserves_the_original_eight_round_limit() {
    expect(retention::fixture_recovery_has_room(0));
    expect(retention::fixture_recovery_has_room(7));
    expect(!retention::fixture_recovery_has_room(8));
    expect(!retention::fixture_recovery_has_room(usize::MAX));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn custody_release_requires_original_child_result_and_owner_retirement() {
    expect(isolation::release_custody(true, true));
    expect(!isolation::release_custody(false, true));
    expect(!isolation::release_custody(true, false));
    expect(!isolation::release_custody(false, false));
}
#[cfg_attr(not(verus_keep_ghost), test)]
fn isolation_requires_complete_test_identity() {
    proof {
        reveal_strlit("case"); reveal_strlit("case-extra"); reveal_strlit("");
        assert("case"@.len() != "case-extra"@.len());
        assert("case"@.len() != ""@.len());
    }
    expect(isolation::same_test("case",Some("case")));
    expect(!isolation::same_test("case",Some("case-extra")));
    expect(!isolation::same_test("case",Some("")));
    expect(!isolation::same_test("case",None));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn isolation_requires_a_successful_exit_and_one_passed_test() {
    let passed = "test result: ok. 1 passed; 0 failed;";
    let zero = "test result: ok. 0 passed; 0 failed;";
    let embedded = " test result: ok. 1 passed; 0 failed;";
    proof {
        reveal_strlit("test result: ok. 1 passed; 0 failed;");
        reveal_strlit("test result: ok. 0 passed; 0 failed;");
        reveal_strlit(" test result: ok. 1 passed; 0 failed;");
        reveal(isolation::LIBTEST_PASS_PREFIX);
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(is_ascii(passed) && is_ascii(zero) && is_ascii(embedded));
        let prefix_len = passed.spec_bytes().len() as int;
        assert(passed.spec_bytes().take(prefix_len) =~= passed.spec_bytes());
        assert(isolation::libtest_pass_at(passed.spec_bytes(), 0));
        assert(zero.spec_bytes()[17] != passed.spec_bytes()[17]);
        assert(embedded.spec_bytes()[0] != passed.spec_bytes()[0]);
        assert(forall|start: int| !#[trigger] isolation::libtest_pass_at(zero.spec_bytes(), start)) by {
            assert(zero.spec_bytes().take(prefix_len)[17] == zero.spec_bytes()[17]);
        }
        assert(forall|start: int| !#[trigger] isolation::libtest_pass_at(embedded.spec_bytes(), start)) by {
            assert(embedded.spec_bytes().take(prefix_len)[0] == embedded.spec_bytes()[0]);
            assert(embedded.spec_bytes()[0] != '\n' as u8);
        }
    }
    expect(isolation::isolated_test_passed(true, passed.as_bytes()));
    expect(!isolation::isolated_test_passed(false, passed.as_bytes()));
    expect(!isolation::isolated_test_passed(true, zero.as_bytes()));
    expect(!isolation::isolated_test_passed(true, embedded.as_bytes()));
}

#[cfg(verus_keep_ghost)]
fn child_reuses_the_marker_only_for_the_same_name(name:&str, other:&str)
    requires name@ != other@,
{
    let skipped = isolation::launch_isolated(name,Some(name),
        |_n:&str| -> u32 requires false, { 0 });
    assert(skipped.is_none());
    let run = |n:&str| -> (out:u32)
        requires n == name,
        ensures out == 17,
    { 17 };
    let missing = isolation::launch_isolated(name,None,run);
    let different = isolation::launch_isolated(name,Some(other),run);
    assert(missing == Some(17u32));
    assert(different == Some(17u32));
}

#[cfg(verus_keep_ghost)]
fn unsuccessful_children_never_forward(stdout:&[u8], stderr:&[u8], forward:bool) {
    let failed = isolation::child_result(false,stdout,stderr,forward);
    assert(failed is Failed);
    let empty:&[u8] = &[];
    let missing = isolation::isolated_record(empty);
    assert(missing matches Err(reason) && reason@ == "successful child omitted its observation"@);
}

#[cfg(verus_keep_ghost)]
fn two_lines_are_ambiguous(bytes:&[u8], i:usize, j:usize)
    requires i < j, isolation::record_start(bytes@,i as int), isolation::record_start(bytes@,j as int),
{
    let result = isolation::isolated_record(bytes);
    assert(result matches Err(reason) && reason@ == "ambiguous child observation"@);
}

fn expect(actual:bool) requires actual, { if !actual {panic!();} }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn isolation_preserves_libtest_line_and_byte_boundaries() {
    let cases: &[(&[u8], bool)] = &[
        (
            b"\xff\r\ntest result: ok. 1 passed; 0 failed; 0 ignored\xff\r\nmore output",
            true,
        ),
        (
            b"running 1 test\ntest result: ok. 1 passed; 0 failed;",
            true,
        ),
        (b"\xfftest result: ok. 1 passed; 0 failed;", false),
        (b"noise\rtest result: ok. 1 passed; 0 failed;", false),
        (b"test result: ok. 1 passed; 0 failed", false),
        (b"", false),
    ];
    for &(stdout, expected) in cases {
        assert_eq!(
            isolation::isolated_test_passed(true, stdout),
            expected,
            "stdout: {stdout:?}"
        );
    }
}

// Use this libtest case as both the isolated command double and its caller.
// Keep each caller's stderr private so even a stray forwarded byte is visible.
#[cfg(not(verus_keep_ghost))]
#[test]
fn isolation_forwards_exactly_one_requested_original_after_success() {
    use std::{env, io::Write, process::Command};

    const NAME: &str = "isolation_forwards_exactly_one_requested_original_after_success";
    const MODE: &str = "CHRONO_MOCK_OBSERVATION_MODE";
    const MARKER: &str = "CHRONO_MOCK_OBSERVATION_TEST";
    const PRIVATE: &str = "CHRONO_MOCK_PRIVATE_INPUT";
    const RECORD: &[u8] = b"CHRONO_TEST_OBSERVATION \xffpayload\r\n";
    if let Ok(mode) = env::var(MODE) {
        assert_ne!(mode, "unexpected-reentry");
        if env::var(PRIVATE).is_ok() || env::var(MARKER).as_deref() == Ok(NAME) {
            assert_eq!(env::var(MARKER).as_deref(), Ok(NAME));
            assert_eq!(env::var(PRIVATE).as_deref(), Ok("child only"));
            assert_eq!(
                env::args().skip(1).collect::<Vec<_>>(),
                ["--exact", NAME, "--nocapture"]
            );
            assert!(isolation::run_isolated_test(
                NAME,
                MARKER,
                &[(MODE, "unexpected-reentry".into())],
                true,
            ));
            let mut log = std::io::stderr().lock();
            log.write_all(b"ignored CHRONO_TEST_OBSERVATION other\n")
                .unwrap();
            if mode != "missing" {
                log.write_all(if mode == "unterminated" {
                    &RECORD[..RECORD.len() - 2]
                } else {
                    RECORD
                })
                .unwrap();
            }
            if matches!(mode.as_str(), "duplicate" | "disabled" | "relay") {
                log.write_all(RECORD).unwrap();
            }
            if mode == "failed" {
                // Even a complete success line from a nested test cannot
                // override the nonzero exit of the process being checked.
                println!("\ntest result: ok. 1 passed; 0 failed;");
                panic!("child diagnostic");
            }
            return;
        }
        let overlay = [(PRIVATE, "child only".into())];
        if mode == "relay" {
            assert!(!isolation::isolated_test(NAME, MARKER, &overlay));
        } else {
            assert!(!isolation::run_isolated_test(
                NAME,
                MARKER,
                &overlay,
                mode != "disabled",
            ));
        }
        assert_eq!(env::var(MARKER).as_deref(), Ok("different"));
        assert!(env::var_os(PRIVATE).is_none());
        return;
    }

    for (mode, expected, error) in [
        ("one", RECORD, None),
        ("unterminated", &RECORD[..RECORD.len() - 2], None),
        ("disabled", &[][..], None),
        ("relay", &[][..], None),
        (
            "missing",
            &[][..],
            Some("successful child omitted its observation"),
        ),
        ("duplicate", &[][..], Some("ambiguous child observation")),
        ("failed", &[][..], Some("isolated capability test failed")),
    ] {
        let result = Command::new(env::current_exe().unwrap())
            .args(["--exact", NAME, "--nocapture"])
            .env_clear()
            .env(MODE, mode)
            .env(MARKER, "different")
            .output()
            .unwrap();
        let log = String::from_utf8_lossy(&result.stderr);
        if let Some(reason) = error {
            assert!(!result.status.success(), "{mode}: {log}");
            assert!(log.contains(reason), "{mode}: {log}");
            if mode == "failed" {
                assert!(log.contains("child diagnostic") && log.contains("0 passed; 1 failed"));
            }
        } else {
            assert!(result.status.success(), "{mode}: {log}");
            assert_eq!(result.stderr, expected, "{mode}");
        }
    }
}
