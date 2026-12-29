//! Give each legacy command consumer a private PATH without mutating the suite's
//! environment or serializing independent tests. The original test runs in full.
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::isolation as process;
#[cfg(not(verus_keep_ghost))]
use chrono_harness::verus;
#[cfg(not(verus_keep_ghost))]
use chrono_test_process as process;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
// Only the matching child has a private PATH. Check its binding before running the case.
fn bound_child<F: FnOnce()>(name: &str, marker: Option<&str>, check: F) -> (child: bool)
    requires (marker matches Some(current) && current@ == name@) ==> check.requires(()),
    ensures child == (marker matches Some(current) && current@ == name@),
        child ==> check.ensures((), ()),
{
    if !process::same_test(name, marker) { return false; }
    check();
    true
}
}

#[cfg(not(verus_keep_ghost))]
pub fn isolated(name: &str) -> bool {
    const MARKER: &str = "CHRONO_RUNNER_GIT_FIXTURE";
    if bound_child(name, std::env::var(MARKER).ok().as_deref(), || {
        assert_eq!(
            chrono_harness::resolve_program(std::path::Path::new("."), "git", None).unwrap(),
            program(),
        );
    }) {
        return true;
    }
    let tools = tempfile::tempdir().unwrap();
    let git = tools.path().join("git");
    super::native_executable::install(env!("CARGO_BIN_EXE_chrono-test-git-input"), &git).unwrap();
    let mut paths = vec![tools.path().to_path_buf()];
    paths.extend(std::env::split_paths(
        &std::env::var_os("PATH").unwrap_or_default(),
    ));
    process::isolated_test(
        name,
        MARKER,
        &[
            ("CHRONO_RUNNER_GIT_FIXTURE_TOOL", git.into_os_string()),
            ("PATH", std::env::join_paths(paths).unwrap()),
        ],
    )
}

#[cfg(not(verus_keep_ghost))]
pub fn program() -> std::path::PathBuf {
    std::env::var_os("CHRONO_RUNNER_GIT_FIXTURE_TOOL")
        .expect("isolated test must bind the command-boundary Git fixture")
        .into()
}
