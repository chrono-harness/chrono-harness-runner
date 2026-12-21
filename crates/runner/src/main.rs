#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
#[path = "cli_entry.rs"]
pub(crate) mod cli_entry;

#[cfg(not(verus_keep_ghost))]
// verus-boundary b4203e20ca2b8ed34e884dbff4fb9ec298414a0aa6ac53bfecc287fb86a21fa9 Binary ABI only, forwards the process exit value from the public library entry.
fn main() -> std::process::ExitCode {
    chrono_harness::cli_main()
}
