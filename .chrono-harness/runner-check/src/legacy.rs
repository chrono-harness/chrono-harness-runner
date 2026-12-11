//! The original Cargo archive command and its separately selectable native regression.
use chrono_harness::route_evidence::pack_cargo_roots;
use std::{
    ffi::{OsStr, OsString},
    path::Path,
    process::ExitCode,
};

pub const PACK_CASE: &str = "test_pack_replays_one_stream_in_plan_order";

pub fn pack(arguments: Vec<OsString>) -> ExitCode {
    let [records, roots @ ..] = arguments.as_slice() else {
        return ExitCode::from(2);
    };
    let Some(roots) = roots
        .iter()
        .map(|r| r.to_str().map(str::to_owned))
        .collect::<Option<Vec<_>>>()
    else {
        eprintln!("non-UTF-8 Cargo root");
        return ExitCode::FAILURE;
    };
    match pack_cargo_roots(Path::new(records), &roots, std::io::stdout().lock()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}

pub fn case(name: Option<&OsStr>) -> ExitCode {
    if name != Some(OsStr::new(PACK_CASE)) {
        return ExitCode::from(2);
    }
    cargo_archive_case::packs_original_compiler_stream_after_all_roots_pass();
    ExitCode::SUCCESS
}

#[path = "../../../crates/runner-tests/tests/support/cargo_archive_case.rs"]
mod cargo_archive_case;
