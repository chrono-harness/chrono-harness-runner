//! The original Cargo archive command and its separately selectable native regression.
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::identifiers;
#[cfg(not(verus_keep_ghost))]
use chrono_harness::route_evidence::pack_cargo_roots_with_path_error;
#[cfg(not(verus_keep_ghost))]
use chrono_identifiers as identifiers;
#[cfg(not(verus_keep_ghost))]
use std::{
    ffi::{OsStr, OsString},
    path::Path,
    process::ExitCode,
};

#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// Original traceback line and indentation consumed by the archive renderer.
pub(crate) fn archive_frame(error: &str, relative: bool) -> (frame: Option<(usize, usize)>)
    ensures frame == (
        if error@ == "Cargo build receipt changed after collection"@ { Some((92usize, 16usize)) }
        else if error@ == "Cargo proof roots were collected from different builds"@ { Some((95usize, 12usize)) }
        else if error@ == "duplicate collected Cargo source root"@ { Some((99usize, 12usize)) }
        else if error@ == "Cargo proof root selection differs from its registration"@ { Some((102usize, 8usize)) }
        else if error@ == "Cargo compiler stdout changed after collection"@ { Some((106usize, 8usize)) }
        else if relative { Some((97usize, 8usize)) }
        else { None }),
{
    if identifiers::equal_text(error, "Cargo build receipt changed after collection") { Some((92, 16)) }
    else if identifiers::equal_text(error, "Cargo proof roots were collected from different builds") { Some((95, 12)) }
    else if identifiers::equal_text(error, "duplicate collected Cargo source root") { Some((99, 12)) }
    else if identifiers::equal_text(error, "Cargo proof root selection differs from its registration") { Some((102, 8)) }
    else if identifiers::equal_text(error, "Cargo compiler stdout changed after collection") { Some((106, 8)) }
    else if relative { Some((97, 8)) }
    else { None }
}
}

#[cfg(not(verus_keep_ghost))]
pub const PACK_CASE: &str = "test_pack_replays_one_stream_in_plan_order";

#[cfg(not(verus_keep_ghost))]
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
    match pack_cargo_roots_with_path_error(
        Path::new(records),
        &roots,
        std::io::stdout().lock(),
        |source, cwd, _| serde_json::json!({"relative_to":[source, cwd]}).to_string(),
    ) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => archive_error(&error),
    }
}

// The old command exposed domain failures through the calling Python interpreter's renderer.
#[cfg(not(verus_keep_ghost))]
fn archive_error(error: &str) -> ExitCode {
    let path_error = serde_json::from_str::<serde_json::Value>(error)
        .ok()
        .and_then(|value| value.get("relative_to").cloned());
    let Some((line, indent)) = archive_frame(error, path_error.is_some()) else {
        eprintln!("{error}");
        return ExitCode::FAILURE;
    };
    let expression = format!(
        "{spaces}raise ValueError(\"{error}\")",
        spaces = " ".repeat(indent)
    );
    let inner = if path_error.is_some() {
        serde_json::json!([
            line,
            "pack_cargo_roots",
            r#"        path = str(Path(row["target"]["source"]).resolve().relative_to(cwd))"#,
            19,
            75
        ])
    } else {
        serde_json::json!([
            line,
            "pack_cargo_roots",
            expression,
            indent,
            expression.len()
        ])
    };
    let frames = serde_json::json!([
        [
            146,
            "<module>",
            r#"        json.dump(pack_cargo_roots(Path(sys.argv[2]), sys.argv[3:]), sys.stdout, separators=(",", ":"))"#,
            18,
            67
        ],
        inner
    ]);
    eprintln!(
        "{}",
        serde_json::json!({"frames":frames, "message":error, "relative_to":path_error})
    );
    ExitCode::from(65)
}

#[cfg(not(verus_keep_ghost))]
pub fn case(name: Option<&OsStr>) -> ExitCode {
    if name != Some(OsStr::new(PACK_CASE)) {
        return ExitCode::from(2);
    }
    cargo_archive_case::packs_original_compiler_stream_after_all_roots_pass();
    ExitCode::SUCCESS
}

#[cfg(not(verus_keep_ghost))]
#[path = "../../../crates/runner-tests/tests/support/cargo_archive_case.rs"]
mod cargo_archive_case;
