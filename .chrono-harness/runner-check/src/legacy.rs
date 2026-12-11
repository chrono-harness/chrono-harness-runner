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
        Err(error) => archive_error(&error),
    }
}

// The old command exposed domain failures through the calling Python interpreter's renderer.
fn archive_error(error: &str) -> ExitCode {
    let (line, indent) = match error {
        "Cargo build receipt changed after collection" => (92, 16),
        "Cargo proof roots were collected from different builds" => (95, 12),
        "duplicate collected Cargo source root" => (99, 12),
        "Cargo proof root selection differs from its registration" => (102, 8),
        "Cargo compiler stdout changed after collection" => (106, 8),
        _ => {
            eprintln!("{error}");
            return ExitCode::FAILURE;
        }
    };
    let expression = format!(
        "{spaces}raise ValueError(\"{error}\")",
        spaces = " ".repeat(indent)
    );
    let frames = serde_json::json!([
        [
            146,
            "<module>",
            r#"        json.dump(pack_cargo_roots(Path(sys.argv[2]), sys.argv[3:]), sys.stdout, separators=(",", ":"))"#,
            18,
            67
        ],
        [
            line,
            "pack_cargo_roots",
            expression,
            indent,
            expression.len()
        ]
    ]);
    eprintln!("{}", serde_json::json!({"frames":frames, "message":error}));
    ExitCode::from(65)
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
