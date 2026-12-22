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
pub const PACK_CASE: &str = "test_pack_replays_one_stream_in_plan_order";

pub(crate) enum PackError { MissingRecords, InvalidRoot(usize) }

#[verifier::prophetic]
pub open spec fn decoded<T, D: Fn(&T) -> Option<String>>(decode: D, arg: &T) -> bool {
    exists|s: String| #[trigger] decode.ensures((arg,), Some(s))
}

/// The first argument is an OS path. Only the remaining root names require UTF-8.
pub(crate) fn pack_arguments<'a, T, D>(args: &'a [T], decode: D) -> (out: Result<(&'a T, Vec<String>), PackError>)
    where D: Fn(&T) -> Option<String>,
    requires forall|i: int| 1 <= i < args.len() ==> #[trigger] decode.requires((&args@[i],)),
    ensures match out {
        Err(PackError::MissingRecords) => args.len() == 0,
        Err(PackError::InvalidRoot(i)) => 1 <= i < args.len() && decode.ensures((&args@[i as int],), None)
            && forall|j: int| 1 <= j < i ==> #[trigger] decoded(decode, &args@[j]),
        Ok((records, roots)) => args.len() > 0 && *records == args@[0]
            && roots.len() == args.len() - 1 && forall|j: int| 0 <= j < roots.len() ==>
                #[trigger] decode.ensures((&args@[j+1],), Some(roots@[j])),
    },
{
    if args.is_empty() { return Err(PackError::MissingRecords); }
    let mut roots = Vec::new();
    let mut i = 1usize;
    while i < args.len()
        invariant 1 <= i <= args.len(), roots.len() == i - 1,
            forall|j: int| 1 <= j < i ==> #[trigger] decoded(decode, &args@[j]),
            forall|j: int| #![trigger roots@[j]] 0 <= j < roots.len() ==>
                decode.ensures((&args@[j+1],), Some(roots@[j])),
            forall|j: int| 1 <= j < args.len() ==> #[trigger] decode.requires((&args@[j],)),
        decreases args.len() - i,
    {
        match decode(&args[i]) {
            None => {
                return Err(PackError::InvalidRoot(i));
            }
            Some(text) => roots.push(text),
        }
        assert(decode.ensures((&args@[i as int],), Some(roots@[i-1])));
        assert(decoded(decode, &args@[i as int]));
        i += 1;
    }
    Ok((&args[0], roots))
}


/// Invoke the archive writer only with the validated records path and complete root sequence.
pub(crate) fn write_archive<'a, T, E, W, R, D>(input: Result<(&'a T, Vec<String>), PackError>,
    write: W, invalid: R, diagnostic: D) -> (code: u8)
    where W: FnOnce(&'a T, Vec<String>) -> Result<(), E>,
        R: FnOnce(usize), D: FnOnce(E) -> u8,
    requires input is Ok ==> write.requires(input->Ok_0),
        forall|i: usize| input == Err::<(&T, Vec<String>), PackError>(PackError::InvalidRoot(i))
            ==> invalid.requires((i,)),
        forall|e: E| input is Ok && #[trigger] write.ensures(input->Ok_0, Err::<(), E>(e))
            ==> diagnostic.requires((e,)),
    ensures match input {
        Err(PackError::MissingRecords) => code == 2,
        Err(PackError::InvalidRoot(i)) => code == 1 && invalid.ensures((i,), ()),
        Ok(pair) => exists|r: Result<(), E>| #[trigger] write.ensures(pair, r) && match r {
            Ok(()) => code == 0,
            Err(e) => diagnostic.ensures((e,), code),
        },
    },
{
    match input {
        Err(PackError::MissingRecords) => 2,
        Err(PackError::InvalidRoot(i)) => { invalid(i); 1 }
        Ok((records, roots)) => match write(records, roots) {
            Ok(()) => 0,
            Err(e) => diagnostic(e),
        },
    }
}
pub(crate) enum ArchiveError { Plain, Relative(usize), Domain(usize, usize) }

pub(crate) fn diagnostic(frame: Option<(usize, usize)>, relative: bool) -> (out: (ArchiveError, u8))
    ensures out == match frame {
        None => (ArchiveError::Plain, 1u8),
        Some((line, indent)) => if relative { (ArchiveError::Relative(line), 65u8) }
            else { (ArchiveError::Domain(line, indent), 65u8) },
    },
{
    match frame {
        None => (ArchiveError::Plain, 1),
        Some((line, indent)) => {
            let inner = if relative { ArchiveError::Relative(line) }
                else { ArchiveError::Domain(line, indent) };
            (inner, 65)
        }
    }
}

pub(crate) fn run_case<F>(name: Option<&str>, test: F) -> (code: u8)
    where F: FnOnce(),
    requires name is Some && name->Some_0@ == PACK_CASE@ ==> test.requires(()),
    ensures if name is Some && name->Some_0@ == PACK_CASE@ { code == 0 && test.ensures((), ()) }
        else { code == 2 },
{
    match name {
        Some(s) if identifiers::equal_text(s, PACK_CASE) => { test(); 0 }
        _ => 2,
    }
}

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
// verus-boundary 5a9a0373d639fec6fb3051ec5cdd5d3d12b549aa7281b290dbba32f1e94f46e0 Supply OS argument decoding, the Cargo archive writer and native diagnostics to pack_arguments and write_archive.
pub fn pack(arguments: Vec<OsString>) -> ExitCode {
    ExitCode::from(write_archive(
        pack_arguments(&arguments, |r| r.to_str().map(str::to_owned)),
        |records, roots| {
            pack_cargo_roots_with_path_error(
                Path::new(records),
                &roots,
                std::io::stdout().lock(),
                |source, cwd, _| serde_json::json!({"relative_to":[source, cwd]}).to_string(),
            )
        },
        |_| eprintln!("non-UTF-8 Cargo root"),
        |error| archive_error(&error),
    ))
}

// The old command exposed domain failures through the calling Python interpreter's renderer.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 8e602f2dd359339c10df6bb434f96c20ba7286b7187e45dae941527d6dfb39ad Project the relative path field and render the frame and status selected by archive_frame and diagnostic.
fn archive_error(error: &str) -> u8 {
    let path_error = serde_json::from_str::<serde_json::Value>(error)
        .ok()
        .and_then(|value| value.get("relative_to").cloned());
    let relative = path_error.is_some();
    let (render, status) = diagnostic(archive_frame(error, relative), relative);
    let inner = match render {
        ArchiveError::Plain => {
            eprintln!("{error}");
            return status;
        }
        ArchiveError::Relative(line) => serde_json::json!([
            line,
            "pack_cargo_roots",
            r#"        path = str(Path(row["target"]["source"]).resolve().relative_to(cwd))"#,
            19,
            75
        ]),
        ArchiveError::Domain(line, indent) => {
            let expression = format!(
                "{spaces}raise ValueError(\"{error}\")",
                spaces = " ".repeat(indent)
            );
            serde_json::json!([
                line,
                "pack_cargo_roots",
                expression,
                indent,
                expression.len()
            ])
        }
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
    status
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e5de5c573b8d6a7357c45352eb73d2f7a6bd4d826fe31a7cced70f48c453789c Decode the OS case name and bind the existing native Cargo fixture to run_case.
pub fn case(name: Option<&OsStr>) -> ExitCode {
    ExitCode::from(run_case(
        name.and_then(OsStr::to_str),
        cargo_archive_case::packs_original_compiler_stream_after_all_roots_pass,
    ))
}

#[cfg(not(verus_keep_ghost))]
#[path = "../../../crates/runner-tests/tests/support/cargo_archive_case.rs"]
mod cargo_archive_case;
