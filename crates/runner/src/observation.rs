//! Factual process/tool observations, without expected-version policy or work selection.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// A bare tool name needs a declared PATH. An explicit empty value is valid.
pub fn search_path<'a>(program: &[u8], declared: Option<&'a str>) -> (out: Result<&'a str, String>)
    ensures match declared {
        Some(path) => out == Ok::<&str, String>(path),
        None => if program@.contains(47u8) { out == Ok::<&str, String>("") }
            else { out matches Err(e) && e@ == "tool resolution requires declared PATH"@ },
    },
{
    if let Some(path) = declared { return Ok(path); }
    let mut i = 0;
    while i < program.len()
        invariant declared is None, i <= program.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] program@[j] != 47,
        decreases program.len() - i,
    {
        if program[i] == b'/' {
            assert(program@[i as int] == 47u8);
            assert(program@.contains(47u8));
            return Ok("");
        }
        i += 1;
    }
    Err("tool resolution requires declared PATH".to_string())
}

pub fn require_process(check: Result<bool, String>) -> (out: Result<(), String>)
    ensures match check {
        Err(e) => out == Err::<(), String>(e),
        Ok(true) => out == Ok::<(), String>(()),
        Ok(false) => out matches Err(e) && e@ == "E_PROCESS_EVIDENCE: unsuccessful or inconsistent retained process"@,
    },
{
    if check? { Ok(()) }
    else { Err("E_PROCESS_EVIDENCE: unsuccessful or inconsistent retained process".to_string()) }
}

/// The original process must succeed before we compare its bytes, text and environment.
/// The digest operation can return its own error after the two streams match.
pub fn retained_process_matches<D, T, E>(
    exit_code: i32, failed: bool, digests: D, texts: T, environment: E,
) -> (out: Result<bool, String>)
    where D: FnOnce() -> bool, T: FnOnce() -> bool, E: FnOnce() -> Result<bool, String>,
    requires digests.requires(()), texts.requires(()), environment.requires(()),
    ensures if exit_code != 0 || failed {
        out == Ok::<bool, String>(false)
    } else {
        exists|hashes: bool| #[trigger] digests.ensures((), hashes)
            && if !hashes { out == Ok::<bool, String>(false) } else {
                exists|readable: bool| #[trigger] texts.ensures((), readable)
                    && if !readable { out == Ok::<bool, String>(false) } else { environment.ensures((), out) }
            }
    },
{
    if exit_code != 0 || failed || !digests() || !texts() { return Ok(false); }
    environment()
}
}

#[cfg(not(verus_keep_ghost))]
use crate::{CommandSpec, ProcessResult, resolve_program, run_process_observed_detailed, sha256};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
};
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Tool {
    pub program: String,
    pub path: PathBuf,
    pub basename: String,
    pub sha256: String,
    pub version: ProcessResult,
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary f5eb7d05044317622d1f3889612406caae6a0cec414937e2e7a24a8d34f70cf8 Resolve and invoke the native executable with the PATH admitted by search_path, then decode its OS path.
pub fn tool(
    root: &Path,
    program: &str,
    version_argv: &[String],
    env: &BTreeMap<String, String>,
    timeout: u64,
    limit: usize,
) -> Result<Tool, String> {
    // Empty PATH is explicit. resolve_program must not consult ambient PATH here.
    let declared = search_path(program.as_bytes(), env.get("PATH").map(String::as_str))?;
    let path = resolve_program(root, program, Some(declared))?;
    let spec = CommandSpec {
        program: path.to_str().ok_or("tool path UTF-8")?.into(),
        args: version_argv.to_vec(),
        env: env.clone(),
        timeout_seconds: timeout,
        output_limit_bytes: limit,
    };
    let version = crate::finish_detailed(run_process_observed_detailed(root, &spec, &[], None))?;
    Ok(Tool {
        program: program.into(),
        basename: path
            .file_name()
            .ok_or("tool basename")?
            .to_str()
            .ok_or("tool basename UTF-8")?
            .into(),
        path,
        sha256: version.sha256.clone(),
        version,
    })
}

/// Pure success and byte correspondence; no invocation or expected-version policy.
#[cfg(not(verus_keep_ghost))]
// verus-boundary a722604a14b09bfd8f78256e573813b194777535f65459b88dbe2d16ebee10d1 Supply byte digests, lossy UTF-8 rendering and the serialized environment to retained_process_matches and require_process.
pub fn process_success(p: &ProcessResult) -> Result<(), String> {
    require_process(retained_process_matches(
        p.exit_code,
        p.failure.is_some(),
        || p.stdout_sha256 == sha256(&p.stdout_bytes) && p.stderr_sha256 == sha256(&p.stderr_bytes),
        || {
            p.stdout == String::from_utf8_lossy(&p.stdout_bytes)
                && p.stderr == String::from_utf8_lossy(&p.stderr_bytes)
        },
        || Ok(p.environment_digest == crate::wire::digest(&p.environment)?),
    ))
}
