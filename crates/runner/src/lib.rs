//! Generic external judge transport. Host policy belongs to the registered judge.
#![allow(unexpected_cfgs)]
// The direct proof starts here. Cargo's status example imports this same
// admission function from its parent policy module.
#[cfg(all(verus_keep_ghost, feature = "linked-identifiers"))]
use super::paths as admission_paths;
#[cfg(not(verus_keep_ghost))]
use crate::verified_paths as admission_paths;
#[cfg(all(verus_keep_ghost, not(feature = "linked-identifiers")))]
use verified_status::paths as admission_paths;
#[cfg(not(verus_keep_ghost))]
pub use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
verus! {
pub fn admit_relative_path(value: &str) -> (out: Result<(), &str>)
    ensures match out {
        Ok(()) => admission_paths::relative_path(value.spec_bytes()),
        Err(invalid) => invalid@ == value@ && !admission_paths::relative_path(value.spec_bytes()),
    },
{
    if admission_paths::valid_relative_path(value.as_bytes()) { Ok(()) }
    else { Err(value) }
}
}

#[cfg(not(verus_keep_ghost))]
mod diagnostic_session;
#[cfg(not(verus_keep_ghost))]
pub mod process_error;
#[cfg(not(verus_keep_ghost))]
mod trace_source;
#[cfg(not(verus_keep_ghost))]
pub use diagnostic_session::{log_cli_error, logged_main, logged_main_at, maintain_runtime_logs};
#[cfg(not(verus_keep_ghost))]
pub mod artifact_disposal;
#[cfg(not(verus_keep_ghost))]
mod canonical_request;
#[cfg(not(verus_keep_ghost))]
mod checkout;
#[cfg(not(verus_keep_ghost))]
pub mod facts;
#[cfg(not(verus_keep_ghost))]
mod facts_binding;
#[cfg(not(verus_keep_ghost))]
mod facts_configs;
#[cfg(not(verus_keep_ghost))]
mod finding_registry;
#[cfg(not(verus_keep_ghost))]
pub mod git_facts_session;
#[cfg(not(verus_keep_ghost))]
pub mod judge_evidence;
#[cfg(not(verus_keep_ghost))]
mod process_child;
#[cfg(feature = "retention-test")]
#[doc(hidden)]
#[cfg(not(verus_keep_ghost))]
pub use process_child::direct_child_status_probe_count;
#[cfg(unix)]
#[cfg(not(verus_keep_ghost))]
mod process_ownership;
/// Existing selector owner resolves a host policy for provider consumers.
#[cfg(not(verus_keep_ghost))]
pub fn load_selected_config(root: &Path, path: &str) -> Result<Value, String> {
    facts_configs::load(root, path).map(|(_, _, config, _)| config)
}
#[cfg(unix)]
#[cfg(not(verus_keep_ghost))]
pub mod command_stream;
#[cfg(not(verus_keep_ghost))]
mod facts_inputs;
#[cfg(not(verus_keep_ghost))]
pub mod full;
#[cfg(not(verus_keep_ghost))]
pub mod initial;
#[cfg(not(verus_keep_ghost))]
pub mod input_file;
#[cfg(not(verus_keep_ghost))]
mod installed_query;
#[cfg(not(verus_keep_ghost))]
mod invocation_query;
#[cfg(not(verus_keep_ghost))]
pub mod maintenance_signal;
#[cfg(not(verus_keep_ghost))]
mod native_source;
#[cfg(not(verus_keep_ghost))]
pub mod observation;
#[cfg(not(verus_keep_ghost))]
pub mod observed_command;
#[cfg(not(verus_keep_ghost))]
pub mod ownership;
#[cfg(not(verus_keep_ghost))]
pub mod prepared;
#[cfg(not(verus_keep_ghost))]
pub mod process_fds;
#[cfg(not(verus_keep_ghost))]
mod publication;
#[cfg(not(verus_keep_ghost))]
pub mod retained_artifacts;
#[cfg(not(verus_keep_ghost))]
pub mod route_evidence;
#[cfg(not(verus_keep_ghost))]
pub mod scoped_report;
#[cfg(not(verus_keep_ghost))]
mod short_console;
#[cfg(not(verus_keep_ghost))]
pub mod source_coverage;
#[cfg(not(verus_keep_ghost))]
mod tool_version;
#[cfg(not(verus_keep_ghost))]
pub mod units;
#[cfg(not(verus_keep_ghost))]
pub mod verified_cargo_admission;
#[cfg(not(all(verus_keep_ghost, feature = "linked-identifiers")))]
pub mod verified_cli;
#[cfg(not(all(verus_keep_ghost, feature = "linked-identifiers")))]
pub mod verified_git_binding;
#[cfg(not(verus_keep_ghost))]
pub use chrono_identifiers as verified_identifiers;
#[cfg(not(verus_keep_ghost))]
pub mod verified_limits;
#[cfg(not(verus_keep_ghost))]
pub mod verified_paths;
#[path = "retained_artifacts/verified_release.rs"]
#[cfg(not(all(verus_keep_ghost, feature = "linked-identifiers")))]
pub mod verified_release;
#[cfg(not(verus_keep_ghost))]
pub mod verified_shallow_reads;
#[cfg(not(all(verus_keep_ghost, feature = "linked-identifiers")))]
pub mod verified_status;
#[cfg(all(verus_keep_ghost, not(feature = "linked-identifiers")))]
use verified_status::identifiers;
// The self-check binary runs this policy before dispatching the registered roots.
#[cfg(all(verus_keep_ghost, not(feature = "linked-identifiers")))]
#[path = "../../../.chrono-harness/runner-check/src/policy.rs"]
mod runner_check_policy;
#[cfg(all(verus_keep_ghost, not(feature = "linked-identifiers")))]
use runner_check_policy as policy;
#[cfg(all(verus_keep_ghost, not(feature = "linked-identifiers")))]
#[path = "../../../.chrono-harness/native-commands/src/main.rs"]
mod native_commands;
#[cfg(all(verus_keep_ghost, not(feature = "linked-identifiers")))]
#[path = "../../../.chrono-harness/runner-check/src/github.rs"]
mod runner_check_github;
#[cfg(all(verus_keep_ghost, not(feature = "linked-identifiers")))]
#[path = "../../../.chrono-harness/runner-check/src/legacy.rs"]
mod runner_check_legacy;
#[cfg(all(verus_keep_ghost, not(feature = "linked-identifiers")))]
#[path = "../../../.chrono-harness/runner-check/src/main.rs"]
mod runner_check_main;
#[cfg(all(verus_keep_ghost, not(feature = "linked-identifiers")))]
#[path = "../../../.chrono-harness/runner-check/src/native.rs"]
mod runner_check_native;
#[cfg(all(verus_keep_ghost, not(feature = "linked-identifiers")))]
#[path = "../../../.chrono-harness/runner-check/src/roots.rs"]
mod runner_check_roots;
// The isolated retention tests use the same identifier and custody checks.
#[cfg(all(verus_keep_ghost, not(feature = "linked-identifiers")))]
#[path = "../../test-process/src/lib.rs"]
mod test_process;
#[cfg(all(verus_keep_ghost, not(feature = "linked-identifiers")))]
#[path = "../../proofs/verifier/src/lib.rs"]
pub mod verified_verifier;
#[cfg(not(verus_keep_ghost))]
pub mod verified_verifier {
    pub use chrono_verifier::*;
    pub mod sources {
        pub use chrono_verifier::sources::*;
        pub mod continuity {
            pub use crate::source_endpoints::{FixedRead, observe, observe_endpoint};
            pub use chrono_verifier::sources::continuity::*;
        }
    }
}
#[cfg(not(verus_keep_ghost))]
mod source_endpoints;
#[cfg(not(verus_keep_ghost))]
pub use verified_status::{CheckResult, Status};
#[cfg(not(verus_keep_ghost))]
pub mod wire;
#[cfg(not(verus_keep_ghost))]
use crate::process_error::{ErrorRecord, Failure, NativeIoError};
#[cfg(not(verus_keep_ghost))]
use crate::verified_limits::{
    launch_policy::{self, Launch, LaunchBounds, LaunchText},
    process_failures,
};
#[cfg(unix)]
#[cfg(not(verus_keep_ghost))]
pub use publication::NativeOutput;
#[cfg(not(verus_keep_ghost))]
pub use publication::{publish_native_output, publish_output, publish_output_to};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use sha2::{Digest, Sha256};
#[cfg(not(verus_keep_ghost))]
use std::collections::BTreeSet;
#[cfg(not(verus_keep_ghost))]
use std::fs;
#[cfg(not(verus_keep_ghost))]
use std::io::{Read, Write};
#[cfg(not(verus_keep_ghost))]
use std::path::{Component, Path, PathBuf};
#[cfg(not(verus_keep_ghost))]
use std::process::{Command, Stdio};
#[cfg(not(verus_keep_ghost))]
use std::sync::{
    Arc, Barrier,
    atomic::{AtomicBool, Ordering},
};
#[cfg(not(verus_keep_ghost))]
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

#[cfg(not(verus_keep_ghost))]
pub const PROTOCOL: &str = "chrono-ci-judge/v1";

#[cfg(not(verus_keep_ghost))]
pub use cli_entry::logged_text_main;

#[derive(Debug, PartialEq, Eq)]
#[cfg(not(verus_keep_ghost))]
pub struct CliOutput {
    pub exit_code: u8,
    pub stdout: String,
    pub stderr: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct CommandSpec {
    pub program: String,
    #[serde(default)]
    pub args: Vec<String>,
    #[serde(default)]
    pub env: std::collections::BTreeMap<String, String>,
    pub timeout_seconds: u64,
    pub output_limit_bytes: usize,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct CheckConfig {
    pub schema: String,
    pub judge: CommandSpec,
    #[serde(deserialize_with = "strict_json_value")]
    pub policy: Value,
    pub report_path: String,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Request {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub scope: Option<units::Scope>,
    #[serde(default)]
    pub observations: Value,
    pub protocol: String,
    pub request_id: String,
    pub host_root: PathBuf,
    pub config_path: String,
    pub config_sha256: String,
    pub base: Option<String>,
    pub candidate: String,
    pub initial: bool,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Response {
    pub protocol: String,
    pub request_id: String,
    pub status: Status,
    pub results: Vec<CheckResult>,
    pub evidence: Value,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[cfg(not(verus_keep_ghost))]
pub struct StdinWrite {
    pub bytes: usize,
    pub sha256: String,
    pub complete: bool,
    pub errno: Option<i32>,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[cfg(not(verus_keep_ghost))]
pub struct ProcessResult {
    pub argv: Vec<String>,
    pub cwd: PathBuf,
    pub environment: std::collections::BTreeMap<String, String>,
    pub environment_digest: String,
    /// Actual process-engine capability carrier, separate from declared inputs.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ownership_fds: Option<String>,
    pub stdin_sha256: String,
    /// Bytes accepted by the pipe. This does not establish a child read.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub stdin_write: Option<StdinWrite>,
    pub stdout_bytes: Vec<u8>,
    pub stderr_bytes: Vec<u8>,
    #[serde(default)]
    pub stdout_complete: bool,
    #[serde(default)]
    pub stderr_complete: bool,
    pub stdout_sha256: String,
    pub stderr_sha256: String,
    pub failure: Option<String>,
    /// Structured failure evidence is additive to the historical string.  It
    /// is deliberately outside the judge-v1 request/response wire contract.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub failure_record: Option<ErrorRecord>,
    #[serde(skip)]
    pub(crate) failure_cause: Option<Arc<ProcessFailure>>,
    pub exit_code: i32,
    /// Actual process-owner drain and direct join, independent of command success.
    #[serde(default)]
    pub owned_work_joined: bool,
    /// Actual terminal signal, including cancellation; exit_code keeps its wire meaning.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub exit_signal: Option<i32>,
    pub stdout: String,
    pub stderr: String,
    pub executable: PathBuf,
    pub sha256: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub judge_version_process: Option<Box<ProcessResult>>,
    /// Retained process records bind the launch identity to this receipt.
    /// These fields are optional only for historical inline records.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub launcher_pid: Option<u32>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub child_pid: Option<u32>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub timeout_seconds: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub output_limit_bytes: Option<usize>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub launch_original: Option<Value>,
}

/// A process setup failure retains its structured owner record while the
/// public compatibility helpers continue returning the historical message.
#[derive(Debug)]
#[cfg(not(verus_keep_ghost))]
pub(crate) struct ProcessFailure {
    pub(crate) message: String,
    pub(crate) error: Failure,
}

#[cfg(not(verus_keep_ghost))]
impl ProcessFailure {
    // verus-boundary 10b72df6dd1d0f12fe44e54656dfa8759780afa85a7a922bf1bee825daa63e66 Convert the domain strings for Failure and retain a separate copy of the native caller message.
    fn domain(code: impl Into<String>, message: impl Into<String>) -> Self {
        let message = message.into();
        let error = Failure::new(code, message.clone());
        Self { message, error }
    }

    // verus-boundary 1d2dbdf51298b0d5559fa79e2281b8dc488fee4fc2bc1c112ff2f0ddcae2323c Wrap the same std IO object with its domain code and native message for the process error record.
    fn native(code: impl Into<String>, message: impl Into<String>, source: std::io::Error) -> Self {
        let message = message.into();
        let error = Failure::wrap(code, message.clone(), NativeIoError::new(source));
        Self { message, error }
    }
}

#[cfg(not(verus_keep_ghost))]
impl From<String> for ProcessFailure {
    // verus-boundary 89fae333eb2c85cdef489f1d96635f54b5de68e98d31b72afce9afdc4583c8e9 Implement the std conversion of an owned message into the E_PROCESS record.
    fn from(message: String) -> Self {
        Self::domain("E_PROCESS", message)
    }
}

#[cfg(not(verus_keep_ghost))]
impl From<&str> for ProcessFailure {
    // verus-boundary decfd560ec19fb5eef829f88fd92d07069e657a2dc20b1cc491b744e26d6a0ea Forward a borrowed string to the owned ProcessFailure conversion.
    fn from(message: &str) -> Self {
        Self::from(message.to_string())
    }
}
#[cfg(not(verus_keep_ghost))]
impl From<std::io::Error> for ProcessFailure {
    // verus-boundary 9f0014561af3bfb6fdd847e50a27c3b7bccb3887bbde682669470d5eecab1840 Bind std IO ownership errors with their native display and original object.
    fn from(source: std::io::Error) -> Self {
        Self::native("E_PROCESS_OWNERSHIP", source.to_string(), source)
    }
}

#[derive(Debug)]
#[cfg(not(verus_keep_ghost))]
pub(crate) struct SharedProcessFailure(pub(crate) Arc<ProcessFailure>);
#[cfg(not(verus_keep_ghost))]
impl std::fmt::Display for SharedProcessFailure {
    // verus-boundary 6bbd277188f030d7e5763be9280c946f7afbc0c75426fe276ebd1fb50b4a5c0f Delegate formatting to the shared process error.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}
#[cfg(not(verus_keep_ghost))]
impl std::error::Error for SharedProcessFailure {
    // verus-boundary 5c38d38e616e6298a9fa1ab65204de5c0be2e44d23bd907a890167dbcc4d5de9 Expose the Arc target as the next native Error source.
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        Some(self.0.as_ref())
    }
}
#[cfg(not(verus_keep_ghost))]
impl crate::process_error::RecordedError for SharedProcessFailure {
    // verus-boundary 7fad083e20629ab2cfb0025d9d28a72b81bfcdab493a51de9316be65deb0adff Project the error node through the failure held by the shared native reference.
    fn error_node(&self) -> crate::process_error::ErrorNode {
        self.0.error.record().error
    }
}
#[cfg(not(verus_keep_ghost))]
impl ProcessFailure {
    // verus-boundary b55485c06d81aa49335df712db5d39d90168a070224661445bb01411f1347b1d Move the existing Arc into the ownership error while preserving the original message and source.
    fn shared(source: Arc<Self>) -> Self {
        Self {
            message: source.message.clone(),
            error: Failure::wrap(
                "E_PROCESS_OWNERSHIP",
                source.message.clone(),
                SharedProcessFailure(source),
            ),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl std::fmt::Display for ProcessFailure {
    // verus-boundary 21e7a06b2315a3aeeaffebd2f5d8779a88a0da867072c599e87c52921be9ca88 Write the native message to the supplied formatter.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}
#[cfg(not(verus_keep_ghost))]
impl std::error::Error for ProcessFailure {
    // verus-boundary 7f0f7095b46f52d29f02879b1a22d0ac76daf501417124f3f61bf557be34dad9 Borrow the retained Failure as a dynamic Error without replacing its source.
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        Some(&self.error)
    }
}
#[cfg(not(verus_keep_ghost))]
impl crate::process_error::RecordedError for ProcessFailure {
    // verus-boundary 3efb8d6c481aac4fd696026bd9e6cef46460e8d00c50221c85f8edc15f3aeaa1 Borrow the process failure and return its serialized error node.
    fn error_node(&self) -> crate::process_error::ErrorNode {
        self.error.record().error
    }
}

#[cfg(not(verus_keep_ghost))]
pub fn sha256(bytes: &[u8]) -> String {
    checkout::object_id_text(&Sha256::digest(bytes))
}
/// Transport bytes with bounded memory, returning their observed identity.
#[cfg(not(verus_keep_ghost))]
// verus-boundary c74cd681b4a76a019927a0b9a4426b5993d34f577e21014c747726af51195d79 Connects Read, Write and the SHA-256 state to copy_hash_stream, which checks each read, write and byte count.
pub fn copy_hashed(input: impl Read, output: impl Write) -> Result<(String, u64), String> {
    verified_status::copy_hash_stream(
        (input, output, Sha256::new()),
        [0_u8; 65536],
        |(mut input, output, hash), mut buffer| {
            let result = input.read(&mut buffer).map_err(|error| error.to_string());
            ((input, output, hash), buffer, result)
        },
        |buffer: &[u8; 65536]| buffer.as_slice(),
        |(input, mut output, hash), chunk| {
            let result = output.write_all(chunk).map_err(|error| error.to_string());
            ((input, output, hash), result)
        },
        |(input, output, mut hash), chunk| {
            hash.update(chunk);
            (input, output, hash)
        },
        |(_, _, hash)| checkout::object_id_text(&hash.finalize()),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 09069fc971e80f2eb7fad636e8a079a5ac4b9994a40d2987c97da86295451ebb Supplies path and open-handle metadata, the native open and the stream reader to regular_input.
pub fn file_identity(path: &Path) -> Result<(String, u64), String> {
    verified_paths::regular_input(
        fs::metadata(path)
            .map(|m| m.is_file())
            .map_err(|e| format!("{}: {e}", path.display())),
        || fs::File::open(path).map_err(|e| format!("{}: {e}", path.display())),
        |file| {
            file.metadata()
                .map(|m| m.is_file())
                .map_err(|e| e.to_string())
        },
        |file| copy_hashed(file, std::io::sink()),
        || format!("not a regular input file: {}", path.display()),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 4f0c268ac4c16d2d378719f37deed86217ce5d4383dc0666326a182d41fe6a99 Formats the invalid input returned by admit_relative_path.
pub fn relative_path(value: &str) -> Result<(), String> {
    admit_relative_path(value).map_err(|invalid| format!("invalid relative path: {invalid:?}"))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 64c562db48aa61d94ceace922b300a7a900ef8085c09a79f05ee4155798ce04a Projects the process error message from the detailed path check.
pub fn no_symlink_parents(root: &Path, relative: &str) -> Result<PathBuf, String> {
    no_symlink_parents_detailed(root, relative).map_err(|error| error.message)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary ee4289eb774ce38f6abb9bf3a2d0badf41c63cd83fb39976a7da9eb1b3b4ea88 Supplies path components, symlink metadata and native error rendering to checked_relative and no_symlink_path.
pub(crate) fn no_symlink_parents_detailed(
    root: &Path,
    relative: &str,
) -> Result<PathBuf, ProcessFailure> {
    verified_paths::checked_relative(
        relative,
        |invalid| format!("invalid relative path: {invalid:?}").into(),
        || {
            verified_paths::no_symlink_path(
                Path::new(relative).components(),
                root.to_path_buf(),
                |mut parts: std::path::Components<'_>| {
                    let part = parts.next();
                    (parts, part)
                },
                |mut path: PathBuf, part: std::path::Component<'_>| {
                    path.push(part);
                    path
                },
                |path: PathBuf| {
                    let observation = fs::symlink_metadata(&path)
                        .map(|metadata| metadata.file_type().is_symlink());
                    (path, observation)
                },
                |error: &std::io::Error| error.kind() == std::io::ErrorKind::NotFound,
            )
            .map_err(|failure| {
                failure.render(
                    |path: PathBuf| {
                        format!("symlink path is not allowed: {}", path.display()).into()
                    },
                    |error: std::io::Error| {
                        ProcessFailure::native("E_PROCESS_PATH_READ", error.to_string(), error)
                    },
                )
            })
        },
    )
}

/// Validate and prepare one registered publication destination before any
/// business or judge process is launched. Missing parent directories are part
/// of publication preparation; existing files at the final address may be
/// replaced, while symlinks and type-conflicting parents are rejected.
#[cfg(not(verus_keep_ghost))]
pub fn prepare_publication(root: &Path, relative: &str) -> Result<PathBuf, String> {
    relative_path(relative)?;
    let components: Vec<_> = Path::new(relative).components().collect();
    let target = root.join(relative);
    verified_paths::prepare_publication(
        &components,
        root.to_path_buf(),
        &target,
        |mut path: PathBuf, component: std::path::Component<'_>| {
            path.push(component);
            path
        },
        |path: PathBuf| {
            let observation =
                fs::symlink_metadata(&path).map(|metadata| verified_paths::PublicationMetadata {
                    symlink: metadata.file_type().is_symlink(),
                    directory: metadata.is_dir(),
                    file: metadata.is_file(),
                });
            (path, observation)
        },
        |error: &std::io::Error| error.kind() == std::io::ErrorKind::NotFound,
        |target: &PathBuf| target.parent(),
        |parent: &Path| fs::create_dir_all(parent),
        || no_symlink_parents(root, relative),
    )
    .map_err(|failure| {
        failure.render(
            |path: PathBuf| format!("symlink path is not allowed: {}", path.display()),
            |path: PathBuf| format!("publication parent is not a directory: {}", path.display()),
            |path: PathBuf| format!("publication destination is not a file: {}", path.display()),
            |error: std::io::Error| error.to_string(),
            |error: String| error,
        )
    })
}

/// Resolve the canonical path identities used by the live route validator.
/// Raw argv/cwd remain in the entry; this value is an additional retained
/// observation for portable offline comparison after the original root is gone.
#[cfg(not(verus_keep_ghost))]
pub fn resolve_invocation(
    root: &Path,
    entry: &Value,
    template: &[String],
    binding: &Value,
) -> Result<Value, String> {
    let argv: Vec<String> = serde_json::from_value(entry["argv"].clone())
        .map_err(|_| "E_ROUTE_MISSING: observed entry argv")?;
    let cwd = Path::new(
        entry["cwd"]
            .as_str()
            .ok_or("E_ROUTE_MISSING: observed cwd")?,
    );
    let expected = wire::binding_args(
        template,
        binding["base"].as_str().unwrap_or(""),
        binding["candidate"].as_str().unwrap_or(""),
    );
    if argv.len() != expected.len() || argv.is_empty() {
        return Err("E_ROUTE_MISSING: canonical argv differs".into());
    }
    let mut paths = vec![Value::Null; argv.len()];
    for (index, (actual, want)) in argv.iter().zip(&expected).enumerate() {
        if let Some(base) = wire::invocation_path(index, &expected) {
            let directory = match base {
                wire::InvocationBase::Root => root,
                wire::InvocationBase::Cwd => cwd,
            };
            let actual_path = fs::canonicalize(directory.join(actual))
                .map_err(|error| format!("E_ROUTE_MISSING: {error}"))?;
            let expected_path = fs::canonicalize(root.join(want))
                .map_err(|error| format!("E_ROUTE_MISSING: {error}"))?;
            if actual_path != expected_path {
                return Err("E_ROUTE_MISSING: canonical path differs".into());
            }
            paths[index] = serde_json::json!({
                "actual": actual_path,
                "expected": expected_path,
            });
        } else if actual != want {
            return Err("E_ROUTE_MISSING: canonical argv differs".into());
        }
    }
    let raw = serde_json::json!({"argv": argv, "cwd": cwd});
    Ok(serde_json::json!({
        "raw_digest": wire::digest(&raw)?,
        "paths": paths,
    }))
}

/// Validate a retained entry's live path identities without touching the
/// original checkout. The raw argv/cwd digest and non-path arguments remain
/// checked, while path equality comes from the identities captured live.
#[cfg(not(verus_keep_ghost))]
pub fn validate_invocation_observation(
    entry: &Value,
    template: &[String],
    binding: &Value,
) -> Result<(), String> {
    let argv: Vec<String> = serde_json::from_value(entry["argv"].clone())
        .map_err(|_| "E_ROUTE_MISSING: observed entry argv")?;
    let cwd = entry["cwd"]
        .as_str()
        .ok_or("E_ROUTE_MISSING: observed cwd")?;
    let expected = wire::binding_args(
        template,
        binding["base"].as_str().unwrap_or(""),
        binding["candidate"].as_str().unwrap_or(""),
    );
    let resolved = entry["resolved_paths"]
        .as_object()
        .ok_or("E_ROUTE_MISSING: resolved entry paths")?;
    let raw = serde_json::json!({"argv": argv, "cwd": cwd});
    if *resolved
        .get("raw_digest")
        .ok_or("E_ROUTE_MISSING: raw entry digest")?
        != wire::digest(&raw)?
    {
        return Err("E_ROUTE_MISSING: raw entry identity differs".into());
    }
    let paths = resolved
        .get("paths")
        .ok_or("E_ROUTE_MISSING: resolved entry paths")?
        .as_array()
        .ok_or("E_ROUTE_MISSING: resolved entry paths")?;
    if argv.len() != expected.len() || paths.len() != argv.len() || argv.is_empty() {
        return Err("E_ROUTE_MISSING: canonical argv differs".into());
    }
    for (index, (actual, want)) in argv.iter().zip(&expected).enumerate() {
        if wire::invocation_path(index, &expected).is_some() {
            let identity = paths[index]
                .as_object()
                .ok_or("E_ROUTE_MISSING: resolved path identity")?;
            let actual_path = identity
                .get("actual")
                .ok_or("E_ROUTE_MISSING: actual path identity")?
                .as_str()
                .ok_or("E_ROUTE_MISSING: resolved path identity")?;
            let expected_path = identity
                .get("expected")
                .ok_or("E_ROUTE_MISSING: expected path identity")?
                .as_str()
                .ok_or("E_ROUTE_MISSING: resolved path identity")?;
            if actual_path != expected_path || actual_path.is_empty() {
                return Err("E_ROUTE_MISSING: canonical path differs".into());
            }
        } else if !paths[index].is_null() || actual != want {
            return Err("E_ROUTE_MISSING: canonical argv differs".into());
        }
    }
    Ok(())
}

verus! {
/// Only a successfully decoded value can be converted. In particular a
/// conversion error must never replace a duplicate-member or framing error.
fn project_json<T,U,E,F>(decoded: Result<T,E>, convert: F) -> (out: Result<U,E>)
    where F: FnOnce(T) -> Result<U,E>,
    requires decoded is Ok ==> convert.requires((decoded->Ok_0,)),
    ensures match decoded {
        Err(error) => out == Err::<U,E>(error),
        Ok(value) => convert.ensures((value,),out),
    },
{
    convert(decoded?)
}

/// A quoted key can itself contain " at line ". A trailing quote means
/// there is no location suffix, even if the text search found a match.
fn duplicate_key_end(tail: &[u8], location: Option<usize>) -> (end: usize)
    requires location is Some ==> location->Some_0 <= tail.len(),
    ensures
        end <= tail.len(),
        end == if tail.len() > 0 && tail[tail.len() - 1] == b'"' {
            tail.len()
        } else { match location { Some(i) => i, None => tail.len() } },
{
    if !tail.is_empty() && tail[tail.len() - 1] == b'"' { tail.len() }
    else { match location { Some(i) => i, None => tail.len() } }
}
}

/// Deserialize an opaque JSON value while rejecting duplicate members recursively.
/// Typed consumers can apply this at dynamic fields without a second whole-document tree.
#[cfg(not(verus_keep_ghost))]
// verus-boundary bd376b26fbb43dd567906b764969abc3f696f271c049f088a5c7f24ed2cd5b89 Bind Serde recursion, literal parsing and diagnostic text to duplicate_key_end and project_json.
pub fn strict_json_value<'de, D: serde::Deserializer<'de>>(d: D) -> Result<Value, D::Error> {
    use serde::de::Error;

    let document = serde_yaml_ng::Value::deserialize(d).map_err(|error| {
        let message = error.to_string();
        if let Some(tail) = message.strip_prefix("duplicate entry with key ") {
            let end = duplicate_key_end(tail.as_bytes(), tail.rfind(" at line "));
            if let Ok(key) = litrs::StringLit::parse(&tail[..end]) {
                return D::Error::custom(format!(
                    "duplicate JSON member {}{}",
                    key.value(),
                    &tail[end..]
                ));
            }
        }
        error
    });
    project_json(document, |value| {
        serde_json::to_value(value).map_err(D::Error::custom)
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary d611c7162ec4e159ebf41f55251f28c8d39d7eedcac8a718ccd4d88f3d1489eb Supply the actual strict value and serde_json end check to checked_value and render the first native error.
pub fn json(bytes: &[u8]) -> Result<Value, String> {
    let mut d = serde_json::Deserializer::from_slice(bytes);
    let parsed = strict_json_value(&mut d);
    verified_git_binding::checked_value(parsed, |_| d.end()).map_err(|e| e.to_string())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 409700a4705a75a70e0f8369eae77c6e7444e429b595a135123b563dbd5b279b Pass the complete document and Serde target conversion to project_json.
pub fn decode<T: serde::de::DeserializeOwned>(bytes: &[u8]) -> Result<T, String> {
    project_json(json(bytes), |value| {
        serde_json::from_value(value).map_err(|e| e.to_string())
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary cb6f77b5df58cfbd272f268f1ed7f1ea57ec80acf98782051e8076e527c05899 Supply filesystem bytes or the path diagnostic to project_json, json and scoped_config.
pub fn load_config(path: &Path) -> Result<CheckConfig, String> {
    let bytes = fs::read(path).map_err(|e| format!("{}: {e}", path.display()));
    project_json(project_json(bytes, |data| json(&data)), scoped_config)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary ff63147f5fc616755d2056d894bb3d871653cb59a4a18cc7673de1b7d7041d4e Bind the Serde result, actual profile fields, command and publication checks to checked_value and check_ci_profile.
fn scoped_config(value: Value) -> Result<CheckConfig, String> {
    let parsed = serde_json::from_value(value).map_err(|e| e.to_string());
    verified_git_binding::checked_value(parsed, |c: &CheckConfig| {
        verified_git_binding::check_ci_profile(
            &c.schema,
            &c.report_path,
            || validate_command(&c.judge),
            |invalid| format!("invalid relative path: {invalid:?}"),
            || units::reference_publication(c).map(|_| ()),
        )
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 54e65418cb14c7f168920ec50e8a34293f59fb3b5e6823707b296fa6e2eae792 Pass the actual argv, environment map and execution limits to command_valid and render the public error.
pub fn validate_command(s: &CommandSpec) -> Result<(), String> {
    if !launch_policy::command_valid(
        s.program.as_bytes(),
        &s.args,
        &s.env,
        s.timeout_seconds,
        s.output_limit_bytes,
    ) {
        return Err("invalid command/bounds".into());
    }
    Ok(())
}
/// Ordered lexical candidates for live resolution and historical invocation verification.
/// Passing a PATH override avoids consulting the collector's ambient PATH.
#[cfg(not(verus_keep_ghost))]
pub fn program_candidates(
    root: &Path,
    program: &str,
    path_override: Option<&str>,
) -> Result<Vec<PathBuf>, String> {
    let root = if root.is_absolute() {
        root.to_path_buf()
    } else {
        std::env::current_dir()
            .map_err(|e| e.to_string())?
            .join(root)
    };
    let raw = Path::new(program);
    let paths = if raw.is_absolute() {
        vec![raw.to_path_buf()]
    } else if program.contains('/') {
        vec![root.join(raw)]
    } else {
        let path = path_override
            .map(std::ffi::OsString::from)
            .or_else(|| std::env::var_os("PATH"))
            .ok_or("PATH is missing")?;
        std::env::split_paths(&path)
            .map(|p| {
                if p.is_absolute() {
                    p.join(raw)
                } else {
                    root.join(p).join(raw)
                }
            })
            .collect()
    };
    Ok(paths)
}
#[cfg(not(verus_keep_ghost))]
pub fn resolve_program(
    root: &Path,
    program: &str,
    path_override: Option<&str>,
) -> Result<PathBuf, String> {
    for p in program_candidates(root, program, path_override)? {
        if p.is_file() {
            // Preserve the invocation basename: rustup/cargo and other multicall tools
            // select behavior from argv[0]. Reading p still hashes the target bytes.
            return Ok(p);
        }
    }
    Err(format!("executable not found: {program}"))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary f9703a3ef1b0710c391618032d24864380f08ebe7013d5b7e1a484e5b8afd239 Supply the inherited launch and declared timeout to the process engine and project the completed result.
pub fn run_process(root: &Path, s: &CommandSpec, input: &[u8]) -> Result<ProcessResult, String> {
    finish_process(finish_detailed(run_process_inner(
        root,
        s,
        input,
        Launch::Inherited,
        Duration::from_secs(s.timeout_seconds),
        None,
    ))?)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary eaa4ca59a75680c017fd8d840688de28b8fd2ab9a226196fac920f90777394bd Move the recorded failure into completed_value alongside the actual ProcessResult.
fn finish_process(mut p: ProcessResult) -> Result<ProcessResult, String> {
    command_stream::completed_value(p.failure.take(), p)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary baf30e11574f14c37e84586e724feab33e3aab65185ea9f543f2ed07e519890a Project the native prelaunch message without discarding a returned ProcessResult.
fn finish_detailed(p: Result<ProcessResult, ProcessFailure>) -> Result<ProcessResult, String> {
    p.map_err(|failure| failure.message)
}
/// Same engine, retaining partial output and true exit even when a process bound fires.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 9cffe569021ccd33ee0d210d4c4abe779cdebc48e84b957c6eb2b005c1d197fa Bind Launch::Observed and the command timeout to the process engine without an evidence directory.
pub fn run_process_observed(
    root: &Path,
    s: &CommandSpec,
    input: &[u8],
    digest: &str,
) -> Result<ProcessResult, String> {
    finish_detailed(run_process_inner(
        root,
        s,
        input,
        Launch::Observed(digest),
        Duration::from_secs(s.timeout_seconds),
        None,
    ))
}
/// Preserve a caller's finer acquisition deadline through the same engine.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 8ae48e7937c3dcf572b70efdeef3d04e00462f5be970e5e733ad540c1d1c5801 Forward the observed digest and exact caller deadline to the process engine.
pub fn run_process_observed_for(
    root: &Path,
    s: &CommandSpec,
    input: &[u8],
    digest: &str,
    timeout: Duration,
) -> Result<ProcessResult, String> {
    finish_detailed(run_process_inner(
        root,
        s,
        input,
        Launch::Observed(digest),
        timeout,
        None,
    ))
}

/// Optional live consumers of the same bounded original stream readers.
/// Writers must return from IO; a failed writer is detached while both pipes drain.
#[cfg(not(verus_keep_ghost))]
pub struct ProcessForward<'a> {
    pub stdout: &'a mut (dyn Write + Send),
    pub stderr: &'a mut (dyn Write + Send),
}

/// Same owned process engine and acquisition deadline, with live output forwarding.
/// A forwarding failure is retained alongside the actual child status.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 154a3820c7c56aaba5e9cb44cab5c4c04997b7c1d609a08397f48f6d1c3f10b8 Pass both borrowed stream writers, deadline and observed image to the native process engine.
pub fn run_process_observed_forwarded_for(
    root: &Path,
    s: &CommandSpec,
    input: &[u8],
    digest: &str,
    timeout: Duration,
    forward: ProcessForward<'_>,
) -> Result<ProcessResult, String> {
    finish_detailed(run_process_inner_with_stdout(
        root,
        s,
        input,
        Launch::Observed(digest),
        timeout,
        s.output_limit_bytes,
        None,
        Some(forward),
    ))
}

/// Runner-owned wire callers use this variant to retain prelaunch causes.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 8a9ecf1796dc7770e1997388c9c60ac8dce5e905fac0a634404752944b9f188f Bind the optional native digest through launch to the first or observed mode and retain structured errors.
pub(crate) fn run_process_observed_detailed(
    root: &Path,
    s: &CommandSpec,
    input: &[u8],
    digest: Option<&str>,
) -> Result<ProcessResult, ProcessFailure> {
    run_process_inner(
        root,
        s,
        input,
        verified_limits::launch(digest, Launch::Observed, || Launch::First),
        Duration::from_secs(s.timeout_seconds),
        None,
    )
}
/// Explicit originals for a consumer that can be terminated by an enclosing owner.
/// Stream files contain only bytes actually read, within the unchanged output bound.
/// A launch record is not a terminal receipt; absent terminal evidence stays unknown.
#[cfg(not(verus_keep_ghost))]
pub struct ProcessEvidence<'a> {
    /// Explicit storage owner, independent of the command's working directory.
    pub root: &'a Path,
    pub stdout: &'a Path,
    pub stderr: &'a Path,
    pub launch: &'a Path,
    /// Existing directory owner; its caller seals the whole operation after joining.
    pub publication: Option<&'a retained_artifacts::retention::Publication>,
}
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct LaunchEvidence {
    schema: String,
    launcher_pid: u32,
    child_pid: u32,
    argv: Vec<String>,
    cwd: PathBuf,
    executable: PathBuf,
    sha256: String,
    environment_digest: String,
    #[serde(default)]
    ownership_fds: Option<String>,
    stdin_sha256: String,
    timeout_seconds: u64,
    output_limit_bytes: usize,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ed04a0d96b9f2544ca4fe91abede974fc93ae56e741391d029ed9d20dec48349 Project the detailed launch evidence error into the public message.
pub fn validate_launch_evidence(path: &Path, process: &ProcessResult) -> Result<(), String> {
    validate_launch_evidence_detailed(path, process).map_err(|failure| failure.message)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 5b42ffeb4463d762e3d6f6abf74041c9ec1f3068f0df380b928a011c13ce173a Read the native launch file, wrap IO errors with their source and pass the bytes to receipt validation.
fn validate_launch_evidence_detailed(
    path: &Path,
    process: &ProcessResult,
) -> Result<(), ProcessFailure> {
    let bytes = fs::read(path).map_err(|e| {
        ProcessFailure::native(
            "E_PROCESS_LAUNCH_EVIDENCE",
            format!("launch evidence read: {e}"),
            e,
        )
    })?;
    validate_launch_evidence_bytes(&bytes, process).map_err(ProcessFailure::from)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 52fccefcf760c98934a6750a14f8a59a551a59c8ad6142f6d2a0df0bd5dc82f4 Decode the wire record and pass borrowed fields, native Path comparisons and receipt_bounds to check_launch. Format the ordered field list.
pub(crate) fn validate_launch_evidence_bytes(
    bytes: &[u8],
    process: &ProcessResult,
) -> Result<(), String> {
    let record: LaunchEvidence =
        decode(&bytes).map_err(|e| format!("launch evidence decode: {e}"))?;
    let expected = launch_policy::receipt_bounds(
        process.child_pid,
        process.launcher_pid,
        process.timeout_seconds,
        process.output_limit_bytes,
    )?;
    launch_policy::check_launch(
        &record.schema,
        LaunchBounds {
            child_pid: record.child_pid,
            launcher_pid: record.launcher_pid,
            timeout_seconds: record.timeout_seconds,
            output_limit_bytes: record.output_limit_bytes,
        },
        expected,
        LaunchText {
            argv: &record.argv,
            digest: &record.sha256,
            environment: &record.environment_digest,
            ownership: record.ownership_fds.as_deref(),
            stdin: &record.stdin_sha256,
        },
        LaunchText {
            argv: &process.argv,
            digest: &process.sha256,
            environment: &process.environment_digest,
            ownership: process.ownership_fds.as_deref(),
            stdin: &process.stdin_sha256,
        },
        record.cwd == process.cwd,
        record.executable == process.executable,
    )
    .map_err(|fields| {
        format!(
            "launch evidence does not match process receipt: {}",
            fields.join(",")
        )
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary ac94a95b87c97b7598f216d1319daed74dea62eaf62d2fd77d3570d5a032a7f6 Bind the command timeout to the retained process entry.
pub fn run_process_observed_retained(
    root: &Path,
    s: &CommandSpec,
    input: &[u8],
    digest: &str,
    evidence: &ProcessEvidence<'_>,
) -> Result<ProcessResult, String> {
    run_process_observed_retained_for(
        root,
        s,
        input,
        digest,
        Duration::from_secs(s.timeout_seconds),
        evidence,
    )
}

/// Retain live originals with the caller's exact acquisition deadline, using the same engine.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 4527d859d8efd8aa86cae28607f4811eb3a2f30af9498db8796b8448c144207f Supply the evidence directory, digest and caller deadline to the native process engine.
pub fn run_process_observed_retained_for(
    root: &Path,
    s: &CommandSpec,
    input: &[u8],
    digest: &str,
    timeout: Duration,
    evidence: &ProcessEvidence<'_>,
) -> Result<ProcessResult, String> {
    finish_detailed(run_process_inner(
        root,
        s,
        input,
        Launch::Observed(digest),
        timeout,
        Some(evidence),
    ))
}

#[cfg(not(verus_keep_ghost))]
fn evidence_path(root: &Path, path: &Path, label: &str) -> Result<PathBuf, ProcessFailure> {
    let absolute = if path.is_absolute() {
        path.to_path_buf()
    } else {
        root.join(path)
    };
    let parent = absolute
        .parent()
        .ok_or_else(|| format!("{label} evidence parent missing"))?;
    let parent = fs::canonicalize(parent).map_err(|error| {
        ProcessFailure::native(
            "E_PROCESS_EVIDENCE_PATH",
            format!("{label} evidence parent: {error}"),
            error,
        )
    })?;
    let absolute = parent.join(
        absolute
            .file_name()
            .ok_or_else(|| format!("{label} evidence path missing"))?,
    );
    let relative = absolute
        .strip_prefix(root)
        .map_err(|_| format!("{label} evidence escapes host root"))?
        .to_str()
        .ok_or_else(|| format!("{label} evidence path is not UTF-8"))?;
    let checked = no_symlink_parents_detailed(root, relative)?;
    let mut parent = checked
        .parent()
        .ok_or_else(|| format!("{label} evidence parent missing"))?;
    loop {
        match fs::symlink_metadata(parent) {
            Ok(metadata) if metadata.file_type().is_symlink() => {
                return Err(format!("{label} evidence parent is a symlink").into());
            }
            Ok(metadata) if !metadata.is_dir() => {
                return Err(format!("{label} evidence parent is not a directory").into());
            }
            Ok(_) => {}
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                return Err(format!("{label} evidence parent missing").into());
            }
            Err(error) => {
                return Err(ProcessFailure::native(
                    "E_PROCESS_EVIDENCE_PATH",
                    format!("{label} evidence parent: {error}"),
                    error,
                ));
            }
        }
        if parent == root {
            break;
        }
        parent = parent
            .parent()
            .ok_or_else(|| format!("{label} evidence escaped host root"))?;
    }
    if let Ok(metadata) = fs::symlink_metadata(&checked) {
        if metadata.file_type().is_symlink() {
            return Err(format!("{label} evidence path is a symlink").into());
        }
        if !metadata.is_file() {
            return Err(format!("{label} evidence path is not a regular file").into());
        }
    }
    Ok(checked)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 385cf8747e6274fe03dc1e3ea89433ff81b56ba9861cff62dfd4596b60050557 Map the three labeled native path lookups to the ordered evidence_paths checks.
fn validate_process_evidence_paths(
    root: &Path,
    evidence: &ProcessEvidence<'_>,
) -> Result<(PathBuf, PathBuf, PathBuf), ProcessFailure> {
    launch_policy::evidence_paths(
        || evidence_path(root, evidence.stdout, "stdout"),
        || evidence_path(root, evidence.stderr, "stderr"),
        || evidence_path(root, evidence.launch, "launch"),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8938d70f5c8d41481ece87a34a4a24fbf1a3d675f99227f91bf3c51c185dc8ad Bind Path stripping, file_identity and JSON encoding to descriptor.
fn launch_descriptor(root: &Path, path: &Path) -> Option<Value> {
    launch_policy::descriptor(
        path.strip_prefix(root).ok().and_then(Path::to_str),
        || file_identity(path).ok().map(|(digest, _)| digest),
        |relative, digest| serde_json::json!({"path": relative, "sha256": digest}),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 376e64e7d543d598b865df5cf20bb26d1d0952eaa27b959f9bb985b56ad0fb1b Supply symlink_metadata, NotFound, native errors and unlink to cleanup_original.
fn cleanup_evidence_path(path: &Path) -> Result<(), ProcessFailure> {
    let native = |error| {
        ProcessFailure::native(
            "E_PROCESS_EVIDENCE_CLEANUP",
            format!("{}: {error}", path.display()),
            error,
        )
    };
    launch_policy::cleanup_original(
        fs::symlink_metadata(path)
            .map(|m| (m.file_type().is_symlink(), m.is_file()))
            .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e)),
        native,
        |link| {
            let kind = if link { "symlink" } else { "non-file" };
            format!("evidence cleanup refused {kind} {}", path.display()).into()
        },
        || fs::remove_file(path).map_err(native),
    )
}
// The existing process engine owns termination on errors and unwinding too.
#[cfg(not(verus_keep_ghost))]
struct OwnedProcess {
    child: process_child::DirectChild,
    #[cfg(unix)]
    ownership: process_ownership::Launch,
    joined: bool,
}
#[cfg(not(verus_keep_ghost))]
impl Drop for OwnedProcess {
    // verus-boundary e901a03337633aa9afb47f90f527ea62bee2f977a89833b3bf4467c6c8b99a96 Bind cleanup_child to Unix owner drain and group termination, then direct child termination and wait.
    fn drop(&mut self) {
        process_child::cleanup_child(
            self.joined,
            self,
            |owner| {
                #[cfg(unix)]
                {
                    owner.ownership.drain();
                    unsafe {
                        libc::kill(-(owner.child.id() as i32), libc::SIGKILL);
                    }
                }
                let _ = owner.child.kill();
                owner
            },
            |owner| {
                let _ = owner.child.wait();
            },
        );
    }
}
/// Acquire explicitly bounded input data on stdout without increasing stderr's
/// diagnostic bound. The caller owns input eligibility, size and identity checks.
/// Original process bytes, hashes, exit status and failures use the same engine.
#[cfg(not(verus_keep_ghost))]
// verus-boundary e6f32c841aeabd90d4fcfe68e5ccdbb178373cbaeec676982cd37a23d1fa8836 Supply the distinct stdout acquisition bound and declared deadline to the observed engine.
pub fn run_process_observed_data(
    root: &Path,
    s: &CommandSpec,
    input: &[u8],
    digest: &str,
    stdout_limit: usize,
) -> Result<ProcessResult, String> {
    finish_detailed(run_process_inner_with_stdout(
        root,
        s,
        input,
        Launch::Observed(digest),
        Duration::from_secs(s.timeout_seconds),
        stdout_limit,
        None,
        None,
    ))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 209ec7662a7063f1ce2ff27c1eb4489443e80df8ee4cff2365daed72dea5e461 Forward the declared stdout limit and serialize argv, cwd, stdin and expected digest on prelaunch failure.
fn run_process_inner(
    root: &Path,
    s: &CommandSpec,
    input: &[u8],
    launch: Launch<'_>,
    timeout: Duration,
    evidence: Option<&ProcessEvidence<'_>>,
) -> Result<ProcessResult, ProcessFailure> {
    run_process_inner_with_stdout(
        root,
        s,
        input,
        launch,
        timeout,
        s.output_limit_bytes,
        evidence,
        None,
    )
    .map_err(|mut failure| {
        failure.error = failure
            .error
            .at(
                "argv",
                serde_json::json!(
                    std::iter::once(&s.program)
                        .chain(&s.args)
                        .collect::<Vec<_>>()
                ),
            )
            .at("cwd", root.to_string_lossy().into_owned())
            .at("stdin_sha256", sha256(input))
            .at(
                "expected_executable_sha256",
                serde_json::json!(launch.digest()),
            )
            .at("operation_started", false);
        failure
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary b8fd95da9d61b481a92f5fb0ef3c22c687144ab9c9a97ea0c5c9953c5876ef2e Read and hash the executable bytes, preserving the IO cause and supplying the digest mismatch error to checked_image.
fn executable_digest(executable: &Path, expected: Option<&str>) -> Result<String, ProcessFailure> {
    launch_policy::checked_image(
        fs::read(executable)
            .map(|bytes| sha256(&bytes))
            .map_err(|e| ProcessFailure::native("E_PROCESS_EXECUTABLE_READ", e.to_string(), e)),
        expected,
        || {
            ProcessFailure::domain(
                "E_PROCESS_EXECUTABLE_DIGEST",
                "prelaunch executable digest mismatch",
            )
        },
    )
}

#[cfg(not(verus_keep_ghost))]
fn run_process_inner_with_stdout(
    root: &Path,
    s: &CommandSpec,
    input: &[u8],
    launch: Launch<'_>,
    timeout: Duration,
    stdout_limit: usize,
    evidence: Option<&ProcessEvidence<'_>>,
    forward: Option<ProcessForward<'_>>,
) -> Result<ProcessResult, ProcessFailure> {
    let span = tracing::info_span!(
        "process",
        launcher_pid = std::process::id(),
        child_pid = tracing::field::Empty,
    );
    let _entered = span.enter();
    tracing::debug!(
        event_id = "process.preparing",
        program = s.program,
        "preparing bounded process invocation"
    );
    validate_command(s)?;
    let executable = launch.executable(
        stdout_limit,
        Path::new(&s.program).is_absolute(),
        || resolve_program(root, &s.program, s.env.get("PATH").map(String::as_str)),
        || PathBuf::from(&s.program),
    )?;
    let root = fs::canonicalize(root)
        .map_err(|e| ProcessFailure::native("E_PROCESS_CWD", format!("process cwd: {e}"), e))?;
    let publication = evidence.and_then(|paths| paths.publication);
    let evidence_root = evidence
        .map(|paths| {
            fs::canonicalize(paths.root).map_err(|e| {
                ProcessFailure::native(
                    "E_PROCESS_EVIDENCE_PATH",
                    format!("process evidence root: {e}"),
                    e,
                )
            })
        })
        .transpose()?;
    let evidence_paths = evidence
        .zip(evidence_root.as_deref())
        .map(|(paths, storage_root)| validate_process_evidence_paths(storage_root, paths))
        .transpose()?;
    let evidence = evidence_paths
        .as_ref()
        .map(|(stdout, stderr, launch)| ProcessEvidence {
            root: evidence_root.as_deref().expect("validated evidence root"),
            stdout,
            stderr,
            launch,
            publication,
        });
    let launcher_pid = std::process::id();
    let mut environment = if !launch.inherits() {
        s.env.clone()
    } else {
        installed_query::child_environment(s)
    };
    let stdin_sha256 = sha256(input);
    let hash = executable_digest(&executable, launch.digest())?;
    let mut command = Command::new(&executable);
    command
        .args(&s.args)
        .env_clear()
        .envs(&environment)
        .current_dir(&root)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        command.process_group(0);
    }
    let mut stream_publications = Vec::new();
    let mut enrolled_streams = [None, None];
    if let Some(paths) = &evidence {
        for (index, (path, bound)) in [
            (paths.stdout, stdout_limit),
            (paths.stderr, s.output_limit_bytes),
        ]
        .into_iter()
        .enumerate()
        {
            if let Some(publication) = paths.publication {
                let path = publication.write_destination(path, bound as u64)?;
                enrolled_streams[index] = Some(fs::File::create_new(path).map_err(|e| {
                    ProcessFailure::native("E_PROCESS_EVIDENCE", format!("stream original: {e}"), e)
                })?);
                continue;
            }
            let relative = path
                .strip_prefix(paths.root)
                .map_err(|e| e.to_string())?
                .to_str()
                .ok_or("stream path UTF-8")?;
            if publication.is_none()
                && retained_artifacts::retention::Inventory::adopted(paths.root)?
                    .is_some_and(|i| i.accepts("check-original", relative))
            {
                let publication = retained_artifacts::retention::create_adopted_for_consumer(
                    paths.root, "check-original", path, false,
                    serde_json::json!({"kind":"process-stream","stream":index,"stdin_sha256":stdin_sha256,"outcome":"not-established"}),
                    Some(bound as u64), "publication-recheck"
                )?.ok_or("stream publication adoption changed")?;
                enrolled_streams[index] = Some(
                    fs::OpenOptions::new()
                        .write(true)
                        .open(path)
                        .map_err(|e| e.to_string())?,
                );
                stream_publications.push(publication);
            }
        }
    }
    #[cfg(unix)]
    let _transfer = process_fds::Transfer::prepare(&mut command)?;
    #[cfg(unix)]
    let ownership_fds = {
        environment.remove(process_fds::ENV);
        _transfer.value.clone()
    };
    #[cfg(not(unix))]
    let ownership_fds = None;
    let environment_digest = wire::digest(&environment)?;
    #[cfg(unix)]
    let ownership = process_ownership::Launch::prepare()?;
    #[cfg(unix)]
    ownership.configure(&mut command);
    // The record has one schema and producer. Reserve its actual metadata
    // bound before spawn, using the widest possible child PID representation.
    let launch_record = evidence.as_ref().map(|_| serde_json::json!({
        "schema": "chrono-process-launch/v2",
        "launcher_pid": launcher_pid, "child_pid": u32::MAX,
        "argv": std::iter::once(executable.to_string_lossy().into_owned()).chain(s.args.clone()).collect::<Vec<_>>(),
        "cwd": root, "executable": executable, "sha256": hash,
        "environment_digest": environment_digest,
        "ownership_fds": ownership_fds, "stdin_sha256": stdin_sha256,
        "timeout_seconds": s.timeout_seconds, "output_limit_bytes": s.output_limit_bytes,
    }));
    if let (Some(paths), Some(publication), Some(record)) =
        (evidence.as_ref(), publication, launch_record.as_ref())
    {
        publication.reserve_external_file(
            paths.launch,
            serde_json::to_vec(record).map_err(|e| e.to_string())?.len() as u64,
        )?;
    }
    // Delay file creation until every setup operation above has succeeded.
    // If spawn itself fails, these are the only files this invocation created
    // and can be removed without touching a pre-existing address.
    let (stdout_original, stderr_original) = match evidence.as_ref() {
        Some(paths) => {
            let stdout = match enrolled_streams[0].take() {
                Some(file) => file,
                None => fs::File::create_new(paths.stdout).map_err(|e| {
                    ProcessFailure::native("E_PROCESS_EVIDENCE", format!("stdout original: {e}"), e)
                })?,
            };
            let stderr = match enrolled_streams[1]
                .take()
                .map(Ok)
                .unwrap_or_else(|| fs::File::create_new(paths.stderr))
            {
                Ok(file) => file,
                Err(error) => {
                    drop(stdout);
                    let cleanup = if stream_publications.is_empty() && paths.publication.is_none() {
                        cleanup_evidence_path(paths.stdout).err()
                    } else {
                        None
                    };
                    let message = match &cleanup {
                        Some(cleanup) => {
                            format!("stderr original: {error}; evidence cleanup: {cleanup}")
                        }
                        None => format!("stderr original: {error}"),
                    };
                    let mut failure = ProcessFailure::native("E_PROCESS_EVIDENCE", message, error);
                    if let Some(cleanup) = cleanup {
                        failure.error = failure.error.with_related("evidence_cleanup", cleanup);
                    }
                    return Err(failure);
                }
            };
            (Some(stdout), Some(stderr))
        }
        None => (None, None),
    };
    let mut result = std::thread::scope(|scope| {
        let launched = {
            // Rust's macOS pipe setup uses pipe + fcntl rather than pipe2.
            // Another managed fork in that interval can inherit a sibling's
            // output writer and hold its EOF until the unrelated child exits.
            // Serialize only spawn; running children and stream readers remain
            // independent, including the ownership observer's launch handshake.
            #[cfg(target_os = "macos")]
            let _spawn = {
                static SPAWN: std::sync::Mutex<()> = std::sync::Mutex::new(());
                SPAWN.lock().unwrap_or_else(|error| error.into_inner())
            };
            command.spawn()
        };
        let child = match launched {
            Ok(child) => child,
            Err(e) => {
                drop(stdout_original);
                drop(stderr_original);
                let cleanup = evidence
                    .as_ref()
                    .filter(|paths| stream_publications.is_empty() && paths.publication.is_none())
                    .map(|paths| {
                        [paths.stdout, paths.stderr]
                            .into_iter()
                            .filter_map(|path| cleanup_evidence_path(path).err())
                            .collect::<Vec<_>>()
                    });
                let cleanup = cleanup.filter(|errors| !errors.is_empty());
                #[cfg(unix)]
                let detail = ownership.spawn_error(&e);
                #[cfg(not(unix))]
                let detail = e.to_string();
                let cleanup_note = cleanup
                    .as_ref()
                    .map(|errors| {
                        format!(
                            "; evidence cleanup: {}",
                            errors
                                .iter()
                                .map(ToString::to_string)
                                .collect::<Vec<_>>()
                                .join("; ")
                        )
                    })
                    .unwrap_or_default();
                let mut failure = ProcessFailure::native(
                    "E_PROCESS_SPAWN",
                    format!("{}: {detail}{cleanup_note}", executable.display()),
                    e,
                );
                failure.error = failure
                    .error
                    .at("executable", executable.to_string_lossy().into_owned());
                #[cfg(unix)]
                {
                    failure.error = failure.error.at("ownership", ownership.spawn_observation());
                }
                if !cleanup_note.is_empty() {
                    failure.error = failure
                        .error
                        .at("evidence_cleanup", cleanup_note.trim_start_matches("; "));
                }
                for cleanup in cleanup.into_iter().flatten() {
                    failure.error = failure.error.with_related("evidence_cleanup", cleanup);
                }
                return Err(failure);
            }
        };
        let mut owner = OwnedProcess {
            child: process_child::DirectChild::new(child),
            #[cfg(unix)]
            ownership,
            joined: false,
        };
        let pid = owner.child.id();
        span.record("child_pid", pid);
        tracing::debug!(
            event_id = "process.launched",
            argv = %serde_json::to_string(&std::iter::once(executable.to_string_lossy().as_ref()).chain(s.args.iter().map(String::as_str)).collect::<Vec<_>>()).expect("argv serialize"),
            cwd = %root.display(), executable_sha256 = hash,
            environment_sha256 = environment_digest, stdin_sha256,
            timeout_seconds = s.timeout_seconds, output_limit_bytes = s.output_limit_bytes,
            "actual child started; no terminal result established",
        );
        #[cfg(unix)]
        owner.ownership.log_identity();
        let publication_failure = evidence.as_ref().and_then(|paths| {
            let mut record = launch_record.as_ref().expect("prepared launch record").clone();
            record["child_pid"] = serde_json::json!(pid);
            let published = (|| -> Result<(), Failure> {
                let relative = paths.launch.strip_prefix(paths.root).map_err(|e|Failure::new("E_PROCESS_EVIDENCE",e.to_string()))?.to_str().ok_or_else(||Failure::new("E_PROCESS_EVIDENCE","launch path UTF-8"))?;
                let raw = serde_json::to_vec(&record).map_err(|e|Failure::new("E_PROCESS_EVIDENCE",e.to_string()))?;
                if publication.is_none() && retained_artifacts::retention::publish_pending_original(paths.root, "check-original", relative, &raw,
                    serde_json::json!({"kind":"process-launch","child_pid":pid,"outcome":"not-established"})).map_err(|e|Failure::new("E_PROCESS_EVIDENCE",e))? { return Ok(()); }
                let mut original = tempfile::NamedTempFile::new_in(
                    paths
                        .launch
                        .parent()
                        .ok_or_else(|| Failure::new("E_PROCESS_EVIDENCE", "launch original parent missing"))?,
                )
                .map_err(|e| Failure::wrap("E_PROCESS_EVIDENCE", format!("launch original: {e}"), NativeIoError::new(e)).at("phase", "create"))?;
                original.write_all(&raw)
                    .map_err(|e| Failure::wrap("E_PROCESS_EVIDENCE", format!("launch original: {e}"), NativeIoError::new(e)).at("phase", "write"))?;
                original.flush().map_err(|e| Failure::wrap("E_PROCESS_EVIDENCE", format!("launch original: {e}"), NativeIoError::new(e)).at("phase", "flush"))?;
                original
                    .persist_noclobber(paths.launch)
                    .map_err(|e| Failure::wrap("E_PROCESS_EVIDENCE", format!("launch original: {e}"), NativeIoError::new(e.error)).at("phase", "persist"))?;
                retained_artifacts::retention::sync_report(paths.launch)
                    .map_err(|e| Failure::wrap("E_PROCESS_EVIDENCE", format!("launch original: {e}"), NativeIoError::new(e)).at("phase", "sync"))?;
                Ok(())
            })();
            published
                .err()
                .map(|error| Failure::wrap("E_PROCESS_EVIDENCE", format!("{error}; launch evidence: {record}"), error).at("launch", record))
        });
        let stdin = owner.child.stdin.take().ok_or("missing process stdin")?;
        let writer = if input.is_empty() {
            // Preserve the child's input pipe and publish EOF directly; there
            // are no bytes whose delivery requires a concurrent writer.
            drop(stdin);
            None
        } else {
            Some(scope.spawn(move || {
                let mut stdin = stdin;
                let mut written = 0;
                while written < input.len() {
                    match stdin.write(&input[written..]) {
                        Ok(0) => return (written, Err(std::io::ErrorKind::WriteZero.into())),
                        Ok(n) => written += n,
                        Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                        Err(e) => return (written, Err(e)),
                    }
                }
                (written, Ok(()))
            }))
        };
        let exceeded = Arc::new(AtomicBool::new(false));
        let limit = s.output_limit_bytes;
        #[cfg(unix)]
        let wake = owner.ownership.wake();
        #[cfg(not(unix))]
        let wake = std::thread::current();
        let monitor = move || {
            #[cfg(unix)]
            wake.notify();
            #[cfg(not(unix))]
            wake.unpark();
        };
        struct StreamResult {
            bytes: Vec<u8>,
            failures: Vec<Failure>,
            complete: bool,
        }
        fn reader<'scope, 'output: 'scope, R: Read + Send + 'scope, W: Fn() + Send + 'scope>(
            scope: &'scope std::thread::Scope<'scope, '_>,
            mut r: R,
            limit: usize,
            flag: Arc<AtomicBool>,
            monitor: W,
            mut original: Option<fs::File>,
            stream: &'static str,
            ready: Arc<Barrier>,
            mut forward: Option<&'scope mut (dyn Write + Send + 'output)>,
        ) -> std::thread::ScopedJoinHandle<'scope, StreamResult> {
            scope.spawn(move || {
                let mut result = StreamResult {
                    bytes: Vec::new(),
                    failures: Vec::new(),
                    complete: true,
                };
                ready.wait();
                let mut buf = [0u8; 8192];
                loop {
                    let n = match r.read(&mut buf) {
                        Ok(n) => n,
                        Err(e) => {
                            result.complete = false;
                            result.failures.push(
                                Failure::wrap(
                                    "E_PROCESS_STREAM_READ",
                                    format!("{stream} read: {e}"),
                                    NativeIoError::new(e),
                                )
                                .at("stream", stream)
                                .at("phase", "read"),
                            );
                            break;
                        }
                    };
                    if n == 0 {
                        break;
                    }
                    if result.bytes.len() + n > limit && !flag.swap(true, Ordering::Relaxed) {
                        monitor();
                    }
                    let keep = n.min(limit.saturating_sub(result.bytes.len()));
                    if keep != n {
                        result.complete = false;
                    }
                    // Publication errors cannot discard bytes already read or
                    // prevent collection of the child's remaining bounded output.
                    result.bytes.extend_from_slice(&buf[..keep]);
                    if let Some(writer) = forward.as_mut() {
                        if let Err(error) =
                            writer.write_all(&buf[..keep]).and_then(|()| writer.flush())
                        {
                            result.failures.push(
                                Failure::wrap(
                                    "E_PROCESS_FORWARD",
                                    format!("{stream} forwarding: {error}"),
                                    NativeIoError::new(error),
                                )
                                .at("stream", stream)
                                .at("phase", "forward"),
                            );
                            forward = None;
                        }
                    }
                    if let Some(file) = &mut original {
                        // File is unbuffered: enclosing termination cannot discard
                        // bytes already retained by a completed write.
                        if let Err(e) = file.write_all(&buf[..keep]) {
                            result.failures.push(
                                Failure::wrap(
                                    "E_PROCESS_EVIDENCE",
                                    format!("{stream} original: {e}"),
                                    NativeIoError::new(e),
                                )
                                .at("stream", stream)
                                .at("phase", "write"),
                            );
                            original = None;
                        }
                    }
                }
                // EOF or an IO error prompts another real child-status probe;
                // neither is treated as evidence that the process has exited.
                monitor();
                result
            })
        }
        let readers_ready = Arc::new(Barrier::new(3));
        let (stdout_forward, stderr_forward) = match forward {
            Some(forward) => (Some(forward.stdout), Some(forward.stderr)),
            None => (None, None),
        };
        tracing::debug!(
            event_id = "process.readers_start",
            "starting original stream readers"
        );
        let stdout = reader(
            scope,
            owner.child.stdout.take().ok_or("missing stdout")?,
            stdout_limit,
            exceeded.clone(),
            monitor.clone(),
            stdout_original,
            "stdout",
            readers_ready.clone(),
            stdout_forward,
        );
        let stderr = reader(
            scope,
            owner.child.stderr.take().ok_or("missing stderr")?,
            limit,
            exceeded.clone(),
            monitor,
            stderr_original,
            "stderr",
            readers_ready.clone(),
            stderr_forward,
        );
        tracing::debug!(
            event_id = "process.readers_ready_wait",
            "waiting at the existing stream-reader start barrier"
        );
        readers_ready.wait();
        // Read the shared clock first: this evidence cutoff cannot extend the
        // existing monitor deadline, including a delay between the two reads.
        #[cfg(unix)]
        let terminal_deadline = process_ownership::terminal_deadline(timeout);
        let start = Instant::now();
        let mut failure = None;
        let mut failure_detail = None;
        #[cfg(unix)]
        let terminal_deadline_ns = terminal_deadline.unwrap_or(0);
        #[cfg(not(unix))]
        let terminal_deadline_ns = 0u64;
        tracing::debug!(
            event_id = "process.monitor_wait",
            terminal_deadline_ns,
            monitor_timeout_millis = timeout.as_millis() as u64,
            "entering existing bounded process monitor"
        );
        let mut status = loop {
            #[cfg(unix)]
            if owner.ownership.cancelled() {
                failure = Some("process cancelled by enclosing owner".to_string());
                break None;
            }
            if exceeded.load(Ordering::Relaxed) {
                failure = Some("process output limit exceeded".into());
                break None;
            }
            let expired = start.elapsed() >= timeout;
            #[cfg(unix)]
            let timely_exit = owner.ownership.observed_exit_before(terminal_deadline);
            #[cfg(not(unix))]
            let timely_exit = false;
            if expired && !timely_exit {
                failure = Some("process timed out".into());
                break None;
            }
            #[cfg(unix)]
            let joined_wake = owner.ownership.wake();
            #[cfg(not(unix))]
            let joined_wake = std::thread::current();
            match owner.child.probe(timely_exit, expired, move || {
                #[cfg(unix)]
                joined_wake.notify();
                #[cfg(not(unix))]
                joined_wake.unpark();
            }) {
                Ok(Some(v)) => break Some(v),
                // A kernel observation never substitutes for joining the child
                // and never grants another wait interval beyond the deadline.
                Ok(None) if expired => {
                    failure = Some("process timed out".into());
                    break None;
                }
                Ok(None) => {}
                Err(e) => {
                    failure = Some(format!("process wait: {e}"));
                    failure_detail = Some(Failure::wrap(
                        "E_PROCESS_WAIT",
                        format!("process wait: {e}"),
                        NativeIoError::new(e),
                    ));
                    break None;
                }
            }
            #[cfg(unix)]
            owner
                .ownership
                .wait_for_wake(timeout.saturating_sub(start.elapsed()));
            #[cfg(not(unix))]
            std::thread::park_timeout(Duration::from_millis(10));
        };
        #[cfg(unix)]
        if let Some(message) = &failure {
            failure_detail = Some(
                failure_detail
                    .take()
                    .unwrap_or_else(|| Failure::new("E_PROCESS", message.clone()))
                    .at(
                        "ownership_at_monitor_end",
                        owner.ownership.monitor_observation(),
                    )
                    .at("monitor_elapsed_millis", start.elapsed().as_millis() as u64)
                    .at("monitor_timeout_millis", timeout.as_millis() as u64)
                    .at("terminal_deadline_ns", terminal_deadline),
            );
        }
        // Record the child's original terminal signal before cleanup can kill
        // the owned group. Engine cancellation and bounds keep their own cause.
        #[cfg(unix)]
        {
            use std::os::unix::process::ExitStatusExt;
            failure = process_failures::terminal_signal(
                failure,
                || status.as_ref().and_then(ExitStatusExt::signal),
                |signal| format!("process terminated by signal {signal} (pid {pid})"),
            );
        }
        #[cfg(unix)]
        tracing::debug!(
            event_id = "process.ownership_drain",
            child_joined = status.is_some(),
            monitor_failure = failure.as_deref().unwrap_or(""),
            "entering owned descendant drain"
        );
        #[cfg(unix)]
        let descendants_joined = owner.ownership.drain();
        #[cfg(not(unix))]
        let descendants_joined = false;
        #[cfg(unix)]
        if !descendants_joined {
            failure_detail =
                process_failures::primary(failure_detail, failure.as_ref(), |message| {
                    Failure::new("E_PROCESS", message.clone())
                });
            let cleanup = Failure::new(
                "E_PROCESS_OWNERSHIP_CLEANUP",
                "nested owner did not acknowledge joined completion",
            )
            .at("child_joined", status.is_some())
            .at(
                "ownership_after_cleanup",
                owner.ownership.monitor_observation(),
            );
            failure_detail = Some(process_failures::subsequent(
                failure_detail,
                cleanup,
                |original, cleanup| original.with_related("ownership_cleanup", cleanup),
            ));
            let original = failure
                .take()
                .unwrap_or_else(|| "process ownership cleanup failed".into());
            failure = Some(format!(
                "{original}; nested owner did not acknowledge joined completion"
            ));
        }
        // Kill lingering descendants even when their direct parent has exited; pipe readers remain bounded.
        #[cfg(unix)]
        unsafe {
            libc::kill(-(pid as i32), libc::SIGKILL);
        }
        if status.is_none() {
            tracing::debug!(
                event_id = "process.child_join",
                "joining child after cancellation or monitor failure"
            );
            let _ = owner.child.kill();
            match owner.child.wait() {
                Ok(v) => status = Some(v),
                Err(e) => {
                    let original = failure.take().unwrap_or_default();
                    failure = Some(format!("{original}; process join: {e}"));
                    let join = Failure::wrap(
                        "E_PROCESS_JOIN",
                        format!("process join: {e}"),
                        NativeIoError::new(e),
                    );
                    let primary = process_failures::primary(
                        failure_detail,
                        process_failures::join_message(original),
                        |message| Failure::new("E_PROCESS", message),
                    );
                    failure_detail = Some(process_failures::subsequent(
                        primary,
                        join,
                        |original, join| original.with_related("process_join", join),
                    ));
                }
            }
        }
        owner.joined = status.is_some();
        tracing::debug!(
            event_id = "process.streams_join",
            child_joined = owner.joined,
            "joining original stdout/stderr readers and stdin writer"
        );
        let stdout_result = stdout.join();
        let stderr_result = stderr.join();
        let delivery = writer.map(|w| w.join()).unwrap_or(Ok((0, Ok(()))));
        let (stdin_write, stdin_error) = match delivery {
            Err(_) => (
                None,
                Some(Failure::new("E_PROCESS_STDIN", "stdin writer panicked")),
            ),
            Ok((bytes, result)) => {
                let sha256 = if bytes == input.len() {
                    stdin_sha256.clone()
                } else {
                    sha256(&input[..bytes])
                };
                let write = StdinWrite {
                    bytes,
                    sha256,
                    complete: result.is_ok(),
                    errno: result.as_ref().err().and_then(|e| e.raw_os_error()),
                };
                // A child can finish successfully without consuming its entire input.
                let error = process_failures::input_failure(
                    result,
                    |e| e.kind() == std::io::ErrorKind::BrokenPipe,
                    |e| {
                        Failure::wrap(
                            "E_PROCESS_STDIN",
                            format!("stdin write: {e}"),
                            NativeIoError::new(e),
                        )
                        .at("written", bytes)
                        .at("requested", input.len())
                    },
                );
                (Some(write), error)
            }
        };
        let a = stdout_result.map_err(|_| "stdout reader panicked")?;
        let b = stderr_result.map_err(|_| "stderr reader panicked")?;
        failure =
            process_failures::output_limit(failure, exceeded.load(Ordering::Relaxed), |original| {
                format!("{original}; process output limit exceeded")
            });
        let launch_publication_failed = publication_failure.is_some();
        failure_detail = process_failures::primary(failure_detail, failure.as_ref(), |message| {
            Failure::new("E_PROCESS", message.clone())
        });
        for error in process_failures::evidence_order(
            publication_failure,
            stdin_error,
            a.failures,
            b.failures,
        ) {
            failure = Some(match failure {
                Some(original) => format!("{original}; {error}"),
                None => error.to_string(),
            });
            failure_detail = Some(process_failures::subsequent(
                failure_detail,
                error,
                |original, error| original.with_related("process_evidence", error),
            ));
        }
        let stdout_complete = a.complete;
        let stderr_complete = b.complete;
        let a = a.bytes;
        let b = b.bytes;
        let failure_cause = failure_detail.map(|error| {
            Arc::new(ProcessFailure {
                message: error.to_string(),
                error: error
                    .at("launcher_pid", launcher_pid)
                    .at("child_pid", pid)
                    .at("operation_started", true),
            })
        });
        let mut process = ProcessResult {
            argv: std::iter::once(executable.to_string_lossy().into_owned())
                .chain(s.args.clone())
                .collect(),
            cwd: root,
            environment_digest,
            environment,
            ownership_fds,
            stdin_sha256,
            stdin_write,
            stdout_sha256: sha256(&a),
            stderr_sha256: sha256(&b),
            stdout: String::from_utf8_lossy(&a).into_owned(),
            stderr: String::from_utf8_lossy(&b).into_owned(),
            stdout_bytes: a,
            stderr_bytes: b,
            stdout_complete,
            stderr_complete,
            failure: failure.clone(),
            exit_code: status.and_then(|s| s.code()).unwrap_or(-1),
            owned_work_joined: owner.joined && descendants_joined,
            exit_signal: {
                #[cfg(unix)]
                {
                    use std::os::unix::process::ExitStatusExt;
                    status.and_then(|s| s.signal())
                }
                #[cfg(not(unix))]
                {
                    None
                }
            },
            executable,
            sha256: hash,
            judge_version_process: None,
            launcher_pid: Some(launcher_pid),
            child_pid: Some(pid),
            timeout_seconds: Some(s.timeout_seconds),
            output_limit_bytes: Some(s.output_limit_bytes),
            failure_record: failure_cause.as_ref().map(|source| source.error.record()),
            failure_cause,
            launch_original: None,
        };
        if let Some(paths) = evidence.as_ref() {
            if let Some(error) = launch_policy::launch_failure(
                launch_publication_failed,
                validate_launch_evidence_detailed(paths.launch, &process),
            ) {
                process.failure = Some(match process.failure.take() {
                    Some(original) => format!("{original}; {error}"),
                    None => error.to_string(),
                });
                let detail = launch_policy::publication_cause(
                    process.failure_cause.take(),
                    error,
                    |original, error| {
                        Failure::wrap(
                            "E_PROCESS",
                            original.message.clone(),
                            SharedProcessFailure(original),
                        )
                        .with_related("launch_evidence", error)
                    },
                    |error| {
                        Failure::wrap("E_PROCESS_LAUNCH_EVIDENCE", error.message.clone(), error)
                    },
                );
                process.failure_record = Some(detail.record());
                process.failure_cause = Some(Arc::new(ProcessFailure {
                    message: detail.to_string(),
                    error: detail,
                }));
            }
            process.launch_original = launch_descriptor(paths.root, paths.launch);
        }
        tracing::debug!(
            event_id = "process.scope_exit",
            "leaving process scope; owned destructors and scoped tasks still must join"
        );
        Ok(process)
    });
    if let Ok(process) = &mut result {
        for publication in stream_publications {
            if let Err(error) = publication.complete(serde_json::json!({"kind":"process-stream","exit_code":process.exit_code,"failure":process.failure,"stdin_sha256":process.stdin_sha256})) {
                process.failure = Some(match process.failure.take() {
                    Some(original) => format!("{original}; stream retention publication: {error}"),
                    None => format!("stream retention publication: {error}"),
                });
                let retention_error = Failure::new("E_PROCESS_STREAM_RETENTION", error);
                let detail = launch_policy::publication_cause(
                    process.failure_cause.take(),
                    retention_error,
                    |original, error| Failure::wrap(
                        "E_PROCESS", original.message.clone(), SharedProcessFailure(original),
                    ).with_related("stream_retention", error),
                    |error| error,
                );
                process.failure_record = Some(detail.record());
                process.failure_cause = Some(Arc::new(ProcessFailure {
                    message: process.failure.as_ref().unwrap().clone(), error: detail,
                }));
            }
        }
    }
    let process = result?;
    tracing::debug!(
        event_id = "process.completed",
        exit_code = process.exit_code,
        failure = process.failure.as_deref().unwrap_or(""),
        stdout_bytes = process.stdout_bytes.len(),
        stderr_bytes = process.stderr_bytes.len(),
        stdout_sha256 = process.stdout_sha256,
        stderr_sha256 = process.stderr_sha256,
        "process engine returned its original result after owned work joined",
    );
    Ok(process)
}
#[cfg(not(verus_keep_ghost))]
pub fn validate_response_protocol(
    r: &Response,
    id: &str,
    exit: i32,
    protocol: &str,
) -> Result<(), String> {
    if r.protocol != protocol
        || r.request_id != id
        || r.results.is_empty()
        || !r.evidence.is_object()
        || r.evidence.as_object().is_none_or(|o| o.is_empty())
    {
        return Err("empty or mismatched judge response".into());
    }
    let mut ids = BTreeSet::new();
    for result in &r.results {
        if result.id.is_empty() || result.cause.is_empty() || !ids.insert(&result.id) {
            return Err("invalid/duplicate judge result".into());
        }
        if result.status == Status::Passed && result.exit_code.is_some_and(|c| c != 0) {
            return Err("passed result has failing exit".into());
        }
        if result.status == Status::Failed && result.exit_code == Some(0) {
            return Err("failed result has successful exit".into());
        }
        if result.status == Status::NotRequired && result.exit_code.is_some() {
            return Err("not-required result must have null exit_code".into());
        }
    }
    let failed = r
        .results
        .iter()
        .any(|v| matches!(v.status, Status::Failed | Status::Blocked));
    let all_unused = r.results.iter().all(|v| v.status == Status::NotRequired);
    if (failed && !matches!(r.status, Status::Failed | Status::Blocked))
        || (!failed && matches!(r.status, Status::Failed | Status::Blocked))
        || (r.status == Status::NotRequired) != all_unused
        || (exit == 0) != (!failed)
    {
        return Err("judge exit/status/results disagreement".into());
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
fn root_for_config(
    path: &Path,
    canonical_host: Option<&Path>,
) -> Result<(PathBuf, String), String> {
    let full = if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir()
            .map_err(|e| e.to_string())?
            .join(path)
    };
    if let Some(host) = canonical_host {
        // Resolve only caller-to-host traversal. Below-root entries must be
        // checked before a link or a following parent component can erase them.
        let components: Vec<_> = full.components().collect();
        for (index, component) in components.iter().enumerate() {
            if *component != Component::Normal(std::ffi::OsStr::new(".chrono-harness")) {
                continue;
            }
            let prefix: PathBuf = components[..index].iter().collect();
            let root = fs::canonicalize(prefix).map_err(|e| e.to_string())?;
            if root != host {
                continue;
            }
            let mut rel = PathBuf::from(".chrono-harness");
            no_symlink_parents(&root, rel.to_str().ok_or("non UTF-8 config path")?)?;
            for component in &components[index + 1..] {
                match component {
                    Component::CurDir => {}
                    Component::Normal(value) => {
                        rel.push(value);
                        no_symlink_parents(&root, rel.to_str().ok_or("non UTF-8 config path")?)?;
                    }
                    Component::ParentDir => {
                        if rel == Path::new(".chrono-harness") || !rel.pop() {
                            return Err("config path escaped host policy root".into());
                        }
                    }
                    _ => return Err("config path escaped host root".into()),
                }
            }
            return Ok((root, rel.to_str().ok_or("non UTF-8 config path")?.into()));
        }
        return Err("config must reside beneath .chrono-harness".into());
    }
    let canonical = fs::canonicalize(&full).map_err(|e| e.to_string())?;
    for p in canonical.ancestors().skip(1) {
        if p.file_name().is_some_and(|n| n == ".chrono-harness") {
            let root = p.parent().ok_or("no host root")?.to_path_buf();
            let rel = canonical
                .strip_prefix(&root)
                .map_err(|e| e.to_string())?
                .to_str()
                .ok_or("non UTF-8 config path")?
                .into();
            return Ok((root, rel));
        }
    }
    Err("config must reside beneath .chrono-harness".into())
}
#[cfg(not(verus_keep_ghost))]
pub fn dispatch(args: &[&str]) -> CliOutput {
    let mut argv = vec![std::env::args().next().unwrap_or_default()];
    argv.extend(args.iter().map(|s| s.to_string()));
    dispatch_observed(
        args,
        serde_json::json!({"argv":argv,"cwd":std::env::current_dir().ok()}),
    )
}
#[cfg(not(verus_keep_ghost))]
fn cli_message(english: &'static str, chinese: &'static str) -> &'static str {
    let locale = ["LC_ALL", "LC_MESSAGES", "LANG"]
        .into_iter()
        .filter_map(|key| std::env::var(key).ok())
        .find(|value| !value.is_empty());
    match locale.as_deref() {
        Some("zh" | "zh-CN") => chinese,
        Some(value) if value.starts_with("zh_CN") => chinese,
        _ => english,
    }
}
#[cfg(not(verus_keep_ghost))]
pub fn dispatch_observed(args: &[&str], entry: Value) -> CliOutput {
    match args {
        [] | ["help"] | ["--help"] | ["-h"] => CliOutput {
            exit_code: 0,
            stdout: format!(
                "chrono-harness check\nchrono-harness check --unit ID\nchrono-harness check --collect\nchrono-harness check --config PROFILE --base OID --candidate OID\n{}",
                cli_message(
                    "Configured short checks read .chrono-harness/config.json and produce their inputs automatically. Legacy explicit spelling is accepted only by legacy registered contracts. Full independent scopes require registered execution_units.\nUse --initial without --base for a parentless candidate. Use --context P for chrono-judge/v1 external judges. Use an explicit chrono-initial-check/v2 profile for root registry inventory. The configured-judges report records each selected judge, its process result and its verdict.\n",
                    "短命令读取 .chrono-harness/config.json 并自动准备输入。旧式显式参数仅适用于对应的旧登记合同。完整的独立范围需要登记 execution_units。\n没有父提交时使用 --initial 并省略 --base。外部 chrono-judge/v1 判官使用 --context P。首次盘点根登记时显式指定 chrono-initial-check/v2 配置。configured-judges 报告列出每个选中判官、进程结果和判定。\n"
                )
            ),
            stderr: String::new(),
        },
        ["--version"] | ["-V"] => CliOutput {
            exit_code: 0,
            stdout: format!("chrono-harness {}\n", env!("CARGO_PKG_VERSION")),
            stderr: String::new(),
        },
        ["check", rest @ ..] => match check(rest, entry) {
            Ok(output) => output,
            Err(e) => CliOutput {
                exit_code: 2,
                stdout: String::new(),
                stderr: format!("E_CHECK: {e}\n"),
            },
        },
        ["retention", rest @ ..] => retained_artifacts::retention_command::command(rest),
        ["retained-artifacts-v1"] => retained_artifacts::session::command(),
        ["retained-artifacts-v1", "--maintenance-round"] => {
            let _round = maintenance_signal::RoundGuard::enter();
            retained_artifacts::session::command()
        }
        _ => CliOutput {
            exit_code: 2,
            stdout: String::new(),
            stderr: cli_message("E_USAGE: use --help\n", "E_USAGE: 请用 --help 查看用法\n").into(),
        },
    }
}
#[cfg(not(verus_keep_ghost))]
fn check(args: &[&str], entry: Value) -> Result<CliOutput, String> {
    let output = |(exit_code, stdout)| CliOutput {
        exit_code,
        stdout,
        stderr: String::new(),
    };
    if let Some(selection) = prepared::Selection::from_short_args(args) {
        let root = fs::canonicalize(std::env::current_dir().map_err(|e| e.to_string())?)
            .map_err(|e| e.to_string())?;
        if let Some(result) = prepared::participate(&root, args)? {
            return Ok(result);
        }
        let _read_scope = retained_artifacts::retention::read_scope(&root)?;
        let (req, p, binding) = prepared::prepare(&root, selection)?;
        let retention = prepared::retention_directory(&req);
        let result = execute_check(
            root.clone(),
            p.profile,
            p.base,
            p.candidate,
            p.initial,
            p.context.map(|c| c.path),
            p.scope,
            entry,
            Some(binding),
        )
        .map(|(code, report)| {
            let console = match verified_cli::completed(code, &report) {
                Ok(console) => console,
                Err(projection_error) => {
                    short_console::projection_fallback(code, &report, &projection_error)
                }
            };
            output((code, console))
        });
        return result.map_err(|error| {
            match prepared::retain_original(&root, &retention, "check-error", error.as_bytes()) {
                Ok(original) => format!(
                    "{}\nOriginal check error: {} (sha256 {})",
                    short_console::error_cause(&error),
                    original.path,
                    original.sha256
                ),
                // Retention failure cannot justify discarding the original error
                // or advertising a completed report or a nonexistent artifact.
                Err(retention_error) => {
                    format!("{error}\nOriginal check error retention failed: {retention_error}")
                }
            }
        });
    }
    if !args.contains(&"--config") {
        return Err("short check accepts only check, check --unit ID, or check --collect".into());
    }

    let mut config = None;
    let mut base = None;
    let mut candidate = None;
    let mut initial = false;
    let mut context = None;
    let mut scope = None;
    let mut i = 0;
    let mut seen = BTreeSet::new();
    while i < args.len() {
        let k = args[i];
        if !seen.insert(k) {
            return Err(format!("duplicate argument {k}"));
        }
        if k == "--initial" {
            initial = true;
            i += 1;
            continue;
        }
        let value = *args.get(i + 1).ok_or("missing argument value")?;
        match k {
            "--config" => config = Some(value),
            "--base" => base = Some(value.to_owned()),
            "--candidate" => candidate = Some(value.to_owned()),
            "--context" => context = Some(value),
            "--unit" | "--collect" => {
                if scope.is_some() {
                    return Err("unit and collect are mutually exclusive".into());
                }
                scope = Some(if k == "--unit" {
                    units::Scope::Unit { unit: value.into() }
                } else {
                    units::Scope::Collect {
                        manifest: value.into(),
                    }
                });
            }
            _ => return Err(format!("unknown argument {k}")),
        }
        i += 2;
    }
    if initial == base.is_some() {
        return Err("supply either --base or --initial".into());
    }
    let candidate = candidate.ok_or("missing --candidate")?;
    let config = Path::new(config.ok_or("missing --config")?);
    let (root, entry_path) = root_for_config(config, None)?;
    let entry_profile = json(&fs::read(root.join(&entry_path)).map_err(|e| e.to_string())?)?;
    // Resolve a native selector before admitting full-unit scope.  The request
    // keeps the literal entry path so route identity and registry provenance
    // still bind the caller's selector; policy checks use the stable selected
    // direct full-v3 profile.
    let (root, config_path, _profile) =
        if facts_configs::config_schema(&entry_profile).admit_selector()? {
            let (root, entry_path) = root_for_config(config, Some(&root))?;
            let (_, _, selected, _) = facts_configs::load(&root, &entry_path)?;
            (root, entry_path, selected)
        } else {
            (root, entry_path, entry_profile)
        };
    execute_check(
        root,
        config_path,
        base,
        candidate,
        initial,
        context.map(str::to_owned),
        scope,
        entry,
        None,
    )
    .map(output)
}
#[allow(clippy::too_many_arguments)]
#[cfg(not(verus_keep_ghost))]
fn execute_check(
    root: PathBuf,
    config_path: String,
    base: Option<String>,
    candidate: String,
    initial: bool,
    context: Option<String>,
    scope: Option<units::Scope>,
    entry: Value,
    preparation: Option<Value>,
) -> Result<(u8, String), String> {
    let (_, _, profile, _) = facts_configs::load(&root, &config_path)?;
    let full_units = if scope.is_some() && profile["schema"] != units::PROFILE {
        units::full_execution_units(&profile)?
            .ok_or("unit/collect selection requires registered full-v3/v4 execution units")
            .map(Some)?
    } else {
        None
    };
    if scope.is_some()
        && profile["schema"] == units::PROFILE
        && profile["policy"].get("units").is_none()
    {
        return Err("unit/collect selection requires registered execution units".into());
    }
    if let (Some(units::Scope::Collect { manifest }), Some(block)) = (&scope, &full_units) {
        let definitions: std::collections::BTreeMap<String, units::Unit> =
            serde_json::from_value(block["units"].clone()).map_err(|e| e.to_string())?;
        units::validate_collection_paths(
            manifest,
            block["report_path"]
                .as_str()
                .ok_or("collection report path")?,
            &definitions
                .values()
                .map(|u| u.report_path.clone())
                .collect::<Vec<_>>(),
        )?;
    }
    let mut entry = entry;
    if let Some(template) = profile["canonical_check"]["argv"].as_array() {
        let mut template: Vec<String> =
            serde_json::from_value(Value::Array(template.clone())).map_err(|e| e.to_string())?;
        if let Some(scope) = &scope {
            template.extend(scope.contract_argv(&profile));
        }
        let binding = serde_json::json!({"base":base,"candidate":candidate});
        let resolved = resolve_invocation(&root, &entry, &template, &binding)?;
        entry
            .as_object_mut()
            .ok_or("observed entry object")?
            .insert("resolved_paths".into(), resolved);
    }
    if profile.get("schema").and_then(Value::as_str) == Some(initial::PROFILE) {
        if !initial || context.is_some() {
            return Err("initial inventory requires --initial without --base or --context".into());
        }
        entry["preparation"] = serde_json::to_value(preparation).map_err(|e| e.to_string())?;
        return initial::check(&root, &config_path, &candidate, entry);
    }
    if !verified_git_binding::is_ci_profile(profile.get("schema").and_then(Value::as_str)) {
        return full::check_prepared(
            &root,
            &config_path,
            base.as_deref()
                .ok_or("full check requires --base; initial mode has no governance success")?,
            &candidate,
            Path::new(&context.ok_or("full check requires --context")?),
            entry,
            scope,
            preparation,
        );
    }
    if context.is_some() {
        return Err("CI profile does not accept --context".into());
    }
    let c = load_config(&root.join(&config_path))?;
    let retained_streams = units::reference_publication(&c)?;
    if retained_streams && preparation.is_none() {
        return Err(
            "retained-reference publication requires the prepared short check entry".into(),
        );
    }
    let output_path = scope
        .as_ref()
        .map(|s| s.report_path(&c))
        .transpose()?
        .unwrap_or(c.report_path.clone());
    let protocol = if scope.is_some() {
        units::PROTOCOL
    } else {
        PROTOCOL
    };
    let bytes = fs::read(root.join(&config_path)).map_err(|e| e.to_string())?;
    let request_id = sha256(
        format!(
            "{}:{:?}:{candidate}:{}",
            std::process::id(),
            SystemTime::now().duration_since(UNIX_EPOCH),
            sha256(&bytes)
        )
        .as_bytes(),
    );
    let mut req = Request {
        observations: serde_json::json!({"entry":entry,"preparation":preparation}),
        scope,
        protocol: protocol.into(),
        request_id: request_id.clone(),
        host_root: root.clone(),
        config_path,
        config_sha256: sha256(&bytes),
        base,
        candidate,
        initial,
    };
    let retention = req.observations["preparation"]["request"]
        .as_object()
        .map(|_| {
            serde_json::from_value::<prepared::InputRequest>(
                req.observations["preparation"]["request"].clone(),
            )
            .map(|p| prepared::retention_directory(&p))
        })
        .transpose()
        .map_err(|e| e.to_string())?;
    if let Some(directory) = retention.as_ref() {
        req.observations["ci_response_original"] = serde_json::json!("chrono-ci-response/v1");
        req.observations["git_facts_directory"] = serde_json::json!(directory);
        req.observations["git_facts_output_limit_bytes"] =
            serde_json::json!(c.judge.output_limit_bytes);
    }
    let report_path = prepare_publication(&root, &output_path)?;
    // Register all retained process originals before launching the judge.  A
    // lifecycle owner may terminate this runner as soon as the child starts;
    // the stream readers and launch record must therefore have stable
    // destinations before spawn rather than being copied after wait.
    let process_evidence = if retained_streams {
        let directory = retention
            .as_deref()
            .ok_or("missing report retention directory")?;
        let stdout = format!("{directory}judge-stdout-{request_id}.bytes");
        let stderr = format!("{directory}judge-stderr-{request_id}.bytes");
        let launch = format!("{directory}judge-launch-{request_id}.json");
        for path in [&stdout, &stderr, &launch] {
            prepare_publication(&root, path)?;
        }
        Some((stdout, stderr, launch))
    } else {
        None
    };
    let input = serde_json::to_vec(&req).map_err(|e| e.to_string())?;
    let prepared_judge = req.observations["preparation"].is_object();
    let proc = if prepared_judge {
        let (_, _, policy, _) = facts_configs::load(&root, ".chrono-harness/config.json")?;
        let credentials = prepared::credential_environment(&policy)?;
        let mut judge = c.judge.clone();
        let overrides = judge.env.clone();
        judge.env.clear();
        for key in policy["environment"]["inherit"]
            .as_array()
            .ok_or("environment inherit")?
        {
            let key = key.as_str().ok_or("environment key")?;
            if !credentials.contains(key) {
                if let Ok(value) = std::env::var(key) {
                    judge.env.insert(key.into(), value);
                }
            }
        }
        for (key, value) in policy["environment"]["values"]
            .as_object()
            .ok_or("environment values")?
        {
            judge.env.insert(
                key.clone(),
                value.as_str().ok_or("environment value")?.into(),
            );
        }
        if overrides.keys().any(|key| credentials.contains(key)) {
            return Err("acquisition credentials cannot be forwarded to the check judge".into());
        }
        judge.env.extend(overrides);
        let path = resolve_program(
            &root,
            &judge.program,
            Some(judge.env.get("PATH").map(String::as_str).unwrap_or("")),
        )?;
        judge.program = path.to_str().ok_or("judge path UTF-8")?.into();
        if let Some((stdout, stderr, launch)) = process_evidence.as_ref() {
            let stdout_path = no_symlink_parents(&root, stdout)?;
            let stderr_path = no_symlink_parents(&root, stderr)?;
            let launch_path = no_symlink_parents(&root, launch)?;
            let evidence = ProcessEvidence {
                root: &root,
                stdout: &stdout_path,
                stderr: &stderr_path,
                launch: &launch_path,
                publication: None,
            };
            finish_detailed(run_process_inner(
                &root,
                &judge,
                &input,
                Launch::First,
                Duration::from_secs(judge.timeout_seconds),
                Some(&evidence),
            ))
        } else {
            finish_detailed(run_process_observed_detailed(&root, &judge, &input, None))
        }
    } else {
        // The unprepared judge inherits its execution environment. Publish
        // identities for these inputs in both successful and failed reports.
        let evidence_paths = process_evidence
            .as_ref()
            .map(|(stdout, stderr, launch)| {
                Ok::<_, String>((
                    no_symlink_parents(&root, stdout)?,
                    no_symlink_parents(&root, stderr)?,
                    no_symlink_parents(&root, launch)?,
                ))
            })
            .transpose()?;
        let evidence = evidence_paths
            .as_ref()
            .map(|(stdout, stderr, launch)| ProcessEvidence {
                root: &root,
                stdout,
                stderr,
                launch,
                publication: None,
            });
        run_process_inner(
            &root,
            &c.judge,
            &input,
            Launch::Inherited,
            Duration::from_secs(c.judge.timeout_seconds),
            evidence.as_ref(),
        )
        .map_err(|failure| failure.message)
    };
    let runner_executable = std::env::current_exe().map_err(|e| e.to_string())?;
    let runner_identity = serde_json::json!({"path":runner_executable,"sha256":sha256(&fs::read(&runner_executable).map_err(|e|e.to_string())?),"version":env!("CARGO_PKG_VERSION")});
    let mut git_facts_original = None;
    let mut response_original = None;
    let mut report = match proc {
        Ok(p) => {
            // A collector verifies the producer's PATH selection offline. Record
            // candidate identities while the original environment is available.
            let inherited_unit =
                !prepared_judge && matches!(req.scope, Some(units::Scope::Unit { .. }));
            let search_candidates = if inherited_unit && !c.judge.program.contains('/') {
                let path = p
                    .environment
                    .get("PATH")
                    .ok_or("missing judge search path")?;
                let candidates = program_candidates(&req.host_root, &c.judge.program, Some(path))?;
                Some(
                    candidates
                        .iter()
                        .map(wire::digest)
                        .collect::<Result<Vec<_>, _>>()?,
                )
            } else {
                None
            };
            let (p, environment_representation) =
                scoped_report::judge_environment(p, prepared_judge, prepared::process_identities);
            let response: Result<Response, String> = match &p.failure {
                Some(failure) => Err(failure.clone()),
                None => decode(&p.stdout_bytes),
            };
            let mut stored_process = if retained_streams {
                let (stdout, stderr, launch) = process_evidence
                    .as_ref()
                    .ok_or("missing process evidence paths")?;
                scoped_report::retain_process_evidence(&root, &p, stdout, stderr, launch)?
            } else {
                serde_json::to_value(&p).map_err(|e| e.to_string())?
            };
            if let Some(label) = environment_representation {
                stored_process["environment_representation"] = Value::from(label);
                if inherited_unit {
                    stored_process["unit_environment_digest"] = Value::from(wire::digest(&(
                        &p.environment_digest,
                        &p.environment,
                        &search_candidates,
                    ))?);
                }
                if let Some(candidates) = search_candidates {
                    stored_process["program_candidates_sha256"] = serde_json::json!(candidates);
                }
            }
            match response.and_then(|r| {
                let original = prepared::response_original(&root, &req, &r, p.exit_code)?;
                let evidence = original
                    .as_ref()
                    .map_or(&r.evidence, |(_, full)| &full.evidence);
                git_facts_original =
                    prepared::git_facts_original(&root, retention.as_deref(), evidence)?;
                response_original = original;
                Ok(r)
            }) {
                Ok(r) => {
                    serde_json::json!({"schema":"chrono-check-report/v1","request":req,"judge":stored_process,"response":r,"parity":"unestablished"})
                }
                Err(e) => {
                    serde_json::json!({"schema":"chrono-check-report/v1","request":req,"transport_failure":e,"judge":stored_process})
                }
            }
        }
        Err(e) => {
            serde_json::json!({"schema":"chrono-check-report/v1","request":req,"transport_failure":e})
        }
    };
    report["runner"] = runner_identity;
    let code = if report.get("transport_failure").is_some() {
        2
    } else if matches!(
        report["response"]["status"].as_str(),
        Some("passed" | "not-required")
    ) {
        0
    } else {
        1
    };
    let retained_report = if let Some(directory) = retention {
        let path = format!("{directory}check-{request_id}.json");
        report["retained_report"] = serde_json::json!(path);
        Some(path)
    } else {
        None
    };
    let evidence = response_original
        .as_ref()
        .map_or(&report["response"]["evidence"], |(_, full)| &full.evidence);
    let mut collected_originals: Vec<String> =
        if matches!(report["request"]["scope"]["kind"].as_str(), Some("collect")) {
            evidence["retained_originals"]
                .as_array()
                .map(|paths| {
                    paths
                        .iter()
                        .map(|p| {
                            p.as_str()
                                .ok_or_else(|| "collection original path".to_owned())
                                .map(str::to_owned)
                        })
                        .collect::<Result<Vec<_>, String>>()
                })
                .transpose()?
                .unwrap_or_default()
        } else {
            Vec::new()
        };
    collected_originals.extend(git_facts_original);
    if let Some(path) = evidence["operation_state"]["path"].as_str() {
        relative_path(path)?;
        collected_originals.push(path.to_owned());
    }
    collected_originals.extend(response_original.map(|(path, _)| path));
    let preparation = &report["request"]["observations"]["preparation"];
    for values in [
        &preparation["result"]["originals"],
        &preparation["receipts"],
    ] {
        if let Some(values) = values.as_array() {
            for value in values {
                collected_originals.push(
                    value["path"]
                        .as_str()
                        .ok_or("declared original path")?
                        .to_owned(),
                );
            }
        }
    }
    for stream in ["stdout_original", "stderr_original", "launch_original"] {
        if let Some(path) = report["judge"][stream]["path"].as_str() {
            collected_originals.push(path.to_owned());
        }
    }
    let pending_native = (preparation["request"]["source"] == "ci").then_some(request_id.clone());
    let mut slot_failure = None;
    let _slot = if retained_report.is_some() {
        let (publication, guard) = scoped_report::publication(
            &root,
            &output_path,
            collected_originals.clone(),
            pending_native.clone(),
            None,
            code,
        );
        slot_failure = publication.failure().map(str::to_owned);
        report["publication"] = serde_json::to_value(publication).map_err(|e| e.to_string())?;
        guard
    } else {
        None
    };
    let console = if retained_streams {
        let projection = serde_json::json!({
            "retained_report": report["retained_report"],
            "response": report.get("response").map(|r| serde_json::json!({"status":r["status"], "results":r["results"]})),
            "transport_failure":report["transport_failure"],
        });
        report.as_object_mut().unwrap().remove("response");
        report["schema"] = serde_json::json!(scoped_report::SCHEMA);
        Some(serde_json::to_string(&projection).map_err(|e| e.to_string())? + "\n")
    } else {
        None
    };
    let text = if c.schema == units::PROFILE {
        serde_json::to_string(&report)
    } else {
        serde_json::to_string_pretty(&report)
    }
    .map_err(|e| e.to_string())?
        + "\n";
    fs::create_dir_all(report_path.parent().ok_or("report parent missing")?)
        .map_err(|e| e.to_string())?;
    if let Some(path) = retained_report {
        if !retained_artifacts::retention::publish_final_original(
            &root,
            "check-original",
            &path,
            text.as_bytes(),
            serde_json::json!({"request_id":request_id,"exit_code":code,"transport_failure":report["transport_failure"]}),
            code == 0,
        )? {
            let mut file = fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(no_symlink_parents(&root, &path)?)
                .map_err(|e| e.to_string())?;
            file.write_all(text.as_bytes()).map_err(|e| e.to_string())?;
        }
        let publication_error = |error: std::io::Error| {
            format!(
                "E_REPORT_EVIDENCE: {}",
                serde_json::json!({
                    "message":error.to_string(),"recovery":{"operation":"recover-report",
                    "report":{"path":path,"sha256":sha256(text.as_bytes())}},"original_exit_code":code,
                })
            )
        };
        if let Some(error) = slot_failure {
            return Err(publication_error(std::io::Error::other(error)));
        }
        retained_artifacts::retention::reference_report_held(
            &root,
            &output_path,
            &path,
            &collected_originals,
            pending_native.as_deref(),
        )
        .map_err(|e| publication_error(std::io::Error::other(e)))?;
        if retained_streams {
            let reference = units::ReportReference {
                schema: units::REPORT_REFERENCE.into(),
                original: prepared::Original {
                    path: path.clone(),
                    sha256: sha256(text.as_bytes()),
                },
            };
            retained_artifacts::retention::replace_report(
                &report_path,
                &serde_json::to_vec(&reference).map_err(|e| e.to_string())?,
            )
            .map_err(&publication_error)?;
            retained_artifacts::retention::settle_report(&root, &output_path, &path)
                .map_err(|e| publication_error(std::io::Error::other(e)))?;
            return Ok((code, console.unwrap_or(text)));
        }
        retained_artifacts::retention::replace_report(&report_path, text.as_bytes())
            .map_err(&publication_error)?;
        retained_artifacts::retention::settle_report(&root, &output_path, &path)
            .map_err(|e| publication_error(std::io::Error::other(e)))?;
        return Ok((code, text));
    }
    fs::write(report_path, &text).map_err(|e| e.to_string())?;
    Ok((code, text))
}

#[cfg(not(verus_keep_ghost))]
mod cli_entry;
#[cfg(not(verus_keep_ghost))]
pub fn cli_main() -> std::process::ExitCode {
    use cli_entry::{Command, Compiler, Mode, Service};
    let raw = std::env::args_os().nth(1);
    let text = raw.as_deref().and_then(std::ffi::OsStr::to_str);
    let mode = cli_entry::classify(text);
    if mode == Mode::Inherited {
        if !cli_entry::valid_arity(mode, std::env::args_os().len()) {
            eprintln!("E_USAGE: inherited-descriptors-v1");
            return 2.into();
        }
        return match process_fds::inherited_available() {
            Ok(available) => {
                println!("{available}");
                0.into()
            }
            Err(error) => {
                eprintln!("{error}");
                2.into()
            }
        };
    }
    if mode == Mode::Exec {
        use std::os::unix::process::CommandExt;
        let mut args = std::env::args_os().skip(2);
        let Some(program) = args.next() else {
            eprintln!("E_USAGE: exec-with-descriptors-v1 PROGRAM [ARGS]");
            return 2.into();
        };
        let mut command = std::process::Command::new(program);
        command.args(args);
        if let Err(error) = process_fds::forward_command(&mut command, &[]) {
            eprintln!("{error}");
            return 2.into();
        }
        let error = command.exec();
        eprintln!("{error}");
        return 2.into();
    }
    if mode == Mode::Native {
        let args: Option<Vec<_>> = std::env::args_os()
            .skip(2)
            .map(|arg| arg.into_string().ok())
            .collect();
        let Some(request) = args
            .as_deref()
            .and_then(|args| native_source::Invocation::parse(args).ok())
        else {
            let usage =
                cli_entry::native_usage(args.as_ref().and_then(|v| v.first()).map(String::as_str));
            eprintln!("E_USAGE: native-source-v1 {usage}");
            return 2.into();
        };
        let result = std::env::current_dir()
            .map_err(|e| e.to_string())
            .and_then(|root| native_source::execute(&root, request))
            .and_then(|receipt| {
                serde_json::to_writer(std::io::stdout().lock(), &receipt).map_err(|e| e.to_string())
            });
        return match result {
            Ok(()) => 0.into(),
            Err(error) => {
                eprintln!("E_NATIVE_SOURCE: {error}");
                2.into()
            }
        };
    }
    if let (Mode::Service(service), Some(operation)) = (mode, text) {
        let args: Vec<_> = std::env::args_os().skip(2).collect();
        let subcommand = cli_entry::compiler(mode, args.first().and_then(|arg| arg.to_str()));
        if matches!(subcommand, Compiler::Pack) {
            let [_, records, roots @ ..] = args.as_slice() else {
                eprintln!("E_USAGE: compiler-output-v1 pack-cargo-roots RECORDS ROOT ...");
                return 2.into();
            };
            let roots = match cli_entry::pack_roots(
                roots
                    .iter()
                    .map(|a| a.to_str().map(str::to_owned))
                    .collect(),
            ) {
                Ok(paths) => paths,
                Err(code) => {
                    if code == 1 {
                        eprintln!("non-UTF-8 Cargo root");
                    } else {
                        eprintln!("E_USAGE: compiler-output-v1 pack-cargo-roots RECORDS ROOT ...");
                    }
                    return code.into();
                }
            };
            return match route_evidence::pack_cargo_roots(
                std::path::Path::new(records),
                &roots,
                std::io::stdout().lock(),
            ) {
                Ok(()) => 0.into(),
                Err(error) => {
                    eprintln!("{error}");
                    1.into()
                }
            };
        }

        if matches!(subcommand, Compiler::Select) {
            let fields: Vec<_> = args.iter().skip(1).map(|arg| arg.to_str()).collect();
            let Some((manifest, source)) = cli_entry::cargo_bin(&fields) else {
                eprintln!("E_USAGE: compiler-output-v1 select-cargo-bin MANIFEST [SOURCE]");
                return 2.into();
            };
            return match route_evidence::select_cargo_bin(
                std::io::stdin().lock(),
                std::io::stdout().lock(),
                manifest,
                source,
            ) {
                Ok(()) => 0.into(),
                Err((code, error)) => {
                    eprintln!("{error}");
                    code.into()
                }
            };
        }
        if !cli_entry::valid_arity(mode, args.len()) {
            eprintln!("E_USAGE: {operation}");
            return 2.into();
        }
        let result =
            std::env::current_dir()
                .map_err(|e| e.to_string())
                .and_then(|cwd| match service {
                    Service::ObservedTool | Service::CompilerOutput => installed_query::service(
                        operation,
                        chrono_bulk::MAX_BYTES,
                        |input, output| route_evidence::serve(operation, input, output),
                    ),
                    Service::ToolVersion => {
                        tool_version::serve(std::io::stdin().lock(), std::io::stdout().lock())
                    }
                    Service::GitFacts => git_facts_session::serve(
                        &cwd,
                        std::io::stdin().lock(),
                        std::io::stdout().lock(),
                    ),
                    Service::SelectedHost => (|| {
                        let path: String = serde_json::from_reader(std::io::stdin().lock())
                            .map_err(|e| e.to_string())?;
                        let config = load_selected_config(&cwd, &path)?;
                        serde_json::to_writer(std::io::stdout().lock(), &config)
                            .map_err(|e| e.to_string())
                    })(),
                    Service::JudgeEvidence => {
                        installed_query::service(operation, 128 * 1024 * 1024, |input, output| {
                            judge_evidence::serve(input, output)
                        })
                    }
                    Service::CheckInvocation => {
                        invocation_query::serve(std::io::stdin().lock(), std::io::stdout().lock())
                    }
                    Service::InstalledQuery => {
                        installed_query::serve(std::io::stdin().lock(), std::io::stdout().lock())
                    }
                    Service::SourceCoverage => installed_query::service(
                        operation,
                        chrono_bulk::MAX_BYTES,
                        |input, output| source_coverage::serve(&cwd, input, output),
                    ),
                });
        return cli_entry::command_exit(result, |error| eprintln!("{error}")).into();
    }
    if mode == Mode::JudgePipeline {
        let name = std::env::args_os().nth(2);
        let name = name
            .as_deref()
            .and_then(std::ffi::OsStr::to_str)
            .unwrap_or("chrono-harness");
        return std::process::ExitCode::from(logged_text_main(name, |args| {
            let Some(parsed) = cli_entry::pipeline(args) else {
                eprintln!(
                    "E_USAGE: judge-pipeline NAME VERSION PRODUCER OPERATION EVALUATOR OPERATION [ARGS]"
                );
                return 2;
            };
            wire::judge_entry(parsed.name, parsed.version, parsed.rest, |req| {
                wire::judge_pipeline(req, parsed.producer, parsed.evaluator)
            })
        }));
    }
    if let Mode::Command(command) = mode {
        return std::process::ExitCode::from(logged_text_main("chrono-harness", |args| {
            if !cli_entry::valid_arity(mode, args.len()) {
                eprintln!("E_USAGE: the command is supplied on stdin");
                return 2;
            }
            let result = std::env::current_dir()
                .map_err(|error| error.to_string())
                .and_then(|root| match command {
                    Command::Record => command_stream::record(&root),
                    Command::Observe => observed_command::command(&root),
                    Command::Run => command_stream::command(&root),
                });
            cli_entry::command_exit(result, |error| eprintln!("{error}"))
        }));
    }
    if mode == Mode::Prepare {
        let args: Vec<_> = std::env::args_os().skip(2).collect();
        let fields: Vec<_> = args.iter().map(|arg| arg.to_str()).collect();
        let result = cli_entry::prepare(&fields)
            .map_err(str::to_owned)
            .and_then(|pair| {
                wire::prepare_command(pair, std::io::stdin().lock(), std::io::stdout().lock())
            });
        return cli_entry::command_exit(result, |error| eprintln!("{error}")).into();
    }
    if mode == Mode::Judge {
        let name = std::env::args_os().nth(2);
        let name = name
            .as_deref()
            .and_then(std::ffi::OsStr::to_str)
            .unwrap_or("chrono-harness");
        return std::process::ExitCode::from(logged_text_main(name, |args| {
            let Some(parsed) = cli_entry::judge(args) else {
                eprintln!(
                    "E_USAGE: judge-command-v1 NAME VERSION PROGRAM OPERATION ERROR_CODE [ARGS]"
                );
                return 2;
            };
            wire::judge_entry(parsed.name, parsed.version, parsed.rest, |req| {
                wire::single_judge(req, parsed.program, parsed.error, parsed.native)
            })
        }));
    }
    std::process::ExitCode::from(logged_text_main("chrono-harness", cli_entry::dispatch_cli))
}
