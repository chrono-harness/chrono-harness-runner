//! Fixed check acquisition using registered producer actions and the existing transport.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::identifiers;
#[cfg(not(verus_keep_ghost))]
use crate::verified_identifiers as identifiers;

verus! {
/// A prepared result identifies exactly one initial or DELTA shape.
pub fn prepared_scope(initial: bool, has_base: bool, standalone_profile: bool,
    context: bool, scope: bool) -> (valid: bool)
    ensures valid == (initial != has_base && !(initial && standalone_profile && (context || scope))),
{
    initial != has_base && !(initial && standalone_profile && (context || scope))
}

pub open spec fn profile_read_matches(read: Result<String,String>, expected: &str, out: Result<(),String>) -> bool {
    match read {
        Err(error) => out == Err::<(),String>(error),
        Ok(actual) => if actual@ == expected@ { out == Ok::<(),String>(()) }
            else { out is Err && out.unwrap_err()@ == "initial profile differs from candidate"@ },
    }
}

/// The parent list comes from the physical commit. Only a parentless candidate can
/// use the host contract; an optional profile must then match its committed blob.
pub fn verify_initial_binding<'a, C, R>(
    parents: usize, profile: Option<(&'a str, &'a str)>, contract: C, committed: R,
) -> (out: Result<(), String>)
    where C: FnOnce() -> Result<(), String>, R: FnOnce(&'a str) -> Result<String, String>,
    requires parents == 0 ==> contract.requires(()),
        parents == 0 && (exists|admitted:Result<(),String>| admitted is Ok && #[trigger] contract.ensures((),admitted)) ==> match profile {
            None => true,
            Some((path, _)) => committed.requires((path,)),
        },
    ensures if parents != 0 {
        out is Err && out.unwrap_err()@ == "prepared initial candidate has parents"@
    } else {
        (out is Err && contract.ensures((), out)) ||
        ((exists|admitted:Result<(),String>| admitted is Ok && #[trigger] contract.ensures((),admitted)) && match profile {
            None => out == Ok::<(), String>(()),
            Some((path, expected)) => exists|read:Result<String, String>|
                #[trigger] committed.ensures((path,), read) && profile_read_matches(read, expected, out),
        })
    },
{
    if parents != 0 { return Err("prepared initial candidate has parents".to_string()); }
    let admitted = contract();
    if let Err(error) = admitted { return Err(error); }
    assert(contract.ensures((), admitted));
    assert(admitted is Ok);
    if let Some((path, expected)) = profile {
        assert(profile == Some((path, expected)));
        assert(committed.requires((path,)));
        let read = committed(path);
        let out = match read {
            Err(error) => Err(error),
            Ok(actual) => if identifiers::equal_text(actual.as_str(), expected) { Ok(()) }
                else { Err("initial profile differs from candidate".to_string()) },
        };
        assert(exists|observed: Result<String,String>| #[trigger] committed.ensures((path,), observed)
            && profile_read_matches(observed, expected, out)) by {
            assert(committed.ensures((path,), read));
            assert(profile_read_matches(read, expected, out));
        }
        return out;
    }
    Ok(())
}

pub fn receipt_count(local: bool, collecting: bool) -> (required: usize)
    ensures required == if local && collecting { 2usize } else { 1usize },
{
    if local && collecting { 2 } else { 1 }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::{
    CommandSpec, ProcessResult, decode, facts, file_identity, no_symlink_parents, observation,
    relative_path, run_process_observed, sha256, short_console, units, wire,
};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
#[path = "prepared_binding.rs"]
mod binding;
#[cfg(not(verus_keep_ghost))]
pub use binding::{
    prepared_endpoints, receipt_producer, source_selector_matches, validate_binding,
};
#[cfg(not(verus_keep_ghost))]
#[path = "prepared_artifacts.rs"]
mod artifacts;
#[cfg(not(verus_keep_ghost))]
pub use artifacts::*;

#[cfg(not(verus_keep_ghost))]
pub const SOURCE: &str = "CHRONO_CHECK_SOURCE";
#[cfg(not(verus_keep_ghost))]
pub const REQUEST: &str = "chrono-check-input-request/v1";
#[cfg(not(verus_keep_ghost))]
pub const RESPONSE: &str = "chrono-check-inputs/v1";
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Action {
    pub operation: String,
    pub tool: String,
    pub argv: Vec<String>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Inputs {
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub inherit_environment: Vec<String>,
    pub local: Action,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ci: Option<Action>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Canonical {
    pub operation: String,
    pub argv: Vec<String>,
    pub profile: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub initial_profile: Option<String>,
    pub inputs: Inputs,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub participation: Option<Action>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
pub enum Selection {
    All,
    Unit { unit: String },
    Collect,
}
#[cfg(not(verus_keep_ghost))]
impl Selection {
    pub fn argv(&self) -> Vec<String> {
        match self {
            Self::All => vec![],
            Self::Unit { unit } => vec!["--unit".into(), unit.clone()],
            Self::Collect => vec!["--collect".into()],
        }
    }
    pub fn matches(&self, scope: &Option<units::Scope>) -> bool {
        match (self, scope) {
            (Self::All, None) | (Self::Collect, Some(units::Scope::Collect { .. })) => true,
            (Self::Unit { unit: a }, Some(units::Scope::Unit { unit: b })) => a == b,
            _ => false,
        }
    }
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct InputRequest {
    pub schema: String,
    pub host_root: PathBuf,
    pub source: String,
    pub host_config: String,
    pub host_config_sha256: String,
    pub effective_config: String,
    pub effective_config_sha256: String,
    pub profile: String,
    pub profile_sha256: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub initial_profile: Option<ProfileBinding>,
    pub selection: Selection,
    pub native_artifacts: Option<NativeArtifacts>,
    // Local collection uses the CI collection owner after local endpoints were observed.
    pub prepared: Option<PreparedCheck>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProfileBinding {
    pub path: String,
    pub sha256: String,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Context {
    pub path: String,
    pub raw: Vec<u8>,
    pub sha256: String,
    pub semantic_digest: String,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PreparedCheck {
    pub schema: String,
    pub request_sha256: String,
    pub source: String,
    pub profile: String,
    pub base: Option<String>,
    pub candidate: String,
    pub initial: bool,
    pub context: Option<Context>,
    pub scope: Option<units::Scope>,
    pub evidence: Value,
    pub originals: Vec<Original>,
}
#[cfg(not(verus_keep_ghost))]
impl InputRequest {
    pub fn profile_for(&self, initial: bool) -> Result<&str, String> {
        crate::verified_git_binding::select_request_profile(
            &self.profile,
            self.initial_profile.as_ref().map(|p| p.path.as_str()),
            initial,
            self.selection == Selection::All,
        )
        .map_err(String::from)
    }
    pub fn validate(&self) -> Result<(), String> {
        use crate::verified_git_binding as policy;
        if !policy::request_header(
            &self.schema,
            &self.source,
            self.host_root.is_absolute(),
            REQUEST,
        ) {
            return Err("invalid check input request/source/root".into());
        }
        let files = [
            (self.host_config.as_str(), self.host_config_sha256.as_str()),
            (
                self.effective_config.as_str(),
                self.effective_config_sha256.as_str(),
            ),
            (self.profile.as_str(), self.profile_sha256.as_str()),
        ];
        policy::request_files(&files, |path| {
            file_identity(&no_symlink_parents(&self.host_root, path)?).map(|(digest, _)| digest)
        })
        .map_err(|error| match error {
            policy::RequestPolicyError::Relative(path) => {
                format!("invalid relative path: {path:?}")
            }
            policy::RequestPolicyError::Location => {
                "check input policy must be beneath .chrono-harness".into()
            }
            policy::RequestPolicyError::Drift(path) => format!("check input policy drift: {path}"),
            policy::RequestPolicyError::Read(error) => error,
        })?;
        let (effective, bytes, _, _) =
            crate::facts_configs::load(&self.host_root, &self.host_config)?;
        if !policy::selected_request_identity(
            &effective,
            &self.effective_config,
            &sha256(&bytes),
            &self.effective_config_sha256,
        ) {
            return Err("check input effective selector identity mismatch".into());
        }
        let cfg = crate::json(
            &fs::read(no_symlink_parents(&self.host_root, &self.effective_config)?)
                .map_err(|e| e.to_string())?,
        )?;
        let c = declaration(&cfg)?;
        let (profile, artifacts) =
            native_policy(&self.host_root, &cfg, &c, &self.source, &self.selection)?;
        policy::request_profiles(
            &profile,
            &self.profile,
            c.initial_profile.as_deref(),
            self.initial_profile.as_ref().map(|p| p.path.as_str()),
        )?;
        if let Some(p) = &self.initial_profile {
            if !crate::verified_identifiers::equal_text(
                &file_identity(&no_symlink_parents(&self.host_root, &p.path)?)?.0,
                &p.sha256,
            ) {
                return Err("initial profile identity drift".into());
            }
            validate_bound_inventory(&self.host_root, &p.path, &self.host_config)?;
        }
        let dir = retention_directory(self);
        if !cfg["artifacts"]
            .as_array()
            .ok_or("artifacts missing")?
            .iter()
            .any(|a| {
                a["tracked"] == false && a["path"].as_str().is_some_and(|p| dir.starts_with(p))
            })
        {
            return Err("short retention directory lacks declared artifact ownership".into());
        }
        if artifacts != self.native_artifacts {
            return Err("check input producer/upload contract mismatch".into());
        }
        if let Selection::Unit { unit } = &self.selection {
            units::id(unit)?;
        }
        Ok(())
    }
}
#[cfg(not(verus_keep_ghost))]
pub fn declaration(config: &Value) -> Result<Canonical, String> {
    crate::facts_configs::current(config)?;
    let c: Canonical =
        serde_json::from_value(config["canonical_check"].clone()).map_err(|e| e.to_string())?;
    if c.operation != "validate.delta"
        || c.argv
            != vec![
                config["runner"]["path"]
                    .as_str()
                    .ok_or("runner path missing")?
                    .to_owned(),
                "check".into(),
            ]
    {
        return Err("short canonical_check must declare runner check".into());
    }
    relative_path(&c.profile)?;
    if !c.profile.starts_with(".chrono-harness/") || c.profile.starts_with(".chrono-harness/state/")
    {
        return Err("short profile must be a host policy".into());
    }
    if let Some(p) = &c.initial_profile {
        relative_path(p)?;
        if !p.starts_with(".chrono-harness/")
            || p.starts_with(".chrono-harness/state/")
            || p == &c.profile
        {
            return Err("initial profile must be a separate host policy".into());
        }
    }
    credential_environment(config)?;
    let inherited = preparation_keys(config, &c.inputs)?;
    if !inherited.contains(SOURCE) || config["environment"]["values"].get(SOURCE).is_some() {
        return Err("short check must inherit CHRONO_CHECK_SOURCE without a fixed override".into());
    }
    if !config["artifacts"]
        .as_array()
        .ok_or("artifacts missing")?
        .iter()
        .any(|a| {
            a["tracked"] == false
                && a["path"].as_str().is_some_and(|p| {
                    ".chrono-harness/state/preparation/".starts_with(p)
                        || p.starts_with(".chrono-harness/state/")
                })
        })
    {
        return Err("short preparation lacks declared artifact ownership".into());
    }
    let mut operations = BTreeSet::new();
    for a in std::iter::once(&c.inputs.local)
        .chain(c.inputs.ci.iter())
        .chain(c.participation.iter())
    {
        if !operations.insert(&a.operation)
            || a.operation.is_empty()
            || a.tool.is_empty()
            || a.argv.is_empty()
            || a.argv.iter().any(|s| s.contains('\0'))
        {
            return Err("invalid check input action".into());
        }
        let mut hits = config["tools"]
            .as_array()
            .ok_or("missing tools")?
            .iter()
            .filter(|t| t["id"] == a.tool);
        let Some(tool) = hits.next().filter(|_| hits.next().is_none()) else {
            return Err(format!("missing/ambiguous input producer tool {}", a.tool));
        };
        crate::tool_version::validate(tool)?;
    }
    Ok(c)
}
/// The declared lifecycle owner acquires protection before any check acquisition.
/// A participating child keeps the same public spelling and original console result.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn participate(root: &Path, args: &[&str]) -> Result<Option<crate::CliOutput>, String> {
    const MARKER: &str = "CHRONO_WORKTREE_CHECK";
    let cfg = crate::load_selected_config(root, ".chrono-harness/config.json")?;
    let canonical = declaration(&cfg)?;
    let Some(action) = canonical.participation else {
        return Ok(None);
    };
    if let Some(marker) = std::env::var_os(MARKER) {
        if std::path::Path::new(&marker) != root {
            return Err("check participation root mismatch".into());
        }
        return Ok(None);
    }
    let (env, _) = environment(&cfg, &canonical.inputs)?;
    let tool = cfg["tools"]
        .as_array()
        .ok_or("missing participation tools")?
        .iter()
        .find(|t| t["id"] == action.tool)
        .ok_or("missing participation tool")?;
    let timeout = cfg["protocol"]["timeout_seconds"]
        .as_u64()
        .ok_or("participation timeout")?;
    let limit = cfg["protocol"]["stdout_limit_bytes"]
        .as_u64()
        .ok_or("participation output bound")? as usize;
    let observed = observe_producer(
        root,
        tool,
        &action,
        &env,
        timeout,
        limit,
        ".chrono-harness/state/preparation/",
    )?;
    retain_original(
        root,
        ".chrono-harness/state/preparation/",
        "worktree-version",
        &serde_json::to_vec(&observed).map_err(|e| e.to_string())?,
    )?;
    let mut argv = action.argv.clone();
    argv.extend(args.iter().map(|s| s.to_string()));
    let spec = CommandSpec {
        program: observed
            .path
            .to_str()
            .ok_or("participation path UTF-8")?
            .into(),
        args: argv,
        env,
        timeout_seconds: timeout,
        output_limit_bytes: limit,
    };
    let process = process_identities(run_process_observed(root, &spec, &[], &observed.sha256)?);
    let original_failure = |message: String| -> String {
        let retained = (|| {
            let mut receipt = serde_json::to_value(&process).map_err(|e| e.to_string())?;
            receipt["environment_representation"] = json!("sha256");
            retain_original(
                root,
                ".chrono-harness/state/preparation/",
                "participation",
                &serde_json::to_vec(&crate::full::compact_process(&receipt)?)
                    .map_err(|e| e.to_string())?,
            )
        })();
        match retained {
            Ok(original) => format!(
                "{message}; original process {} (sha256 {})",
                original.path, original.sha256
            ),
            Err(error) => format!(
                "{message}; cannot retain original participation: {error}; stdout sha256 {}, stderr sha256 {}",
                process.stdout_sha256, process.stderr_sha256
            ),
        }
    };
    if process.failure.is_some() {
        return Err(original_failure(format!(
            "check participation failed: {:?}",
            process.failure
        )));
    }
    let report: Value = crate::json(&process.stdout_bytes)
        .map_err(|e| original_failure(format!("check participation result: {e}")))?;
    let inner = match report.get("managed_process") {
        Some(inner) => inner,
        None => {
            return Err(original_failure(format!(
                "check participation refused: {}",
                report["error"]
            )));
        }
    };
    let inner = crate::full::expand_process(inner)
        .map_err(|e| original_failure(format!("check process original streams: {e}")))?;
    if inner["failure"].as_str().is_some() {
        return Err(original_failure(format!(
            "check process failed: {}; original lifecycle report {}",
            inner["failure"], report["report_path"]
        )));
    }
    let exit = match inner["exit_code"].as_i64() {
        Some(exit) => exit,
        None => return Err(original_failure("check process exit".into())),
    };
    if report["status"] != "used" && report["managed_command_failed"] != true {
        return Err(original_failure(format!(
            "check lifecycle failed: {}; original report {}",
            report["error"], report["report_path"]
        )));
    }
    let stdout = match inner["stdout"].as_str() {
        Some(stdout) => stdout,
        None => return Err(original_failure("check process stdout".into())),
    };
    let stderr = match inner["stderr"].as_str() {
        Some(stderr) => stderr,
        None => return Err(original_failure("check process stderr".into())),
    };
    let owner_stderr = std::str::from_utf8(&process.stderr_bytes)
        .map_err(|e| original_failure(format!("check lifecycle stderr UTF-8: {e}")))?;
    let exit_code = match u8::try_from(exit) {
        Ok(exit) => exit,
        Err(_) => return Err(original_failure("check process exit out of range".into())),
    };
    Ok(Some(crate::CliOutput {
        exit_code,
        stdout: stdout.into(),
        stderr: format!("{stderr}{owner_stderr}"),
    }))
}
/// Acquisition credentials are declared in the existing environment policy and never forwarded to judges.
#[cfg(not(verus_keep_ghost))]
pub fn credential_environment(cfg: &Value) -> Result<BTreeSet<String>, String> {
    let names: Vec<String> = match cfg["environment"].get("credential_environment") {
        Some(v) => serde_json::from_value(v.clone()).map_err(|e| e.to_string())?,
        None => vec![],
    };
    let mut out = BTreeSet::new();
    for name in names {
        if name == SOURCE
            || name.is_empty()
            || name.contains(['=', '\0'])
            || !out.insert(name.clone())
            || !cfg["environment"]["inherit"]
                .as_array()
                .is_some_and(|a| a.iter().any(|k| k == &name))
            || cfg["environment"]["values"].get(&name).is_some()
        {
            return Err("invalid acquisition credential environment binding".into());
        }
    }
    Ok(out)
}
#[cfg(not(verus_keep_ghost))]
fn environment_hashes(env: &BTreeMap<String, String>) -> BTreeMap<String, String> {
    env.iter()
        .map(|(k, v)| (k.clone(), sha256(v.as_bytes())))
        .collect()
}
/// Project a freshly observed process for an owner's receipt, without changing
/// its original effective-environment digest or any process/stream evidence.
/// The receipt owner must label this environment representation as `sha256`.
#[cfg(not(verus_keep_ghost))]
pub fn process_identities(mut process: ProcessResult) -> ProcessResult {
    process.environment = environment_hashes(&process.environment);
    process
}
/// Input producers also receive host-declared transport variables. Business
/// processes and input snapshots use the product environment separately.
#[cfg(not(verus_keep_ghost))]
fn preparation_keys<'a>(cfg: &'a Value, inputs: &'a Inputs) -> Result<BTreeSet<&'a str>, String> {
    let mut keys = BTreeSet::new();
    for value in cfg["environment"]["inherit"]
        .as_array()
        .ok_or("environment inherit missing")?
    {
        let key = value.as_str().ok_or("environment key")?;
        if key.is_empty() || key.contains(['=', '\0']) || !keys.insert(key) {
            return Err("invalid/duplicate environment inheritance".into());
        }
    }
    for key in &inputs.inherit_environment {
        if key.is_empty()
            || key.contains(['=', '\0'])
            || cfg["environment"]["values"].get(key).is_some()
            || !keys.insert(key.as_str())
        {
            return Err("invalid/overlapping preparation environment inheritance".into());
        }
    }
    Ok(keys)
}
#[cfg(not(verus_keep_ghost))]
fn environment(cfg: &Value, inputs: &Inputs) -> Result<(BTreeMap<String, String>, Value), String> {
    let mut env = BTreeMap::new();
    let mut observed = serde_json::Map::new();
    for k in preparation_keys(cfg, inputs)? {
        match std::env::var(k) {
            Ok(v) => {
                observed.insert(k.into(), json!(sha256(v.as_bytes())));
                env.insert(k.into(), v);
            }
            Err(std::env::VarError::NotPresent) => {
                observed.insert(k.into(), Value::Null);
            }
            Err(_) => return Err(format!("non UTF-8 environment {k}")),
        }
    }
    for (k, v) in cfg["environment"]["values"]
        .as_object()
        .ok_or("environment values missing")?
    {
        env.insert(k.clone(), v.as_str().ok_or("environment value")?.into());
    }
    Ok((env, Value::Object(observed)))
}
#[cfg(not(verus_keep_ghost))]
fn prelaunch_error(
    root: &Path,
    directory: &str,
    prefix: &str,
    phase: &str,
    tool: &str,
    error: &str,
) -> String {
    let cause = short_console::brief(error);
    match retain_original(root, directory, prefix, error.as_bytes()) {
        Ok(original) => format!(
            "input producer {phase} failed: {} | {cause}\nOriginal {phase}: {} (sha256 {})",
            short_console::brief(tool),
            original.path,
            original.sha256
        ),
        Err(retention_error) => format!(
            "input producer {phase} failed: {} | {error}; original {phase} retention failed: {retention_error}",
            short_console::brief(tool)
        ),
    }
}
#[cfg(not(verus_keep_ghost))]
fn observe_producer(
    root: &Path,
    t: &Value,
    a: &Action,
    env: &BTreeMap<String, String>,
    timeout: u64,
    limit: usize,
    directory: &str,
) -> Result<observation::Tool, String> {
    let version: Vec<String> =
        serde_json::from_value(t["version_argv"].clone()).map_err(|e| e.to_string())?;
    if version.is_empty() {
        return Err("producer requires version_argv".into());
    }
    let mut tool = observation::tool(
        root,
        t["program"].as_str().ok_or("producer program missing")?,
        &version,
        env,
        timeout,
        limit,
    )
    .map_err(|error| {
        prelaunch_error(
            root,
            directory,
            "producer-version",
            "version probe",
            &a.tool,
            &error,
        )
    })?;
    tool.version = process_identities(tool.version);
    let outcome = if tool.version.failure.is_some() || tool.version.exit_code != 0 {
        Err("version probe failed".to_string())
    } else {
        crate::tool_version::check(t, &a.operation, &tool.version.stdout)
    };
    if let Err(reason) = outcome {
        let bytes = serde_json::to_vec(&tool).map_err(|e| e.to_string())?;
        let original = retain_original(root, directory, "producer-version", &bytes)
            .map_err(|e| format!(
                "input producer {reason}; original version probe retention failed: {e}; original probe: {}",
                String::from_utf8_lossy(&bytes)
            ))?;
        return Err(format!(
            "input producer {reason}: {} | observed {} | exit {} | {} | {}\nOriginal version probe: {}",
            short_console::brief(&a.tool),
            short_console::brief(&tool.version.stdout),
            tool.version.exit_code,
            short_console::brief(
                tool.version
                    .failure
                    .as_deref()
                    .unwrap_or("no transport failure")
            ),
            short_console::brief(&tool.version.stderr),
            original.path
        ));
    }
    Ok(tool)
}
#[cfg(not(verus_keep_ghost))]
fn invoke(
    root: &Path,
    cfg: &Value,
    a: &Action,
    env: &BTreeMap<String, String>,
    req: &InputRequest,
) -> Result<(PreparedCheck, Original), String> {
    let t = cfg["tools"]
        .as_array()
        .ok_or("missing tools")?
        .iter()
        .find(|t| t["id"] == a.tool)
        .ok_or("missing producer tool")?;
    let timeout = cfg["protocol"]["timeout_seconds"]
        .as_u64()
        .ok_or("producer timeout missing")?;
    let limit = cfg["protocol"]["stdout_limit_bytes"]
        .as_u64()
        .ok_or("producer bound missing")? as usize;
    let tool = observe_producer(root, t, a, env, timeout, limit, &retention_directory(req))?;
    let input = serde_json::to_vec(req).map_err(|e| e.to_string())?;
    let spec = CommandSpec {
        program: tool.path.to_str().ok_or("producer path UTF-8")?.into(),
        args: a.argv.clone(),
        env: env.clone(),
        timeout_seconds: timeout,
        output_limit_bytes: limit,
    };
    let process = match run_process_observed(root, &spec, &input, &tool.sha256) {
        Ok(process) => process_identities(process),
        Err(error) => {
            return Err(prelaunch_error(
                root,
                &retention_directory(req),
                "acquisition",
                "acquisition",
                &a.tool,
                &error,
            ));
        }
    };
    let receipt = json!({"action":a,"tool":tool,"request":req,"process":process,"environment_representation":"sha256"});
    // Preserve failed original transport before interpreting output.
    let bytes = serde_json::to_vec(&receipt).map_err(|e| e.to_string())?;
    let original = retain_original(root, &retention_directory(req), "acquisition", &bytes)
        .map_err(|e| {
            format!(
                "original acquisition retention failed: {e}; original acquisition: {}",
                String::from_utf8_lossy(&bytes)
            )
        })?;
    if process.failure.is_some() || process.exit_code != 0 {
        return Err(format!(
            "input producer failed: {} (exit {}, {}) | {}\nOriginal acquisition: {}",
            short_console::brief(&a.tool),
            process.exit_code,
            short_console::brief(process.failure.as_deref().unwrap_or("no transport failure")),
            short_console::producer_cause(&process.stderr, &process.stdout),
            original.path
        ));
    }
    let p: PreparedCheck = decode(&process.stdout_bytes).map_err(|e| {
        format!(
            "input producer decode failed: {} | {}\nOriginal acquisition: {}",
            short_console::brief(&a.tool),
            short_console::brief(&e),
            original.path
        )
    })?;
    validate_result(req, &p).map_err(|e| {
        format!(
            "input producer validation failed: {} | {}\nOriginal acquisition: {}",
            short_console::brief(&a.tool),
            short_console::brief(&e),
            original.path
        )
    })?;
    if let Some(inventory) = crate::retained_artifacts::retention::Inventory::adopted(root)? {
        inventory.dependencies_paths(
            &original.path,
            &p.originals
                .iter()
                .map(|o| o.path.clone())
                .collect::<Vec<_>>(),
        )?;
        if let Some(consumer) = p.evidence.get("report_consumer") {
            let consumer: crate::retained_artifacts::retention::Consumer =
                serde_json::from_value(consumer.clone()).map_err(|e| e.to_string())?;
            if consumer.originals.len() != 1
                || !p
                    .originals
                    .iter()
                    .any(|original| original.path == consumer.originals[0].path)
                || p.evidence["report_path"] != consumer.originals[0].path
            {
                return Err("input producer handoff differs from its exact original".into());
            }
            inventory.transfer_consumer(&consumer, &original.path)?;
        }
    }
    Ok((p, original))
}
#[cfg(not(verus_keep_ghost))]
pub fn retain(root: &Path, prefix: &str, v: &Value) -> Result<String, String> {
    retain_bytes(
        root,
        prefix,
        &serde_json::to_vec(v).map_err(|e| e.to_string())?,
    )
}
#[cfg(not(verus_keep_ghost))]
pub fn retain_directory(root: &Path, directory: &str, prefix: &str) -> Result<PathBuf, String> {
    let dir = no_symlink_parents(root, directory)?;
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    Ok(tempfile::Builder::new()
        .prefix(prefix)
        .tempdir_in(dir)
        .map_err(|e| e.to_string())?
        .keep())
}
#[cfg(not(verus_keep_ghost))]
pub fn retain_bytes(root: &Path, prefix: &str, bytes: &[u8]) -> Result<String, String> {
    use std::io::Write;
    let dir = no_symlink_parents(root, ".chrono-harness/state/preparation")?;
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let path = crate::retained_artifacts::retention::unique_path(&dir, prefix, ".json")?;
    let publication = crate::retained_artifacts::retention::create_adopted_for_consumer(
        root,
        "check-original",
        &path,
        false,
        json!({"publication":"started","outcome":"not-established"}),
        None,
        "publication-recheck",
    )?;
    if let Some(publication) = &publication {
        publication.check_length(bytes.len() as u64)?;
    }
    let mut f = fs::OpenOptions::new()
        .write(true)
        .open(&path)
        .map_err(|e| e.to_string())?;
    f.write_all(bytes).map_err(|e| e.to_string())?;
    f.sync_all().map_err(|e| e.to_string())?;
    if let Some(publication) = publication {
        publication.complete(
            json!({"kind":"preparation-original","sha256":sha256(bytes),"length":bytes.len()}),
        )?;
    }
    Ok(path
        .strip_prefix(fs::canonicalize(root).map_err(|e| e.to_string())?)
        .map_err(|e| e.to_string())?
        .to_str()
        .ok_or("evidence path UTF-8")?
        .into())
}
#[cfg(not(verus_keep_ghost))]
pub fn validate_result_identity(req: &InputRequest, p: &PreparedCheck) -> Result<(), String> {
    if p.schema != RESPONSE
        || p.request_sha256 != sha256(&serde_json::to_vec(req).map_err(|e| e.to_string())?)
        || p.source != req.source
        || p.profile != req.profile_for(p.initial)?
        || !prepared_scope(
            p.initial,
            p.base.is_some(),
            req.initial_profile.is_some(),
            p.context.is_some(),
            p.scope.is_some(),
        )
        || !req.selection.matches(&p.scope)
        || !p.evidence.is_object()
        || p.evidence.as_object().is_none_or(|o| o.is_empty())
    {
        return Err("prepared check identity/scope mismatch".into());
    }
    facts::full_oid(&p.candidate)?;
    if let Some(base) = &p.base {
        facts::full_oid(base)?;
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
pub fn validate_result(req: &InputRequest, p: &PreparedCheck) -> Result<(), String> {
    validate_result_identity(req, p)?;
    validate_originals(&req.host_root, p, None)?;
    if let Some(a) = &req.native_artifacts {
        if p.originals
            .iter()
            .any(|o| !o.path.starts_with(&a.directory))
        {
            return Err("original evidence outside selected native upload root".into());
        }
    }
    facts::full_oid(&p.candidate)?;
    if let Some(b) = &p.base {
        facts::full_oid(b)?;
    }
    if p.initial {
        let reader = facts::Reader::for_config(&req.host_root, &req.host_config)?;
        reader.verify_config(&req.host_root, &p.candidate)?;
        let parents = reader.parents(&req.host_root, &p.candidate)?;
        let profile = req
            .initial_profile
            .as_ref()
            .map(|p| (p.path.as_str(), p.sha256.as_str()));
        verify_initial_binding(
            parents.len(),
            profile,
            || validate_initial_contract(&req.host_root, req),
            |path| {
                reader
                    .blob(&req.host_root, &p.candidate, path)
                    .map(|bytes| sha256(&bytes))
            },
        )?;
    }
    Ok(())
}
/// An explicit inventory profile binds either its initial judge or its scoped
/// file and project inventory to this host's registered fact source.
#[cfg(not(verus_keep_ghost))]
fn validate_bound_inventory(root: &Path, path: &str, host_config: &str) -> Result<(), String> {
    let path = no_symlink_parents(root, path)?;
    let value = crate::json(&fs::read(&path).map_err(|e| e.to_string())?)?;
    if value["schema"] == units::PROFILE {
        let profile = crate::scoped_config(value)?;
        if profile.policy["units"]
            .as_object()
            .is_none_or(|units| units.is_empty())
            || profile.policy["facts_config"] != host_config
            || profile.policy["registration_config"] != host_config
        {
            return Err(
                "scoped inventory requires nonempty units and matching host bindings".into(),
            );
        }
    } else {
        let profile: crate::initial::Profile =
            serde_json::from_value(value).map_err(|e| e.to_string())?;
        profile.validate()?;
        if !crate::verified_identifiers::equal_text(&profile.host_config, host_config) {
            return Err("initial profile host binding mismatch".into());
        }
    }
    Ok(())
}
/// Existing scoped unit inventory remains explicit in its nonempty unit policy.
/// Standalone inventory requires the separate initial judge/profile binding.
#[cfg(not(verus_keep_ghost))]
pub fn validate_initial_contract(root: &Path, req: &InputRequest) -> Result<(), String> {
    if req.initial_profile.is_some() {
        return validate_bound_inventory(root, req.profile_for(true)?, &req.host_config);
    }
    let profile = crate::load_config(&no_symlink_parents(root, &req.profile)?)?;
    if profile.schema != units::PROFILE
        || profile.policy["units"]
            .as_object()
            .is_none_or(|units| units.is_empty())
    {
        return Err("initial profile binding missing".into());
    }
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
pub fn prepare(
    root: &Path,
    selection: Selection,
) -> Result<(InputRequest, PreparedCheck, Value), String> {
    let (effective, bytes, cfg, sel) =
        crate::facts_configs::load(root, ".chrono-harness/config.json")?;
    let c = declaration(&cfg)?;
    facts::git_declaration(&cfg)?;
    let (env, inherited) = environment(&cfg, &c.inputs)?;
    let source = env.get(SOURCE).map(String::as_str).unwrap_or("local");
    if !matches!(source, "local" | "ci") {
        return Err("CHRONO_CHECK_SOURCE must be local or ci".into());
    }
    let (profile, native_artifacts) = native_policy(root, &cfg, &c, source, &selection)?;
    let mut req = InputRequest {
        schema: REQUEST.into(),
        host_root: root.into(),
        source: source.into(),
        host_config: ".chrono-harness/config.json".into(),
        host_config_sha256: file_identity(&no_symlink_parents(
            root,
            ".chrono-harness/config.json",
        )?)?
        .0,
        effective_config: effective,
        effective_config_sha256: sha256(&bytes),
        profile_sha256: file_identity(&no_symlink_parents(root, &profile)?)?.0,
        profile,
        initial_profile: c
            .initial_profile
            .as_ref()
            .map(|path| -> Result<ProfileBinding, String> {
                Ok(ProfileBinding {
                    path: path.clone(),
                    sha256: file_identity(&no_symlink_parents(root, path)?)?.0,
                })
            })
            .transpose()?,
        native_artifacts,
        selection,
        prepared: None,
    };
    let profile = crate::load_selected_config(root, &req.profile)?;
    if matches!(
        profile["schema"].as_str(),
        Some("chrono-ci-check/v1" | "chrono-ci-check/v2" | "chrono-ci-check/v3")
    ) && (profile["policy"]["registration_config"] != req.host_config
        || profile["policy"]["facts_config"] != req.host_config)
    {
        return Err(
            "short scoped profile requires matching registration_config and bound facts_config"
                .into(),
        );
    }
    if req.selection != Selection::All && profile["schema"] != units::PROFILE {
        units::full_execution_units(&profile)?
            .ok_or("full independent scopes require registered execution units")?;
    }
    req.validate()?;
    let local = source == "local";
    let action = receipt_producer(local, 0, &c.inputs.local, c.inputs.ci.as_ref())
        .ok_or("CI input binding missing")?;
    let (mut p, first) = invoke(root, &cfg, action, &env, &req)?;
    let mut receipts = vec![first];
    if receipt_count(local, req.selection == Selection::Collect) == 2 {
        req.prepared = Some(p);
        let (next, receipt) = invoke(
            root,
            &cfg,
            c.inputs
                .ci
                .as_ref()
                .ok_or("collection requires the registered CI producer binding")?,
            &env,
            &req,
        )?;
        p = next;
        receipts.push(receipt);
    }
    req.validate()?;
    let binding = json!({"schema":"chrono-prepared-check/v1","request":req,"result":p,"selection":sel.as_ref().map(|s|&s.observation),"environment":{"representation":"sha256","source":source,"inherited":inherited,"effective":environment_hashes(&env),"effective_digest":wire::digest(&env)?},"receipts":receipts});
    Ok((req, p, binding))
}
