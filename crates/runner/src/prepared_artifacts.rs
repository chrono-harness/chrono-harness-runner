//! Addressed short preparation originals and the selected native upload contract.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// Oversized original bytes cannot reach the digest comparison.
pub fn bounded_original<F>(length: usize, digest_matches: F) -> (valid: bool)
    where F: FnOnce() -> bool,
    requires length <= 67108864 ==> digest_matches.requires(()),
    ensures if length > 67108864 { !valid } else { digest_matches.ensures((), valid) },
{
    length <= 67108864 && digest_matches()
}
}
#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use std::io::{Read, Write};

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NativeArtifacts {
    pub config_path: String,
    pub config_sha256: String,
    pub directory: String,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Original {
    pub path: String,
    pub sha256: String,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ArtifactTransport {
    pub source_directory: String,
    pub directory: String,
}
#[cfg(not(verus_keep_ghost))]
fn directory(path: &str) -> Result<(), String> {
    units::artifact_path(path)?;
    if !path.ends_with('/') {
        return Err("artifact directory must end /".into());
    }
    Ok(())
}
/// Public upload lookup for consumers that do not need the selected profile.
#[cfg(not(verus_keep_ghost))]
pub fn native_artifacts(
    root: &Path,
    cfg: &Value,
    source: &str,
    selection: &Selection,
) -> Result<Option<NativeArtifacts>, String> {
    if source == "local" {
        return Ok(None);
    }
    native_policy(root, cfg, &declaration(cfg)?, source, selection).map(|(_, artifacts)| artifacts)
}
/// Resolve the declared CI action's existing provider selection, never a host-wide upload fallback.
#[cfg(not(verus_keep_ghost))]
pub(super) fn native_policy(
    root: &Path,
    cfg: &Value,
    c: &Canonical,
    source: &str,
    selection: &Selection,
) -> Result<(String, Option<NativeArtifacts>), String> {
    if source == "local" {
        return Ok((c.profile.clone(), None));
    }
    let action = c.inputs.ci.as_ref().ok_or("native input binding missing")?;
    let paths: Vec<_> = action
        .argv
        .windows(2)
        .filter(|a| a[0] == "--config")
        .map(|a| a[1].as_str())
        .collect();
    if paths.len() != 1 {
        return Err("native producer requires one explicit provider --config".into());
    }
    let path = paths[0];
    relative_path(path)?;
    let raw = fs::read(no_symlink_parents(root, path)?).map_err(|e| e.to_string())?;
    let provider = crate::json(&raw)?;
    let settings = match provider["schema"].as_str() {
        Some("chrono-github-units/v1" | "chrono-github-units/v2") => match selection {
            Selection::Unit { unit } => &provider["units"][unit],
            _ => &provider["collection"],
        },
        Some("chrono-github-ci/v4") if *selection == Selection::All => &provider,
        Some("chrono-github-full-ci/v2") => {
            let scope: Option<crate::units::Scope> =
                serde_json::from_value(provider.get("scope").cloned().unwrap_or(Value::Null))
                    .map_err(|e| e.to_string())?;
            if !selection.matches(&scope) {
                return Err("full provider scope differs from short selection".into());
            }
            &provider
        }
        _ => return Err("unsupported native short provider/scope".into()),
    };
    let dir = settings["artifact_directory"]
        .as_str()
        .ok_or("selected native artifact_directory missing")?;
    directory(dir)?;
    if !cfg["artifacts"]
        .as_array()
        .ok_or("artifacts missing")?
        .iter()
        .any(|a| a["tracked"] == false && a["path"].as_str().is_some_and(|p| dir.starts_with(p)))
    {
        return Err("native upload directory lacks declared artifact ownership".into());
    }
    let mut profile = c.profile.clone();
    if provider["schema"] == "chrono-github-units/v2" && *selection == Selection::All {
        if let Some(standalone) = provider.get("standalone_profile") {
            let path = standalone.as_str().ok_or("invalid standalone_profile")?;
            relative_path(path)?;
            if !path.starts_with(".chrono-harness/") || path.starts_with(".chrono-harness/state/") {
                return Err("standalone profile must be a host policy".into());
            }
            profile = path.to_owned();
        }
    }
    Ok((
        profile,
        Some(NativeArtifacts {
            config_path: path.into(),
            config_sha256: sha256(&raw),
            directory: dir.into(),
        }),
    ))
}
#[cfg(not(verus_keep_ghost))]
pub fn retention_directory(req: &InputRequest) -> String {
    req.native_artifacts
        .as_ref()
        .map(|a| format!("{}preparation/", a.directory))
        .unwrap_or_else(|| ".chrono-harness/state/preparation/".into())
}
#[cfg(not(verus_keep_ghost))]
pub fn original(root: &Path, path: &str) -> Result<Original, String> {
    units::artifact_path(path)?;
    Ok(Original {
        path: path.into(),
        sha256: file_identity(&no_symlink_parents(root, path)?)?.0,
    })
}
/// Reuse exact original bytes in the selected evidence owner; no recursive evidence duplication.
#[cfg(not(verus_keep_ghost))]
pub fn retain_original(
    root: &Path,
    dir: &str,
    prefix: &str,
    bytes: &[u8],
) -> Result<Original, String> {
    directory(dir)?;
    units::id(prefix)?;
    let path = format!("{dir}{prefix}-{}.json", sha256(bytes));
    if crate::retained_artifacts::retention::publish_pending_original(
        root,
        "check-original",
        &path,
        bytes,
        serde_json::json!({"kind":"addressed-original","sha256":sha256(bytes),"length":bytes.len()}),
    )? {
        return original(root, &path);
    }
    let target = no_symlink_parents(root, &path)?;
    fs::create_dir_all(target.parent().ok_or("original parent")?).map_err(|e| e.to_string())?;
    match fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&target)
    {
        Ok(mut f) => f.write_all(bytes).map_err(|e| e.to_string())?,
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
            if fs::read(&target).map_err(|e| e.to_string())? != bytes {
                return Err("addressed original bytes mismatch".into());
            }
        }
        Err(e) => return Err(e.to_string()),
    }
    original(root, &path)
}
#[cfg(not(verus_keep_ghost))]
pub fn original_path(
    o: &Original,
    transport: Option<&ArtifactTransport>,
) -> Result<String, String> {
    units::artifact_path(&o.path)?;
    let path = if let Some(t) = transport {
        directory(&t.source_directory)?;
        directory(&t.directory)?;
        let relative = o
            .path
            .strip_prefix(&t.source_directory)
            .ok_or("original evidence outside selected native upload root")?;
        relative_path(relative)?;
        format!("{}{relative}", t.directory)
    } else {
        o.path.clone()
    };
    Ok(path)
}
#[cfg(not(verus_keep_ghost))]
pub fn read_original(
    root: &Path,
    o: &Original,
    transport: Option<&ArtifactTransport>,
) -> Result<Vec<u8>, String> {
    let path = original_path(o, transport)?;
    let _use = crate::retained_artifacts::retention::read_guard(root, &path)?;
    let target = no_symlink_parents(root, &path)?;
    let meta = fs::symlink_metadata(&target)
        .map_err(|e| format!("missing original evidence {path}: {e}"))?;
    if !meta.is_file() || meta.len() > 64 * 1024 * 1024 {
        return Err("original evidence is not a bounded regular file".into());
    }
    let mut raw = vec![];
    fs::File::open(target)
        .map_err(|e| e.to_string())?
        .take(64 * 1024 * 1024 + 1)
        .read_to_end(&mut raw)
        .map_err(|e| e.to_string())?;
    if !bounded_original(raw.len(), || sha256(&raw) == o.sha256) {
        return Err(format!("original evidence digest mismatch: {path}"));
    }
    Ok(raw)
}
/// Resolve a short-check response without replacing the observed stdout or its digest.
#[cfg(not(verus_keep_ghost))]
// verus-boundary d59e43f89955d9b2b64c5da5975e01e19a96e63fdb054b6f27f57ae6696ea220 Decode the offered envelope and its content-addressed original, passing the observations to the production length and identity checks.
pub fn response_original(
    root: &Path,
    request: &crate::Request,
    response: &crate::Response,
    exit: i32,
) -> Result<Option<(String, crate::Response)>, String> {
    crate::validate_response_protocol(response, &request.request_id, exit, &request.protocol)?;
    let marked = |r: &crate::Response| r.results.iter().any(|v| v.id == "ci.response-original");
    let Some(reference) = response.evidence.get("response_original") else {
        if marked(response) {
            return Err("missing CI response original declaration".into());
        }
        return Ok(None);
    };
    let observation = &request.observations;
    let directory = observation["git_facts_directory"]
        .as_str()
        .ok_or("missing response directory")?;
    let registration: InputRequest =
        serde_json::from_value(observation["preparation"]["request"].clone())
            .map_err(|e| e.to_string())?;
    let digest = reference["sha256"]
        .as_str()
        .ok_or("missing response digest")?;
    let length = reference["length"]
        .as_u64()
        .ok_or("missing response length")?;
    let path = format!("{directory}ci-response-{digest}.json");
    let result = &response.results[0];
    let unique = response.results.len() == 1
        && result.id == "ci.response-original"
        && result.cause == "See evidence.response_original."
        && result.exit_code.is_none()
        && result.status == response.status
        && response.evidence
            == json!({"response_original":{"path":path,"sha256":digest,"length":length}});
    if !crate::verified_limits::addressed_response(
        observation["ci_response_original"] == "chrono-ci-response/v1",
        unique,
        directory == retention_directory(&registration) && crate::wire::is_digest(digest),
        length,
        observation["git_facts_output_limit_bytes"]
            .as_u64()
            .unwrap_or(0),
    ) {
        return Err("invalid CI response original declaration".into());
    }
    let original = Original {
        path,
        sha256: digest.into(),
    };
    let raw = read_original(root, &original, None)?;
    let full: crate::Response = decode(&raw)?;
    crate::validate_response_protocol(&full, &request.request_id, exit, &request.protocol)?;
    if !crate::verified_limits::original_response_matches(
        raw.len(),
        length,
        raw.last() == Some(&b'\n'),
        full.status == response.status,
        full.evidence.get("response_original").is_some() || marked(&full),
    ) {
        return Err("CI response original differs from receipt".into());
    }
    Ok(Some((original.path, full)))
}

/// Validate the addressed Git observations before publishing their path.
#[cfg(not(verus_keep_ghost))]
pub fn git_facts_original(
    root: &Path,
    directory: Option<&str>,
    evidence: &Value,
) -> Result<Option<String>, String> {
    let Some(value) = evidence.get("git_facts_original") else {
        return Ok(None);
    };
    let directory = directory.ok_or("Git facts original requires a prepared directory")?;
    if evidence.get("git_facts").is_some() {
        return Err("judge returned both inline and addressed Git facts".into());
    }
    let original: Original = serde_json::from_value(value.clone()).map_err(|e| e.to_string())?;
    if !crate::wire::is_digest(&original.sha256)
        || original.path != format!("{directory}git-facts-{}.json", original.sha256)
    {
        return Err("Git facts original differs from the declared content address".into());
    }
    read_original(root, &original, None)?;
    Ok(Some(original.path))
}

#[cfg(not(verus_keep_ghost))]
fn read_binding_original(
    root: &Path,
    original: &Original,
    transport: Option<&ArtifactTransport>,
    artifacts: Option<&Value>,
) -> Result<Vec<u8>, String> {
    if let Some(artifacts) = artifacts {
        units::artifact_path(&original.path)?;
        let raw = crate::retained_artifacts::bytes(root, artifacts, &original.path, transport)?;
        if sha256(&raw) != original.sha256 {
            return Err("retained preparation original digest mismatch".into());
        }
        Ok(raw)
    } else {
        read_original(root, original, transport)
    }
}
#[cfg(not(verus_keep_ghost))]
pub fn validate_originals(
    root: &Path,
    p: &PreparedCheck,
    transport: Option<&ArtifactTransport>,
) -> Result<(), String> {
    validate_originals_with_artifacts(root, p, transport, None)
}
#[cfg(not(verus_keep_ghost))]
fn validate_originals_with_artifacts(
    root: &Path,
    p: &PreparedCheck,
    transport: Option<&ArtifactTransport>,
    artifacts: Option<&Value>,
) -> Result<(), String> {
    validate_originals_with_reader(p, &mut |o| {
        read_binding_original(root, o, transport, artifacts)
    })
}

#[cfg(not(verus_keep_ghost))]
fn validate_originals_with_reader(
    p: &PreparedCheck,
    read: &mut impl FnMut(&Original) -> Result<Vec<u8>, String>,
) -> Result<(), String> {
    let mut paths = BTreeSet::new();
    for o in &p.originals {
        if !paths.insert(&o.path) {
            return Err("duplicate original evidence path".into());
        }
        read(o)?;
    }
    let report = Original {
        path: p.evidence["report_path"]
            .as_str()
            .ok_or("original producer report missing")?
            .into(),
        sha256: p.evidence["report_sha256"]
            .as_str()
            .ok_or("original producer report digest missing")?
            .into(),
    };
    if !p.originals.contains(&report) {
        return Err("producer report missing from original evidence closure".into());
    }
    if let Some(c) = &p.context {
        let o = Original {
            path: c.path.clone(),
            sha256: c.sha256.clone(),
        };
        if !p.originals.contains(&o)
            || read(&o)? != c.raw
            || sha256(&c.raw) != c.sha256
            || wire::digest(&crate::json(&c.raw)?)? != c.semantic_digest
        {
            return Err("prepared context raw/semantic identity mismatch".into());
        }
    }
    // The retained producer explicitly addresses its other originals; omissions cannot be hidden in a report.
    let evidence = crate::json(&read(&report)?)?;
    if evidence.get("current_observation") != p.evidence.get("current_observation") {
        return Err("current observation differs from original producer report".into());
    }
    if let Some(refs) = evidence.get("originals") {
        let refs: Vec<Original> =
            serde_json::from_value(refs.clone()).map_err(|e| e.to_string())?;
        if refs.iter().any(|o| !p.originals.contains(o)) {
            return Err("producer original evidence closure incomplete".into());
        }
    }
    Ok(())
}
/// Offline native consumers retain original observation identities and resolve only addressed artifact paths.
#[cfg(not(verus_keep_ghost))]
pub fn validate_portable_binding(
    root: &Path,
    binding: &Value,
    transport: Option<&ArtifactTransport>,
) -> Result<(), String> {
    validate_retained_binding(root, binding, transport, None)
}
#[cfg(not(verus_keep_ghost))]
pub fn validate_retained_binding(
    root: &Path,
    binding: &Value,
    transport: Option<&ArtifactTransport>,
    artifacts: Option<&Value>,
) -> Result<(), String> {
    validate_portable_binding_with_reader(root, binding, transport, |o| {
        read_binding_original(root, o, transport, artifacts)
    })
}

/// The preparation owner makes exactly the same typed reads during native
/// acquisition and offline verification. The reader only supplies original
/// bytes; it never discovers a closure or grants semantic acceptance.
#[cfg(not(verus_keep_ghost))]
pub fn validate_portable_binding_with_reader(
    root: &Path,
    binding: &Value,
    transport: Option<&ArtifactTransport>,
    mut read: impl FnMut(&Original) -> Result<Vec<u8>, String>,
) -> Result<(), String> {
    let mut read = |o: &Original| -> Result<Vec<u8>, String> {
        original_path(o, transport)?;
        let raw = read(o)?;
        if !bounded_original(raw.len(), || sha256(&raw) == o.sha256) {
            return Err(format!(
                "original evidence digest/limit mismatch: {}",
                o.path
            ));
        }
        Ok(raw)
    };
    let req: InputRequest =
        serde_json::from_value(binding["request"].clone()).map_err(|e| e.to_string())?;
    let p: PreparedCheck =
        serde_json::from_value(binding["result"].clone()).map_err(|e| e.to_string())?;
    let (_, _, cfg, _) = crate::facts_configs::load(root, &req.host_config)?;
    let c = declaration(&cfg)?;
    let (profile, artifacts) = native_policy(root, &cfg, &c, &req.source, &req.selection)?;
    if req.profile != profile
        || req.initial_profile.as_ref().map(|p| p.path.as_str()) != c.initial_profile.as_deref()
    {
        return Err("portable preparation profile binding mismatch".into());
    }
    if artifacts != req.native_artifacts {
        return Err("producer/upload contract mismatch".into());
    }
    if let Some(t) = transport {
        if req
            .native_artifacts
            .as_ref()
            .is_none_or(|a| a.directory != t.source_directory)
        {
            return Err("original upload/transport root mismatch".into());
        }
    }
    validate_result_identity(&req, &p)?;
    if p.initial {
        validate_initial_contract(root, &req)?;
    }
    for (path, hash) in [
        (&req.host_config, &req.host_config_sha256),
        (&req.effective_config, &req.effective_config_sha256),
        (&req.profile, &req.profile_sha256),
    ] {
        if file_identity(&no_symlink_parents(root, path)?)?.0 != *hash {
            return Err("portable preparation policy identity mismatch".into());
        }
    }
    if let Some(p) = &req.initial_profile {
        if file_identity(&no_symlink_parents(root, &p.path)?)?.0 != p.sha256 {
            return Err("portable initial profile identity mismatch".into());
        }
    }
    if let Some(a) = &req.native_artifacts {
        if p.originals
            .iter()
            .any(|o| !o.path.starts_with(&a.directory))
        {
            return Err("original evidence outside selected native upload root".into());
        }
    }
    validate_originals_with_reader(&p, &mut read)?;
    let refs: Vec<Original> =
        serde_json::from_value(binding["receipts"].clone()).map_err(|e| e.to_string())?;
    if refs.len() != receipt_count(req.source == "local", req.selection == Selection::Collect) {
        return Err("short producer receipt count mismatch".into());
    }
    for (index, o) in refs.iter().enumerate() {
        if req
            .native_artifacts
            .as_ref()
            .is_some_and(|a| !o.path.starts_with(&a.directory))
        {
            return Err("acquisition outside selected native upload root".into());
        }
        let r = crate::json(&read(o)?)?;
        let request: InputRequest =
            serde_json::from_value(r["request"].clone()).map_err(|e| e.to_string())?;
        let process: ProcessResult =
            serde_json::from_value(r["process"].clone()).map_err(|e| e.to_string())?;
        let result: PreparedCheck = decode(&process.stdout_bytes)?;
        validate_result_identity(&request, &result)?;
        let c = declaration(&cfg)?;
        let expected = receipt_producer(
            req.source == "local",
            index,
            &c.inputs.local,
            c.inputs.ci.as_ref(),
        )
        .ok_or("missing CI binding")?;
        if r["action"] != serde_json::to_value(expected).map_err(|e| e.to_string())?
            || request.native_artifacts != req.native_artifacts
            || process.stdout != String::from_utf8_lossy(&process.stdout_bytes)
            || process.stderr != String::from_utf8_lossy(&process.stderr_bytes)
        {
            return Err("original acquisition binding mismatch".into());
        }
        if process.stdin_sha256 != sha256(&serde_json::to_vec(&request).map_err(|e| e.to_string())?)
            || process.stdout_sha256 != sha256(&process.stdout_bytes)
            || process.stderr_sha256 != sha256(&process.stderr_bytes)
            || process.failure.is_some()
            || process.exit_code != 0
            || result.request_sha256 != process.stdin_sha256
        {
            return Err("original acquisition transport mismatch".into());
        }
        validate_originals_with_reader(&result, &mut read)?;
        if index + 1 == refs.len()
            && (r["request"] != binding["request"]
                || crate::json(&process.stdout_bytes)? != binding["result"])
        {
            return Err("short final producer result mismatch".into());
        }
    }
    Ok(())
}
