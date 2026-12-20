//! Canonical consumers verify the original short acquisition observations.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::identifiers;
#[cfg(not(verus_keep_ghost))]
use crate::verified_identifiers as identifiers;

verus! {
/// The monitor recorded either absence of the source selector, or its digest.
pub fn source_selector_matches(observed: &str, requested: &str, selector_matches: Option<bool>) -> (valid: bool)
    ensures valid == (observed@ == requested@ && match selector_matches {
        None => requested@ == "local"@, Some(digest_matches) => digest_matches,
    }),
{
    identifiers::equal_text(observed, requested) && match selector_matches {
        None => identifiers::equal_text(requested, "local"),
        Some(digest_matches) => digest_matches,
    }
}

pub fn prepared_endpoints(expected_base: Option<&str>, actual_base: Option<&str>,
    expected_candidate: &str, actual_candidate: &str, expected_initial: bool, actual_initial: bool) -> (valid: bool)
    ensures valid == (expected_candidate@ == actual_candidate@ && expected_initial == actual_initial
        && match (expected_base, actual_base) {
            (Some(a), Some(b)) => a@ == b@, (None, None) => true, _ => false,
        }),
{
    identifiers::equal_text(expected_candidate, actual_candidate) && expected_initial == actual_initial
        && match (expected_base, actual_base) {
            (Some(a), Some(b)) => identifiers::equal_text(a, b), (None, None) => true, _ => false,
        }
}

pub fn receipt_producer<'a, T>(local: bool, index: usize, first: &'a T, ci: Option<&'a T>)
    -> (action: Option<&'a T>)
    ensures action == if local && index == 0 { Some(first) } else { ci },
{
    if local && index == 0 { Some(first) } else { ci }
}
}

#[cfg(not(verus_keep_ghost))]
use super::*;

/// Consumers compare acquisition identities with their actual fixed request and registry.
#[cfg(not(verus_keep_ghost))]
pub fn validate_binding(
    root: &Path,
    cfg: &Value,
    profile: &str,
    base: Option<&str>,
    candidate: &str,
    initial: bool,
    scope: &Option<units::Scope>,
    context: Option<&wire::Context>,
    binding: &Value,
) -> Result<(), String> {
    let c = declaration(cfg)?;
    let req: InputRequest = serde_json::from_value(binding["request"].clone())
        .map_err(|_| "missing short preparation request")?;
    let p: PreparedCheck = serde_json::from_value(binding["result"].clone())
        .map_err(|_| "missing short preparation result")?;
    req.validate()?;
    validate_result(&req, &p)?;
    if let Some(units::Scope::Collect { manifest }) = &p.scope {
        if req.source == "ci" || req.prepared.is_some() {
            let report = crate::json(&read_original(
                root,
                &Original {
                    path: p.evidence["report_path"]
                        .as_str()
                        .ok_or("producer report missing")?
                        .into(),
                    sha256: p.evidence["report_sha256"]
                        .as_str()
                        .ok_or("producer report hash missing")?
                        .into(),
                },
                None,
            )?)?;
            let hash = if req.source == "ci" {
                report["manifest"]["sha256"].as_str()
            } else {
                report["manifest_sha256"].as_str()
            }
            .ok_or("collection producer manifest identity missing")?;
            if file_identity(&no_symlink_parents(root, manifest)?)?.0 != hash {
                return Err("prepared collection manifest differs from original producer".into());
            }
        }
    }
    match (&p.context, context) {
        (None, None) => {}
        (Some(prepared), Some(actual))
            if actual.sha256 == prepared.semantic_digest
                && fs::canonicalize(&actual.path).map_err(|e| e.to_string())?
                    == fs::canonicalize(no_symlink_parents(root, &prepared.path)?)
                        .map_err(|e| e.to_string())? => {}
        _ => return Err("prepared context differs from actual check context".into()),
    }
    if binding["schema"] != "chrono-prepared-check/v1"
        || req.host_root != root
        || req.profile_for(initial)? != profile
        || p.profile != profile
        || !prepared_endpoints(
            base,
            p.base.as_deref(),
            candidate,
            &p.candidate,
            initial,
            p.initial,
        )
        || &p.scope != scope
    {
        return Err("short preparation differs from actual check request".into());
    }
    let observed = binding["environment"]["source"].as_str().unwrap_or("local");
    let selector: Option<String> =
        serde_json::from_value(binding["environment"]["inherited"][SOURCE].clone())
            .map_err(|_| "check source selector disagreement")?;
    let selector_matches = selector
        .as_ref()
        .map(|value| value == &sha256(req.source.as_bytes()));
    if !source_selector_matches(observed, &req.source, selector_matches)
        || (!c.inputs.inherit_environment.iter().any(|key| key == SOURCE)
            && std::env::var(SOURCE).unwrap_or_else(|_| "local".into()) != req.source)
    {
        return Err("check source selector disagreement".into());
    }
    validate_portable_binding(root, binding, None)?;
    let refs: Vec<Original> =
        serde_json::from_value(binding["receipts"].clone()).map_err(|e| e.to_string())?;
    let receipts: Vec<Value> = refs
        .iter()
        .map(|r| crate::json(&read_original(root, r, None)?))
        .collect::<Result<_, String>>()?;
    let count = receipt_count(req.source == "local", req.selection == Selection::Collect);
    if receipts.len() != count {
        return Err("short producer receipt count mismatch".into());
    }
    let mut first_request = req.clone();
    first_request.prepared = None;
    if receipts[0]["request"] != serde_json::to_value(&first_request).map_err(|e| e.to_string())? {
        return Err("short endpoint producer request mismatch".into());
    }
    if count == 2
        && req
            .prepared
            .as_ref()
            .map(serde_json::to_value)
            .transpose()
            .map_err(|e| e.to_string())?
            != Some(crate::json(
                &serde_json::from_value::<ProcessResult>(receipts[0]["process"].clone())
                    .map_err(|e| e.to_string())?
                    .stdout_bytes,
            )?)
    {
        return Err("short collection endpoint handoff mismatch".into());
    }
    let mut effective_env = BTreeMap::new();
    for key in preparation_keys(cfg, &c.inputs)? {
        let observed = binding["environment"]["inherited"]
            .get(key)
            .ok_or("missing prepared environment observation")?;
        let value: Option<String> =
            serde_json::from_value(observed.clone()).map_err(|e| e.to_string())?;
        if let Some(v) = value {
            effective_env.insert(key.into(), v);
        }
    }
    for (key, value) in cfg["environment"]["values"]
        .as_object()
        .ok_or("environment values missing")?
    {
        effective_env.insert(
            key.clone(),
            sha256(value.as_str().ok_or("environment value")?.as_bytes()),
        );
    }
    if binding["environment"]["representation"] != "sha256"
        || binding["environment"]["effective"]
            != serde_json::to_value(&effective_env).map_err(|e| e.to_string())?
    {
        return Err("prepared effective environment mismatch".into());
    }
    for (i, r) in receipts.iter().enumerate() {
        let request: InputRequest =
            serde_json::from_value(r["request"].clone()).map_err(|e| e.to_string())?;
        request.validate()?;
        let process: ProcessResult =
            serde_json::from_value(r["process"].clone()).map_err(|e| e.to_string())?;
        let a: Action = serde_json::from_value(r["action"].clone()).map_err(|e| e.to_string())?;
        let expected = receipt_producer(
            req.source == "local",
            i,
            &c.inputs.local,
            c.inputs.ci.as_ref(),
        )
        .ok_or("missing CI binding")?;
        let result: PreparedCheck = decode(&process.stdout_bytes)?;
        validate_result(&request, &result)?;
        let tool: observation::Tool =
            serde_json::from_value(r["tool"].clone()).map_err(|e| e.to_string())?;
        let declared = cfg["tools"]
            .as_array()
            .ok_or("missing tools")?
            .iter()
            .find(|t| t["id"] == expected.tool)
            .ok_or("producer tool missing")?;
        if r["environment_representation"] != "sha256"
            || tool.version.environment != effective_env
            || tool.version.environment_digest != binding["environment"]["effective_digest"]
            || tool.program != declared["program"].as_str().ok_or("producer program")?
            || file_identity(&tool.path)?.0 != tool.sha256
            || tool.version.failure.is_some()
            || tool.version.exit_code != 0
            || tool.version.executable != tool.path
            || tool.version.sha256 != tool.sha256
            || tool.version.cwd != root
            || tool.version.argv.first().map(String::as_str) != tool.path.to_str()
            || declared["version_argv"] != serde_json::json!(&tool.version.argv[1..])
            || tool.version.stdin_sha256 != sha256(&[])
            || tool.version.stdout_sha256 != sha256(&tool.version.stdout_bytes)
            || tool.version.stderr_sha256 != sha256(&tool.version.stderr_bytes)
            || tool.version.stdout != String::from_utf8_lossy(&tool.version.stdout_bytes)
            || tool.version.stderr != String::from_utf8_lossy(&tool.version.stderr_bytes)
        {
            return Err("prepared producer executable/version mismatch".into());
        }
        crate::tool_version::check(declared, &expected.operation, &tool.version.stdout)?;
        if &serde_json::to_value(&a).map_err(|e| e.to_string())?
            != &serde_json::to_value(expected).map_err(|e| e.to_string())?
            || process.failure.is_some()
            || process.exit_code != 0
            || process.stdin_sha256
                != sha256(&serde_json::to_vec(&request).map_err(|e| e.to_string())?)
            || process.stdout_sha256 != sha256(&process.stdout_bytes)
            || process.stderr_sha256 != sha256(&process.stderr_bytes)
            || process.environment_digest != binding["environment"]["effective_digest"]
            || process.argv.first().map(String::as_str) != process.executable.to_str()
            || process.stdout != String::from_utf8_lossy(&process.stdout_bytes)
            || process.stderr != String::from_utf8_lossy(&process.stderr_bytes)
            || process.cwd != root
            || process.argv.iter().skip(1).cloned().collect::<Vec<_>>() != a.argv
            || process.environment
                != serde_json::from_value::<BTreeMap<String, String>>(
                    binding["environment"]["effective"].clone(),
                )
                .map_err(|e| e.to_string())?
            || process.sha256 != r["tool"]["sha256"]
            || process.executable.to_str() != r["tool"]["path"].as_str()
        {
            return Err("short producer receipt mismatch".into());
        }
    }
    if receipts.last().unwrap()["request"] != binding["request"]
        || crate::json(
            &serde_json::from_value::<ProcessResult>(receipts.last().unwrap()["process"].clone())
                .map_err(|e| e.to_string())?
                .stdout_bytes,
        )? != binding["result"]
    {
        return Err("short final producer result mismatch".into());
    }
    Ok(())
}
