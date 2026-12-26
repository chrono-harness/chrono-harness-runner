//! Explicit native-platform selection for a separate Git facts policy.
#[cfg(verus_keep_ghost)]
use super::GitConfigSchema;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
impl GitConfigSchema {
    pub fn admit_selector(&self) -> (out: Result<bool, &'static str>)
        ensures out == match self {
            Self::Direct => Ok::<bool, &str>(false),
            Self::Unsupported => Err::<bool, &str>("unsupported Git config selector schema"),
            _ => Ok::<bool, &str>(true),
        },
    {
        match self {
            Self::Unsupported => Err("unsupported Git config selector schema"),
            _ => Ok(self.is_selector()),
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::verified_git_binding::{
    GitConfigSchema, admit_git_selector_target, admit_selector_binding, classify_git_config_schema,
};
#[cfg(not(verus_keep_ghost))]
use crate::{json, no_symlink_parents, sha256};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json as value};
#[cfg(not(verus_keep_ghost))]
use std::{fs, path::Path};

#[cfg(not(verus_keep_ghost))]
pub(crate) fn config_schema(config: &Value) -> GitConfigSchema {
    classify_git_config_schema(config["schema"].as_str())
}

/// 标准 JSON 接口只转交对象借用和字段操作；投影分支及参数由 Verus 决定。
#[cfg(not(verus_keep_ghost))]
pub(crate) fn registry_selection_observation(mut observation: Value) -> Value {
    let _ = crate::verified_status::normalize_registry_selection_object(
        observation.as_object_mut(),
        |object: &mut serde_json::Map<String, Value>, key: &str| {
            object.remove(key);
            object
        },
        |object: &mut serde_json::Map<String, Value>, key: &str, schema: &str| {
            object.insert(key.into(), Value::String(schema.into()));
            object
        },
    );
    observation
}

#[cfg(not(verus_keep_ghost))]
pub(crate) struct Selection {
    pub path: String,
    pub bytes: Vec<u8>,
    pub observation: Value,
    pub registry_path: String,
}

#[derive(Clone, Copy)]
#[cfg(not(verus_keep_ghost))]
pub(crate) struct RegistryTarget<'a> {
    pub path: &'a str,
    pub platform: Option<&'a str>,
}

/// The identity of the configuration used by a fixed endpoint.  `entry_path`
/// is always the path supplied by the caller; `effective_path` is the direct
/// v3 target selected from that entry (or the entry itself for a direct
/// configuration).  The two paths are deliberately kept separate so a
/// selector document is never represented as the selected policy document.
#[derive(Clone, Debug, PartialEq, serde::Serialize)]
#[cfg(not(verus_keep_ghost))]
pub struct Identity {
    pub entry_path: String,
    pub effective_path: String,
    pub selection: Option<Value>,
}

/// Admission is checked before any configured tool can run. Registration
/// owns the complete cross-document graph and the semantics of each locator.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn current(config: &Value) -> Result<(), String> {
    if config["schema_version"] != 5 {
        return Err("schema_version: migrate active config to v5".into());
    }
    let fields = |row: &Value, path: &str, allowed: &[&str]| -> Result<(), String> {
        let object = row
            .as_object()
            .ok_or_else(|| format!("{path}: expected object"))?;
        if let Some(key) = object.keys().find(|key| !allowed.contains(&key.as_str())) {
            return Err(format!("{path}.{key}: unexpected field in v5"));
        }
        Ok(())
    };
    fields(
        config,
        "$",
        &[
            "schema_version",
            "status",
            "enforcement",
            "runner",
            "registries",
            "tools",
            "artifacts",
            "facts_git",
            "protocol",
            "canonical_check",
            "environment",
            "input_closure",
            "semantic_fields",
            "execution_units",
        ],
    )?;
    if let Some(runner) = config.get("runner") {
        fields(runner, "runner", &["path"])?;
        crate::relative_path(runner["path"].as_str().ok_or("runner.path")?)?;
    }
    for (i, tool) in config["tools"]
        .as_array()
        .ok_or("tools: expected array")?
        .iter()
        .enumerate()
    {
        let path = format!("tools[{i}]");
        fields(
            tool,
            &path,
            &[
                "id",
                "program",
                "resolution",
                "version_argv",
                "version_requirements",
            ],
        )?;
        crate::tool_version::validate(tool).map_err(|e| format!("{path}: {e}"))?;
    }
    let env = &config["environment"];
    fields(
        env,
        "environment",
        &["inherit", "values", "credential_environment", "inputs"],
    )?;
    if let Some(inputs) = env.get("inputs") {
        for (i, input) in inputs
            .as_array()
            .ok_or("environment.inputs: expected array")?
            .iter()
            .enumerate()
        {
            let path = format!("environment.inputs[{i}]");
            fields(
                input,
                &path,
                &[
                    "id",
                    "location",
                    "presence",
                    "relative_to_tool",
                    "relative_to_sysroot",
                    "sdk_alias",
                    "system_alias",
                    "xcrun_tool",
                ],
            )?;
            if let Some(sysroot) = input.get("relative_to_sysroot") {
                fields(
                    sysroot,
                    &format!("{path}.relative_to_sysroot"),
                    &["tool", "target"],
                )?;
            }
            for name in ["sdk_alias", "system_alias"] {
                if let Some(alias) = input.get(name) {
                    let path = format!("{path}.{name}");
                    fields(alias, &path, &["platform", "sdk_root", "resolved", "links"])?;
                    for (index, link) in alias["links"]
                        .as_array()
                        .ok_or("alias.links")?
                        .iter()
                        .enumerate()
                    {
                        fields(link, &format!("{path}.links[{index}]"), &["path", "target"])?;
                    }
                }
            }
        }
    }
    Ok(())
}

/// A direct policy keeps its original semantics. A selector has one level only;
/// all paths are host declarations, and unsupported platforms have no fallback.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn load(
    root: &Path,
    path: &str,
) -> Result<(String, Vec<u8>, Value, Option<Selection>), String> {
    let resolved = read_local(root, path)?;
    validate_local(path, &resolved.0, &resolved.2)?;
    Ok(resolved)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn read_local(
    root: &Path,
    path: &str,
) -> Result<(String, Vec<u8>, Value, Option<Selection>), String> {
    let bytes = fs::read(no_symlink_parents(root, path)?).map_err(|e| e.to_string())?;
    resolve(path, bytes, |target| {
        fs::read(no_symlink_parents(root, target)?).map_err(|e| e.to_string())
    })
    .map_err(|e| format!("{path}: {e}"))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn validate_local(path: &str, selected: &str, cfg: &Value) -> Result<(), String> {
    if cfg["schema"] == "chrono-initial-check/v1" {
        return Err(format!(
            "{path}.schema: migrate initial profile to chrono-initial-check/v2"
        ));
    }
    if !matches!(
        cfg["schema"].as_str(),
        Some(
            "chrono-ci-check/v1"
                | "chrono-ci-check/v2"
                | "chrono-ci-check/v3"
                | crate::initial::PROFILE
        )
    ) {
        current(cfg).map_err(|e| format!("{selected}: {e}"))?;
    }
    Ok(())
}

/// Resolve a selector from bytes belonging to a fixed endpoint.  The reader
/// supplied by the caller is the only way to acquire the selected target, so
/// historical endpoints cannot accidentally use the candidate working tree.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn resolve(
    path: &str,
    bytes: Vec<u8>,
    read: impl FnMut(&str) -> Result<Vec<u8>, String>,
) -> Result<(String, Vec<u8>, Value, Option<Selection>), String> {
    resolve_target(path, bytes, None, read)
}

/// A request-bound reader fixes the policy path, while an immutable endpoint
/// supplies that path's original executable declaration as data. Only opening
/// the candidate's execution binding reads the current executable bytes.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn resolve_target(
    path: &str,
    bytes: Vec<u8>,
    target: Option<RegistryTarget<'_>>,
    mut read: impl FnMut(&str) -> Result<Vec<u8>, String>,
) -> Result<(String, Vec<u8>, Value, Option<Selection>), String> {
    use crate::verified_git_binding::{
        admit_selector_object, admit_selector_platform_name, admit_selector_platforms,
    };

    let config = json(&bytes)?;
    let schema = config_schema(&config);
    if !schema.admit_selector()? {
        return Ok((path.into(), bytes, config, None));
    }
    let object = config.as_object();
    admit_selector_object(
        object.map(|map| map.len()),
        object.is_some_and(|map| map.contains_key("platforms")),
    )?;
    host_path(path, None)?;
    let platforms =
        admit_selector_platforms(config["platforms"].as_object().map(|map| (map, map.len())))?;
    let version3 = schema.has_registry_path();
    let identities = schema.has_identity();
    for (platform, target) in platforms {
        admit_selector_platform_name(platform, platform.trim())?;
        let targets = if identities {
            identity_targets(target, version3)?
        } else {
            vec![target.as_str().ok_or("Git config selector path required")?]
        };
        for target in targets {
            host_path(target, Some(path))?;
        }
    }
    let native_platform = format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH);
    let platform = target
        .and_then(|target| target.platform)
        .unwrap_or(&native_platform);
    let host = platforms
        .get(platform)
        .ok_or_else(|| format!("Git config selector has no registered platform {platform}"))?;
    let mut identity = None;
    let mut registry_path = None;
    let selected = if identities {
        use crate::verified_git_binding::select_git_target;

        let program = host["program"]
            .as_str()
            .ok_or("Git selector program required")?;
        let rows = host["configurations"].as_array().unwrap();
        let target = target
            .ok_or("migrate active Git selector to chrono-git-configs/v1 (platform paths)")?;
        let index =
            select_git_target(&JsonTargetRows(rows), None, Some(target.path)).ok_or_else(|| {
                format!(
                    "Git config selector has no bound registry policy path for {platform}: {}",
                    target.path
                )
            })?;
        let row = &rows[index];
        identity = Some((program, row["sha256"].as_str().unwrap()));
        if version3 {
            registry_path = Some(row["registry_path"].as_str().unwrap());
        }
        row["path"].as_str().unwrap()
    } else {
        host.as_str().ok_or("Git config selector path required")?
    };
    let selected_bytes = read(selected)?;
    let selected_config = json(&selected_bytes)?;
    admit_git_selector_target(
        selected_config["schema_version"].as_u64(),
        selected_config.get("schema").is_some(),
    )?;
    if let Some((program, hash)) = identity {
        // Historical selectors are data only. Check their original links
        // without granting the historical policy execution authority.
        let lookup = |rows: &Value, name: &str| -> Result<Value, String> {
            let key = selected_config["facts_git"][name]
                .as_str()
                .ok_or("missing historical reference")?;
            let mut matches = rows
                .as_array()
                .ok_or("historical reference array")?
                .iter()
                .filter(|row| row["id"] == key);
            let first = matches.next().ok_or("missing historical reference")?;
            if matches.next().is_some() {
                return Err("ambiguous historical reference".into());
            }
            Ok(first.clone())
        };
        let tool = lookup(&selected_config["tools"], "tool")?;
        let input = lookup(&selected_config["environment"]["inputs"], "input")?;
        admit_selector_binding(
            program,
            hash,
            tool["program"].as_str(),
            Some((input["location"].as_str(), input["sha256"].as_str())),
        )?;
    }
    let mut observation = value!({"schema":"chrono-git-config-selection/v1",
        "path":path,"sha256":sha256(&bytes),"platform":platform,"config_path":selected});
    if let Some(registry_path) = registry_path {
        observation["registry_path"] = value!(registry_path);
    }
    let selection = Selection {
        path: path.into(),
        registry_path: registry_path.unwrap_or(selected).into(),
        observation,
        bytes,
    };
    Ok((
        selected.into(),
        selected_bytes,
        selected_config,
        Some(selection),
    ))
}

/// Resolve a selector using an already captured registry value map.  This is
/// used by registration consumers after the fixed snapshot has been built and
/// verifies that the real selected target value is present under its own path.
#[cfg(not(verus_keep_ghost))]
pub fn identity(
    values: &std::collections::BTreeMap<String, Value>,
    path: &str,
) -> Result<Identity, String> {
    identity_for_selection(values, path, None)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn identity_for_selection(
    values: &std::collections::BTreeMap<String, Value>,
    path: &str,
    source: Option<&Value>,
) -> Result<Identity, String> {
    let entry = values.get(path).ok_or("missing configuration entry")?;
    let schema = config_schema(entry);
    if !schema.admit_selector()? {
        if source.is_some() {
            return Err("direct registry has no platform selection".into());
        }
        return Ok(Identity {
            entry_path: path.into(),
            effective_path: path.into(),
            selection: None,
        });
    }
    // A captured value map contains exactly one effective policy. Reconstruct
    // its declared identity from that data, without consulting today's Git.
    let local = format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH);
    let platform = match source {
        Some(selection) => selection["platform"]
            .as_str()
            .ok_or("source registry platform missing")?,
        None => &local,
    };
    let target = if schema.has_identity() {
        let host = &entry["platforms"][&platform];
        let targets = identity_targets(host, schema.has_registry_path())?;
        Some(RegistryTarget {
            path: crate::verified_git_binding::select_captured_target(
                &targets,
                &CapturedRegistry(values),
            )?,
            platform: Some(platform),
        })
    } else {
        source.map(|_| RegistryTarget {
            path,
            platform: Some(platform),
        })
    };
    let bytes = serde_json::to_vec(entry).map_err(|e| e.to_string())?;
    let (effective_path, _, _, selection) = resolve_target(path, bytes, target, |target| {
        let value = values
            .get(target)
            .ok_or_else(|| format!("missing selected configuration target {target}"))?;
        serde_json::to_vec(value).map_err(|e| e.to_string())
    })?;
    // 原始 selector 字节保留在 snapshot 中；值身份只保留结构化绑定字段，
    // 不为 JSON 重新排版后的字节虚构摘要。
    let selection = selection.map(|s| registry_selection_observation(s.observation));
    if source.is_some() && selection.as_ref() != source {
        return Err("captured registry differs from supplied source selection".into());
    }
    Ok(Identity {
        entry_path: path.into(),
        effective_path,
        selection,
    })
}

/// Bind the source job's selection to the original candidate before using its
/// declared registry path to select historical data.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn unit_target<'a>(
    entry: &str,
    selector_bytes: &[u8],
    selection: &'a Value,
    binding: &'a Value,
) -> Result<RegistryTarget<'a>, String> {
    let config = json(selector_bytes)?;
    let schema = config_schema(&config);
    let platform = selection["platform"]
        .as_str()
        .ok_or("unit selector platform missing")?;
    let digest = binding["sha256"]
        .as_str()
        .ok_or("unit Git digest missing")?;
    let selected = selection["config_path"]
        .as_str()
        .ok_or("unit configuration path missing")?;
    let host = &config["platforms"][platform];
    let program = binding["program"]
        .as_str()
        .ok_or("unit Git program missing")?;
    if !schema.is_selector()
        || selection["schema"] != "chrono-git-config-selection/v1"
        || selection["path"] != entry
        || selection["sha256"] != sha256(selector_bytes)
    {
        return Err("unit Git binding differs from the fixed candidate selector".into());
    }
    if matches!(schema, GitConfigSchema::V1) {
        if host.as_str() != Some(selected) || selection.get("registry_path").is_some() {
            return Err("unit configuration path differs from its candidate platform".into());
        }
        return Ok(RegistryTarget {
            path: selected,
            platform: Some(platform),
        });
    }
    if host["program"] != program {
        return Err("unit Git binding differs from the fixed candidate selector".into());
    }
    identity_targets(host, schema.has_registry_path())?;
    let mut rows = host["configurations"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|row| row["sha256"] == digest);
    let row = rows.next().ok_or("unit Git digest is not registered")?;
    if rows.next().is_some()
        || row["path"] != selected
        || row.get("registry_path") != selection.get("registry_path")
    {
        return Err("unit Git digest or configuration path differs from its candidate row".into());
    }
    Ok(RegistryTarget {
        path: selection["registry_path"].as_str().unwrap_or(selected),
        platform: Some(platform),
    })
}

#[cfg(not(verus_keep_ghost))]
struct CapturedRegistry<'a>(&'a std::collections::BTreeMap<String, Value>);

#[cfg(not(verus_keep_ghost))]
impl crate::verified_git_binding::RegistryMembership for CapturedRegistry<'_> {
    fn contains_path(&self, path: &str) -> bool {
        self.0.contains_key(path)
    }
}

#[cfg(not(verus_keep_ghost))]
fn identity_targets(host: &Value, version3: bool) -> Result<Vec<&str>, String> {
    use crate::verified_git_binding::{
        admit_identity_configurations, admit_identity_object, admit_identity_program,
        collect_identity_paths, validate_identity_registry_paths,
    };

    admit_identity_object(
        host.as_object().map(|object| object.len()),
        host.get("program").is_some(),
        host.get("configurations").is_some(),
    )?;
    let program = host["program"].as_str();
    admit_identity_program(
        program,
        program.is_some_and(|program| Path::new(program).is_absolute()),
    )?;
    let rows = admit_identity_configurations(
        host["configurations"]
            .as_array()
            .map(|rows| (rows, rows.len())),
    )?;
    let mut hashes = SeenSelectorText::default();
    let mut unique_paths = SeenSelectorText::default();
    let paths = collect_identity_paths(
        &JsonSelectorRows(rows),
        version3,
        &mut hashes,
        &mut unique_paths,
    )?;
    validate_identity_registry_paths(version3, &JsonSelectorRows(rows), &paths)
        .map_err(render_selector_path_error)?;
    Ok(paths)
}

#[cfg(not(verus_keep_ghost))]
fn host_path(path: &str, entry: Option<&str>) -> Result<(), String> {
    crate::verified_git_binding::admit_complete_selector_host_path(path, entry)
        .map_err(render_selector_path_error)
}

#[cfg(not(verus_keep_ghost))]
fn render_selector_path_error(error: crate::verified_git_binding::SelectorPathError<'_>) -> String {
    error.render(|invalid| format!("invalid relative path: {invalid:?}"))
}

#[cfg(not(verus_keep_ghost))]
struct JsonSelectorRows<'a>(&'a [Value]);

#[cfg(not(verus_keep_ghost))]
impl<'a> crate::verified_git_binding::SelectorRows<'a> for JsonSelectorRows<'a> {
    fn len(&self) -> usize {
        self.0.len()
    }

    fn row(&self, index: usize) -> crate::verified_git_binding::SelectorRow<'a> {
        let row = &self.0[index];
        crate::verified_git_binding::SelectorRow {
            fields: row.as_object().map(|map| map.len()),
            digest: row["sha256"].as_str(),
            path_present: row.get("path").is_some(),
            path: row["path"].as_str(),
            registry_path_present: row.get("registry_path").is_some(),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl<'a> crate::verified_git_binding::SelectorRegistryRows<'a> for JsonSelectorRows<'a> {
    fn len(&self) -> usize {
        self.0.len()
    }

    fn registry_path(&self, index: usize) -> Option<&'a str> {
        self.0[index]["registry_path"].as_str()
    }
}

#[cfg(not(verus_keep_ghost))]
struct JsonTargetRows<'a>(&'a [Value]);

#[cfg(not(verus_keep_ghost))]
impl crate::verified_git_binding::GitTargetRows for JsonTargetRows<'_> {
    fn len(&self) -> usize {
        self.0.len()
    }

    fn text(
        &self,
        index: usize,
        field: &crate::verified_git_binding::GitTargetField,
    ) -> Option<&str> {
        use crate::verified_git_binding::GitTargetField;

        let key = match field {
            GitTargetField::Digest => "sha256",
            GitTargetField::Path => "path",
        };
        self.0[index][key].as_str()
    }
}

#[derive(Default)]
#[cfg(not(verus_keep_ghost))]
pub(crate) struct SeenSelectorText<'a>(std::collections::BTreeSet<&'a str>);

#[cfg(not(verus_keep_ghost))]
impl<'a> crate::verified_git_binding::SelectorSeen<'a> for SeenSelectorText<'a> {
    // verus-boundary 1d96cde7ec3712db0034ae98ac83062e62d98541a40ab5b41308dc6c6f902f80 Use standard BTreeSet insertion and its original freshness result for complete borrowed strings.
    fn record(&mut self, text: &'a str) -> bool {
        self.0.insert(text)
    }
}

#[cfg(not(verus_keep_ghost))]
impl Selection {
    pub fn unchanged(&self, root: &Path) -> Result<(), String> {
        let actual = fs::read(no_symlink_parents(root, &self.path)?).map_err(|e| e.to_string())?;
        crate::verified_git_binding::admit_selector_bytes(&actual, &self.bytes).map_err(Into::into)
    }
}
