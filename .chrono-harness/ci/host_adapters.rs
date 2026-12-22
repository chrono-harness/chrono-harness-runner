//! Deployment checks for the files selected by this host.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

mod roadmap_lock {
    use super::*;

    verus! {
    #[derive(Clone, Copy)]
    pub enum RoadmapAction { Checkout, GithubScript, HostRelease }

    pub fn roadmap_action(action: RoadmapAction, owner_id: u64, repo_id: u64) -> (accepted: bool)
        ensures accepted == match action {
            RoadmapAction::Checkout => owner_id == 44036562 && repo_id == 197814629,
            RoadmapAction::GithubScript => owner_id == 44036562 && repo_id == 205262760,
            RoadmapAction::HostRelease => owner_id == 359866493 && repo_id == 1467658410,
        },
    {
        match action {
            RoadmapAction::Checkout => owner_id == 44036562 && repo_id == 197814629,
            RoadmapAction::GithubScript => owner_id == 44036562 && repo_id == 205262760,
            RoadmapAction::HostRelease => owner_id == 359866493 && repo_id == 1467658410,
        }
    }
    }
}
use roadmap_lock::{RoadmapAction, roadmap_action};

verus! {
/// Schedule maintenance after installing the selected tools and rules.
pub fn setup_sequence(commands: &[String], instructions: bool) -> (accepted: bool)
    ensures accepted == (commands.len() == (if instructions { 3usize } else { 2usize })
        && commands@[0]@ == "sh .chrono-harness/install-tools.sh"@
        && (!instructions || commands@[1]@ == "mise exec -- chrono-instructions sync-rules --host-root ."@)
        && commands@[commands@.len() - 1]@ == "sh .chrono-harness/setup-maintenance.sh"@),
{
    if commands.len() != (if instructions { 3usize } else { 2usize }) { return false; }
    commands[0] == "sh .chrono-harness/install-tools.sh".to_string() && (!instructions
        || commands[1] == "mise exec -- chrono-instructions sync-rules --host-root .".to_string())
        && commands[commands.len() - 1] == "sh .chrono-harness/setup-maintenance.sh".to_string()
}

pub fn deployed_maintenance() -> (source: &'static str)
    ensures source@ == include_str!("../setup-maintenance.sh")@,
{
    include_str!("../setup-maintenance.sh")
}

pub fn maintenance_digest_matches(digest: &String) -> (accepted: bool)
    ensures accepted == (digest@ == "43cbb0841c3ba7a5b56982de8ec3c6a8b89bdf0ae5efc811103936bbf03e76fe"@),
{
    *digest == "43cbb0841c3ba7a5b56982de8ec3c6a8b89bdf0ae5efc811103936bbf03e76fe".to_string()
}

pub fn mise_manifest() -> (s: &'static str)
    ensures s@ == include_str!("../../.config/mise/conf.d/chrono-harness.toml")@,
{
    include_str!("../../.config/mise/conf.d/chrono-harness.toml")
}

/// Bind the launcher, installation request and mise reader of the verified receipt.
pub fn deployed_tool_installer() -> (source: &'static str)
    ensures source@ == concat!(include_str!("../install-tools.sh"), "\0",
        include_str!("../installer/request.json"), "\0",
        include_str!("../../.config/mise/conf.d/selected-chrono-harness.toml"))@,
{
    concat!(include_str!("../install-tools.sh"), "\0",
        include_str!("../installer/request.json"), "\0",
        include_str!("../../.config/mise/conf.d/selected-chrono-harness.toml"))
}

pub fn installer_digest_matches(digest: &String) -> (accepted: bool)
    ensures accepted == (digest@ == "c692455c2e3e21ce153b64d76f6a1c6e18ca5c2ea0f465fd4f8faa0ecb280228"@),
{
    *digest == "c692455c2e3e21ce153b64d76f6a1c6e18ca5c2ea0f465fd4f8faa0ecb280228".to_string()
}

/// Both deployed files are inputs to this proof compilation and its native test.
pub fn deployed_roadmap() -> (pair: (&'static str, &'static str))
    ensures pair.0@ == include_str!("../../.github/roadmap.cjs")@,
        pair.1@ == include_str!("../../.github/workflows/issue-roadmap.yml")@,
{
    (include_str!("../../.github/roadmap.cjs"), include_str!("../../.github/workflows/issue-roadmap.yml"))
}

pub fn deployed_roadmap_lock() -> (lock: &'static str)
    ensures lock@ == include_str!("../../.github/workflows/actions.lock")@,
{
    include_str!("../../.github/workflows/actions.lock")
}

/// The native caller hashes the actual UTF-8 bytes embedded above.
pub fn roadmap_matches(script: &String, workflow: &String) -> (accepted: bool)
    ensures accepted == (script@ == "f598cdf74c8d74c2b9cedd95d0a9c462f41bbee180f042634c399b72cd64c527"@ && workflow@ == "c54b78544cd1da46175247e7ef8223ae99c4da12a29405d3834de45533ae8150"@),
{
    *script == "f598cdf74c8d74c2b9cedd95d0a9c462f41bbee180f042634c399b72cd64c527".to_string() && *workflow == "c54b78544cd1da46175247e7ef8223ae99c4da12a29405d3834de45533ae8150".to_string()
}

pub open spec fn hex_digit(b: u8) -> bool {
    48 <= b <= 57 || 97 <= b <= 102
}

pub open spec fn oid(bytes: Seq<u8>) -> bool {
    bytes.len() == 40 && (forall|j: int| 0 <= j < 40 ==> hex_digit(#[trigger] bytes[j]))
        && exists|j: int| 0 <= j < 40 && #[trigger] bytes[j] != 48
}

pub fn commit_oid(bytes: &[u8]) -> (valid: bool)
    ensures valid == oid(bytes@),
{
    if bytes.len() != 40 { return false; }
    let mut i = 0usize;
    let mut nonzero = false;
    while i < bytes.len()
        invariant bytes.len() == 40, i <= bytes.len(),
            forall|j: int| 0 <= j < i ==> hex_digit(#[trigger] bytes@[j]),
            nonzero == (exists|j: int| 0 <= j < i && #[trigger] bytes@[j] != 48),
        decreases bytes.len() - i,
    {
        let b = bytes[i];
        if !(48 <= b && b <= 57 || 97 <= b && b <= 102) { return false; }
        nonzero = nonzero || b != 48;
        proof {
            if !nonzero {
                assert forall|j: int| 0 <= j < i + 1 implies #[trigger] bytes@[j] == 48 by {
                    if j >= i { assert(j == i); }
                }
            }
        }
        i += 1;
    }
    nonzero
}

pub open spec fn ref_byte(b: u8) -> bool {
    48 <= b <= 57 || 65 <= b <= 90 || 97 <= b <= 122 || b == 46 || b == 95 || b == 45 || b == 47
}

pub fn valid_reference(bytes: &[u8]) -> (valid: bool)
    ensures valid == (bytes.len() > 0 && forall|j: int| 0 <= j < bytes.len()
        ==> ref_byte(#[trigger] bytes@[j])),
{
    if bytes.is_empty() { return false; }
    let mut i = 0usize;
    while i < bytes.len()
        invariant i <= bytes.len(), forall|j: int| 0 <= j < i ==> ref_byte(#[trigger] bytes@[j]),
        decreases bytes.len() - i,
    {
        let b = bytes[i];
        if !(48 <= b && b <= 57 || 65 <= b && b <= 90 || 97 <= b && b <= 122
            || b == 46 || b == 95 || b == 45 || b == 47) { return false; }
        i += 1;
    }
    true
}

pub fn repository(action: RoadmapAction) -> (name: &'static str)
    ensures name@ == match action {
        RoadmapAction::Checkout => "actions/checkout"@,
        RoadmapAction::GithubScript => "actions/github-script"@,
        RoadmapAction::HostRelease => "chrono-harness/chrono-harness-host-release"@,
    },
{
    match action {
        RoadmapAction::Checkout => "actions/checkout",
        RoadmapAction::GithubScript => "actions/github-script",
        RoadmapAction::HostRelease => "chrono-harness/chrono-harness-host-release",
    }
}

pub fn locked_action(action: RoadmapAction, reference: &str, sha: &str,
    named: Option<&str>, host: Option<Option<&str>>, owner: u64, repo: u64) -> (valid: bool)
    ensures valid == (
        reference.spec_bytes().len() > 0
        && (forall|i: int| 0 <= i < reference.spec_bytes().len()
            ==> ref_byte(#[trigger] reference.spec_bytes()[i]))
        && (if oid(reference.spec_bytes()) { reference@ == sha@ }
            else { named is Some && named.unwrap()@ == reference@ })
        && (host is None || (host.unwrap() is Some && host.unwrap().unwrap()@ == "github.com"@))
        && oid(sha.spec_bytes())
        && match action {
            RoadmapAction::Checkout => owner == 44036562 && repo == 197814629,
            RoadmapAction::GithubScript => owner == 44036562 && repo == 205262760,
            RoadmapAction::HostRelease => owner == 359866493 && repo == 1467658410,
        }),
{
    valid_reference(reference.as_bytes())
        && (if commit_oid(reference.as_bytes()) { str::eq(reference, sha) }
            else { matches!(named, Some(value) if str::eq(value, reference)) })
        && match host { None => true, Some(Some(h)) => str::eq(h, "github.com"), _ => false }
        && commit_oid(sha.as_bytes()) && roadmap_action(action, owner, repo)
}

/// Each pair records the source spelling and the YAML adapter's ASCII-insensitive match.
/// Exactly one folded match must exist, and its original spelling must be canonical.
pub fn unique_source(rows: &[(&str, bool)], expected: &str) -> (out: Option<usize>)
    ensures match out {
        Some(i) => i < rows.len() && rows@[i as int].1 && rows@[i as int].0@ == expected@
            && forall|j: int| 0 <= j < rows.len() && #[trigger] rows@[j].1 ==> j == i,
        None => (forall|j: int| 0 <= j < rows.len() ==> !#[trigger] rows@[j].1)
            || (exists|j: int| 0 <= j < rows.len() && #[trigger] rows@[j].1 && rows@[j].0@ != expected@)
            || (exists|j: int, k: int| 0 <= j < k < rows.len()
                && #[trigger] rows@[j].1 && #[trigger] rows@[k].1),
    },
{
    let mut found: Option<usize> = None;
    let mut i = 0usize;
    while i < rows.len()
        invariant i <= rows.len(), match found {
            None => forall|j: int| 0 <= j < i ==> !#[trigger] rows@[j].1,
            Some(k) => k < i && rows@[k as int].1 && rows@[k as int].0@ == expected@
                && forall|j: int| 0 <= j < i && #[trigger] rows@[j].1 ==> j == k,
        },
        decreases rows.len() - i,
    {
        if rows[i].1 {
            if !str::eq(rows[i].0, expected) || found.is_some() { return None; }
            found = Some(i);
        }
        i += 1;
    }
    found
}

pub fn release_pin<'a>(previous: Option<&str>, current: &'a str) -> (out: Option<&'a str>)
    ensures out == if oid(current.spec_bytes())
        && (previous is None || previous.unwrap()@ == current@) { Some(current) } else { None },
{
    if !commit_oid(current.as_bytes()) { return None; }
    match previous {
        Some(old) if !str::eq(old, current) => None,
        _ => Some(current),
    }
}

pub enum WorkflowStep { Checkout, Script, Release }

pub fn workflow_step(nested: bool, value: &str, checkout: &str, script: &str, release: &str)
    -> (out: Option<WorkflowStep>)
    ensures out == if nested {
        if value@ == release@ { Some(WorkflowStep::Release) } else { None }
    } else if value@ == checkout@ { Some(WorkflowStep::Checkout) }
    else if value@ == script@ { Some(WorkflowStep::Script) }
    else { None },
{
    if nested {
        if str::eq(value, release) { Some(WorkflowStep::Release) } else { None }
    } else if str::eq(value, checkout) { Some(WorkflowStep::Checkout) }
    else if str::eq(value, script) { Some(WorkflowStep::Script) }
    else { None }
}

pub fn setup_keys(keys: &[&str], installed: bool, selected: bool) -> (ok: bool)
    ensures ok == (installed == selected && forall|i: int| 0 <= i < keys.len()
        ==> (#[trigger] keys@[i]@ == "run"@ || keys@[i]@ == "description"@)),
{
    if installed != selected { return false; }
    let mut i = 0usize;
    while i < keys.len()
        invariant i <= keys.len(), forall|j: int| 0 <= j < i
            ==> (#[trigger] keys@[j]@ == "run"@ || keys@[j]@ == "description"@),
        decreases keys.len() - i,
    {
        if !str::eq(keys[i], "run") && !str::eq(keys[i], "description") { return false; }
        i += 1;
    }
    true
}

pub fn setup_valid(keys: &[&str], installed: bool, selected: bool, commands: &[String])
    -> (ok: bool)
    ensures ok == (installed == selected
        && (forall|i: int| 0 <= i < keys.len()
            ==> (#[trigger] keys@[i]@ == "run"@ || keys@[i]@ == "description"@))
        && commands.len() == (if selected { 3usize } else { 2usize })
        && commands@[0]@ == "sh .chrono-harness/install-tools.sh"@
        && (!selected || commands@[1]@ == "mise exec -- chrono-instructions sync-rules --host-root ."@)
        && commands@[commands@.len() - 1]@ == "sh .chrono-harness/setup-maintenance.sh"@),
{
    setup_keys(keys, installed, selected) && setup_sequence(commands, selected)
}

pub fn lock_mapping<T, F>(version: &str, read: F) -> (out: Option<T>)
    where F: FnOnce() -> Option<T>,
    requires version@ == "v0.0.3"@ ==> read.requires(()),
    ensures if version@ == "v0.0.3"@ { read.ensures((), out) } else { out is None },
{
    if str::eq(version, "v0.0.3") { read() } else { None }
}
}

#[cfg(not(verus_keep_ghost))]
mod deployed {
    use super::*;
    use serde_yaml::Value;

    // verus-boundary 560265e793c689b62860069400b550b79379f8b9df6269b00005b333a982c378 Use the host SHA-256 implementation and format the digest of the deployed bytes.
    pub(super) fn roadmap_digest(source: &str) -> String {
        use sha2::{Digest, Sha256};
        Sha256::digest(source.as_bytes())
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect()
    }

    // verus-boundary abe6d32ebea5b65830d3b85524b31e14ff9c15fc4bba2a4245a4cf77ce81e182 Split workflow lines and render the projection using release_pin for each revision.
    pub(super) fn pinned_release_verifier(workflow: &str) -> Option<String> {
        let prefix = "        uses: chrono-harness/chrono-harness-host-release@";
        let mut used = None;
        let mut projected = String::with_capacity(workflow.len());
        for line in workflow.split_inclusive('\n') {
            let Some(reference) = line.strip_prefix(prefix) else {
                projected.push_str(line);
                continue;
            };
            let sha = reference.strip_suffix('\n')?;
            used = Some(release_pin(used, sha)?);
            projected.push_str(prefix);
            projected.push_str("PINNED\n");
        }
        used.map(|_| projected)
    }

    // verus-boundary 49cea997560c857c8aec907c9813cb0c4f72180001d4de3c71f04517a31a661f Decode YAML and ASCII case comparisons for unique_source and locked_action.
    fn locked_roadmap_reference<'a>(
        lock: &'a Value,
        workflow: &'a [Value],
        action: RoadmapAction,
    ) -> Option<(&'a str, &'a str)> {
        let repository = repository(action);
        let sources = workflow
            .iter()
            .map(|item| {
                let (source, _) = item.as_str()?.split_once('@')?;
                Some((source, source.eq_ignore_ascii_case(repository)))
            })
            .collect::<Option<Vec<_>>>()?;
        let name = workflow
            .get(unique_source(&sources, repository)?)?
            .as_str()?;
        let (_, reference) = name.split_once('@')?;
        let entry = lock["dependencies"].get(name)?;
        let sha = entry["commit"].as_str()?.strip_prefix("sha1-")?;
        locked_action(
            action,
            reference,
            sha,
            entry["ref"].as_str(),
            entry.get("hostname").map(Value::as_str),
            entry["owner_id"].as_u64()?,
            entry["repo_id"].as_u64()?,
        )
        .then_some((name, sha))
    }

    // verus-boundary e6af4df25ab430b92c164146ec16e4c04f4fa7f178d566fc701a8d69efc258a8 Read the versioned YAML mapping and render locked workflow lines selected by workflow_step.
    pub(super) fn roadmap_structure(workflow: &str, lock: &str) -> Option<String> {
        let lock: Value = serde_yaml::from_str(lock).ok()?;
        let mapping = lock_mapping(lock["version"].as_str()?, || {
            lock["workflows"][".github/workflows/issue-roadmap.yml"].as_sequence()
        })?;
        let (checkout, _) = locked_roadmap_reference(&lock, mapping, RoadmapAction::Checkout)?;
        let (github_script, _) =
            locked_roadmap_reference(&lock, mapping, RoadmapAction::GithubScript)?;
        let (release, sha) = locked_roadmap_reference(&lock, mapping, RoadmapAction::HostRelease)?;
        let mut projected = String::with_capacity(workflow.len());
        for line in workflow.split_inclusive('\n') {
            let step = line
                .strip_prefix("      - uses: ")
                .map(|v| (false, v))
                .or_else(|| line.strip_prefix("        uses: ").map(|v| (true, v)));
            let Some((nested, value)) = step else {
                projected.push_str(line);
                continue;
            };
            match workflow_step(
                nested,
                value.strip_suffix('\n')?,
                checkout,
                github_script,
                release,
            )? {
                WorkflowStep::Checkout => {
                    projected.push_str("      - uses: actions/checkout@LOCKED\n")
                }
                WorkflowStep::Script => {
                    projected.push_str("      - uses: actions/github-script@LOCKED\n")
                }
                WorkflowStep::Release => {
                    projected.push_str("        uses: chrono-harness/chrono-harness-host-release@");
                    projected.push_str(sha);
                    projected.push('\n');
                }
            }
        }
        pinned_release_verifier(&projected)
    }

    // verus-boundary 052ce9c0e0e9d68a8cbf2fad898bc1a43d5135427084a0d4e853024f4ab8f599 Decode the mise TOML task and supply its keys, tools and commands to setup_valid.
    pub(super) fn setup_matches(source: &str, instructions: bool) -> bool {
        let Ok(doc) = source.parse::<toml::Table>() else {
            return false;
        };
        let instruction_tool = doc
            .get("tools")
            .and_then(toml::Value::as_table)
            .is_some_and(|tools| tools.contains_key("http:chrono-instructions"));
        let Some(setup) = doc
            .get("tasks")
            .and_then(|tasks| tasks.get("harness-setup"))
            .and_then(toml::Value::as_table)
        else {
            return false;
        };
        let keys = setup.keys().map(String::as_str).collect::<Vec<_>>();
        let commands: Vec<String> = match setup.get("run") {
            Some(toml::Value::String(one)) => vec![one.clone()],
            Some(toml::Value::Array(steps)) => {
                let Some(all) = steps
                    .iter()
                    .map(|value| value.as_str().map(str::to_owned))
                    .collect::<Option<Vec<_>>>()
                else {
                    return false;
                };
                all
            }
            _ => return false,
        };
        setup_valid(&keys, instruction_tool, instructions, &commands)
    }
}

#[path = "../../crates/runner-tests/tests/roadmap_adapters.rs"]
mod native;
