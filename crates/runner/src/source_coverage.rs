//! Fixed endpoints and verifier declarations supplied by the route planner.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "canonical_request.rs"]
pub(crate) mod canonical_request;
#[cfg(verus_keep_ghost)]
#[path = "native_source.rs"]
pub(crate) mod native_source;
#[cfg(verus_keep_ghost)]
#[path = "wire.rs"]
pub(crate) mod wire_contract;

#[cfg(verus_keep_ghost)]
#[path = "source_endpoints.rs"]
pub(crate) mod source_endpoints;

verus! {
/// Historical configuration must never authorize an initial adoption.
pub fn new_registration(old: bool, kind: &str, mode: &str) -> (ok: bool)
    ensures ok == (!old && kind@ == "blob"@ && (mode@ == "100644"@ || mode@ == "100755"@)),
{
    !old && str::eq(kind, "blob") && (str::eq(mode, "100644") || str::eq(mode, "100755"))
}

pub fn adoption_policy(schema: &str, base: &str, expected: &str, facts: &str,
    registration: &str, config: &str) -> (ok: bool)
    ensures ok == (schema@ == "chrono-ci-check/v3"@ && base@ == expected@
        && facts@ == config@ && registration@ == config@),
{
    str::eq(schema, "chrono-ci-check/v3") && str::eq(base, expected)
        && str::eq(facts, config) && str::eq(registration, config)
}

pub fn new_registry<E,F>(selected: bool, historical: bool, present: bool, filemap: bool, siblings: F)
    -> (out: Result<bool,E>)
    where F: FnOnce() -> Result<bool,E>,
    requires selected && !historical && present && filemap ==> siblings.requires(()),
    ensures if !selected || historical || !present { out == Ok::<bool,E>(false) }
        else if !filemap { out == Ok::<bool,E>(true) }
        else { match out {
            Ok(ok) => siblings.ensures((), Ok(!ok)),
            Err(e) => siblings.ensures((), Err(e)),
        }},
{
    if !selected || historical || !present { return Ok(false); }
    Ok(!filemap || !siblings()?)
}

pub fn adoption_gate(previous: bool, observed: bool, bound: bool, strict: Option<bool>)
    -> (out: Result<(), &'static str>)
    ensures out.is_ok() == (!previous && observed && bound && strict == Some(true)),
        previous || !observed ==> out is Err && out->Err_0@ ==
            "E_GIT_FACTS: adoption requires observed Git without a previous registry"@,
        !previous && observed && (!bound || strict != Some(true)) ==> out is Err &&
            out->Err_0@ == "E_GIT_FACTS: adoption requires bound observations and strict classification"@,
{
    if previous || !observed {
        Err("E_GIT_FACTS: adoption requires observed Git without a previous registry")
    } else if !bound || !matches!(strict, Some(true)) {
        Err("E_GIT_FACTS: adoption requires bound observations and strict classification")
    } else { Ok(()) }
}

pub fn continuity_inputs<F>(adoption: bool, paths: F) -> (out: Vec<String>)
    where F: FnOnce() -> Vec<String>,
    requires !adoption ==> paths.requires(()),
    ensures if adoption { out.len() == 0 } else { paths.ensures((), out) },
{
    if adoption { Vec::new() } else { paths() }
}

/// The caller looks up both entries with the same exact Git path.
pub fn existing_at_adoption(
    classified: bool, rust: bool, old_kind: &str, old_mode: &str, old_oid: &str,
    new_kind: &str, new_mode: &str, new_oid: &str,
) -> (yes: bool)
    ensures yes == (!classified && !rust && old_kind@ == "blob"@ && new_kind@ == "blob"@
        && (old_mode@ == "100644"@ || old_mode@ == "100755"@)
        && old_mode@ == new_mode@ && old_oid@ == new_oid@),
{
    !classified && !rust && str::eq(old_kind, "blob") && str::eq(new_kind, "blob")
        && (str::eq(old_mode, "100644") || str::eq(old_mode, "100755"))
        && str::eq(old_mode, new_mode) && str::eq(old_oid, new_oid)
}

/// Only an authenticated request naming both outer endpoints can reach the Git reader.
pub fn bind_request_endpoints<E, F: FnOnce() -> E>(
    previous: Option<&String>, candidate: &String, base: &String, head: &String, read: F,
) -> (reply: Result<E, &'static str>)
    requires read.requires(()),
    ensures match reply {
        Ok(value) => candidate@ == head@ && (previous matches Some(p) && p@ == base@)
            && read.ensures((), value),
        Err(error) => error@ == "E_GIT_FACTS: source coverage endpoints differ from request"@
            && !(candidate@ == head@ && (previous matches Some(p) && p@ == base@)),
    },
{
    if *candidate == *head && matches!(previous, Some(p) if *p == *base) {
        Ok(read())
    } else {
        Err("E_GIT_FACTS: source coverage endpoints differ from request")
    }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::{
    facts, source_endpoints,
    verified_verifier::{OutputContract, ProofInvocation, source_pipeline, sources},
    wire,
};
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeSet,
    io::{Read, Write},
    path::Path,
};

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Endpoint {
    commit: String,
    filemap: Value,
    projects: Value,
    artifacts: Vec<String>,
}
#[cfg(not(verus_keep_ghost))]
impl Endpoint {
    // verus-boundary 2742ec51d9abd4386e379761f6c2c49a4e5a912a1c0947bc7c0f23a0401d8c4f Borrow the endpoint JSON and clone artifact paths for the verifier.
    fn view(&self) -> (&str, &Value, &Value, Vec<String>) {
        (
            &self.commit,
            &self.filemap,
            &self.projects,
            self.artifacts.clone(),
        )
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(tag = "mode", rename_all = "kebab-case", deny_unknown_fields)]
enum Git {
    Legacy,
    Observed { config: String, observations: Value },
    Request { request: Box<wire::Request> },
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct MethodScope {
    operation: String,
    owner: String,
    tool: String,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Invocation {
    operation: String,
    argv: Vec<String>,
    output_contract: Option<OutputContract>,
    output_limit_bytes: usize,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Query {
    previous: Option<Endpoint>,
    adoption: Option<Adoption>,
    candidate: Endpoint,
    affected: Vec<String>,
    scopes: Vec<MethodScope>,
    invocations: Vec<Invocation>,
    git: Git,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Adoption {
    base: String,
    profile: String,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1cdc99fcd19537162e9147ef2a6c02b82e9bd907d4f8e6c7532e124b0d78dbb0 Supply bound Git trees and configuration JSON to new_registration, adoption_policy, new_registry and existing_at_adoption.
fn adoption_inventory(
    reader: &facts::Reader,
    root: &Path,
    config: &str,
    candidate: &str,
    adoption: &Adoption,
    registry: &mut sources::SourceRegistry,
) -> Result<(), String> {
    if !reader.is_bound() {
        return Err("E_GIT_FACTS: adoption requires bound Git".into());
    }
    let base = adoption.base.as_str();
    facts::full_oid(base)?;
    reader.verify_oid(root, base)?;
    reader.verify_oid(root, candidate)?;
    let old = reader.tree(root, base)?;
    let new = reader.tree(root, candidate)?;
    let read = |path: &str| {
        if !new
            .get(path)
            .is_some_and(|e| new_registration(old.contains_key(path), &e.kind, &e.mode))
        {
            return Err(format!(
                "E_GIT_FACTS: expected new adoption registration: {path}"
            ));
        }
        reader.blob(root, candidate, path)
    };
    let selected = facts::selected_config_with(config, read)?;
    let profile = adoption.profile.as_str();
    let canonical = &selected["canonical_check"];
    let bound_profile = canonical
        .get("initial_profile")
        .or_else(|| canonical.get("profile"));
    if bound_profile.and_then(Value::as_str) != Some(profile) {
        return Err("E_GIT_FACTS: adoption profile differs from fixed configuration".into());
    }
    let check = crate::json(&read(profile)?)?;
    let policy = &check["policy"];
    if !matches!((check["schema"].as_str(), policy["adoption_base"].as_str(), policy["facts_config"].as_str(), policy["registration_config"].as_str()),
        (Some(schema), Some(declared), Some(facts), Some(registration))
            if adoption_policy(schema, declared, base, facts, registration, config))
    {
        return Err("E_GIT_FACTS: adoption_base or registration binding mismatch".into());
    }
    for key in ["filemap", "projects"] {
        let path = policy[key]
            .as_str()
            .ok_or("missing adoption registry path")?;
        if !new_registry(
            selected["registries"][key] == path,
            old.contains_key(path),
            new.contains_key(path),
            key == "filemap",
            || facts::filemap_sibling_paths(path, &old).map(|paths| !paths.is_empty()),
        )? {
            return Err(format!(
                "E_GIT_FACTS: missing or historical adoption registry: {path}"
            ));
        }
    }
    // There was no prior registry. Only narrow the set of new-file obligations.
    // Keep every explicit proof and every Rust source in the ordinary plan.
    registry.files.entries.retain(|file| {
        let path = file.path.as_str();
        let (Some(before), Some(after)) = (old.get(path), new.get(path)) else {
            return true;
        };
        !existing_at_adoption(
            file.verification.is_some(),
            path.ends_with(".rs"),
            &before.kind,
            &before.mode,
            &before.oid,
            &after.kind,
            &after.mode,
            &after.oid,
        )
    });
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0a6c3d1f14f5af276572e2141d57dc30caf2072563d8b0fe5250b30949875074 Project decoded Git observations and plan entries through adoption_gate, continuity_inputs and the source pipeline.
fn validate(q: &Query, cwd: &Path, observation: &mut Value) -> Result<(), String> {
    let mut registry: sources::SourceRegistry =
        serde_json::from_value(q.candidate.filemap.clone()).map_err(|e| e.to_string())?;
    if let Some(adoption) = &q.adoption {
        let observed = match &q.git {
            Git::Observed {
                config,
                observations,
            } => Some((config, observations)),
            _ => None,
        };
        adoption_gate(
            q.previous.is_some(),
            observed.is_some(),
            observed.is_some_and(|(_, value)| value["git_facts"].is_object()),
            registry.files.require_new_file_classification,
        )?;
        let (config, observations) = observed.ok_or("E_GIT_FACTS: missing observed Git")?;

        let oid = &q.candidate.commit;
        let reader = facts::Reader::from_observations(cwd, config, oid, observations)?;
        let result = adoption_inventory(&reader, cwd, config, oid, adoption, &mut registry);
        *observation = reader.observation();
        result?;
    }
    let previous: Result<Option<sources::SourceRegistry>, String> = q
        .previous
        .as_ref()
        .map(|endpoint| serde_json::from_value(endpoint.filemap.clone()))
        .transpose()
        .map_err(|e| e.to_string());
    let paths = continuity_inputs(q.adoption.is_some(), || {
        source_pipeline::continuity_paths(
            &registry.files.entries,
            registry.files.require_new_file_classification,
            &q.affected,
        )
    });
    let nodes = q
        .affected
        .iter()
        .cloned()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let scopes = q
        .scopes
        .iter()
        .map(|method| sources::SourceMethodScope {
            operation: &method.operation,
            owner: &method.owner,
            tool: &method.tool,
        })
        .collect();
    let invocations = q
        .invocations
        .iter()
        .map(|method| ProofInvocation {
            operation: &method.operation,
            argv: &method.argv,
            output_contract: &method.output_contract,
            output_limit_bytes: method.output_limit_bytes,
        })
        .collect();

    source_pipeline::with_source_continuity(
        (),
        q.previous.as_ref().map(Endpoint::view),
        q.candidate.view(),
        &paths,
        |state, previous, candidate, paths| {
            let result = source_endpoints::with_selected_paths(
                paths,
                sources::continuity::Continuity::empty(),
                || {
                    let (root, reader) = match &q.git {
                        Git::Legacy => (cwd, facts::Reader::legacy()),
                        Git::Observed {
                            config,
                            observations,
                        } => (
                            cwd,
                            facts::Reader::from_observations(
                                cwd,
                                config,
                                candidate.0,
                                observations,
                            )?,
                        ),
                        Git::Request { request } => (
                            request.candidate.root.as_path(),
                            facts::Reader::for_request(request)?,
                        ),
                    };
                    let result = source_endpoints::observe_selected(
                        &reader, root, previous, candidate, paths,
                    );
                    *observation = reader.observation();
                    result
                },
            );
            (state, result)
        },
        |state, continuity| {
            let result = source_pipeline::validate_source_plan(
                &registry,
                previous
                    .as_ref()
                    .map(Option::as_ref)
                    .map_err(String::as_str),
                &nodes,
                &invocations,
                &scopes,
                &continuity,
            )
            .map_err(|error| error.render(|message, path| format!("{message}{path}")));
            (state, result)
        },
    )
    .1
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 304d1fe41d7030d49f734529e541fc0e88eb6bf06a8cf3c1784be96704c720af Decode requests and publish the serialized result of endpoint-bound evaluation.
pub fn serve(cwd: &Path, input: impl Read, mut output: impl Write) -> Result<(), String> {
    let q: Query = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    facts::full_oid(&q.candidate.commit)?;
    if let Some(previous) = &q.previous {
        facts::full_oid(&previous.commit)?;
    }
    let mut observation = Value::Null;
    let mut evaluate = || validate(&q, cwd, &mut observation);
    let result = match &q.git {
        Git::Request { request } => {
            request.validate()?;
            bind_request_endpoints(
                q.previous.as_ref().map(|p| &p.commit),
                &q.candidate.commit,
                &request.base.commit,
                &request.candidate.commit,
                evaluate,
            )?
        }
        _ => evaluate(),
    };
    let error = result.err();
    serde_json::to_writer(
        &mut output,
        &json!({
            "previous":q.previous.as_ref().map(|p| &p.commit), "candidate":q.candidate.commit,
            "git_facts":observation, "error":error
        }),
    )
    .map_err(|e| e.to_string())?;
    output.flush().map_err(|e| e.to_string())
}
