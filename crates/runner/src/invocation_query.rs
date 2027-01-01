//! Admission of a worktree request before reading its registered input files.
#[cfg(verus_keep_ghost)]
use super::identifiers;
#[cfg(not(verus_keep_ghost))]
use crate::verified_identifiers as identifiers;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// Resolve the observed entry before admitting the same request's preparation.
pub(crate) fn admit_scoped_request<'a, R, A, C, E, Entry, Preparation>(
    admit_entry: bool, short: bool, request: &'a R, argv: &'a A, config: &'a C,
    resolve: Entry, validate: Preparation,
) -> (out: Result<(), E>)
    where Entry: FnOnce(&'a R, &'a A) -> Result<(), E>,
        Preparation: FnOnce(&'a R, &'a C) -> Result<(), E>,
    requires
        admit_entry ==> resolve.requires((request, argv)),
        admit_entry && short && resolve.ensures((request, argv), Ok::<(), E>(()))
            ==> validate.requires((request, config)),
    ensures if admit_entry {
        (out is Err && resolve.ensures((request, argv), out))
            || (resolve.ensures((request, argv), Ok::<(), E>(()))
                && if short { validate.ensures((request, config), out) }
                    else { out == Ok::<(), E>(()) })
    } else { out == Ok::<(), E>(()) },
{
    if !admit_entry {
        return Ok(());
    }
    resolve(request, argv)?;
    if short { validate(request, config) } else { Ok(()) }
}

pub fn validate_local_preparation<F>(source: &str, has_artifacts: bool, prepared: bool, validate: F)
    -> (result: Result<(), String>)
    where F: FnOnce() -> Result<(), String>,
    requires (source@ == "local"@ && !has_artifacts && !prepared) ==> validate.requires(()),
    ensures
        if source@ == "local"@ && !has_artifacts && !prepared {
            validate.ensures((), result)
        } else {
            result is Err && result->Err_0@ == "expected an unprepared local input request"@
        },
{
    if identifiers::equal_text(source, "local") && !has_artifacts && !prepared {
        validate()
    } else {
        Err("expected an unprepared local input request".to_owned())
    }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::wire::Request;
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    io::{Read, Write},
    path::PathBuf,
};

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(tag = "mode", rename_all = "kebab-case", deny_unknown_fields)]
enum Query {
    ScopedRequest {
        request: Box<crate::Request>,
        config: Value,
        admit_entry: bool,
    },
    LocalPreparation {
        request: Box<crate::prepared::InputRequest>,
    },
    Participation {
        config: Value,
    },
    Template {
        root: PathBuf,
        entry: Value,
        argv: Vec<String>,
        binding: Value,
    },
    Request {
        request: Box<Request>,
        config: Value,
    },
}
#[cfg(not(verus_keep_ghost))]
pub(super) fn serve(input: impl Read, mut output: impl Write) -> Result<(), String> {
    let query: Query = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    match query {
        Query::ScopedRequest {
            request,
            config,
            admit_entry,
        } => {
            let short = config["schema_version"] == 5;
            let initial = request.base.is_none();
            if initial && !short {
                return Err("initial scoped invocation requires short configuration".into());
            }
            let mut argv: Vec<String> = if initial {
                crate::prepared::declaration(&config)?.argv
            } else {
                serde_json::from_value(config["canonical_check"]["argv"].clone())
                    .map_err(|e| e.to_string())?
            };
            if let Some(scope) = &request.scope {
                argv.extend(scope.contract_argv(&config));
            }
            admit_scoped_request(
                admit_entry,
                short,
                request.as_ref(),
                &argv,
                &config,
                |request, argv| {
                    let endpoints = match &request.base {
                        Some(base) => json!({"base":base,"candidate":request.candidate}),
                        None => json!({}),
                    };
                    crate::resolve_invocation(
                        &request.host_root,
                        &request.observations["entry"],
                        argv,
                        &endpoints,
                    )
                    .map(|_| ())
                },
                |request, config| {
                    crate::prepared::validate_binding(
                        &request.host_root,
                        config,
                        &request.config_path,
                        request.base.as_deref(),
                        &request.candidate,
                        request.initial,
                        &request.scope,
                        None,
                        &request.observations["preparation"],
                    )
                },
            )?;
        }
        Query::LocalPreparation { request } => {
            validate_local_preparation(
                &request.source,
                request.native_artifacts.is_some(),
                request.prepared.is_some(),
                || request.validate(),
            )?;
        }
        Query::Participation { config } => {
            let declaration = crate::prepared::declaration(&config)?;
            return serde_json::to_writer(&mut output, &declaration.participation)
                .map_err(|error| error.to_string());
        }
        Query::Template {
            root,
            entry,
            argv,
            binding,
        } => {
            crate::resolve_invocation(&root, &entry, &argv, &binding)?;
        }
        Query::Request { request, config } => {
            request.validate()?;
            let mut argv: Vec<String> =
                serde_json::from_value(config["canonical_check"]["argv"].clone())
                    .map_err(|e| e.to_string())?;
            if let Some(scope) = &request.scope {
                argv.extend(scope.contract_argv(&config));
            }
            crate::resolve_invocation(
                &request.candidate.root,
                &request.observations["entry"],
                &argv,
                &json!({"base":request.base.commit,"candidate":request.candidate.commit}),
            )?;
            if config["schema_version"] == 5 {
                crate::prepared::validate_binding(
                    &request.candidate.root,
                    &config,
                    &request.config_path,
                    Some(&request.base.commit),
                    &request.candidate.commit,
                    false,
                    &request.scope,
                    Some(&request.context),
                    &request.observations["preparation"],
                )?;
            }
        }
    }
    output
        .write_all(b"null")
        .and_then(|_| output.flush())
        .map_err(|e| e.to_string())
}
