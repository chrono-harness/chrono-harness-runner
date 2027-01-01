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
#[verifier::prophetic]
pub(crate) open spec fn entry_result<'r, 'a, R, A, C, E, Entry, Preparation>(
    short: bool, request: &'r R, argv: &'a A, config: &'r C,
    resolve: Entry, validate: Preparation, out: Result<(), E>,
) -> bool
    where Entry: FnOnce(&'r R, &'a A) -> Result<(), E>,
        Preparation: FnOnce(&'r R, &'r C) -> Result<(), E>,
{
    (out is Err && resolve.ensures((request, argv), out))
        || (resolve.ensures((request, argv), Ok::<(), E>(()))
            && if short { validate.ensures((request, config), out) }
                else { out == Ok::<(), E>(()) })
}

/// Resolve the observed entry before admitting the same request's preparation.
pub(crate) fn admit_scoped_request<'r, 'a, R, A, C, E, Entry, Preparation>(
    admit_entry: bool, short: bool, request: &'r R, argv: &'a A, config: &'r C,
    resolve: Entry, validate: Preparation,
) -> (out: Result<(), E>)
    where Entry: FnOnce(&'r R, &'a A) -> Result<(), E>,
        Preparation: FnOnce(&'r R, &'r C) -> Result<(), E>,
    requires
        admit_entry ==> resolve.requires((request, argv)),
        admit_entry && short && resolve.ensures((request, argv), Ok::<(), E>(()))
            ==> validate.requires((request, config)),
    ensures if admit_entry {
        entry_result(short, request, argv, config, resolve, validate, out)
    } else { out == Ok::<(), E>(()) },
{
    if !admit_entry {
        return Ok(());
    }
    resolve(request, argv)?;
    if short { validate(request, config) } else { Ok(()) }
}

#[verifier::prophetic]
pub(crate) open spec fn request_argv<'r, S, Profile, Suffix>(
    prefix: Seq<String>, scope: Option<&'r S>, profile: Profile, suffix: Suffix, argv: Seq<String>,
) -> bool
    where Suffix: FnOnce(&'r S, Profile) -> Vec<String>,
{
    match scope {
        None => argv == prefix,
        Some(scope) => exists|tail: Vec<String>|
            #[trigger] suffix.ensures((scope, profile), tail) && argv == prefix + tail@,
    }
}

fn append_request_scope<'r, S, Profile: Copy, Suffix>(
    mut argv: Vec<String>, scope: Option<&'r S>, profile: Profile, suffix: Suffix,
) -> (out: Vec<String>)
    where Suffix: FnOnce(&'r S, Profile) -> Vec<String>,
    requires scope is Some ==> suffix.requires((scope.unwrap(), profile)),
    ensures request_argv(argv@, scope, profile, suffix, out@),
{
    let ghost prefix = argv;
    if let Some(selected) = scope {
        let mut tail = suffix(selected, profile);
        assert(suffix.ensures((selected, profile), tail));
        let ghost original_tail = tail;
        argv.append(&mut tail);
        assert(argv@ == prefix@ + original_tail@);
        assert(request_argv(prefix@, scope, profile, suffix, argv@));
    }
    assert(request_argv(prefix@, scope, profile, suffix, argv@));
    argv
}

#[verifier::prophetic]
pub(crate) open spec fn scoped_prefix<'c, C, Declaration, Decode>(
    base: Option<&str>, config: &'c C, declaration: Declaration, decode: Decode,
    prefix: Result<Vec<String>, String>,
) -> bool
    where Declaration: FnOnce(&'c C) -> Result<Vec<String>, String>,
        Decode: FnOnce(&'c C) -> Result<Vec<String>, String>,
{
    if base is None { declaration.ensures((config,), prefix) }
    else { decode.ensures((config,), prefix) }
}

/// Select the argv source from the actual base before appending the original scope.
pub(crate) fn scoped_request_argv<'c, 's, C, S, Declaration, Decode, Suffix>(
    base: Option<&str>, short: bool, config: &'c C, scope: Option<&'s S>,
    declaration: Declaration, decode: Decode, suffix: Suffix,
) -> (out: Result<Vec<String>, String>)
    where Declaration: FnOnce(&'c C) -> Result<Vec<String>, String>,
        Decode: FnOnce(&'c C) -> Result<Vec<String>, String>,
        Suffix: FnOnce(&'s S, &'c C) -> Vec<String>,
    requires
        base is None && short ==> declaration.requires((config,)),
        base is Some ==> decode.requires((config,)),
        forall|prefix: Vec<String>| (base is Some || short)
            && #[trigger] scoped_prefix(base, config, declaration, decode, Ok(prefix))
            && scope is Some ==> suffix.requires((scope.unwrap(), config)),
    ensures
        if base is None && !short {
            out is Err && out->Err_0@ == "initial scoped invocation requires short configuration"@
        } else {
            exists|source: Result<Vec<String>, String>|
                #[trigger] scoped_prefix(base, config, declaration, decode, source)
                && match source {
                    Err(error) => out == Err::<Vec<String>, String>(error),
                    Ok(prefix) => out is Ok && request_argv(prefix@, scope, config, suffix, out->Ok_0@),
                }
        },
{
    let initial = base.is_none();
    if initial && !short {
        return Err("initial scoped invocation requires short configuration".to_owned());
    }
    let source = if initial {
        let result = declaration(config);
        assert(declaration.ensures((config,), result));
        result
    } else {
        let result = decode(config);
        assert(decode.ensures((config,), result));
        result
    };
    assert(scoped_prefix(base, config, declaration, decode, source));
    let prefix = source?;
    let ghost original = prefix;
    assert(scoped_prefix(base, config, declaration, decode, Ok(original)));
    let argv = append_request_scope(prefix, scope, config, suffix);
    assert(request_argv(original@, scope, config, suffix, argv@));
    Ok(argv)
}

/// Verify the seal before decoding the template, then admit the entry built
/// from that template and the original scope.
pub(crate) fn admit_wire_request<'r, R, C, S, E, Seal, Decode, Suffix, Entry, Preparation>(
    request: &'r R, config: &'r C, scope: Option<&'r S>,
    seal: Seal, decode: Decode, suffix: Suffix, resolve: Entry, validate: Preparation,
) -> (out: Result<(), E>)
    where Seal: FnOnce(&'r R) -> Result<(), E>,
        Decode: FnOnce(&'r C) -> Result<(Vec<String>, Option<i64>), E>,
        Suffix: FnOnce(&'r S, Option<i64>) -> Vec<String>,
        Entry: FnOnce(&'r R, &Vec<String>) -> Result<(), E>,
        Preparation: FnOnce(&'r R, &'r C) -> Result<(), E>,
    requires
        seal.requires((request,)),
        seal.ensures((request,), Ok::<(), E>(())) ==> decode.requires((config,)),
        forall|prefix: Vec<String>, version: Option<i64>|
            seal.ensures((request,), Ok::<(), E>(()))
            && #[trigger] decode.ensures((config,), Ok::<_, E>((prefix, version)))
            && scope is Some ==> suffix.requires((scope.unwrap(), version)),
        forall|prefix: Vec<String>, version: Option<i64>, argv: &Vec<String>|
            seal.ensures((request,), Ok::<(), E>(()))
            && #[trigger] decode.ensures((config,), Ok::<_, E>((prefix, version)))
            && #[trigger] request_argv(prefix@, scope, version, suffix, argv@)
            ==> resolve.requires((request, argv))
                && (version == Some(5i64) && resolve.ensures((request, argv), Ok::<(), E>(()))
                    ==> validate.requires((request, config))),
    ensures
        exists|admitted: Result<(), E>| #[trigger] seal.ensures((request,), admitted)
            && match admitted {
                Err(error) => out == Err::<(), E>(error),
                Ok(()) => exists|decoded: Result<(Vec<String>, Option<i64>), E>|
                    #[trigger] decode.ensures((config,), decoded) && match decoded {
                        Err(error) => out == Err::<(), E>(error),
                        Ok((prefix, version)) => exists|argv: &Vec<String>|
                            #[trigger] request_argv(prefix@, scope, version, suffix, argv@)
                            && entry_result(version == Some(5i64), request, argv, config, resolve, validate, out),
                    },
            },
{
    let admitted = seal(request);
    assert(seal.ensures((request,), admitted));
    admitted?;
    let decoded = decode(config);
    assert(decode.ensures((config,), decoded));
    let (argv, version) = decoded?;
    let ghost prefix = argv;
    let argv = append_request_scope(argv, scope, version, suffix);
    assert(request_argv(prefix@, scope, version, suffix, argv@));
    let args = &argv;
    let short = version == Some(5i64);
    let result = admit_scoped_request(true, short, request, args, config, resolve, validate);
    assert(entry_result(short, request, args, config, resolve, validate, result));
    result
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

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(tag = "mode", rename_all = "kebab-case", deny_unknown_fields))]
pub(crate) enum Query<S, L, P, C, R> {
    ScopedRequest {
        request: S,
        config: C,
        admit_entry: bool,
    },
    LocalPreparation {
        request: L,
    },
    Participation {
        config: C,
    },
    Template {
        root: P,
        entry: C,
        argv: Vec<String>,
        binding: C,
    },
    Request {
        request: R,
        config: C,
    },
}

#[verifier::prophetic]
pub(crate) open spec fn query_checked<S, L, P, C, R, E, Scoped, Local, Template, Wire>(
    query: Query<S, L, P, C, R>, scoped: Scoped, local: Local, template: Template, wire: Wire,
    result: Result<(), E>,
) -> bool
    where Scoped: FnOnce(S, C, bool) -> Result<(), E>,
        Local: FnOnce(L) -> Result<(), E>,
        Template: FnOnce(P, C, Vec<String>, C) -> Result<(), E>,
        Wire: FnOnce(R, C) -> Result<(), E>,
{
    match query {
        Query::ScopedRequest { request, config, admit_entry } =>
            scoped.ensures((request, config, admit_entry), result),
        Query::LocalPreparation { request } => local.ensures((request,), result),
        Query::Participation { .. } => false,
        Query::Template { root, entry, argv, binding } =>
            template.ensures((root, entry, argv, binding), result),
        Query::Request { request, config } => wire.ensures((request, config), result),
    }
}

// Keep the original output handle out of admission. It belongs to exactly one
// output operation, selected by the decoded query and the first result.
pub(crate) fn dispatch_query<S, L, P, C, R, W, A, E, Scoped, Local, Template, Wire,
    Declare, Serialize, Publish>(
    decoded: Result<Query<S, L, P, C, R>, E>, output: W,
    scoped: Scoped, local: Local, template: Template, wire: Wire,
    declare: Declare, serialize: Serialize, publish: Publish,
) -> (out: Result<(), E>)
    where Scoped: FnOnce(S, C, bool) -> Result<(), E>,
        Local: FnOnce(L) -> Result<(), E>,
        Template: FnOnce(P, C, Vec<String>, C) -> Result<(), E>,
        Wire: FnOnce(R, C) -> Result<(), E>,
        Declare: FnOnce(C) -> Result<Option<A>, E>,
        Serialize: FnOnce(W, Option<A>) -> Result<(), E>,
        Publish: FnOnce(W, &'static str) -> Result<(), E>,
    requires
        match decoded {
            Err(_) => true,
            Ok(query) => match query {
                Query::ScopedRequest { request, config, admit_entry } =>
                    scoped.requires((request, config, admit_entry)),
                Query::LocalPreparation { request } => local.requires((request,)),
                Query::Participation { config } => declare.requires((config,))
                    && forall|action: Option<A>|
                        #[trigger] declare.ensures((config,), Ok(action))
                        ==> serialize.requires((output, action)),
                Query::Template { root, entry, argv, binding } =>
                    template.requires((root, entry, argv, binding)),
                Query::Request { request, config } => wire.requires((request, config)),
            },
        },
        decoded is Ok
            && query_checked(decoded->Ok_0, scoped, local, template, wire, Ok::<(), E>(()))
            ==> publish.requires((output, "null")),
    ensures match decoded {
        Err(error) => out == Err::<(), E>(error),
        Ok(query) => match query {
            Query::Participation { config } => exists|action: Result<Option<A>, E>|
                #[trigger] declare.ensures((config,), action) && match action {
                    Ok(action) => serialize.ensures((output, action), out),
                    Err(error) => out == Err::<(), E>(error),
                },
            _ => exists|checked: Result<(), E>|
                #[trigger] query_checked(query, scoped, local, template, wire, checked)
                && match checked {
                    Ok(()) => publish.ensures((output, "null"), out),
                    Err(error) => out == Err::<(), E>(error),
                },
        },
    },
{
    let query = decoded?;
    let ghost selected = query;
    let checked = match query {
        Query::ScopedRequest { request, config, admit_entry } => {
            let ghost args = (request, config, admit_entry);
            let result = scoped(request, config, admit_entry);
            assert(scoped.ensures(args, result));
            result
        },
        Query::LocalPreparation { request } => {
            let ghost args = (request,);
            let result = local(request);
            assert(local.ensures(args, result));
            result
        },
        Query::Participation { config } => {
            let ghost args = (config,);
            let action = declare(config);
            assert(declare.ensures(args, action));
            return serialize(output, action?);
        },
        Query::Template { root, entry, argv, binding } => {
            let ghost args = (root, entry, argv, binding);
            let result = template(root, entry, argv, binding);
            assert(template.ensures(args, result));
            result
        },
        Query::Request { request, config } => {
            let ghost args = (request, config);
            let result = wire(request, config);
            assert(wire.ensures(args, result));
            result
        },
    };
    assert(query_checked(selected, scoped, local, template, wire, checked));
    checked?;
    publish(output, "null")
}
}

#[cfg(not(verus_keep_ghost))]
use crate::wire::Request;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    io::{Read, Write},
    path::PathBuf,
};

#[cfg(not(verus_keep_ghost))]
pub(super) fn serve(input: impl Read, output: impl Write) -> Result<(), String> {
    let query: Result<
        Query<
            Box<crate::Request>,
            Box<crate::prepared::InputRequest>,
            PathBuf,
            Value,
            Box<Request>,
        >,
        String,
    > = serde_json::from_reader(input).map_err(|error| error.to_string());
    dispatch_query(
        query,
        output,
        |request, config, admit_entry| {
            let short = config["schema_version"] == 5;
            let argv = scoped_request_argv(
                request.base.as_deref(),
                short,
                &config,
                request.scope.as_ref(),
                |config| crate::prepared::declaration(config).map(|declaration| declaration.argv),
                |config| {
                    serde_json::from_value(config["canonical_check"]["argv"].clone())
                        .map_err(|e| e.to_string())
                },
                |scope, config| scope.contract_argv(config),
            )?;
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
            )
        },
        |request| {
            validate_local_preparation(
                &request.source,
                request.native_artifacts.is_some(),
                request.prepared.is_some(),
                || request.validate(),
            )
        },
        |root, entry, argv, binding| {
            crate::resolve_invocation(&root, &entry, &argv, &binding).map(|_| ())
        },
        |request, config| {
            admit_wire_request(
                request.as_ref(),
                &config,
                request.scope.as_ref(),
                Request::validate,
                |config| {
                    let argv = serde_json::from_value(config["canonical_check"]["argv"].clone())
                        .map_err(|e| e.to_string())?;
                    Ok((argv, config["schema_version"].as_i64()))
                },
                |scope, version| scope.profile_argv(version),
                |request, argv| {
                    crate::resolve_invocation(
                        &request.candidate.root,
                        &request.observations["entry"],
                        argv,
                        &json!({"base":request.base.commit,"candidate":request.candidate.commit}),
                    )
                    .map(|_| ())
                },
                |request, config| {
                    crate::prepared::validate_binding(
                        &request.candidate.root,
                        config,
                        &request.config_path,
                        Some(&request.base.commit),
                        &request.candidate.commit,
                        false,
                        &request.scope,
                        Some(&request.context),
                        &request.observations["preparation"],
                    )
                },
            )
        },
        |config| crate::prepared::declaration(&config).map(|declaration| declaration.participation),
        |mut output, participation| {
            serde_json::to_writer(&mut output, &participation).map_err(|error| error.to_string())
        },
        |mut output, text| {
            crate::publication::write_output(&mut output, text.as_bytes())
                .map_err(|(error, _)| error.to_string())
        },
    )
}
