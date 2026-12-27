//! Execute a selected installed JSON interface at its declared coordinates.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
#[derive(PartialEq)]
pub enum HostSearch { Environment, InvokedDirectory }

pub fn selected_search(has_path: bool) -> (out: HostSearch)
    ensures (out is Environment) == has_path, (out is InvokedDirectory) == !has_path,
{
    if has_path { HostSearch::Environment } else { HostSearch::InvokedDirectory }
}
#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(rename_all = "kebab-case"))]
pub enum Environment { Inherited, SearchPath }

pub fn query_path<F>(environment: Environment, path: F) -> (out: Result<Option<String>, String>)
    where F: FnOnce() -> Result<String, String>,
    requires path.requires(()),
    ensures match environment {
        Environment::Inherited => out == Ok::<Option<String>, String>(None),
        Environment::SearchPath => match out {
            Ok(Some(value)) => path.ensures((), Ok::<String, String>(value)),
            Err(e) => path.ensures((), Err::<String, String>(e)),
            _ => false,
        },
    },
{
    match environment {
        Environment::Inherited => Ok(None),
        Environment::SearchPath => match path() {
            Ok(value) => Ok(Some(value)),
            Err(e) => Err(e),
        },
    }
}

pub fn query_host<T, A, B>(has_path: bool, inherited: A, directory: B) -> (out: T)
    where A: FnOnce() -> T, B: FnOnce() -> T,
    requires inherited.requires(()), directory.requires(()),
    ensures if has_path { inherited.ensures((), out) } else { directory.ensures((), out) },
{
    match selected_search(has_path) {
        HostSearch::Environment => inherited(),
        HostSearch::InvokedDirectory => directory(),
    }
}

/// Process errors take precedence over a failed writer. Re-read the executable only on success.
pub fn finish_query<E, I>(success: bool, bytes: Vec<u8>, failure: E,
    sent: Result<(), String>, digest: &String, identity: I) -> (out: Result<Vec<u8>, String>)
    where E: FnOnce() -> String, I: FnOnce() -> Result<String, String>,
    requires failure.requires(()), identity.requires(()),
    ensures if !success { out is Err && failure.ensures((), out->Err_0) }
        else { match sent {
            Err(e) => out == Err::<Vec<u8>, String>(e),
            Ok(()) => exists|observed: Result<String, String>|
                #[trigger] identity.ensures((), observed) && match observed {
                    Err(e) => out == Err::<Vec<u8>, String>(e),
                    Ok(actual) => if actual@ == digest@ { out == Ok::<Vec<u8>, String>(bytes) }
                        else { out is Err && out->Err_0@ == "E_RETIREMENT: registration executable changed"@ },
                },
        } },
{
    if !success { return Err(failure()); }
    if let Err(e) = sent { return Err(e); }
    let observed = identity();
    assert(identity.ensures((), observed));
    match observed {
        Err(e) => Err(e),
        Ok(actual) => if actual == *digest { Ok(bytes) }
            else { Err("E_RETIREMENT: registration executable changed".to_string()) },
    }
}

pub fn failure_text<F>(decoded: Result<String, String>, fallback: F) -> (out: String)
    where F: FnOnce() -> String,
    requires fallback.requires(()),
    ensures match decoded {
        Err(e) => out == e,
        Ok(text) => if text@.len() == 0 { fallback.ensures((), out) }
            else if text@.last() == '\n' { out@ == text@.drop_last() }
            else { out@ == text@ },
    },
{
    let mut text = match decoded { Ok(text) => text, Err(e) => return e };
    let ghost original = text@;
    match text.pop() {
        None => return fallback(),
        Some(c) => if c != '\n' { text.push(c); assert(text@ =~= original); },
    }
    text
}
}

#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use std::{
    io::{Read, Write},
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Query {
    root: PathBuf,
    environment: Environment,
    program: String,
    operation: String,
    input: Value,
}

#[cfg(not(verus_keep_ghost))]
const DATA_SCOPE: &str = "CHRONO_BULK_DATA_SHA256";

/// Keep the child's environment and the process record identical. An explicit
/// command offer replaces the ambient offer even when their operations differ.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 224a535d56ae37a786c4233bb06c7c65252c53eba1d8ea9e1b6880596a068e3c Bind inherited environment, explicit operation and serialized offer to mark_child_offer before recording and starting the command.
pub(crate) fn child_environment(
    spec: &crate::CommandSpec,
) -> std::collections::BTreeMap<String, String> {
    let mut env: std::collections::BTreeMap<String, String> = std::env::vars().collect();
    env.remove(chrono_bulk::ENV);
    env.remove(DATA_SCOPE);
    env.extend(spec.env.clone());
    if let (Some(raw), [operation]) = (spec.env.get(chrono_bulk::ENV), spec.args.as_slice()) {
        if let Ok(header) = serde_json::from_str::<Value>(raw) {
            if crate::verified_limits::mark_child_offer(
                spec.env.contains_key(DATA_SCOPE),
                header["operation"].as_str(),
                operation,
            ) {
                env.insert(DATA_SCOPE.into(), crate::sha256(raw.as_bytes()));
            }
        }
    }
    env
}

/// An evaluator may start a separate Runner service with its inherited environment.
#[cfg(not(verus_keep_ghost))]
// verus-boundary dd46df7a3f4aeb895ceef6d65a2778914490b6aa3557632fd6cef72054113dc4 Bind the exact serialized data offer to the evaluator environment, without altering the payload or the observed process streams.
pub(crate) fn configure_data(
    call: &chrono_bulk::Exchange,
    env: &mut std::collections::BTreeMap<String, String>,
) {
    call.configure(env);
    env.insert(
        DATA_SCOPE.into(),
        crate::sha256(env[chrono_bulk::ENV].as_bytes()),
    );
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 361ce6004d3505c932239034c1b3edddb6fbaba7724a309272634863bbf9efc5 Read the service environment, decode the target and compute the digest used by inherited_data_offer before opening any service files.
fn service_peer(operation: &str, limit: u64) -> Result<Option<chrono_bulk::Receiver>, String> {
    let Some(raw) = std::env::var_os(chrono_bulk::ENV) else {
        return Ok(None);
    };
    let offer = raw.to_str().ok_or("non-UTF8 bulk offer")?;
    if let Ok(scope) = std::env::var(DATA_SCOPE) {
        let header: Value =
            serde_json::from_str(offer).map_err(|e| format!("invalid bulk offer: {e}"))?;
        let target = header["operation"]
            .as_str()
            .ok_or("missing bulk operation")?;
        if crate::verified_limits::inherited_data_offer(
            &scope,
            &crate::sha256(offer.as_bytes()),
            target,
            operation,
        ) {
            return Ok(None);
        }
    }
    chrono_bulk::Receiver::parse(operation, offer, limit, chrono_bulk::MAX_BYTES).map(Some)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3bfb9e7c768c4c680efda81d0b955839c846f74e0bbd6837bd3c2db3bf183347 Forward the caller's serialized input and inherited process environment.
pub(crate) fn inherited(
    root: &Path,
    program: &str,
    operation: &str,
    input: &(impl Serialize + Sync),
) -> Result<Vec<u8>, String> {
    invoke(
        root,
        Environment::Inherited,
        program,
        operation,
        input,
        true,
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9845f593c161c042e990c591742a1695d61fdedbec0e86d63488d36b6fc9ddb1 Read the process PATH on demand through query_path and bind the selected search.
fn invoke(
    root: &Path,
    environment: Environment,
    program: &str,
    operation: &str,
    input: &(impl Serialize + Sync),
    negotiated: bool,
) -> Result<Vec<u8>, String> {
    let search = query_path(environment, || {
        std::env::var("PATH").map_err(|e| e.to_string())
    })?;
    invoke_selected(
        root,
        program,
        operation,
        input,
        search.as_deref(),
        negotiated,
    )
}

/// A route checker may have a cleared environment and an explicit directory of host tool aliases.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 514b841bcc6cdea30135d8563c2020fb73c77dab1abd5b64f63e818df69d3d5c Provide environment and invocation-directory lookup callbacks to query_host.
pub(crate) fn host_tool(
    root: &Path,
    program: &str,
    operation: &str,
    input: &(impl Serialize + Sync),
) -> Result<Vec<u8>, String> {
    query_host(
        std::env::var_os("PATH").is_some(),
        || inherited(root, program, operation, input),
        || {
            let invocation = std::env::args_os()
                .next()
                .ok_or("missing runner invocation")?;
            let directory = Path::new(&invocation)
                .parent()
                .filter(|p| !p.as_os_str().is_empty())
                .ok_or("missing selected host tools directory")?;
            let directory = std::path::absolute(directory).map_err(|e| e.to_string())?;
            let search = directory.to_str().ok_or("non-UTF8 host tools directory")?;
            invoke_selected(root, program, operation, input, Some(search), true)
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d72a2f33274ac0215669a332b7cd6a28d99f3e364fd52deaa32406aa34712b22 Resolve and launch the installed process, join its writer and bind OS results to finish_query.
fn invoke_selected(
    root: &Path,
    program: &str,
    operation: &str,
    input: &(impl Serialize + Sync),
    search: Option<&str>,
    negotiated: bool,
) -> Result<Vec<u8>, String> {
    let program = crate::resolve_program(root, program, search)?;
    let digest = crate::file_identity(&program)?.0;
    let mut command = Command::new(&program);
    if let Some(search) = search {
        command.current_dir(root).env_clear().env("PATH", search);
    }
    // An outer offer binds the wrapper. Never pass it through to a nested
    // operation, including when the selected command inherits its environment.
    command.env_remove(chrono_bulk::ENV).env_remove(DATA_SCOPE);
    let transfer = if negotiated {
        let bytes = serde_json::to_vec(input).map_err(|e| e.to_string())?;
        let call = chrono_bulk::Exchange::new(
            operation,
            &bytes,
            67_108_864,
            67_108_864,
            chrono_bulk::MAX_BYTES,
            chrono_bulk::MAX_BYTES,
        )?;
        let mut env = std::collections::BTreeMap::new();
        configure_data(&call, &mut env);
        command.envs(env);
        Some((call, bytes))
    } else {
        None
    };
    command
        .arg(operation)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    crate::process_fds::forward_command(&mut command, &[])?;
    let mut child = command
        .spawn()
        .map_err(|e| format!("start {}: {e}", program.display()))?;
    let mut stdin = child.stdin.take().unwrap();
    let (output, sent) = std::thread::scope(|scope| {
        let delivery = &transfer;
        let sender = scope.spawn(move || match delivery {
            Some((call, bytes)) => stdin
                .write_all(call.input(bytes))
                .map_err(|e| e.to_string()),
            None => serde_json::to_writer(stdin, input).map_err(|e| e.to_string()),
        });
        (child.wait_with_output(), sender.join())
    });
    let output = output.map_err(|e| e.to_string())?;
    let stdout = finish_query(
        output.status.success(),
        output.stdout,
        || {
            failure_text(
                String::from_utf8(output.stderr).map_err(|e| e.to_string()),
                || format!("{} {operation} {}", program.display(), output.status),
            )
        },
        sent.unwrap_or_else(|_| Err("installed query request writer panicked".into())),
        &digest,
        || crate::file_identity(&program).map(|identity| identity.0),
    )?;
    match transfer {
        Some((call, _)) => call.finish(stdout),
        None => Ok(stdout),
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 10bf8c2f776980017429fe594ca4dc92dead72d1af76aff45ea7e4a5758f230f Connect one service to its original streams or to a validated request and the corresponding reply destination.
pub(crate) fn service(
    operation: &str,
    request_limit: u64,
    run: impl FnOnce(&mut dyn std::io::BufRead, &mut dyn Write) -> Result<(), String>,
) -> Result<(), String> {
    let mut input = std::io::stdin().lock();
    let mut output = std::io::stdout().lock();
    let Some(peer) = service_peer(operation, request_limit)? else {
        return run(&mut input, &mut output);
    };
    let request = peer.read(input)?;
    let mut response = Vec::new();
    run(&mut request.as_slice(), &mut response)?;
    peer.write(output, &response)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c8cd0708e7eac0378ee9d89e78134c3ea833a8048a04823a9d0d7466818bedb9 Read an installed-query JSON message and flush the invoked tool's bytes.
pub(crate) fn serve(input: impl Read, mut output: impl Write) -> Result<(), String> {
    let exchange = service_peer("installed-query-v1", chrono_bulk::MAX_BYTES)?;
    let q: Query = match &exchange {
        Some(peer) => serde_json::from_slice(&peer.read(input)?),
        None => serde_json::from_reader(input),
    }
    .map_err(|e| e.to_string())?;
    let bytes = invoke(
        &q.root,
        q.environment,
        &q.program,
        &q.operation,
        &q.input,
        exchange.is_some(),
    )?;
    if let Some(peer) = exchange {
        return peer.write(output, &bytes);
    }
    output
        .write_all(&bytes)
        .and_then(|_| output.flush())
        .map_err(|e| e.to_string())
}
