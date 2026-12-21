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
// verus-boundary 0f09a78a78f2c77fc795da9fe258b9ed782940493d36a7e8be043ea15aebd6c9 Forward the caller's serialized input and inherited process environment.
pub(crate) fn inherited(
    root: &Path,
    program: &str,
    operation: &str,
    input: &(impl Serialize + Sync),
) -> Result<Vec<u8>, String> {
    invoke(root, Environment::Inherited, program, operation, input)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d6abd71aa1ee6fd4801e441ffd2627d63d8f32ce6c0f224147efaff45fe7a9ed Read the process PATH on demand through query_path and bind the selected search.
fn invoke(
    root: &Path,
    environment: Environment,
    program: &str,
    operation: &str,
    input: &(impl Serialize + Sync),
) -> Result<Vec<u8>, String> {
    let search = query_path(environment, || {
        std::env::var("PATH").map_err(|e| e.to_string())
    })?;
    invoke_selected(root, program, operation, input, search.as_deref())
}

/// A route checker may have a cleared environment and an explicit directory of host tool aliases.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 2aeda559a4da11400fd25c8ec241337da490be3b40f71dc863339a06dcff0918 Provide environment and invocation-directory lookup callbacks to query_host.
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
            invoke_selected(root, program, operation, input, Some(search))
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b74de703002dcd4f890dad6287d197ab6f401b8a16ed3d96dbaff68c475706e8 Resolve and launch the installed process, join its writer and bind OS results to finish_query.
fn invoke_selected(
    root: &Path,
    program: &str,
    operation: &str,
    input: &(impl Serialize + Sync),
    search: Option<&str>,
) -> Result<Vec<u8>, String> {
    let program = crate::resolve_program(root, program, search)?;
    let digest = crate::file_identity(&program)?.0;
    let mut command = Command::new(&program);
    if let Some(search) = search {
        command.current_dir(root).env_clear().env("PATH", search);
    }
    command
        .arg(operation)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    crate::process_fds::forward_command(&mut command, &[])?;
    let mut child = command
        .spawn()
        .map_err(|e| format!("start {}: {e}", program.display()))?;
    let stdin = child.stdin.take().unwrap();
    let (output, sent) = std::thread::scope(|scope| {
        let sender = scope.spawn(|| serde_json::to_writer(stdin, input));
        (child.wait_with_output(), sender.join())
    });
    let output = output.map_err(|e| e.to_string())?;
    finish_query(
        output.status.success(),
        output.stdout,
        || {
            failure_text(
                String::from_utf8(output.stderr).map_err(|e| e.to_string()),
                || format!("{} {operation} {}", program.display(), output.status),
            )
        },
        sent.map_err(|_| "installed query request writer panicked".to_owned())
            .and_then(|result| result.map_err(|e| e.to_string())),
        &digest,
        || crate::file_identity(&program).map(|identity| identity.0),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 08662406336a07575bcebcfea8e0388c34bc95665b0370eafc8ae31483bc36cf Read an installed-query JSON message and flush the invoked tool's bytes.
pub(crate) fn serve(input: impl Read, mut output: impl Write) -> Result<(), String> {
    let q: Query = serde_json::from_reader(input).map_err(|e| e.to_string())?;
    let bytes = invoke(&q.root, q.environment, &q.program, &q.operation, &q.input)?;
    output
        .write_all(&bytes)
        .and_then(|_| output.flush())
        .map_err(|e| e.to_string())
}
