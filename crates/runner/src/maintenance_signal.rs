//! Nonblocking hints to the existing maintenance owner. No task or disposal state.
#[cfg(verus_keep_ghost)]
#[path = "artifact_disposal.rs"]
#[rustfmt::skip]
pub mod artifact_disposal;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
verus! {
pub fn maintenance_notice_required(status: &str) -> (required: bool)
    ensures required == (status@ != "not-adopted"@ && status@ != "maintenance-internal-no-new-event"@),
{
    !str::eq(status, "not-adopted")
        && !str::eq(status, "maintenance-internal-no-new-event")
}

#[verifier::inline]
pub open spec fn maintenance_location(path: &str, directory: bool) -> bool {
    let bytes = path.spec_bytes();
    let prefix = ".chrono-harness/state/".spec_bytes();
    bytes.len() >= prefix.len() && bytes.take(prefix.len() as int) == prefix
        && (bytes.last() == 47) == directory
}

pub fn valid_maintenance_location(path: &str, directory: bool) -> (valid: bool)
    ensures valid == maintenance_location(path, directory),
{
    let bytes = path.as_bytes();
    let prefix = ".chrono-harness/state/".as_bytes();
    proof {
        reveal_strlit(".chrono-harness/state/");
        assert(vstd::string::is_ascii(".chrono-harness/state/"));
        vstd::string::is_ascii_spec_bytes(".chrono-harness/state/");
    }
    if bytes.len() < prefix.len() { return false; }
    let mut i = 0;
    while i < prefix.len()
        invariant
            bytes@ == path.spec_bytes(),
            prefix@ == ".chrono-harness/state/".spec_bytes(),
            0 < prefix.len() <= bytes.len(),
            i <= prefix.len(),
            forall|j: int| 0 <= j < i ==> bytes@[j] == prefix@[j],
        decreases prefix.len() - i,
    {
        if bytes[i] != prefix[i] {
            assert(bytes@.take(prefix.len() as int)[i as int] != prefix@[i as int]);
            return false;
        }
        i += 1;
    }
    assert(bytes@.take(prefix.len() as int) =~= prefix@);
    (bytes[bytes.len() - 1] == 47) == directory
}

#[verifier::inline]
pub open spec fn maintenance_policy_fields(schema: &str, directory: &str, socket: &str) -> bool
{
    schema@ == "chrono-unified-maintenance/v2"@
        && maintenance_location(directory, true) && maintenance_location(socket, false)
}

pub fn valid_maintenance_policy_fields(schema: &str, directory: &str, socket: &str) -> (valid: bool)
    ensures valid == maintenance_policy_fields(schema, directory, socket),
{
    str::eq(schema, "chrono-unified-maintenance/v2")
        && valid_maintenance_location(directory, true) && valid_maintenance_location(socket, false)
}

#[verifier::prophetic]
pub open spec fn policy_validation_result<'a, S, A, B>(source: S,
    schema: &str, directory: &'a str, socket: &'a str,
    directory_check: A, socket_check: B, out: (S, Result<(), String>)) -> bool
    where A: FnOnce(S, &'a str) -> (S, Result<(), String>),
        B: FnOnce(S, &'a str) -> (S, Result<(), String>),
{
    exists|checked: S, result: Result<(), String>|
        #[trigger] directory_check.ensures((source, directory), (checked, result))
        && match result {
            Err(error) => out == (checked, Err::<(), String>(error)),
            Ok(()) => exists|checked_socket: S, socket_result: Result<(), String>|
                #[trigger] socket_check.ensures((checked, socket), (checked_socket, socket_result))
                && match socket_result {
                    Err(error) => out == (checked_socket, Err::<(), String>(error)),
                    Ok(()) => out.0 == checked_socket && if maintenance_policy_fields(
                        schema, directory, socket) { out.1 == Ok::<(), String>(()) }
                        else { match out.1 {
                            Err(error) => error@ == "invalid explicit maintenance policy"@,
                            _ => false,
                        } },
                },
        }
}

/// 先核目录、再核 socket，最后判断字段；首错保留原状态和完整错误。
pub fn validate_policy<'a, S, A, B>(source: S, schema: &str, directory: &'a str,
    socket: &'a str, directory_check: A, socket_check: B)
    -> (out: (S, Result<(), String>))
    where A: FnOnce(S, &'a str) -> (S, Result<(), String>),
        B: FnOnce(S, &'a str) -> (S, Result<(), String>),
    requires directory_check.requires((source, directory)),
        forall|state: S| socket_check.requires((state, socket)),
    ensures policy_validation_result(source, schema, directory, socket,
        directory_check, socket_check, out),
{
    let (state, result) = directory_check(source, directory);
    let ghost checked = state;
    let ghost directory_result = result;
    assert(directory_check.ensures((source, directory), (checked, directory_result)));
    match result {
        Err(error) => return (state, Err(error)),
        Ok(()) => (),
    }
    let (state, result) = socket_check(state, socket);
    let ghost checked_socket = state;
    let ghost socket_result = result;
    assert(socket_check.ensures((checked, socket), (checked_socket, socket_result)));
    match result {
        Err(error) => return (state, Err(error)),
        Ok(()) => (),
    }
    if valid_maintenance_policy_fields(schema, directory, socket) {
        (state, Ok(()))
    } else {
        (state, Err("invalid explicit maintenance policy".to_string()))
    }
}

pub fn valid_hint_length(bytes: usize) -> (valid: bool)
    ensures valid == (0 < bytes && bytes <= 64),
{ bytes > 0 && bytes <= 64 }

pub open spec fn hint_send_completion<S>(source: S, bytes: usize,
    sent: Result<usize, String>, out: (S, Result<(), String>)) -> bool
{
    out.0 == source && match sent {
        Err(error) => out.1 == Err::<(), String>(error),
        Ok(count) => if count == bytes { out.1 == Ok::<(), String>(()) }
            else { match out.1 {
                Err(error) => error@ == "incomplete maintenance datagram"@,
                _ => false,
            } },
    }
}

#[verifier::prophetic]
pub open spec fn hint_send_result<S, T, O, B, W>(source: S, bytes: usize,
    open: O, nonblocking: B, send: W, out: (S, Result<(), String>)) -> bool
    where O: FnOnce(S) -> (S, Result<T, String>),
        B: FnOnce(S, &T, bool) -> (S, Result<(), String>),
        W: FnOnce(S, T) -> (S, Result<usize, String>),
{
    if bytes == 0 || bytes > 64 {
        out.0 == source && match out.1 {
            Err(error) => error@ == "maintenance hint exceeds 64 bytes"@,
            _ => false,
        }
    } else {
        exists|opened: S, socket: Result<T, String>|
            #[trigger] open.ensures((source,), (opened, socket))
            && match socket {
                Err(error) => out == (opened, Err::<(), String>(error)),
                Ok(socket) => exists|configured: S, result: Result<(), String>|
                    #[trigger] nonblocking.ensures((opened, &socket, true),
                        (configured, result))
                    && match result {
                        Err(error) => out == (configured, Err::<(), String>(error)),
                        Ok(()) => exists|sent: Result<usize, String>|
                            #[trigger] send.ensures((configured, socket), (out.0, sent))
                            && hint_send_completion(out.0, bytes, sent, out),
                    },
            }
    }
}

/// 只发送合法长度的提示；先启用非阻塞，首错保留原文，核对实际发送长度。
pub fn send_hint<S, T, O, B, W>(source: S, bytes: usize,
    open: O, nonblocking: B, send: W) -> (out: (S, Result<(), String>))
    where O: FnOnce(S) -> (S, Result<T, String>),
        B: FnOnce(S, &T, bool) -> (S, Result<(), String>),
        W: FnOnce(S, T) -> (S, Result<usize, String>),
    requires open.requires((source,)),
        forall|state: S, socket: &T, enabled: bool| nonblocking.requires((state, socket, enabled)),
        forall|state: S, socket: T| send.requires((state, socket)),
    ensures hint_send_result(source, bytes, open, nonblocking, send, out),
{
    if !valid_hint_length(bytes) {
        return (source, Err("maintenance hint exceeds 64 bytes".to_string()));
    }
    let (state, result) = open(source);
    let ghost opened = state;
    let ghost observed_socket = result;
    assert(open.ensures((source,), (opened, observed_socket)));
    let socket = match result {
        Err(error) => return (state, Err(error)),
        Ok(socket) => socket,
    };
    let ghost original_socket = socket;
    let (state, result) = nonblocking(state, &socket, true);
    let ghost configured = state;
    let ghost configuration = result;
    assert(nonblocking.ensures((opened, &original_socket, true),
        (configured, configuration)));
    match result {
        Err(error) => return (state, Err(error)),
        Ok(()) => (),
    }
    let (state, result) = send(state, socket);
    let ghost sent = result;
    assert(send.ensures((configured, original_socket), (state, sent)));
    let out = match result {
        Err(error) => (state, Err(error)),
        Ok(count) => if count == bytes { (state, Ok(())) }
            else { (state, Err("incomplete maintenance datagram".to_string())) },
    };
    assert(hint_send_completion(state, bytes, sent, out));
    out
}
pub struct RootShape {
    pub absolute: bool,
    pub traversal: bool,
}

/// Unrelated contexts must have valid syntax, but their hosts may have disappeared.
pub fn route<P, A, B>(local: P, owner: P, source: RootShape, target: RootShape,
    same: bool, check_source: A, check_owner: B) -> (out: Result<P, String>)
    where A: FnOnce() -> Result<bool, String>, B: FnOnce() -> Result<bool, String>,
    requires check_source.requires(()), check_owner.requires(()),
    ensures if !source.absolute || source.traversal || !target.absolute || target.traversal {
        out is Err && out->Err_0@ == "maintenance context requires physical absolute roots"@
    } else if !same { out == Ok::<P, String>(local) }
    else {
        exists|first: Result<bool, String>| #[trigger] check_source.ensures((), first)
            && match first {
                Err(e) => out == Err::<P, String>(e),
                Ok(false) => out is Err && out->Err_0@ == "maintenance context requires physical absolute roots"@,
                Ok(true) => exists|last: Result<bool, String>| #[trigger] check_owner.ensures((), last)
                    && match last {
                        Err(e) => out == Err::<P, String>(e),
                        Ok(false) => out is Err && out->Err_0@ == "maintenance context requires physical absolute roots"@,
                        Ok(true) => out == Ok::<P, String>(owner),
                    },
            }
    },
{
    let invalid = "maintenance context requires physical absolute roots";
    if !source.absolute || source.traversal || !target.absolute || target.traversal {
        return Err(invalid.to_string());
    }
    if !same { return Ok(local); }
    let first = check_source();
    assert(check_source.ensures((), first));
    match first {
        Err(e) => return Err(e),
        Ok(false) => return Err(invalid.to_string()),
        Ok(true) => (),
    }
    let last = check_owner();
    assert(check_owner.ensures((), last));
    match last {
        Err(e) => Err(e),
        Ok(false) => Err(invalid.to_string()),
        Ok(true) => Ok(owner),
    }
}

pub fn read_policy<P, D>(bytes: Result<Option<Vec<u8>>, String>, decode: D)
    -> (out: Result<Option<(P, Vec<u8>)>, String>)
    where D: FnOnce(&Vec<u8>) -> Result<P, String>,
    requires forall|b: &Vec<u8>| decode.requires((b,)),
    ensures match bytes {
        Err(e) => out == Err::<Option<(P, Vec<u8>)>, String>(e),
        Ok(None) => out == Ok::<Option<(P, Vec<u8>)>, String>(None),
        Ok(Some(b)) => exists|policy: Result<P, String>| #[trigger] decode.ensures((&b,), policy)
            && out == match policy { Ok(p) => Ok(Some((p, b))), Err(e) => Err(e) },
    },
{
    match bytes {
        Err(e) => Err(e),
        Ok(None) => Ok(None),
        Ok(Some(b)) => {
            let policy = decode(&b);
            assert(decode.ensures((&b,), policy));
            match policy {
                Ok(p) => Ok(Some((p, b))),
                Err(e) => Err(e),
            }
        },
    }
}

pub struct Wake {
    pub status: &'static str,
    pub accepted: bool,
    pub error: Option<String>,
}

pub fn request<S, P, T, R, A, W>(depth: usize, state: S, destination: R, policy: A, wake: W)
    -> (out: (S, Wake))
    where R: FnOnce() -> Result<P, String>,
        A: FnOnce(S, &P) -> (S, Result<Option<T>, String>),
        W: FnOnce(S, P, T) -> (S, Result<(), String>),
    requires destination.requires(()), forall|p: &P| policy.requires((state, p)),
        forall|s: S, p: P, t: T| wake.requires((s, p, t)),
    ensures if depth > 0 {
        out.0 == state && out.1.status@ == "maintenance-internal-no-new-event"@
            && !out.1.accepted && out.1.error is None
    } else {
        exists|root: Result<P, String>| #[trigger] destination.ensures((), root)
            && match root {
                Err(e) => out.0 == state && wake_error(out.1, e),
                Ok(p) => exists|adopted: (S, Result<Option<T>, String>)|
                    #[trigger] policy.ensures((state, &p), adopted)
                    && match adopted.1 {
                        Err(e) => out.0 == adopted.0 && wake_error(out.1, e),
                        Ok(None) => out.0 == adopted.0 && out.1.status@ == "not-adopted"@
                            && !out.1.accepted && out.1.error is None,
                        Ok(Some(t)) => exists|sent: (S, Result<(), String>)|
                            #[trigger] wake.ensures((adopted.0, p, t), sent) && out.0 == sent.0
                            && match sent.1 {
                                Err(e) => wake_error(out.1, e),
                                Ok(()) => out.1.status@ == "requested"@ && out.1.accepted && out.1.error is None,
                            },
                    },
            }
    },
{
    if depth != 0 {
        return (state, Wake { status: "maintenance-internal-no-new-event", accepted: false, error: None });
    }
    let root = destination();
    assert(destination.ensures((), root));
    let p = match root { Err(e) => return (state, failed(e)), Ok(p) => p };
    let adopted = policy(state, &p);
    assert(policy.ensures((state, &p), adopted));
    let t = match adopted.1 {
        Err(e) => return (adopted.0, failed(e)),
        Ok(None) => return (adopted.0, Wake { status: "not-adopted", accepted: false, error: None }),
        Ok(Some(t)) => t,
    };
    let sent = wake(adopted.0, p, t);
    assert(wake.ensures((adopted.0, p, t), sent));
    match sent.1 {
        Err(e) => (sent.0, failed(e)),
        Ok(()) => (sent.0, Wake { status: "requested", accepted: true, error: None }),
    }
}

pub open spec fn wake_error(w: Wake, e: String) -> bool {
    w.status@ == "wake-failed"@ && !w.accepted && w.error == Some(e)
}

fn failed(error: String) -> (w: Wake)
    ensures wake_error(w, error),
{
    Wake { status: "wake-failed", accepted: false, error: Some(error) }
}


pub fn resolve_context<P, C, R>(local: P, context: Option<C>, resolve: R)
    -> (out: Result<P, String>)
    where R: FnOnce(P, C) -> Result<P, String>,
    requires forall|c: C| resolve.requires((local, c)),
    ensures match context {
        None => out == Ok::<P, String>(local),
        Some(c) => resolve.ensures((local, c), out),
    },
{
    match context { None => Ok(local), Some(c) => resolve(local, c) }
}

pub fn dispatch_socket<S, P, W>(state: S, socket: Result<P, String>, write: W)
    -> (out: (S, Result<(), String>))
    where W: FnOnce(S, P) -> (S, Result<(), String>),
    requires forall|p: P| write.requires((state, p)),
    ensures match socket {
        Err(e) => out == (state, Err::<(), String>(e)),
        Ok(p) => write.ensures((state, p), out),
    },
{
    match socket { Err(e) => (state, Err(e)), Ok(p) => write(state, p) }
}

}

#[cfg(not(verus_keep_ghost))]
use crate::artifact_disposal;
#[cfg(not(verus_keep_ghost))]
use crate::{decode, no_symlink_parents, relative_path, sha256};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    cell::Cell,
    fs,
    io::{self, Write},
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
pub const POLICY_PATH: &str = ".chrono-harness/maintenance.json";

/// Routing context from an already admitted lifecycle caller. This is only an
/// activation destination, never an ownership capability or disposal policy.
#[cfg(not(verus_keep_ghost))]
pub const CONTEXT_ENV: &str = "CHRONO_MAINTENANCE_CONTEXT";

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct RequestContext {
    source_root: PathBuf,
    owner_root: PathBuf,
}

#[cfg(not(verus_keep_ghost))]
impl RequestContext {
    // verus-boundary a162af7e1f0bf12758ffba32accc4d4333579e1c7c7306768074fbe8480a9f2e Copy native paths and validate the constructed route against the caller's source path.
    pub fn new(source_root: &Path, owner_root: &Path) -> Result<Self, String> {
        let context = Self {
            source_root: source_root.into(),
            owner_root: owner_root.into(),
        };
        context.destination(source_root)?;
        Ok(context)
    }

    // verus-boundary 72c265277a9133eea3fe8e1b33b39dc370d5d4157bca3a2249170b4dc078f483 Provide Path component facts and canonicalization callbacks to route.
    fn destination<'a>(&'a self, root: &'a Path) -> Result<&'a Path, String> {
        let shape = |path: &Path| RootShape {
            absolute: path.is_absolute(),
            traversal: path.components().any(|part| {
                matches!(
                    part,
                    std::path::Component::CurDir | std::path::Component::ParentDir
                )
            }),
        };
        let physical = |path: &Path| {
            fs::canonicalize(path)
                .map(|resolved| resolved == path)
                .map_err(|e| e.to_string())
        };
        route(
            root,
            self.owner_root.as_path(),
            shape(&self.source_root),
            shape(&self.owner_root),
            self.source_root == root,
            || physical(&self.source_root),
            || physical(&self.owner_root),
        )
    }
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Policy {
    pub schema: String,
    pub state_directory: String,
    pub socket: String,
}
#[cfg(not(verus_keep_ghost))]
impl Policy {
    // verus-boundary 695902f177b441df343f200bb0a46bf499454e19c451fabc438bbf78b8db7d35 Supply the host relative path validator for the two validate_policy callbacks.
    pub fn validate(&self) -> Result<(), String> {
        validate_policy(
            (),
            &self.schema,
            &self.state_directory,
            &self.socket,
            |(), path| ((), relative_path(path.trim_end_matches('/'))),
            |(), path| ((), relative_path(path)),
        )
        .1
    }
    // verus-boundary 913bde8d889c458a1a6ae0b22053627e97997deb8eb709b7f247ec647aba8ee2 Resolve a validated socket using the host symlink guard.
    pub fn socket_path(&self, root: &Path) -> Result<PathBuf, String> {
        self.validate()?;
        no_symlink_parents(root, &self.socket)
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3531a25609cafd83622f3a11ad30d6cd2e7995ba5fcf56b602464b5434bdff76 Bind guarded filesystem reads, JSON deserialization and host validation to read_policy.
pub fn adopted(root: &Path) -> Result<Option<(Policy, Vec<u8>)>, String> {
    let path = no_symlink_parents(root, POLICY_PATH)?;
    let bytes = fs::read(path).map_err(|e| (e.kind() == io::ErrorKind::NotFound, e.to_string()));
    read_policy(artifact_disposal::optional_read(bytes), |bytes| {
        let policy: Policy = decode(bytes)?;
        policy.validate()?;
        Ok(policy)
    })
}

#[cfg(not(verus_keep_ghost))]
::std::thread_local! { static IN_ROUND: Cell<usize> = const { Cell::new(0) }; }
/// Maintenance's own report publication/release is not new external work.
/// The guard is local to the executing thread and never suppresses callers.
#[cfg(not(verus_keep_ghost))]
pub struct RoundGuard;
#[cfg(not(verus_keep_ghost))]
impl RoundGuard {
    // verus-boundary 901e9dc9613d76e477cafb32d4b1eaf5af36833281cb1f3106a5e9fbffb2d414 Acquire one thread-local nesting level for the lifetime of the native guard.
    pub fn enter() -> Self {
        IN_ROUND.with(|depth| depth.set(depth.get() + 1));
        Self
    }
}
#[cfg(not(verus_keep_ghost))]
impl Drop for RoundGuard {
    // verus-boundary dff1fd4c39658123b676b056cd312b70c148da74b417c96d1417dd05636916a5 Release the thread-local nesting level from Rust Drop.
    fn drop(&mut self) {
        IN_ROUND.with(|depth| depth.set(depth.get() - 1));
    }
}

/// A datagram is an activation hint, not an acknowledgement from the executor.
/// Responsibility was durably recorded by the caller's original owner first.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 18dca4e2b33e20b38150bd967e23da865d7156d69694e671059a82a5ad3a2136 Read the optional process environment as UTF-8 for the context-aware caller.
pub fn request_adopted(root: &Path, reason: &str) -> Value {
    let context = std::env::var(CONTEXT_ENV).ok();
    request_with_context(root, reason, context.as_deref())
}

/// Explicit context is also available to admitted in-process callers. A route
/// for a different source cannot redirect this host's event.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 3933e788286cf3b3254dc74c2e6681760c36907a4ee5da0b00f1fc0d042f3df4 Supply thread-local depth, native paths, policy bytes and socket I/O to request and serialize its receipt.
pub fn request_with_context(root: &Path, reason: &str, context: Option<&str>) -> Value {
    let receipt = json!({"schema":"chrono-maintenance-request/v1", "reason":reason,
        "round_completion":"not-established", "disposal":"not-attempted",
        "responsibility":"existing-owner-state"});
    let (mut receipt, outcome) = request(
        IN_ROUND.with(Cell::get),
        receipt,
        || {
            resolve_context(root.to_owned(), context, |local, raw| {
                let context: RequestContext = decode(raw.as_bytes())?;
                context.destination(&local).map(Path::to_owned)
            })
        },
        |mut receipt, root| {
            // Keep the native path for I/O even when JSON cannot represent it.
            receipt["activation_root"] = json!(root.to_str());
            (receipt, adopted(root))
        },
        |mut receipt, root, (policy, bytes)| {
            receipt["policy_sha256"] = json!(sha256(&bytes));
            dispatch_socket(receipt, policy.socket_path(&root), |mut receipt, socket| {
                receipt["socket"] = json!(socket.to_str());
                (receipt, send(&socket, reason.as_bytes()))
            })
        },
    );
    receipt["status"] = json!(outcome.status);
    receipt["accepted"] = json!(outcome.accepted);
    if let Some(error) = outcome.error {
        receipt["error"] = json!(error);
    }
    receipt
}

#[cfg(unix)]
#[cfg(not(verus_keep_ghost))]
// verus-boundary 57a111e5130b22a50c5361db0d00d81866ab00b3ff32cf3a810415d93147a035 Bind the UnixDatagram handle, flags and payload to send_hint.
pub fn send(socket: &Path, bytes: &[u8]) -> Result<(), String> {
    use std::os::unix::net::UnixDatagram;
    send_hint(
        (),
        bytes.len(),
        |()| {
            (
                (),
                UnixDatagram::unbound().map_err(|error| error.to_string()),
            )
        },
        |(), sender: &UnixDatagram, enabled| {
            let result = sender
                .set_nonblocking(enabled)
                .map_err(|error| error.to_string());
            ((), result)
        },
        |(), sender: UnixDatagram| {
            (
                (),
                sender
                    .send_to(bytes, socket)
                    .map_err(|error| error.to_string()),
            )
        },
    )
    .1
}
#[cfg(not(unix))]
#[cfg(not(verus_keep_ghost))]
pub use self::unsupported::send;
#[cfg(not(unix))]
#[cfg(not(verus_keep_ghost))]
mod unsupported {
    // verus-boundary 860431f544b4e23410ebdc6a34b20d4feaec5a230b60fdfdf8647ccd53e25b41 Report the absence of a Unix socket provider on non-Unix targets.
    pub fn send(_: &std::path::Path, _: &[u8]) -> Result<(), String> {
        Err("maintenance activation requires an adopted Unix socket provider".into())
    }
}

/// Void APIs retain their original result and expose activation separately.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 933fe956583e90daafcbd117ee1d0340fb3b73aee10ea24386ff1ba99d27a099 Write the JSON receipt to locked stderr when maintenance_notice_required selects it.
pub fn announce_adopted(root: &Path, reason: &str) {
    let receipt = request_adopted(root, reason);
    if maintenance_notice_required(receipt["status"].as_str().unwrap_or_default()) {
        // The retention operation already succeeded, even if its notice has no reader.
        let _ = writeln!(io::stderr().lock(), "W_MAINTENANCE_ACTIVATION: {receipt}");
    }
}
