//! Invocation-scoped JSON lines connection to one policy-bound Git reader.
#[cfg(verus_keep_ghost)]
use crate::identifiers;
#[cfg(not(verus_keep_ghost))]
use crate::verified_identifiers as identifiers;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub(crate) enum Access { Commit, Blob, Ancestors, Count, Shallow, Branch, Observation, Configured }

pub(crate) fn session_allowed(candidate: bool, op: Access) -> (ok: bool)
    ensures ok == (candidate || op is Commit || op is Blob || op is Ancestors
        || op is Count || op is Shallow || op is Branch || op is Observation),
{
    candidate || !matches!(op, Access::Configured)
}

pub(crate) fn resolve_previous<E,F>(base: bool, resolve: F) -> (out: Result<(),E>)
    where F: FnOnce() -> Result<(),E>,
    requires base ==> resolve.requires(()),
    ensures if base { resolve.ensures((), out) } else { out == Ok::<(),E>(()) },
{
    if base { resolve() } else { Ok(()) }
}

pub(crate) fn fetch_args<'a>(commit: &'a str, shallow: bool) -> (out: Vec<&'a str>)
    ensures out.len() == (if shallow { 6int } else { 4int }),
        out@[0]@ == "fetch"@, out@[1]@ == "--no-tags"@,
        shallow ==> out@[2]@ == "--depth=2"@ && out@[3]@ == "--filter=blob:none"@,
        out@[out.len()-2]@ == "origin"@, out@.last() == commit,
{
    let mut args = Vec::new();
    args.push("fetch");
    args.push("--no-tags");
    if shallow {
        args.push("--depth=2");
        args.push("--filter=blob:none");
    }
    args.push("origin");
    args.push(commit);
    args
}

pub(crate) fn changed_inventory<B,T,E,D,A>(base: Option<B>, diff: D, all: A) -> (out: Result<T,E>)
    where D: FnOnce(B) -> Result<T,E>, A: FnOnce() -> T,
    requires base is Some ==> diff.requires((base->Some_0,)), base is None ==> all.requires(()),
    ensures match base {
        Some(oid) => diff.ensures((oid,), out),
        None => out is Ok && all.ensures((), out->Ok_0),
    },
{
    match base { Some(oid) => diff(oid), None => Ok(all()) }
}

pub(crate) fn count_digits(bytes: &[u8]) -> (ok: bool)
    ensures ok == (bytes.len() > 0 && forall|i: int| 0 <= i < bytes.len() ==>
        48 <= #[trigger] bytes@[i] <= 57),
{
    let mut i = 0;
    while i < bytes.len()
        invariant i <= bytes.len(),
            forall|j: int| 0 <= j < i ==> 48 <= #[trigger] bytes@[j] <= 57,
        decreases bytes.len() - i,
    {
        if bytes[i] < 48 || bytes[i] > 57 { return false; }
        i += 1;
    }
    !bytes.is_empty()
}

pub(crate) fn endpoint_commit<'a>(base: Option<&'a str>, candidate: &'a str, previous: bool)
    -> (out: Result<&'a str, &'static str>)
    ensures if !previous { out == Ok::<&str,&str>(candidate) } else {
        match base {
            Some(commit) => out == Ok::<&str,&str>(commit),
            None => out == Err::<&str,&str>("E_PROTOCOL: no base endpoint"),
        }
    },
{
    if !previous { return Ok(candidate); }
    match base { Some(oid) => Ok(oid), None => Err("E_PROTOCOL: no base endpoint") }
}

/// Verify fixed identity before opening the working configuration, then read the registry.
pub(crate) fn snapshot_read<T,E,H,C,R>(checked: bool, head: H, config: C, read: R)
    -> (out: Result<T,E>)
    where H: FnOnce() -> Result<(),E>, C: FnOnce() -> Result<(),E>, R: FnOnce() -> Result<T,E>,
    requires checked ==> head.requires(()),
        checked && head.ensures((), Ok(())) ==> config.requires(()),
        !checked || (head.ensures((), Ok(())) && config.ensures((), Ok(()))) ==> read.requires(()),
    ensures if !checked { read.ensures((), out) } else {
        (out is Err && head.ensures((), Err(out->Err_0))) ||
        (head.ensures((), Ok(())) && ((out is Err && config.ensures((), Err(out->Err_0))) ||
            (config.ensures((), Ok(())) && read.ensures((), out))))
    },
{
    if checked { head()?; config()?; }
    read()
}

pub(crate) fn use_observed<T,E,O,F>(observe: bool, observed: O, plain: F) -> (out: Result<T,E>)
    where O: FnOnce() -> Result<T,E>, F: FnOnce() -> Result<T,E>,
    requires observe ==> observed.requires(()), !observe ==> plain.requires(()),
    ensures if observe { observed.ensures((), out) } else { plain.ensures((), out) },
{
    if observe { observed() } else { plain() }
}

pub(crate) fn output_sources<B,M>(binding: Option<B>, modes: Option<M>)
    -> (out: Result<(B,M), &'static str>)
    ensures match binding {
        None => out == Err::<(B,M),&str>("E_PROTOCOL: no registered CI output binding"),
        Some(b) => match modes {
            None => out == Err::<(B,M),&str>("E_PROTOCOL: output binding requires candidate tree-entries"),
            Some(m) => out == Ok::<(B,M),&str>((b,m)),
        },
    },
{
    let Some(b) = binding else { return Err("E_PROTOCOL: no registered CI output binding"); };
    let Some(m) = modes else { return Err("E_PROTOCOL: output binding requires candidate tree-entries"); };
    Ok((b,m))
}

pub(crate) fn retain_modes(retain: bool, candidate: bool) -> (out: Result<bool,&'static str>)
    ensures if retain && !candidate {
        out == Err::<bool,&str>("E_PROTOCOL: output binding requires the candidate endpoint")
    } else { out == Ok::<bool,&str>(retain) },
{
    if retain && !candidate { Err("E_PROTOCOL: output binding requires the candidate endpoint") }
    else { Ok(retain) }
}

pub(crate) fn unit_reader<F>(configured: bool, bound: F) -> (allow: bool)
    where F: FnOnce() -> bool,
    requires configured ==> bound.requires(()),
    ensures if configured { bound.ensures((), allow) } else { !allow },
{
    configured && bound()
}

pub(crate) const FRAME_LIMIT: usize = 64 * 1024 * 1024;

/// Strip the terminating LF only after admitting the complete bounded line.
pub(crate) fn complete_frame(mut bytes: Vec<u8>, limit: usize)
    -> (out: Result<Option<Vec<u8>>, &'static str>)
    ensures match out {
        Ok(None) => bytes@.len() == 0,
        Ok(Some(payload)) => bytes@.len() > 0 && bytes@.last() == 10
            && bytes@.len() - 1 <= limit && payload@ == bytes@.drop_last(),
        Err(error) => bytes@.len() > 0 && (bytes@.last() != 10 || bytes@.len() - 1 > limit)
            && error@ == "E_PROTOCOL: invalid or oversized Git facts frame"@,
    },
{
    match bytes.pop() {
        None => Ok(None),
        Some(10) if bytes.len() <= limit => Ok(Some(bytes)),
        _ => Err("E_PROTOCOL: invalid or oversized Git facts frame"),
    }
}

pub(crate) fn require_checkout_head(observed: &str, endpoint: &str) -> (out: Result<(), &'static str>)
    ensures out == if observed@ == endpoint@ { Ok::<(), &str>(()) }
        else { Err::<(), &str>("E_SNAPSHOT_IDENTITY: capture requires the explicit checked-out commit") },
{
    if identifiers::equal_text(observed, endpoint) { Ok(()) }
    else { Err("E_SNAPSHOT_IDENTITY: capture requires the explicit checked-out commit") }
}

pub(crate) fn require_checkout_config(current: &[u8], committed: &[u8]) -> (out: Result<(), &'static str>)
    ensures out == if current@ == committed@ { Ok::<(), &str>(()) }
        else { Err::<(), &str>("E_SNAPSHOT_IDENTITY: config differs from the fixed commit") },
{
    if identifiers::equal_bytes(current, committed) { Ok(()) }
    else { Err("E_SNAPSHOT_IDENTITY: config differs from the fixed commit") }
}
}

#[cfg(not(verus_keep_ghost))]
#[path = "git_facts_output.rs"]
mod output;
#[cfg(not(verus_keep_ghost))]
use crate::{facts, verified_shallow_reads, wire};
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeMap,
    fs,
    io::{BufRead, Read, Write},
    path::{Path, PathBuf},
};

/// Count commits reachable from include and absent from exclude using a single
/// invocation of the session's Git reader. The reader owns the process receipt.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 32c3592c9e1b85c8801385c374c0bd5ad04393b7d47480de3948c79ed860a0f0 Parse the Git reader's bounded decimal result with count_digits and native u64 conversion.
pub fn reachable_difference_count(
    include: &str,
    exclude: &str,
    git: impl FnOnce(&[&str]) -> Result<Vec<u8>, String>,
) -> Result<u64, String> {
    facts::full_oid(include)?;
    facts::full_oid(exclude)?;
    let output = facts::utf8(git(&["rev-list", "--count", include, "--not", exclude])?)?;
    output
        .strip_suffix('\n')
        .filter(|s| count_digits(s.as_bytes()))
        .and_then(|s| s.parse::<u64>().ok())
        .ok_or_else(|| "invalid Git revision count".into())
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(tag = "mode", rename_all = "kebab-case", deny_unknown_fields)]
enum Open {
    History,
    Scoped {
        config: Option<String>,
        base: Option<String>,
        candidate: String,
    },
    PreparedCollection {
        config: String,
        base: String,
        candidate: String,
        context: PathBuf,
        scope: crate::units::Scope,
        judge: String,
    },
    Config {
        config: String,
        #[serde(default)]
        observe_failure: bool,
        base: String,
        candidate: String,
    },
    Observed {
        config: String,
        base: Option<String>,
        candidate: String,
        observations: Value,
    },
    Request {
        request: Box<wire::Request>,
    },
}
#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(rename_all = "lowercase")]
enum Endpoint {
    Base,
    Candidate,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(tag = "op", rename_all = "kebab-case", deny_unknown_fields)]
enum Operation {
    PrepareOutputBinding {
        methods: Vec<output::Method>,
        registry: Value,
    },
    BindOperationOutput {
        state: String,
        operation: String,
        original: Option<output::Original>,
    },
    VerifyTree {
        endpoint: Endpoint,
    },
    VerifyCommit {
        commit: String,
    },
    CheckBranchName {
        branch: String,
    },
    Ancestors {
        commit: String,
    },
    ReachableDifferenceCount {
        include: String,
        exclude: String,
    },
    ShallowBoundaries,
    Delta,
    CheckoutRoot,
    CandidateInventory,
    TreeEntries {
        endpoint: Endpoint,
        #[serde(default)]
        retain_output_modes: bool,
    },
    FilemapAt {
        endpoint: Endpoint,
        path: String,
    },
    RegistryAt {
        endpoint: Endpoint,
        config: String,
    },
    BlobBatch {
        endpoint: Endpoint,
        paths: Vec<String>,
    },
    RegistrySnapshot {
        endpoint: Endpoint,
    },
    UnitRegistrySnapshot {
        endpoint: Endpoint,
        source_selection: Value,
        source_binding: Value,
    },
    CheckedOutSnapshot {
        endpoint: Endpoint,
    },
    CheckoutExcluding {
        artifacts: Vec<String>,
    },
    JsonBlob {
        endpoint: Endpoint,
        path: String,
    },
    Observation,
    VerifyConfig {
        candidate: String,
    },
    Head,
    CommitAvailable {
        commit: String,
    },
    FetchCommit {
        commit: String,
        shallow: bool,
    },
    ResolveCommit {
        commit: String,
    },
    CheckReference {
        reference: String,
    },
    RemoteReference {
        reference: String,
    },
    ChangedPaths {
        base: Option<String>,
        candidate: String,
    },
    Parents {
        commit: String,
    },
    ShowText {
        commit: String,
        path: String,
    },
    BlobBytes {
        commit: String,
        path: String,
    },
}
#[cfg(not(verus_keep_ghost))]
struct Session {
    root: PathBuf,
    config: String,
    base: Option<String>,
    candidate: String,
    reader: facts::Reader,
    shallow_reads: Vec<Value>,
    candidate_modes: Option<BTreeMap<String, String>>,
    output_binding: Option<output::Binding>,
    collection: Option<(
        crate::retained_artifacts::retention::ReadScope,
        crate::full::CollectionSnapshot,
    )>,
}
#[cfg(not(verus_keep_ghost))]
impl Session {
    // verus-boundary e57161e4817ec3e74ba2b17c9a0e875897a19ae3c3e734a998839fa12a630db0 Decode the session mode and construct bound readers via use_observed with native lease and snapshot handles.
    fn open(cwd: &Path, open: Open) -> Result<(Self, Value), String> {
        let mut header = json!({});
        let mut collection = None;
        let (root, config, base, candidate, reader) = match open {
            Open::History => (
                cwd.to_owned(),
                String::new(),
                None,
                String::new(),
                facts::Reader::legacy(),
            ),
            Open::Config {
                config,
                observe_failure,
                base,
                candidate,
            } => {
                facts::full_oid(&base)?;
                facts::full_oid(&candidate)?;
                let reader = use_observed(
                    observe_failure,
                    || {
                        facts::Reader::for_config_observed(cwd, &config).map_err(|e| {
                            json!({"message":e.message,"git_facts":e.observation}).to_string()
                        })
                    },
                    || facts::Reader::for_config(cwd, &config),
                )?;
                (cwd.to_owned(), config, Some(base), candidate, reader)
            }
            Open::Scoped {
                config,
                base,
                candidate,
            } => {
                if let Some(base) = &base {
                    facts::full_oid(base)?;
                }
                facts::full_oid(&candidate)?;
                let reader = match &config {
                    Some(path) => facts::Reader::for_config_observed(cwd, path).map_err(|e| {
                        json!({"message":e.message,"git_facts":e.observation}).to_string()
                    })?,
                    None => facts::Reader::legacy(),
                };
                (
                    cwd.to_owned(),
                    config.unwrap_or_default(),
                    base,
                    candidate,
                    reader,
                )
            }
            Open::PreparedCollection {
                config,
                base,
                candidate,
                context,
                scope,
                judge,
            } => {
                if !matches!(scope, crate::units::Scope::Collect { .. }) {
                    return Err("collection scope required".into());
                }
                facts::full_oid(&base)?;
                facts::full_oid(&candidate)?;
                crate::units::id(&judge)?;
                let lease = crate::retained_artifacts::retention::read_scope(cwd)?;
                let mut temporary = None;
                let (mut request, _, reader, profile) = crate::full::prepare_request_with_snapshot(
                    cwd,
                    &config,
                    &base,
                    &candidate,
                    &context,
                    Value::Null,
                    Some(scope),
                    None,
                    Some(&mut temporary),
                )?;
                collection = Some((lease, temporary.ok_or("missing collection baseline")?));
                request.judge_id = judge;
                request.seal()?;
                header["request"] = json!(request);
                header["config"] = profile;
                (cwd.to_owned(), config, Some(base), candidate, reader)
            }
            Open::Observed {
                config,
                base,
                candidate,
                observations,
            } => {
                if let Some(base) = &base {
                    facts::full_oid(base)?;
                }
                facts::full_oid(&candidate)?;
                let reader =
                    facts::Reader::from_observations(cwd, &config, &candidate, &observations)?;
                (cwd.to_owned(), config, base, candidate, reader)
            }
            Open::Request { request } => {
                let reader = facts::Reader::for_request(&request)?;
                (
                    request.candidate.root,
                    request.config_path,
                    Some(request.base.commit),
                    request.candidate.commit,
                    reader,
                )
            }
        };
        header["bound"] = json!(reader.is_bound());
        Ok((
            Self {
                root,
                config,
                base,
                candidate,
                reader,
                shallow_reads: Vec::new(),
                candidate_modes: None,
                output_binding: None,
                collection,
            },
            header,
        ))
    }
    // verus-boundary c8010b5db15c7fa7581024033e78982507ed7e911326af073bd81cc58ad67ed2 Borrow the selected revision via endpoint_commit.
    fn commit(&self, endpoint: Endpoint) -> Result<&str, String> {
        endpoint_commit(
            self.base.as_deref(),
            &self.candidate,
            matches!(endpoint, Endpoint::Base),
        )
        .map_err(Into::into)
    }
    // verus-boundary ac3c67fa5a562a36a8914cb5d92e1c2369f996ff1ca0d74828c3277bef20e54f Supply live checkout and configuration observations to snapshot_read.
    fn snapshot(&self, endpoint: Endpoint, checked_out: bool) -> Result<Value, String> {
        let commit = self.commit(endpoint)?;
        snapshot_read(
            checked_out,
            || {
                self.reader.verify_config(&self.root, commit)?;
                self.reader.verify_oid(&self.root, commit)?;
                let head = facts::utf8(self.reader.git(&self.root, &["rev-parse", "HEAD"])?)?;
                require_checkout_head(head.trim(), commit).map_err(String::from)
            },
            || {
                let path = crate::no_symlink_parents(&self.root, &self.config)?;
                let bytes = self.reader.blob(&self.root, commit, &self.config)?;
                let current = fs::read(path).map_err(|error| error.to_string())?;
                require_checkout_config(&current, &bytes).map_err(String::from)
            },
            || self.registry_at(commit, &self.config),
        )
    }
    // verus-boundary 1b8b46157832a512d341856339f319f0e6cc68d1730646330af1d6e30d76947b Read a fixed registry snapshot using the native Git reader.
    fn registry_at(&self, commit: &str, config: &str) -> Result<Value, String> {
        crate::relative_path(config)?;
        let snap = self.reader.registry_snapshot(&self.root, commit, config)?;
        Self::snapshot_response(snap)
    }
    // verus-boundary 48380fcafb1e9e507fd4edb9eaa2cc824103605c791ada681030fc55d2c620be Attach the effective path and selection to serialized snapshot documents.
    fn snapshot_response(snap: facts::RegistrySnapshot) -> Result<Value, String> {
        let mut response = Self::snapshot_documents(snap.bytes, snap.values)?;
        response["effective_path"] = json!(snap.effective_path);
        response["selection"] = json!(snap.selection);
        Ok(response)
    }
    // verus-boundary d82448ed53b37a7864f65909d472b1f4503c69f214f52e927bd5d503511fe7eb Convert the original registry byte map to UTF-8 JSON.
    fn snapshot_documents(
        bytes: BTreeMap<String, Vec<u8>>,
        values: BTreeMap<String, Value>,
    ) -> Result<Value, String> {
        let originals = bytes
            .into_iter()
            .map(|(path, bytes)| String::from_utf8(bytes).map(|text| (path, text)))
            .collect::<Result<BTreeMap<_, _>, _>>()
            .map_err(|error| error.to_string())?;
        Ok(json!({"values": values, "originals": originals}))
    }
    // verus-boundary 45f1776af7dc824c178f8499ebb1f7a095181a02ffa8c04c2894421657cead53 Dispatch decoded operations to Git and JSON with session_allowed, output_sources, retain_modes, unit_reader and changed_inventory.
    fn execute(&mut self, op: Operation) -> Result<Value, String> {
        let access = match &op {
            Operation::VerifyCommit { .. } => Access::Commit,
            Operation::BlobBytes { .. } => Access::Blob,
            Operation::Ancestors { .. } => Access::Ancestors,
            Operation::ReachableDifferenceCount { .. } => Access::Count,
            Operation::ShallowBoundaries => Access::Shallow,
            Operation::CheckBranchName { .. } => Access::Branch,
            Operation::Observation => Access::Observation,
            _ => Access::Configured,
        };
        if !session_allowed(!self.candidate.is_empty(), access) {
            return Err("E_PROTOCOL: no configured history endpoints".into());
        }
        match op {
            Operation::PrepareOutputBinding { methods, registry } => {
                self.output_binding = Some(output::Binding::new(methods, registry));
                Ok(Value::Null)
            }
            Operation::BindOperationOutput {
                state,
                operation,
                original,
            } => {
                let (binding, modes) =
                    output_sources(self.output_binding.as_ref(), self.candidate_modes.as_ref())?;
                binding.check(
                    &state,
                    &operation,
                    original,
                    &output::Candidate {
                        reader: &self.reader,
                        root: &self.root,
                        commit: &self.candidate,
                        modes,
                    },
                )?;
                Ok(Value::Null)
            }
            Operation::TreeEntries {
                endpoint,
                retain_output_modes,
            } => {
                let retain_output_modes =
                    retain_modes(retain_output_modes, matches!(endpoint, Endpoint::Candidate))?;
                let tree = self.reader.tree(&self.root, self.commit(endpoint)?)?;
                if retain_output_modes {
                    self.candidate_modes = Some(
                        tree.iter()
                            .map(|(path, entry)| (path.text.clone(), entry.mode.clone()))
                            .collect(),
                    );
                }
                let entries: BTreeMap<_, _> = tree
                    .into_iter()
                    .map(|(path, entry)| {
                        (
                            path.text,
                            json!({"mode":entry.mode,"kind":entry.kind,"oid":entry.oid}),
                        )
                    })
                    .collect();
                Ok(json!(entries))
            }
            Operation::FilemapAt { endpoint, path } => {
                let snap =
                    self.reader
                        .filemap_snapshot(&self.root, self.commit(endpoint)?, &path)?;
                Self::snapshot_documents(snap.bytes, snap.values)
            }
            Operation::RegistryAt { endpoint, config } => {
                self.registry_at(self.commit(endpoint)?, &config)
            }
            Operation::BlobBatch { endpoint, paths } => {
                for path in &paths {
                    crate::relative_path(path)?;
                }
                Ok(json!(self.reader.blobs(
                    &self.root,
                    self.commit(endpoint)?,
                    &paths
                )?))
            }
            Operation::RegistrySnapshot { endpoint } => self.snapshot(endpoint, false),
            Operation::UnitRegistrySnapshot {
                endpoint,
                source_selection,
                source_binding,
            } => {
                if !unit_reader(!self.config.is_empty(), || self.reader.is_bound()) {
                    return Err("unit registry requires a bound Git facts reader".into());
                }
                let bytes = self
                    .reader
                    .blob(&self.root, &self.candidate, &self.config)?;
                let target = crate::facts_configs::unit_target(
                    &self.config,
                    &bytes,
                    &source_selection,
                    &source_binding,
                )?;
                resolve_previous(matches!(endpoint, Endpoint::Base), || {
                    crate::facts_configs::resolve_target(
                        &self.config,
                        bytes,
                        Some(target),
                        |path| self.reader.blob(&self.root, &self.candidate, path),
                    )
                    .map(|_| ())
                })?;
                let snap = self.reader.registry_snapshot_for(
                    &self.root,
                    self.commit(endpoint)?,
                    &self.config,
                    Some(target),
                )?;
                Self::snapshot_response(snap)
            }
            Operation::CheckedOutSnapshot { endpoint } => self.snapshot(endpoint, true),
            Operation::CheckoutExcluding { artifacts } => {
                let paths: Vec<_> = artifacts.iter().map(String::as_str).collect();
                let checkout =
                    self.reader
                        .checkout_excluding(&self.root, &self.candidate, &paths)?;
                serde_json::to_value(checkout).map_err(|e| e.to_string())
            }
            Operation::VerifyTree { endpoint } => Ok(self
                .reader
                .verify_oid(&self.root, self.commit(endpoint)?)?
                .into()),
            Operation::VerifyCommit { commit } => {
                Ok(self.reader.verify_oid(&self.root, &commit)?.into())
            }
            Operation::CheckBranchName { branch } => {
                let reference = format!("refs/heads/{branch}");
                self.reader
                    .git(&self.root, &["check-ref-format", &reference])?;
                Ok(Value::Null)
            }
            Operation::Ancestors { commit } => {
                facts::full_oid(&commit)?;
                let list = facts::utf8(self.reader.git(&self.root, &["rev-list", &commit])?)?;
                Ok(json!(list.lines().collect::<Vec<_>>()))
            }
            Operation::ReachableDifferenceCount { include, exclude } => {
                let count = reachable_difference_count(&include, &exclude, |args| {
                    self.reader.git(&self.root, args)
                })?;
                Ok(json!(count))
            }
            Operation::ShallowBoundaries => {
                let path = facts::utf8(
                    self.reader
                        .git(&self.root, &["rev-parse", "--git-path", "shallow"])?,
                )?;
                let path = self.root.join(path.trim());
                let read = fs::read_to_string(&path)
                    .map(|text| json!(text.lines().collect::<Vec<_>>()))
                    .map_err(|error| {
                        (
                            error.kind() == std::io::ErrorKind::NotFound,
                            format!("E_HISTORY_MISSING: {error}"),
                        )
                    });
                verified_shallow_reads::observe_shallow_file(
                    &mut self.shallow_reads,
                    self.reader.is_bound(),
                    read,
                    json!([]),
                    |state, response| json!({"path": path, "state": state, "response": response}),
                )
            }
            Operation::CheckoutRoot => {
                let top = facts::utf8(
                    self.reader
                        .git(&self.root, &["rev-parse", "--show-toplevel"])?,
                )?;
                let path = fs::canonicalize(top.trim()).map_err(|error| error.to_string())?;
                serde_json::to_value(path).map_err(|error| error.to_string())
            }
            Operation::CandidateInventory => {
                let before = self
                    .base
                    .as_ref()
                    .map(|oid| self.reader.tree(&self.root, oid))
                    .transpose()?;
                let after = self.reader.tree(&self.root, &self.candidate)?;
                let delta = before.map(|tree| facts::delta(&tree, &after));
                let entries: BTreeMap<_, _> = after
                    .into_iter()
                    .map(|(path, entry)| (path.text, json!({"mode":entry.mode,"kind":entry.kind})))
                    .collect();
                Ok(json!({"entries":entries,"delta":delta}))
            }
            Operation::Delta => {
                let before = self.reader.tree(&self.root, self.commit(Endpoint::Base)?)?;
                let after = self.reader.tree(&self.root, &self.candidate)?;
                Ok(json!(facts::delta(&before, &after)))
            }
            Operation::JsonBlob { endpoint, path } => {
                crate::relative_path(&path)?;
                let bytes = self
                    .reader
                    .blob(&self.root, self.commit(endpoint)?, &path)?;
                crate::json(&bytes).map_err(|error| format!("E_SEMANTIC_INPUT: {path}: {error}"))
            }
            Operation::Observation => {
                let mut observed = self.reader.observation();
                if let Some(records) =
                    verified_shallow_reads::observed_shallow_reads(&self.shallow_reads)
                {
                    observed["shallow_reads"] = json!(records);
                }
                Ok(observed)
            }
            Operation::VerifyConfig { candidate } => {
                facts::full_oid(&candidate)?;
                self.reader.verify_config(&self.root, &candidate)?;
                Ok(Value::Null)
            }
            Operation::Head => Ok(json!(facts::utf8(
                self.reader.git(&self.root, &["rev-parse", "HEAD"])?
            )?)),
            Operation::CommitAvailable { commit } => {
                Ok(json!(self.reader.commit_available(&self.root, &commit)?))
            }
            Operation::FetchCommit { commit, shallow } => {
                facts::full_oid(&commit)?;
                let args = fetch_args(&commit, shallow);
                Ok(json!(facts::utf8(self.reader.git(&self.root, &args)?)?))
            }
            Operation::ResolveCommit { commit } => {
                facts::full_oid(&commit)?;
                Ok(json!(facts::utf8(self.reader.git(
                    &self.root,
                    &["rev-parse", &format!("{commit}^{{commit}}")]
                )?)?))
            }
            Operation::CheckReference { reference } => {
                self.reader
                    .git(&self.root, &["check-ref-format", &reference])?;
                Ok(Value::Null)
            }
            Operation::RemoteReference { reference } => Ok(json!(facts::utf8(
                self.reader
                    .git(&self.root, &["ls-remote", "--refs", "origin", &reference])?
            )?)),
            Operation::ChangedPaths { base, candidate } => {
                let after = self.reader.tree(&self.root, &candidate)?;
                let paths: Vec<_> = changed_inventory(
                    base,
                    |base| -> Result<_, String> {
                        Ok(facts::delta(&self.reader.tree(&self.root, &base)?, &after)
                            .into_iter()
                            .map(|d| d.path)
                            .collect())
                    },
                    || after.keys().map(|p| p.text.clone()).collect(),
                )?;
                Ok(json!(paths))
            }
            Operation::Parents { commit } => Ok(json!(self.reader.parents(&self.root, &commit)?)),
            Operation::ShowText { commit, path } => {
                facts::full_oid(&commit)?;
                crate::relative_path(&path)?;
                let bytes = self
                    .reader
                    .git(&self.root, &["show", &format!("{commit}:{path}")])?;
                Ok(json!(
                    String::from_utf8(bytes).map_err(|_| "git output not UTF-8")?
                ))
            }
            Operation::BlobBytes { commit, path } => {
                facts::full_oid(&commit)?;
                crate::relative_path(&path)?;
                Ok(json!(self.reader.blob(&self.root, &commit, &path)?))
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 44db898e3ec8b80f6e2459283f4f72f12d5e4b7ed8b86e8ba80ac154974a132a Read a bounded line from BufRead for complete_frame.
fn frame(reader: &mut impl BufRead) -> Result<Option<Vec<u8>>, String> {
    let mut data = Vec::new();
    reader
        .take(FRAME_LIMIT as u64 + 2)
        .read_until(b'\n', &mut data)
        .map_err(|e| e.to_string())?;
    complete_frame(data, FRAME_LIMIT).map_err(Into::into)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 1d2294e5f96de59dd61381a6fb224cf1527fb1c3d0f458253eced64b8eb5a18a Write and flush a serialized Git session reply.
fn reply(output: &mut impl Write, result: Result<Value, String>) -> Result<(), String> {
    serde_json::to_writer(&mut *output, &result).map_err(|e| e.to_string())?;
    output
        .write_all(b"\n")
        .and_then(|_| output.flush())
        .map_err(|e| e.to_string())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 4e1a2fbafae57650cc2571cacd1ce37b318dc390fd67d2ef09d2a3912ed02457 Read and write framed messages and release the retained collection lease at EOF.
pub fn serve(cwd: &Path, mut input: impl BufRead, mut out: impl Write) -> Result<(), String> {
    let first = frame(&mut input)?.ok_or("E_PROTOCOL: missing Git facts session header")?;
    let (mut session, header) =
        match crate::decode(&first).and_then(|open| Session::open(cwd, open)) {
            Ok(session) => session,
            Err(error) => return reply(&mut out, Err(error)),
        };
    reply(&mut out, Ok(header))?;
    while let Some(line) = frame(&mut input)? {
        let result = crate::decode(&line).and_then(|op| session.execute(op));
        reply(&mut out, result)?;
    }
    if let Some((_lease, mut temporary)) = session.collection {
        temporary.close()?;
    }
    Ok(())
}
