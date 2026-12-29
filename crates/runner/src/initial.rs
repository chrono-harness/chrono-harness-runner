//! Explicit single-endpoint inventory transport. It never constructs a DELTA base.
#[cfg(verus_keep_ghost)]
use crate::identifiers;
#[cfg(not(verus_keep_ghost))]
use crate::verified_identifiers as identifiers;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// Each position contributes its own ID exactly once on failure and nothing on success.
#[verifier::prophetic]
pub(crate) open spec fn blocked_prefix<F: Fn(&String) -> bool>(
    ids: Seq<String>, passed: F, n: int, blocked: Seq<&String>,
) -> bool
    decreases n,
{
    if n <= 0 { blocked.len() == 0 } else {
        let id = &ids[n - 1];
        (passed.ensures((id,), true) && blocked_prefix(ids, passed, n - 1, blocked)) ||
        (passed.ensures((id,), false) && blocked.len() > 0 && blocked.last() == id &&
            blocked_prefix(ids, passed, n - 1, blocked.drop_last()))
    }
}

/// Preserve the order of missing or failed prerequisites for the blocked record.
pub(crate) fn blocked_by<'a,F>(ids: &'a [String], passed: F) -> (blocked: Vec<&'a String>)
    where F: Fn(&String) -> bool,
    requires forall|i: int| 0 <= i < ids.len() ==> passed.requires((&(#[trigger] ids@[i]),)),
    ensures blocked.len() <= ids.len(),
        blocked_prefix(ids@, passed, ids.len() as int, blocked@),
        forall|i: int| 0 <= i < ids.len() ==>
            passed.ensures((&(#[trigger] ids@[i]),), true)
                || (passed.ensures((&ids@[i],), false) && blocked@.contains(&ids@[i])),
        forall|j: int| 0 <= j < blocked.len() ==>
            ids@.contains(*#[trigger] blocked@[j]) && passed.ensures((blocked@[j],), false),
{
    let mut blocked = Vec::new();
    let mut i = 0;
    while i < ids.len()
        invariant i <= ids.len(), blocked.len() <= i,
            blocked_prefix(ids@, passed, i as int, blocked@),
            forall|j: int| 0 <= j < ids.len() ==> passed.requires((&(#[trigger] ids@[j]),)),
            forall|j: int| 0 <= j < i ==> passed.ensures((&(#[trigger] ids@[j]),), true)
                || (passed.ensures((&ids@[j],), false) && blocked@.contains(&ids@[j])),
            forall|j: int| 0 <= j < blocked.len() ==>
                ids@.contains(*#[trigger] blocked@[j]) && passed.ensures((blocked@[j],), false),
        decreases ids.len() - i,
    {
        if !passed(&ids[i]) {
            assert(ids@.contains(ids@[i as int]));
            let ghost before = blocked@;
            blocked.push(&ids[i]);
            proof {
                assert(blocked@[before.len() as int] == &ids@[i as int]);
                assert(blocked@.drop_last() =~= before);
                assert(blocked@.contains(&ids@[i as int]));
                assert forall|j: int| 0 <= j < i && before.contains(&(#[trigger] ids@[j]))
                    implies blocked@.contains(&ids@[j]) by {
                    let p = choose|p: int| 0 <= p < before.len() && before[p] == &ids@[j];
                    assert(blocked@[p] == &ids@[j]);
                }
            }
        }
        assert(blocked_prefix(ids@, passed, i + 1, blocked@));
        i += 1;
    }
    blocked
}

pub(crate) fn report_directory<E,F>(canonical: bool, load: F) -> (out: Result<String,E>)
    where F: FnOnce() -> Result<Option<String>,E>,
    requires canonical ==> load.requires(()),
    ensures match out {
        Err(error) => canonical && load.ensures((), Err(error)),
        Ok(dir) => (canonical && load.ensures((), Ok(Some(dir))))
            || (dir@ == ".chrono-harness/state/"@ && (!canonical || load.ensures((), Ok(None)))),
    },
{
    if canonical {
        if let Some(dir) = load()? { return Ok(dir); }
    }
    Ok(".chrono-harness/state/".to_string())
}

pub(crate) fn publish_once<R,W>(exists: bool, expected: &[u8], read: R, write: W)
    -> (out: Result<(),String>)
    where R: FnOnce() -> Result<Vec<u8>,String>, W: FnOnce() -> Result<(),String>,
    requires exists ==> read.requires(()), !exists ==> write.requires(()),
    ensures if !exists { write.ensures((), out) } else {
        (out is Err && read.ensures((), Err(out->Err_0)))
            || exists|bytes: Vec<u8>| #[trigger] read.ensures((), Ok(bytes)) &&
                (if bytes@ == expected@ { out is Ok }
                    else { out is Err && out->Err_0@ == "initial report identity collision"@ })
    },
{
    if !exists { return write(); }
    let bytes = read()?;
    if identifiers::equal_bytes(bytes.as_slice(), expected) { Ok(()) }
    else { Err("initial report identity collision".to_string()) }
}

pub(crate) fn profile_limits(schema: &str, expected: &str, local: bool, timeout: u64, bound: usize)
    -> (ok: bool)
    ensures ok == (schema@ == expected@ && local && timeout > 0 && 1 <= bound <= 67108864),
{
    identifiers::equal_text(schema, expected) && local && timeout != 0 && bound != 0
        && bound <= 64 * 1024 * 1024
}

pub(crate) fn initial_identity<E,F>(valid: bool, recorded: &String, compute: F)
    -> (result: Result<bool,E>)
    where F: FnOnce() -> Result<String,E>,
    requires valid ==> compute.requires(()),
    ensures if !valid { result == Ok::<bool,E>(false) } else {
        match result {
            Err(e) => compute.ensures((), Err(e)),
            Ok(ok) => exists|s: String| #[trigger] compute.ensures((), Ok(s)) && ok == (s@ == recorded@),
        }
    },
{
    Ok(valid && *recorded == compute()?)
}

pub(crate) fn binding_allowed(id: &str, judge: &str, selector: &str, modes: &[String], args: &[String])
    -> (ok: bool)
    ensures ok == (id@ == judge@ && selector@ == "every-initial"@ && modes.len() == 1
        && modes@[0]@ == "inventory"@
        && forall|i: int| 0 <= i < args.len() ==> #[trigger] args@[i]@ != "{base}"@),
{
    if !identifiers::equal_text(id, judge) || !str::eq(selector, "every-initial")
        || modes.len() != 1 || !str::eq(modes[0].as_str(), "inventory") {
        return false;
    }
    let mut i = 0;
    while i < args.len()
        invariant i <= args.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] args@[j]@ != "{base}"@,
        decreases args.len() - i,
    {
        if str::eq(args[i].as_str(), "{base}") { return false; }
        i += 1;
    }
    true
}

pub(crate) fn candidate_arg(arg: &String, oid: &String) -> (out: String)
    ensures out@ == (if arg@ == "{candidate}"@ { oid@ } else { arg@ }),
{
    if str::eq(arg.as_str(), "{candidate}") { oid.clone() } else { arg.clone() }
}

pub(crate) fn initial_response<T,E,F>(failed: Option<E>, decode: F) -> (out: Result<T,E>)
    where F: FnOnce() -> Result<T,E>,
    requires failed is None ==> decode.requires(()),
    ensures match failed {
        Some(e) => out == Err::<T,E>(e),
        None => decode.ensures((), out),
    },
{
    match failed { Some(e) => Err(e), None => decode() }
}

pub(crate) fn failure_state(executed: bool) -> (label: &'static str)
    ensures label@ == (if executed { "executed"@ } else { "error"@ }),
{
    if executed { "executed" } else { "error" }
}

pub(crate) fn check_initial_profile(actual: &[u8], committed: &[u8]) -> (out: Result<(), &'static str>)
    ensures out == if actual@ == committed@ { Ok::<(), &str>(()) }
        else { Err::<(), &str>("initial profile differs from candidate") },
{
    if identifiers::equal_bytes(actual, committed) { Ok(()) }
    else { Err("initial profile differs from candidate") }
}

pub(crate) fn require_parentless(parents: usize) -> (out: Result<(), &'static str>)
    ensures out == if parents == 0 { Ok::<(), &str>(()) }
        else { Err::<(), &str>("initial inventory requires parentless commit") },
{
    if parents == 0 { Ok(()) } else { Err("initial inventory requires parentless commit") }
}

/// The runner's existing WireStatus contract maps pass/warn to 0, fail to 1 and error to 2.
pub(crate) fn inventory_status(exit: i32) -> (label: &'static str)
    ensures label == if exit == 0 { "complete" } else if exit == 1 { "failed" } else { "error" },
{
    match exit { 0 => "complete", 1 => "failed", _ => "error" }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::{
    ProcessResult, decode, facts, full, no_symlink_parents, sha256,
    wire::{self, Binding, Checkout, Endpoint, Executable, Response, Status, TransportFailure},
};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json as value};
#[cfg(not(verus_keep_ghost))]
use std::{collections::BTreeMap, fs, path::Path};

#[cfg(not(verus_keep_ghost))]
pub const PROFILE: &str = "chrono-initial-check/v2";
#[cfg(not(verus_keep_ghost))]
pub const PROTOCOL: &str = "chrono-initial-judge/v1";

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Profile {
    pub schema: String,
    pub host_config: String,
    pub judges: Vec<Binding>,
    pub timeout_seconds: u64,
    pub stdout_limit_bytes: usize,
}
#[cfg(not(verus_keep_ghost))]
impl Profile {
    // verus-boundary 4b724f83b63f47e3f78483ddf010a62d9d88ce9b563b07a8da7edd138dc65c85 Discard only the validated native binding list for callers requesting validation alone.
    pub fn validate(&self) -> Result<(), String> {
        self.scheduled().map(drop)
    }

    // verus-boundary e8894d6159915ad02d60845c5ba8a405079b00e6c92aea15ac061ab06afb265e Supply profile values to profile_limits, path validation and schedule_mode, returning the checked inventory order.
    fn scheduled(&self) -> Result<Vec<Binding>, String> {
        crate::relative_path(&self.host_config)?;
        if !profile_limits(
            &self.schema,
            PROFILE,
            self.host_config.starts_with(".chrono-harness/"),
            self.timeout_seconds,
            self.stdout_limit_bytes,
        ) {
            return Err("invalid initial profile/config/limits".into());
        }
        for binding in &self.judges {
            crate::relative_path(&binding.executable)?;
        }
        full::schedule_mode(&self.judges, "every-initial", "inventory")
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Request {
    pub protocol: String,
    pub request_id: String,
    pub judge_id: String,
    pub mode: String,
    pub candidate: Endpoint,
    pub profile_path: String,
    pub profile_sha256: String,
    pub config_path: String,
    pub registry_digest: String,
    pub checkout: Checkout,
    pub runner: Executable,
    pub observations: Value,
    pub prior_results: Vec<Response>,
}
#[cfg(not(verus_keep_ghost))]
impl Request {
    // verus-boundary 14298e86cdf8441b8b717d011e5462fecad927752779e024ddc40a88ee40bde1 Serialize the request projection and digest it without request_id.
    fn identity(&self) -> Result<String, String> {
        let mut v = serde_json::to_value(self).map_err(|e| e.to_string())?;
        v.as_object_mut()
            .ok_or("request object")?
            .remove("request_id");
        wire::digest(&v)
    }
    // verus-boundary eda4279401fb6283d22a0225cc5769d9e9b508992ca55900d4c1fd5c102f6f11 Store the computed request digest.
    pub fn seal(&mut self) -> Result<(), String> {
        self.request_id = self.identity()?;
        Ok(())
    }
    // verus-boundary 4c07b0a6667bf62debe559fd889e23441f4324f6328450ddc9f0570cc9289c45 Pass header validity and the serialized digest callback to initial_identity.
    pub fn validate(&self) -> Result<(), String> {
        if !initial_identity(
            crate::verified_identifiers::valid_request_header(
                self.protocol.as_str(),
                self.mode.as_str(),
                self.judge_id.as_str(),
                PROTOCOL,
                "inventory",
            ),
            &self.request_id,
            || self.identity(),
        )? {
            return Err("E_PROTOCOL: initial request identity/mode".into());
        }
        Ok(())
    }
    // verus-boundary db17e08d3505e031d89fbbe0486970f158fae237dad8a894c9d922b494cb9df3 Copy the request identifiers into the native response envelope.
    pub fn response(&self, status: Status) -> Response {
        Response {
            protocol: PROTOCOL.into(),
            request_id: self.request_id.clone(),
            judge_id: self.judge_id.clone(),
            status,
            findings: vec![],
            evidence: vec![],
            outputs: BTreeMap::new(),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8b403864e62fbd78ebd9d3a8ce47789f4f9a601a528c0bf2057002fed7b8c56c Bind the process transport to binding_allowed, candidate_arg and initial_response.
pub fn invoke(
    req: &Request,
    b: &Binding,
    env: &BTreeMap<String, String>,
    timeout: u64,
    limit: usize,
) -> Result<(Response, ProcessResult), TransportFailure> {
    req.validate()?;
    if !binding_allowed(&b.id, &req.judge_id, &b.selector, &b.modes, &b.argv) {
        return Err("E_PROTOCOL: initial binding identity/base placeholder".into());
    }
    let args = b
        .argv
        .iter()
        .map(|arg| candidate_arg(arg, &req.candidate.commit))
        .collect();
    let p = wire::run_judge(
        &req.candidate.root,
        b,
        env,
        timeout,
        limit,
        args,
        &wire::canonical(req)?,
    )?;
    let response = initial_response(p.failure.clone(), || {
        decode::<Response>(&p.stdout_bytes)
            .map_err(|message| format!("E_PROTOCOL: {message}"))
            .and_then(|r| {
                wire::validate_response_at(
                    &req.candidate.root,
                    PROTOCOL,
                    &req.request_id,
                    &req.judge_id,
                    &r,
                    p.exit_code,
                    None,
                    req,
                )?;
                Ok(r)
            })
    });
    match response {
        Ok(r) => Ok((r, p)),
        Err(message) => Err(TransportFailure::with_process(message, p)),
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary cfd13be6b7f1f92a5c4c58e6005a4f4b27956cea871e548b72aaf9dbf85f8d93 Supply Git state, environment and scheduled process observations to blocked_by, report_directory and publish_once.
pub fn check(
    root: &Path,
    profile_path: &str,
    candidate: &str,
    entry: Value,
) -> Result<(u8, String), String> {
    let bytes = fs::read(no_symlink_parents(root, profile_path)?).map_err(|e| e.to_string())?;
    let profile: Profile = decode(&bytes)?;
    let ordered = profile.scheduled()?;
    let reader = facts::Reader::for_config(root, &profile.host_config)?;
    reader.verify_config(root, candidate)?;
    let tree = reader.verify_oid(root, candidate)?;
    let committed_profile = reader.blob(root, candidate, profile_path)?;
    check_initial_profile(&bytes, &committed_profile)?;
    require_parentless(reader.parents(root, candidate)?.len())?;
    let registries = reader.registry_values(root, candidate, &profile.host_config)?;
    let identity = facts::registry_identity(&registries, &profile.host_config)?;
    let cfg = registries
        .get(&identity.effective_path)
        .ok_or("missing effective initial configuration")?;
    if cfg["canonical_check"].get("profile").is_some() {
        crate::prepared::validate_binding(
            root,
            cfg,
            profile_path,
            None,
            candidate,
            true,
            &None,
            None,
            &entry["preparation"],
        )?;
    }
    let mut environment = BTreeMap::<String, String>::new();
    let mut inherited = BTreeMap::<String, Option<String>>::new();
    for key in cfg["environment"]["inherit"]
        .as_array()
        .ok_or("environment.inherit")?
    {
        let key = key.as_str().ok_or("environment key")?;
        let value = std::env::var(key).ok();
        inherited.insert(key.into(), value.clone());
        if let Some(value) = value {
            environment.insert(key.into(), value);
        }
    }
    for (key, val) in cfg["environment"]["values"]
        .as_object()
        .ok_or("environment.values")?
    {
        environment.insert(key.clone(), val.as_str().ok_or("environment value")?.into());
    }
    let credentials = crate::prepared::credential_environment(cfg)?;
    for key in &credentials {
        environment.remove(key);
        inherited.insert(key.clone(), None);
    }
    let mut observed_environment = value!({"inherited":inherited,"effective":environment});
    if cfg["schema_version"] == 5 {
        observed_environment["omitted_credentials"] = value!(credentials);
    }
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let runner = Executable {
        path: exe.to_str().ok_or("runner UTF-8")?.into(),
        sha256: sha256(&fs::read(&exe).map_err(|e| e.to_string())?),
        version: env!("CARGO_PKG_VERSION").into(),
    };
    let mut request = Request {
        protocol: PROTOCOL.into(),
        request_id: String::new(),
        judge_id: String::new(),
        mode: "inventory".into(),
        candidate: Endpoint {
            commit: candidate.into(),
            tree: tree.clone(),
            root: root.into(),
        },
        profile_path: profile_path.into(),
        profile_sha256: sha256(&bytes),
        config_path: profile.host_config.clone(),
        registry_digest: wire::digest(&registries)?,
        checkout: reader.checkout_excluding(root, candidate, &facts::artifact_directories(cfg)?)?,
        runner: runner.clone(),
        observations: value!({"git_facts":reader.observation(),"entry":entry,"environment":observed_environment,
            "registry_binding":{"entry_path":identity.entry_path,"effective_path":identity.effective_path,"selection":identity.selection}}),
        prior_results: vec![],
    };
    let mut responses = BTreeMap::<String, Response>::new();
    let mut records = vec![];
    let mut status = Status::Pass;
    for binding in ordered {
        let blocked = blocked_by(&binding.after, |id| {
            responses.get(id).is_some_and(|r| r.status < Status::Fail)
        });
        if !blocked.is_empty() {
            records.push(value!({"id":binding.id,"binding":binding,"state":"blocked","blocked_by":blocked,"exit_code":null}));
            status = Status::Error;
            continue;
        }
        request.judge_id = binding.id.clone();
        request.prior_results = binding
            .after
            .iter()
            .map(|id| responses[id].clone())
            .collect();
        request.observations["judges"] = value!(records);
        request.seal()?;
        match invoke(
            &request,
            &binding,
            &environment,
            profile.timeout_seconds,
            profile.stdout_limit_bytes,
        ) {
            Ok((response, process)) => {
                status = status.maximum(response.status.clone());
                records.push(value!({"id":binding.id,"binding":binding,"state":"executed","request_id":request.request_id,
                    "request_digest":wire::digest(&request)?,"exit_code":process.exit_code,"response":response,"process":process}));
                responses.insert(binding.id, response);
            }
            Err(failure) => {
                status = Status::Error;
                records.push(value!({"id":binding.id,"binding":binding,"state":failure_state(failure.process.is_some()),
                    "request_id":request.request_id,"transport_failure":failure.message,"process":failure.process}));
            }
        }
    }
    let directory = report_directory(
        cfg["canonical_check"].get("profile").is_some(),
        || -> Result<_, String> {
            let req: crate::prepared::InputRequest = serde_json::from_value(
                request.observations["entry"]["preparation"]["request"].clone(),
            )
            .map_err(|e| e.to_string())?;
            Ok(req.native_artifacts.map(|a| a.directory))
        },
    )?;
    let state = no_symlink_parents(root, directory.trim_end_matches('/'))?;
    fs::create_dir_all(&state).map_err(|e| e.to_string())?;
    let mut report = value!({"schema":"chrono-initial-report/v1","git_facts":reader.observation(),"scope":"initial-inventory",
        "status":inventory_status(status.exit_code()),
        "base":null,"delta":null,"candidate":candidate,"candidate_tree":tree,"governance":"not-evaluated",
        "previous_enforcement":"none","parity":"unestablished","profile_path":profile_path,"profile_sha256":request.profile_sha256,
        "registry_digest":request.registry_digest,"runner":runner,"environment":request.observations["environment"],"entry":request.observations["entry"],"preparation":request.observations["entry"]["preparation"],"judges":records});
    let retained = format!("{directory}initial-{}.json", wire::digest(&report)?);
    report["retained_report"] = value!(retained);
    let text = serde_json::to_string_pretty(&report).map_err(|e| e.to_string())? + "\n";
    let unique = no_symlink_parents(root, &retained)?;
    publish_once(
        unique.exists(),
        text.as_bytes(),
        || fs::read(&unique).map_err(|e| e.to_string()),
        || {
            use std::io::Write;
            fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&unique)
                .map_err(|e| e.to_string())?
                .write_all(text.as_bytes())
                .map_err(|e| e.to_string())
        },
    )?;
    fs::write(
        no_symlink_parents(root, &format!("{directory}initial-report.json"))?,
        &text,
    )
    .map_err(|e| e.to_string())?;
    Ok((status.exit_code() as u8, text))
}
