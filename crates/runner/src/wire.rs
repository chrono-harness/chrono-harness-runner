//! Shared chrono-judge/v1 wire types and transport. No host admissibility policy.
#[cfg(not(verus_keep_ghost))]
use crate::process_error::{ErrorRecord, Failure, ReceivedError};
#[cfg(not(verus_keep_ghost))]
use crate::{
    CommandSpec, ProcessResult, decode, no_symlink_parents, no_symlink_parents_detailed,
    run_process_observed_detailed, sha256,
};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use std::{collections::BTreeMap, fs, path::PathBuf};
#[cfg(not(verus_keep_ghost))]
pub const PROTOCOL: &str = "chrono-judge/v1";
#[cfg(not(verus_keep_ghost))]
/// 运行共用判官协议入口，具体求值由调用方负责。
pub fn judge_main(name: &str, version: &str, judge: impl FnOnce(&Request) -> Response) -> u8 {
    crate::logged_text_main(name, |args| judge_entry(name, version, args, judge))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn judge_bindings(path: &str, registry: &Value) -> Result<Vec<Binding>, String> {
    if registry["schema_version"] != 2 {
        return Err(format!(
            "{path}.schema_version: migrate judge registry to v2"
        ));
    }
    for field in registry.as_object().ok_or("judge registry object")?.keys() {
        if !matches!(
            field.as_str(),
            "schema_version" | "status" | "migration_validator" | "judges"
        ) {
            return Err(format!("{path}.{field}: unknown judge registry field"));
        }
    }
    registry["judges"]
        .as_array()
        .ok_or_else(|| format!("{path}.judges: expected array"))?
        .iter()
        .enumerate()
        .map(|(i, row)| Binding::deserialize(row).map_err(|e| format!("{path}.judges[{i}]: {e}")))
        .collect()
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn judge_entry(
    name: &str,
    version: &str,
    args: &[String],
    judge: impl FnOnce(&Request) -> Response,
) -> u8 {
    use std::io::Read;
    let (state, outcome) = crate::verified_cli::run_judge_entry(
        (),
        crate::verified_cli::judge_owned_mode(args),
        |()| {
            let mut bytes = vec![];
            let result = std::io::stdin()
                .take(crate::verified_cli::JUDGE_READ_LIMIT)
                .read_to_end(&mut bytes)
                .map(|_| bytes);
            ((), result)
        },
        |(), bytes| ((), crate::decode::<Request>(&bytes)),
        |(), request| {
            let response = judge(&request);
            let exit = response.status.exit_code() as u8;
            ((), response, exit)
        },
        |(), response| ((), canonical(&response)),
        |(), bytes| {
            let result = crate::publication::write_output(&mut std::io::stdout().lock(), &bytes);
            ((), result)
        },
    );
    crate::verified_cli::finish_judge_entry(
        state,
        outcome,
        |()| println!("{name} {version}"),
        |()| {
            crate::log_cli_error("E_USAGE: --protocol chrono-judge/v1");
            eprintln!("E_USAGE: --protocol chrono-judge/v1");
        },
        |()| {
            crate::log_cli_error("E_PROTOCOL: request read/bound");
            eprintln!("E_PROTOCOL: request read/bound");
        },
        |(), error| {
            crate::log_cli_error(&format!("E_PROTOCOL: {error}"));
            eprintln!("E_PROTOCOL: {error}");
        },
    )
    .1
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Prepared {
    request_id: String,
    #[serde(default)]
    outputs: BTreeMap<String, Value>,
    result: Result<Value, String>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Decision {
    status: Status,
    findings: Vec<Finding>,
    #[serde(default)]
    evidence: Vec<Evidence>,
    outputs: BTreeMap<String, Value>,
}

#[cfg(not(verus_keep_ghost))]
fn protocol_limits(req: &Request) -> Result<Value, String> {
    let config = crate::load_selected_config(&req.candidate.root, &req.config_path)?;
    Ok(config["protocol"].clone())
}
#[cfg(not(verus_keep_ghost))]
fn run_data(
    req: &Request,
    limits: &Value,
    [program, operation]: [&str; 2],
    input: &[u8],
) -> Result<Vec<u8>, String> {
    let env: BTreeMap<String, String> =
        serde_json::from_value(req.observations["environment"]["effective"].clone())
            .map_err(|e| e.to_string())?;
    let timeout_seconds = limits["timeout_seconds"]
        .as_u64()
        .ok_or("invalid protocol timeout")?;
    let output_limit_bytes = limits["stdout_limit_bytes"]
        .as_u64()
        .and_then(|n| usize::try_from(n).ok())
        .ok_or("invalid protocol output bound")?;
    let command = CommandSpec {
        program: program.into(),
        args: vec![operation.into()],
        env,
        timeout_seconds,
        output_limit_bytes,
    };
    let process = crate::run_process(&req.candidate.root, &command, input)?;
    if process.exit_code != 0 {
        let error = std::str::from_utf8(&process.stderr_bytes).map_err(|e| e.to_string())?;
        return Err(if error.is_empty() {
            format!("{program} {operation} exited with {}", process.exit_code)
        } else {
            error.strip_suffix('\n').unwrap_or(error).into()
        });
    }
    Ok(process.stdout_bytes)
}

#[cfg(not(verus_keep_ghost))]
fn sealed_data(req: &Request, command: [&str; 2]) -> Result<Vec<u8>, String> {
    req.validate()?;
    let limits = protocol_limits(req)?;
    let payload = serde_json::json!({"request":req,"protocol":limits});
    run_data(req, &limits, command, &canonical(&payload)?)
}

#[cfg(not(verus_keep_ghost))]
/// The installed evaluator owns its findings. The caller chooses the admission error code.
pub(crate) fn single_judge(
    req: &Request,
    command: [&str; 2],
    error_code: &str,
    mode: &str,
) -> Response {
    let mut response = req.response(Status::Pass);
    let inherited = mode == "inherited";
    let data = if mode == "admission-result" {
        let admission = req.validate();
        crate::installed_query::inherited(
            &req.candidate.root,
            command[0],
            command[1],
            &serde_json::json!({"request":req,"admission":admission}),
        )
    } else if inherited {
        req.validate().and_then(|()| {
            crate::installed_query::inherited(
                &req.candidate.root,
                command[0],
                command[1],
                &serde_json::json!({"request":req}),
            )
        })
    } else {
        sealed_data(req, command)
    };
    match data.and_then(|bytes| decode::<Decision>(&bytes)) {
        Ok(decision) => {
            response.status = decision.status;
            response.findings = decision.findings;
            response.evidence = decision.evidence;
            response.outputs = decision.outputs;
        }
        Err(message) => {
            response.status = if inherited {
                Status::Fail
            } else {
                Status::Error
            };
            let code = if inherited {
                message.split(':').next().unwrap_or(error_code)
            } else {
                error_code
            };
            response.findings.push(Finding {
                code: code.into(),
                level: "error".into(),
                message,
                delta_refs: vec!["/request".into()],
                causes: vec![],
            });
        }
    }
    response
}

#[cfg(not(verus_keep_ghost))]
/// An installed input producer can use the same admission and bounds outside the native judge entry.
pub(crate) fn prepare_command(
    command: [&str; 2],
    input: impl std::io::Read,
    mut output: impl std::io::Write,
) -> Result<(), String> {
    use std::io::Read;
    let mut bytes = vec![];
    input
        .take(64 * 1024 * 1024 + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| e.to_string())?;
    if bytes.len() > 64 * 1024 * 1024 {
        return Err("E_PROTOCOL: request read/bound".into());
    }
    let req: Request = decode(&bytes)?;
    let result = sealed_data(&req, command).and_then(|bytes| {
        let prepared: Prepared = decode(&bytes)?;
        if prepared.request_id != req.request_id {
            return Err("E_PROTOCOL: prepared input identity".into());
        }
        Ok(bytes)
    });
    let bytes = match result {
        Ok(bytes) => bytes,
        Err(error) => canonical(
            &serde_json::json!({"request_id":req.request_id,"outputs":{},"result":{"Err":error}}),
        )?,
    };
    output
        .write_all(&bytes)
        .and_then(|_| output.flush())
        .map_err(|e| e.to_string())
}
#[cfg(not(verus_keep_ghost))]
/// Two installed data commands form a judge. Request admission, both limits and response publication stay in the runner.
pub(crate) fn judge_pipeline(
    req: &Request,
    preparation: [&str; 2],
    evaluation: [&str; 2],
) -> Response {
    let mut response = req.response(Status::Pass);
    let prepare = || {
        req.validate()?;
        let limits = protocol_limits(req)?;
        let bytes = run_data(req, &limits, preparation, &req.canonical()?)?;
        let prepared: Prepared = decode(&bytes)?;
        Ok((
            limits,
            prepared.request_id,
            prepared.outputs,
            prepared.result,
        ))
    };
    let (outputs, decision) = crate::verified_status::prepared_decision(
        prepare(),
        &req.request_id,
        |limits, input, prepared_outputs| {
            let bytes = run_data(req, &limits, evaluation, &canonical(&input)?)?;
            crate::verified_status::admit_decision(decode(&bytes), |decision: &Decision| {
                decision
                    .outputs
                    .keys()
                    .any(|key| prepared_outputs.contains_key(key))
            })
        },
    );
    if let Some(outputs) = outputs {
        response.outputs = outputs;
    }
    match decision {
        Ok(decision) => {
            response.status = decision.status;
            response.findings = decision.findings;
            response.outputs.extend(decision.outputs);
        }
        Err(message) => {
            response.status = Status::Error;
            let code = message
                .split(':')
                .next()
                .filter(|s| s.starts_with("E_"))
                .unwrap_or("E_INPUT");
            response.findings.push(Finding {
                code: code.into(),
                level: "error".into(),
                message,
                delta_refs: vec!["/request".into()],
                causes: vec![],
            });
        }
    }
    response
}

#[cfg(not(verus_keep_ghost))]
pub fn canonical<T: Serialize>(value: &T) -> Result<Vec<u8>, String> {
    crate::canonical_request::canonical(value)
}
#[cfg(not(verus_keep_ghost))]
pub fn digest<T: Serialize>(value: &T) -> Result<String, String> {
    Ok(sha256(&canonical(value)?))
}
#[cfg(not(verus_keep_ghost))]
pub use crate::verified_identifiers::valid_digest_text as is_digest;
#[cfg(not(verus_keep_ghost))]
pub use crate::verified_status::{
    Checkout, Delta, Evidence, Finding, IndexFlag, WireStatus as Status, append_finding,
};
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Response {
    pub protocol: String,
    pub request_id: String,
    pub judge_id: String,
    pub status: Status,
    pub findings: Vec<Finding>,
    pub evidence: Vec<Evidence>,
    pub outputs: BTreeMap<String, Value>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Endpoint {
    pub commit: String,
    pub tree: String,
    pub root: PathBuf,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Registries {
    pub base: PathBuf,
    pub candidate: PathBuf,
    pub digest: String,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Context {
    pub path: PathBuf,
    pub sha256: String,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Executable {
    pub path: String,
    pub sha256: String,
    pub version: String,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Request {
    /// Optional full execution selector.  It is omitted from legacy requests so
    /// v1/v2 consumers retain their original wire shape; a selector is carried
    /// in the sealed request and therefore cannot silently become a full run.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub scope: Option<crate::units::Scope>,
    #[serde(default)]
    pub observations: Value,
    pub protocol: String,
    pub request_id: String,
    pub judge_id: String,
    pub mode: String,
    pub base: Endpoint,
    pub candidate: Endpoint,
    pub delta: Vec<Delta>,
    pub registries: Registries,
    pub context: Context,
    pub impact: Value,
    pub prior_results: Vec<Response>,
    pub config_path: String,
    pub checkout: Checkout,
    pub runner: Executable,
}
#[cfg(not(verus_keep_ghost))]
impl Request {
    fn identity(&self) -> Result<String, String> {
        Ok(sha256(&self.canonical_projection(None)?))
    }
    /// Original canonical stdin bytes, without expanding borrowed observations
    /// into another owned JSON tree. This preserves the v1 wire representation.
    pub fn canonical(&self) -> Result<Vec<u8>, String> {
        self.canonical_projection(Some(&self.request_id))
    }
    fn canonical_projection(&self, request_id: Option<&str>) -> Result<Vec<u8>, String> {
        // Keep the large observations borrowed while encoding the typed header.
        // The exhaustive destructuring keeps
        // a new request field from silently escaping the identity contract.
        #[derive(Serialize)]
        struct Projection<'a> {
            #[serde(skip_serializing_if = "Option::is_none")]
            scope: Option<&'a crate::units::Scope>,
            #[serde(skip_serializing_if = "Option::is_none")]
            request_id: Option<&'a str>,
            protocol: &'a str,
            judge_id: &'a str,
            mode: &'a str,
            base: &'a Endpoint,
            candidate: &'a Endpoint,
            delta: &'a [Delta],
            registries: &'a Registries,
            context: &'a Context,
            impact: &'a Value,
            prior_results: &'a [Response],
            config_path: &'a str,
            checkout: &'a Checkout,
            runner: &'a Executable,
        }
        let Self {
            scope,
            observations,
            protocol,
            request_id: _,
            judge_id,
            mode,
            base,
            candidate,
            delta,
            registries,
            context,
            impact,
            prior_results,
            config_path,
            checkout,
            runner,
        } = self;
        crate::canonical_request::encode(
            &Projection {
                scope: scope.as_ref(),
                request_id,
                protocol,
                judge_id,
                mode,
                base,
                candidate,
                delta,
                registries,
                context,
                impact,
                prior_results,
                config_path,
                checkout,
                runner,
            },
            observations,
        )
    }
    pub fn seal(&mut self) -> Result<(), String> {
        self.request_id = self.identity()?;
        Ok(())
    }
    pub fn validate(&self) -> Result<(), String> {
        self.validate_header()?;
        check_request_identity(&self.request_id, self.identity())
    }
    fn validate_header(&self) -> Result<(), String> {
        if !crate::verified_identifiers::valid_request_header(
            self.protocol.as_str(),
            self.mode.as_str(),
            self.judge_id.as_str(),
            PROTOCOL,
            "evaluate",
        ) {
            return Err("E_PROTOCOL: request identity/mode".into());
        }
        Ok(())
    }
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
/// An invocation-owned request whose seal and original stdin were produced
/// together. Neither its request nor its bytes can be mutated by the caller.
pub(crate) struct PreparedRequest {
    request: Request,
    stdin: Vec<u8>,
}
#[cfg(not(verus_keep_ghost))]
impl PreparedRequest {
    pub(crate) fn new(mut request: Request) -> Result<Self, String> {
        request.seal()?;
        let stdin = request.canonical()?;
        Ok(Self { request, stdin })
    }
    pub(crate) fn request(&self) -> &Request {
        &self.request
    }
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Binding {
    pub id: String,
    pub executable: String,
    pub argv: Vec<String>,
    pub selector: String,
    pub after: Vec<String>,
    pub modes: Vec<String>,
}

#[cfg(not(verus_keep_ghost))]
/// The transport binds a probe to the execution it precedes. Only the final
/// entry under the host's binary directory may link to an external image.
pub(crate) fn judge_executable(
    root: &std::path::Path,
    binding: &Binding,
) -> Result<(PathBuf, bool), crate::ProcessFailure> {
    let declared = std::path::Path::new(&binding.executable);
    crate::relative_path(&binding.executable)?;
    let directory = std::path::Path::new(".chrono-harness/bin");
    if declared.parent() != Some(directory) {
        return no_symlink_parents_detailed(root, &binding.executable).map(|p| (p, false));
    }
    let parent = no_symlink_parents_detailed(root, ".chrono-harness/bin")?;
    let name = declared.file_name().ok_or("judge executable filename")?;
    let path = parent.join(name);
    let read_error = |e: std::io::Error| {
        crate::ProcessFailure::native("E_PROCESS_EXECUTABLE_READ", e.to_string(), e)
    };
    if !fs::symlink_metadata(&path)
        .map_err(read_error)?
        .is_symlink()
    {
        return Ok((path, false));
    }
    let target = fs::canonicalize(&path).map_err(read_error)?;
    let checkout = fs::canonicalize(root).map_err(read_error)?;
    let regular = fs::metadata(&target).map_err(read_error)?.is_file();
    if !crate::verified_paths::installed_judge_target(
        regular,
        target.starts_with(&checkout),
        target.file_name() == Some(name),
    ) {
        return Err("invalid installed judge executable target".into());
    }
    Ok((target, true))
}

#[cfg(not(verus_keep_ghost))]
impl Binding {
    fn completed_probe(process: &ProcessResult) -> bool {
        crate::verified_status::judge_version_matches(
            process.exit_code,
            process.failure.is_some(),
            process.stdout_complete,
            process.owned_work_joined,
        )
    }

    /// Validate the linked installation from its original version subprocess.
    /// Retained records can be read after the originating checkout has been removed.
    pub(crate) fn receipt_image<'a>(
        &self,
        root: &std::path::Path,
        process: &'a ProcessResult,
    ) -> Result<&'a std::path::Path, String> {
        crate::relative_path(&self.executable)?;
        let path = std::path::Path::new(&self.executable);
        let image = &process.executable;
        if let Some(version) = &process.judge_version_process {
            crate::observation::process_success(version)?;
            if path.parent() != Some(std::path::Path::new(".chrono-harness/bin"))
                || image.starts_with(root)
                || !image.is_absolute()
                || image.file_name() != path.file_name()
                || version.executable != *image
                || process.sha256 != version.sha256
                || version.argv != [image.to_string_lossy().as_ref(), "--version"]
                || version.environment != process.environment
                || version.cwd != process.cwd
                || version.stdin_sha256 != sha256(b"")
                || version.judge_version_process.is_some()
                || !Self::completed_probe(version)
            {
                return Err("installed judge version receipt differs from binding".into());
            }
        } else if *image != root.join(path) {
            return Err("judge executable receipt differs from binding".into());
        }
        Ok(image)
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn run_judge(
    root: &std::path::Path,
    binding: &Binding,
    env: &BTreeMap<String, String>,
    timeout: u64,
    limit: usize,
    args: Vec<String>,
    stdin: &[u8],
) -> Result<ProcessResult, TransportFailure> {
    let (target, installed) = judge_executable(root, binding)?;
    let mut spec = CommandSpec {
        program: target.to_str().ok_or("non UTF-8 executable")?.into(),
        args,
        env: env.clone(),
        timeout_seconds: timeout,
        output_limit_bytes: limit,
    };
    let version = if installed {
        let args = std::mem::replace(&mut spec.args, vec!["--version".into()]);
        let receipt = run_process_observed_detailed(root, &spec, &[], None)?;
        spec.args = args;
        if !Binding::completed_probe(&receipt) {
            let failure = TransportFailure::from_process_error(
                "installed judge version probe failed".into(),
                &receipt,
            );
            return Err(failure.with_version_receipt(&receipt));
        }
        Some(Box::new(receipt))
    } else {
        None
    };
    let hash = version.as_ref().map(|probe| probe.sha256.as_str());
    let mut process = run_process_observed_detailed(root, &spec, stdin, hash).map_err(|error| {
        let failure = TransportFailure::from(error);
        match &version {
            Some(receipt) => failure.with_version_receipt(receipt),
            None => failure,
        }
    })?;
    if let Err(error) = crate::executable_digest(&target, Some(&process.sha256)) {
        process.failure = Some(format!("judge executable changed after launch: {error}"));
    }
    process.judge_version_process = version;
    Ok(process)
}

#[cfg(not(verus_keep_ghost))]
pub fn validate_response(req: &Request, r: &Response, exit: i32) -> Result<(), String> {
    validate_response_at(
        &req.candidate.root,
        PROTOCOL,
        &req.request_id,
        &req.judge_id,
        r,
        exit,
        Some(&req.delta),
        req,
    )
}
#[cfg(not(verus_keep_ghost))]
/// Shared response contract; the request protocol owns admissible finding references.
pub(crate) fn validate_response_at(
    root: &std::path::Path,
    protocol: &str,
    request_id: &str,
    judge_id: &str,
    r: &Response,
    exit: i32,
    delta: Option<&[Delta]>,
    request: &impl Serialize,
) -> Result<(), String> {
    crate::verified_status::validate_response_fields(
        &r.protocol,
        &r.request_id,
        &r.judge_id,
        &r.status,
        exit,
        protocol,
        request_id,
        judge_id,
        &r.findings,
        delta,
    )?;
    validate_request_pointers(request, r)?;
    crate::verified_status::validate_response_evidence(
        Ok(()),
        (),
        &r.evidence,
        |(), path| ((), no_symlink_parents(root, path)),
        |(), path: &PathBuf| ((), path.is_file()),
        |(), path: &PathBuf| {
            (
                (),
                fs::read(path).map_err(|error| format!("E_PROTOCOL: evidence: {error}")),
            )
        },
        |(), bytes: &[u8]| ((), sha256(bytes)),
    )
    .1
}
#[cfg(not(verus_keep_ghost))]
fn validate_request_pointers(request: &impl Serialize, r: &Response) -> Result<(), String> {
    // Build the JSON view only when a finding names an actual protocol field.
    let document = std::cell::LazyCell::new(|| serde_json::to_value(request));
    let mut registry = None;
    for reference in r.findings.iter().flat_map(|finding| &finding.delta_refs) {
        if reference.starts_with('/') {
            let value = document
                .as_ref()
                .map_err(|e| format!("E_PROTOCOL: request JSON: {e}"))?;
            registry
                .get_or_insert_with(|| crate::finding_registry::Resolver::new(value))
                .check(reference)
                .map_err(|e| format!("E_PROTOCOL: invalid finding reference {reference}: {e}"))?;
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
/// Offline collection uses only the bound stdin and response. Evidence files
/// can already have been removed from the original checkout.
pub(crate) fn validate_recorded_findings(
    request: &Request,
    response: &Response,
) -> Result<(), String> {
    if !crate::verified_status::valid_response_findings(&response.findings, Some(&request.delta)) {
        return Err("invalid finding".into());
    }
    crate::full::validate_git_stream_sources(request, response)?;
    validate_request_pointers(request, response)
}

#[cfg(not(verus_keep_ghost))]
#[derive(Debug)]
pub struct TransportFailure {
    pub message: String,
    pub process: Option<ProcessResult>,
    error: Failure,
}
#[cfg(not(verus_keep_ghost))]
impl From<String> for TransportFailure {
    fn from(message: String) -> Self {
        let error = Failure::new("E_JUDGE_TRANSPORT", message.clone());
        Self {
            message,
            process: None,
            error,
        }
    }
}
#[cfg(not(verus_keep_ghost))]
impl From<crate::ProcessFailure> for TransportFailure {
    fn from(source: crate::ProcessFailure) -> Self {
        Self {
            message: source.message.clone(),
            process: None,
            error: Failure::wrap("E_JUDGE_TRANSPORT", source.message.clone(), source),
        }
    }
}
#[cfg(not(verus_keep_ghost))]
impl std::fmt::Display for TransportFailure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}
#[cfg(not(verus_keep_ghost))]
impl std::error::Error for TransportFailure {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        Some(&self.error)
    }
}
#[cfg(not(verus_keep_ghost))]
/// Versioned runner report extension; never a judge-v1 request/response field.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TransportDiagnostic {
    pub schema: TransportDiagnosticSchema,
    pub error: ErrorRecord,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum TransportDiagnosticSchema {
    #[serde(rename = "chrono-runner-transport-failure/v1")]
    V1,
}
#[cfg(not(verus_keep_ghost))]
impl TransportFailure {
    fn from_process_error(message: String, process: &ProcessResult) -> Self {
        let mut failure = Self::from(message);
        if let Some(source) = &process.failure_cause {
            failure.error = Failure::wrap(
                "E_JUDGE_TRANSPORT",
                failure.message.clone(),
                crate::SharedProcessFailure(source.clone()),
            );
        } else if let Some(record) = process.failure_record.clone() {
            failure.error = Failure::wrap(
                "E_JUDGE_TRANSPORT",
                failure.message.clone(),
                ReceivedError::from(record),
            );
        }
        failure
    }
    pub(crate) fn with_process(message: String, process: ProcessResult) -> Self {
        let mut failure = Self::from_process_error(message, &process);
        failure.process = Some(process);
        failure
    }
    fn with_version_receipt(mut self, receipt: &ProcessResult) -> Self {
        self.error = self.error.at("version_process", serde_json::json!(receipt));
        self
    }

    fn context(mut self, req: &Request) -> Self {
        self.error = self
            .error
            .at("request_id", req.request_id.clone())
            .at("judge_id", req.judge_id.clone())
            .at("operation", "judge.invoke")
            .at("operation_started", self.process.is_some());
        self
    }
    pub fn diagnostic(&self) -> TransportDiagnostic {
        TransportDiagnostic {
            schema: TransportDiagnosticSchema::V1,
            error: self.error.record(),
        }
    }
}
#[cfg(not(verus_keep_ghost))]
impl From<&str> for TransportFailure {
    fn from(message: &str) -> Self {
        message.to_string().into()
    }
}
#[cfg(not(verus_keep_ghost))]
pub fn invoke(
    req: &Request,
    b: &Binding,
    env: &BTreeMap<String, String>,
    timeout: u64,
    limit: usize,
) -> Result<(Response, ProcessResult), String> {
    invoke_detailed(req, b, env, timeout, limit).map_err(|e| e.message)
}
#[cfg(not(verus_keep_ghost))]
pub fn invoke_detailed(
    req: &Request,
    b: &Binding,
    env: &BTreeMap<String, String>,
    timeout: u64,
    limit: usize,
) -> Result<(Response, ProcessResult), TransportFailure> {
    (|| {
        req.validate()?;
        invoke_bytes(req, b, env, timeout, limit, &req.canonical()?)
    })()
    .map_err(|failure: TransportFailure| failure.context(req))
}
#[cfg(not(verus_keep_ghost))]
pub(crate) fn invoke_prepared(
    req: &PreparedRequest,
    b: &Binding,
    env: &BTreeMap<String, String>,
    timeout: u64,
    limit: usize,
) -> Result<(Response, ProcessResult), TransportFailure> {
    (|| {
        req.request.validate_header()?;
        invoke_bytes(&req.request, b, env, timeout, limit, &req.stdin)
    })()
    .map_err(|failure: TransportFailure| failure.context(&req.request))
}
#[cfg(not(verus_keep_ghost))]
fn invoke_bytes(
    req: &Request,
    b: &Binding,
    env: &BTreeMap<String, String>,
    timeout: u64,
    limit: usize,
    stdin: &[u8],
) -> Result<(Response, ProcessResult), TransportFailure> {
    if b.id != req.judge_id {
        return Err("E_PROTOCOL: binding identity".into());
    }
    let args = b
        .argv
        .iter()
        .map(|arg| match arg.as_str() {
            "{base}" => req.base.commit.clone(),
            "{candidate}" => req.candidate.commit.clone(),
            _ => arg.clone(),
        })
        .collect();
    let p = run_judge(&req.candidate.root, b, env, timeout, limit, args, stdin)?;
    if let Some(message) = p.failure.clone() {
        return Err(TransportFailure::with_process(message, p));
    }
    let result = decode::<Response>(&p.stdout_bytes).and_then(|response| {
        validate_response(req, &response, p.exit_code)?;
        Ok(response)
    });
    match result {
        Ok(response) => Ok((response, p)),
        Err(message) => Err(TransportFailure::with_process(
            format!(
                "E_PROTOCOL: {message}; exit={}; stderr={}",
                p.exit_code, p.stderr
            ),
            p,
        )),
    }
}

#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// A persisted request is accepted only when its v1 projection recreates its original ID.
pub(crate) fn check_request_identity(recorded: &String, computed: Result<String,String>) -> (result: Result<(),String>)
    ensures match computed {
        Err(error) => result == Err::<(),String>(error),
        Ok(id) => result.is_ok() == (recorded@ == id@),
    },
{
    let calculated = computed?;
    if String::eq(recorded, &calculated) { Ok(()) }
    else { Err("E_PROTOCOL: request identity/mode".to_string()) }
}
}
