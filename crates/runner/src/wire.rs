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
// verus-boundary f11d16be315fc301c56e00318b665e455e9fdbdb20b9a4ff10bd0887eb427b02 Enter the logged native command runner.
pub fn judge_main(name: &str, version: &str, judge: impl FnOnce(&Request) -> Response) -> u8 {
    crate::logged_text_main(name, |args| judge_entry(name, version, args, judge))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9205a30c56abcde2d5c2239755e60dd83a6f55db8d1e586c823d81eddd8eda5a Decode the v2 JSON registry with the registry_field allowlist.
pub(crate) fn judge_bindings(path: &str, registry: &Value) -> Result<Vec<Binding>, String> {
    if registry["schema_version"] != 2 {
        return Err(format!(
            "{path}.schema_version: migrate judge registry to v2"
        ));
    }
    for field in registry.as_object().ok_or("judge registry object")?.keys() {
        if !registry_field(field) {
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
// verus-boundary 6a178af20a9e85297cb45067824548dba6f4c5d91bc94cef795c639107a825d9 Connect real stdin, diagnostics and output to run_judge_entry and finish_judge_entry.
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
// verus-boundary 0f033449ae2395d9bff3d03fdbb34ad733acf16edf4541cc3dfc73c922fb901b Load the selected configuration and borrow its protocol object.
fn protocol_limits(req: &Request) -> Result<Value, String> {
    let config = crate::load_selected_config(&req.candidate.root, &req.config_path)?;
    Ok(config["protocol"].clone())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary d387c1aa50d751a14452508b153ace29668b46860b3da40d269662759cded5b9 Decode environment and limits, run the external command and map streams via command_output.
fn run_data(
    req: &Request,
    limits: &Value,
    [program, operation]: [&str; 2],
    input: &[u8],
    preparation: bool,
) -> Result<Vec<u8>, String> {
    let mut env: BTreeMap<String, String> =
        serde_json::from_value(req.observations["environment"]["effective"].clone())
            .map_err(|e| e.to_string())?;
    let timeout_seconds = limits["timeout_seconds"]
        .as_u64()
        .ok_or("invalid protocol timeout")?;
    let output_limit_bytes = limits["stdout_limit_bytes"]
        .as_u64()
        .and_then(|n| usize::try_from(n).ok())
        .ok_or("invalid protocol output bound")?;
    // A preparation adapter may exec another program. Bind that stage to the
    // preparation interface, independent of the adapter's local operation name.
    let exchange = chrono_bulk::Exchange::new(
        data_operation(operation, preparation),
        input,
        67_108_864,
        output_limit_bytes as u64,
        chrono_bulk::MAX_BYTES,
        chrono_bulk::MAX_BYTES,
    )?;
    crate::installed_query::configure_data(&exchange, &mut env);
    let command = CommandSpec {
        program: program.into(),
        args: vec![operation.into()],
        env,
        timeout_seconds,
        output_limit_bytes,
    };
    let process = crate::run_process(&req.candidate.root, &command, exchange.input(input))?;
    let stdout = command_output(process.exit_code, process.stdout_bytes, || {
        let error = match std::str::from_utf8(&process.stderr_bytes) {
            Ok(error) => error,
            Err(e) => return e.to_string(),
        };
        if error.is_empty() {
            format!("{program} {operation} exited with {}", process.exit_code)
        } else {
            error.strip_suffix('\n').unwrap_or(error).into()
        }
    })?;
    exchange.finish(stdout)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c03bd0723a1789e6c4c101745a0c14b20afcaea3914e8ac35b05e75ed21884ac Serialize the admitted request and selected limits to external stdin.
fn sealed_data(req: &Request, command: [&str; 2]) -> Result<Vec<u8>, String> {
    req.validate()?;
    let limits = protocol_limits(req)?;
    let payload = serde_json::json!({"request":req,"protocol":limits});
    run_data(req, &limits, command, &canonical(&payload)?, false)
}

#[cfg(not(verus_keep_ghost))]
/// The installed evaluator owns its findings. The caller chooses the admission error code.
// verus-boundary 86f1b5c514f34ad01130eea5a1d10bd1ea3bed9b0366a6ab17e148ef4b6a7c6d Decode the decision returned by evaluate and render evaluator_error diagnostics.
pub(crate) fn single_judge(
    req: &Request,
    command: [&str; 2],
    error_code: &str,
    mode: &str,
) -> Response {
    let mut response = req.response(Status::Pass);
    let route = delivery(mode);
    let data = evaluate(
        route,
        || req.validate(),
        |admission| {
            crate::installed_query::inherited(
                &req.candidate.root,
                command[0],
                command[1],
                &serde_json::json!({"request":req,"admission":admission}),
            )
        },
        || {
            crate::installed_query::inherited(
                &req.candidate.root,
                command[0],
                command[1],
                &serde_json::json!({"request":req}),
            )
        },
        || sealed_data(req, command),
    );
    match data.and_then(|bytes| decode::<Decision>(&bytes)) {
        Ok(decision) => {
            response.status = decision.status;
            response.findings = decision.findings;
            response.evidence = decision.evidence;
            response.outputs = decision.outputs;
        }
        Err(message) => {
            let (inherited, code) = evaluator_error(route, message.split(':').next(), error_code);
            response.status = if inherited {
                Status::Fail
            } else {
                Status::Error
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
// verus-boundary d64a57070d07f8ab465e03e1dd890663fcd378ae717f05a0c96cab056a894fd1 Read bounded_input, decode prepared_input and publish canonical bytes to the writer.
pub(crate) fn prepare_command(
    command: [&str; 2],
    input: impl std::io::Read,
    mut output: impl std::io::Write,
) -> Result<(), String> {
    use std::io::Read;
    let exchange =
        chrono_bulk::Receiver::from_env("prepare-command-v1", 67_108_864, chrono_bulk::MAX_BYTES)?;
    let bytes = if let Some(peer) = &exchange {
        peer.read(input)?
    } else {
        let mut bytes = vec![];
        input
            .take(64 * 1024 * 1024 + 1)
            .read_to_end(&mut bytes)
            .map_err(|e| e.to_string())?;
        bytes
    };
    if !bounded_input(bytes.len()) {
        return Err("E_PROTOCOL: request read/bound".into());
    }
    let req: Request = decode(&bytes)?;
    let result = sealed_data(&req, command).and_then(|bytes| {
        let prepared: Prepared = decode(&bytes)?;
        prepared_input(&prepared.request_id, &req.request_id, bytes)
    });
    let bytes = match result {
        Ok(bytes) => bytes,
        Err(error) => canonical(
            &serde_json::json!({"request_id":req.request_id,"outputs":{},"result":{"Err":error}}),
        )?,
    };
    if let Some(peer) = exchange {
        return peer.write(output, &bytes);
    }
    output
        .write_all(&bytes)
        .and_then(|_| output.flush())
        .map_err(|e| e.to_string())
}
#[cfg(not(verus_keep_ghost))]
/// Two installed data commands form a judge. Request admission, both limits and response publication stay in the runner.
// verus-boundary 5b2e23fc7dab7c92ac566aa364db0c0b7eaf77886fecdded312ea9da43e391e8 Connect installed preparation and evaluation programs to prepared_decision and admit_decision.
pub(crate) fn judge_pipeline(
    req: &Request,
    preparation: [&str; 2],
    evaluation: [&str; 2],
) -> Response {
    let mut response = req.response(Status::Pass);
    let prepare = || {
        req.validate()?;
        let limits = protocol_limits(req)?;
        let bytes = run_data(req, &limits, preparation, &req.canonical()?, true)?;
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
            let bytes = run_data(req, &limits, evaluation, &canonical(&input)?, false)?;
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
// verus-boundary 2181f81c115d1e6f7529e4c1dce8a154c20ec7750bd70f735759a9d7c205e5a4 Forward typed Serde values to the canonical request encoder.
pub fn canonical<T: Serialize>(value: &T) -> Result<Vec<u8>, String> {
    crate::canonical_request::canonical(value)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 720d13be8dd41f5a660d66c3d186b8551a8cd6fc958b58168f4a11b1fc1273f6 Hash the native canonical byte buffer.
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
    #[serde(deserialize_with = "strict_outputs")]
    pub outputs: BTreeMap<String, Value>,
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 9f8e04ae4db9e43147a8939827a76d74b6cd5161ece545f5d4e7572ecca6690b Decode each named output with strict_json_value and unwrap successful values under project_json.
fn strict_outputs<'de, D: serde::Deserializer<'de>>(
    d: D,
) -> Result<BTreeMap<String, Value>, D::Error> {
    #[derive(Deserialize)]
    #[serde(transparent)]
    struct Output(#[serde(deserialize_with = "crate::strict_json_value")] Value);

    crate::project_json(BTreeMap::<String, Output>::deserialize(d), |outputs| {
        Ok(outputs
            .into_iter()
            .map(|(key, item)| (key, item.0))
            .collect())
    })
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
    #[serde(default, deserialize_with = "crate::strict_json_value")]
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
    #[serde(deserialize_with = "crate::strict_json_value")]
    pub impact: Value,
    pub prior_results: Vec<Response>,
    pub config_path: String,
    pub checkout: Checkout,
    pub runner: Executable,
}
#[cfg(not(verus_keep_ghost))]
impl Request {
    // verus-boundary 1bda08cc8e48b46010f4ccb16f13c2a5d6b845f02314a7d42f6de4cb2375a9b9 Hash the borrowed projection without its computed request ID.
    fn identity(&self) -> Result<String, String> {
        Ok(sha256(&self.canonical_projection(None)?))
    }
    /// Original canonical stdin bytes, without expanding borrowed observations
    /// into another owned JSON tree. This preserves the v1 wire representation.
    // verus-boundary 5fffc0572d771ad6d9e1195a7c6d0a2fa6434f961805dbc869acec588c347cbb Encode the projection including the recorded ID.
    pub fn canonical(&self) -> Result<Vec<u8>, String> {
        self.canonical_projection(Some(&self.request_id))
    }
    // verus-boundary 15ccc67a283043928579f5bdb4e36cad82bc4814a26b3b7c143cc8fb5c541875 Serialize borrowed request fields without copying observation data.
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
    // verus-boundary eda4279401fb6283d22a0225cc5769d9e9b508992ca55900d4c1fd5c102f6f11 Store the digest of the serialized projection.
    pub fn seal(&mut self) -> Result<(), String> {
        self.request_id = self.identity()?;
        Ok(())
    }
    // verus-boundary 3942d137c920521b6eb9644e93069310bb70c59f27fade62bcdc2d64a8b8af16 Supply the encoded projection and stored identity to check_request_identity.
    pub fn validate(&self) -> Result<(), String> {
        self.validate_header()?;
        check_request_identity(&self.request_id, self.identity())
    }
    // verus-boundary 84f05a9d272474ff6e04707ea397c142de8804b73e6f6f11ec629c263233f1cb Borrow protocol fields for valid_request_header.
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
    // verus-boundary db17e08d3505e031d89fbbe0486970f158fae237dad8a894c9d922b494cb9df3 Clone the request and judge identifiers into the response envelope.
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
    // verus-boundary b6ff766263c564a80a1e9580e5e854d7cb52f1daa12b65857e520c4b62fd8108 Own the sealed request and its original serialized stdin together.
    pub(crate) fn new(mut request: Request) -> Result<Self, String> {
        request.seal()?;
        let stdin = request.canonical()?;
        Ok(Self { request, stdin })
    }
    // verus-boundary b44bb90eb46a2f48292fb8152fec6a185c5953fbd8e726cef469ffb735808f32 Borrow the immutable request retained with stdin.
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
// verus-boundary 3eb9c703f7c312ee047ec8fea2dfbfb81e5100fc01597ef1dae465726fbec8b6 Resolve installed symlinks and pass canonical filesystem facts to installed_judge_target.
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
    // verus-boundary ca617f5851500d4fca2866f8a42f66d207a4d4cb68562db3766f984d039ba5ee Project native process observations into judge_version_matches.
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
    // verus-boundary 1db5d4cef8751633f1326d168ce7ac75a04df6a5ed8f993f61af90e5b1840515 Compare recorded paths, argv and environment for installation_receipt.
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
            if !installation_receipt(
                path.parent() == Some(std::path::Path::new(".chrono-harness/bin")),
                image.starts_with(root),
                image.is_absolute(),
                image.file_name() == path.file_name(),
                version.executable == *image,
                process.sha256 == version.sha256,
                version.argv == [image.to_string_lossy().as_ref(), "--version"],
                version.environment == process.environment,
                version.cwd == process.cwd,
                version.stdin_sha256 == sha256(b""),
                version.judge_version_process.is_some(),
                Self::completed_probe(version),
            ) {
                return Err("installed judge version receipt differs from binding".into());
            }
        } else if *image != root.join(path) {
            return Err("judge executable receipt differs from binding".into());
        }
        Ok(image)
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 130ed4d4e7cddf64e43eebc95c5ab9fd7486e52e98d7dfe0063c073aefc47757 Launch the version and evaluation processes with version_probe, probe_result and native digest checks.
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
    let version = version_probe(installed, || -> Result<_, TransportFailure> {
        let args = std::mem::replace(&mut spec.args, vec!["--version".into()]);
        let receipt = run_process_observed_detailed(root, &spec, &[], None)?;
        spec.args = args;
        let completed = Binding::completed_probe(&receipt);
        probe_result(receipt, completed, |receipt| {
            TransportFailure::from_process_error(
                "installed judge version probe failed".into(),
                &receipt,
            )
            .with_version_receipt(&receipt)
        })
        .map(Box::new)
    })?;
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
// verus-boundary a2a7ee68c97a619952038c45ad50a5ca11c9a34913379d2a39c53081580b5beb Borrow the typed request and response fields for validate_response_at.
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
// verus-boundary 11cbccc0646f7a03a2c9dc28d3da444a3b9ac3ae9829c352fc24c10acca98242 Supply response fields and native evidence file reads to the registered verifier.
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
// verus-boundary c437f154ae9694a1c8647301f18ea83f30596f40a350235b8e1a7b3231b1e4d5 Resolve JSON pointers lazily through pointer_check and the registry resolver.
fn validate_request_pointers(request: &impl Serialize, r: &Response) -> Result<(), String> {
    // Build the JSON view only when a finding names an actual protocol field.
    let document = std::cell::LazyCell::new(|| serde_json::to_value(request));
    let mut registry = None;
    for reference in r.findings.iter().flat_map(|finding| &finding.delta_refs) {
        pointer_check(
            reference.as_bytes().first().copied(),
            || -> Result<(), String> {
                let value = document
                    .as_ref()
                    .map_err(|e| format!("E_PROTOCOL: request JSON: {e}"))?;
                registry
                    .get_or_insert_with(|| crate::finding_registry::Resolver::new(value))
                    .check(reference)
                    .map_err(|e| format!("E_PROTOCOL: invalid finding reference {reference}: {e}"))
            },
        )?;
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
/// Offline collection uses only the bound stdin and response. Evidence files
/// can already have been removed from the original checkout.
// verus-boundary 8811d67ca99699e430e28b0d85612d149934b9160b6f9c94bf83cc89dc17f858 Pass retained records to valid_response_findings and the Git stream verifier.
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
    // verus-boundary 3787318e7df4cd0500df2d51452dbf8e7a0fc08ac23d20c28c48fa283c3fe60e Construct an owned transport diagnostic from a native string.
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
    // verus-boundary 53192c0a70905c0b6e9e7c49e9ef74081ca9fb783cc45627d542ea9c07119b6a Preserve the process error as a native error source.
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
    // verus-boundary 238661b20b94451837226487b75dee81cf4d482b1224271ec055ebe473118c04 Write the message to the native formatter.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message)
    }
}
#[cfg(not(verus_keep_ghost))]
impl std::error::Error for TransportFailure {
    // verus-boundary 9984c61b2edf6e67923ba1e53b90f913d1321baed6cfefda427d8730ccc55824 Borrow the native error trait object.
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
    // verus-boundary d6358cb4f0098a1a96cc84e3a611389763921218fac821fae1011166791382a7 Wrap the original cause chosen by failure_source.
    fn from_process_error(message: String, process: &ProcessResult) -> Self {
        let mut failure = Self::from(message);
        let source = match failure_source(
            process.failure_cause.is_some(),
            process.failure_record.is_some(),
        ) {
            Cause::Native => process.failure_cause.as_ref().map(|source| {
                Failure::wrap(
                    "E_JUDGE_TRANSPORT",
                    failure.message.clone(),
                    crate::SharedProcessFailure(source.clone()),
                )
            }),
            Cause::Recorded => process.failure_record.clone().map(|record| {
                Failure::wrap(
                    "E_JUDGE_TRANSPORT",
                    failure.message.clone(),
                    ReceivedError::from(record),
                )
            }),
            Cause::Missing => None,
        };
        if let Some(source) = source {
            failure.error = source;
        }
        failure
    }
    // verus-boundary 6aedab586c3c9db281ff77c26158957e1c6095e45c9e635bffded51a88009a9e Attach the owned process receipt to the diagnostic.
    pub(crate) fn with_process(message: String, process: ProcessResult) -> Self {
        let mut failure = Self::from_process_error(message, &process);
        failure.process = Some(process);
        failure
    }
    // verus-boundary 1d023dce8c6631f82d3b391fb19ce48becce466cabb189d691a76bf0beec252a Serialize the version probe into the diagnostic record.
    fn with_version_receipt(mut self, receipt: &ProcessResult) -> Self {
        self.error = self.error.at("version_process", serde_json::json!(receipt));
        self
    }

    // verus-boundary 80fb48ff954a997c17262d9164ac77a4b6ddab823f834a98afbb17c79e78e6c3 Annotate native error records with request and process context.
    fn context(mut self, req: &Request) -> Self {
        self.error = self
            .error
            .at("request_id", req.request_id.clone())
            .at("judge_id", req.judge_id.clone())
            .at("operation", "judge.invoke")
            .at("operation_started", self.process.is_some());
        self
    }
    // verus-boundary 0386377e34f2a123d2a9fa0277846ef7bb539d1e9f4cfbcdfd9ba60524a88341 Export the native error chain as a structured record.
    pub fn diagnostic(&self) -> TransportDiagnostic {
        TransportDiagnostic {
            schema: TransportDiagnosticSchema::V1,
            error: self.error.record(),
        }
    }
}
#[cfg(not(verus_keep_ghost))]
impl From<&str> for TransportFailure {
    // verus-boundary b44d5e5a1d15e3d3ff58af1e5c87148e62e9b76a3ceafeb196509bfe5e296954 Allocate an owned diagnostic message.
    fn from(message: &str) -> Self {
        message.to_string().into()
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary d01a2c45a4a693ab0335499a0681389c4541aba23a325359a5cbebc600477a50 Project the detailed transport error to the string API.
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
// verus-boundary be788b6633e910061b6d70327c1a3f98bad02a5f3c82072f8c5c268e53e6cc39 Serialize a validated request and attach transport error context.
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
// verus-boundary e96e3124632e1b87fb3e583732d9c9e44fe2f08c8f54bc9f477c803d4f528f42 Borrow the sealed stdin and attach transport error context.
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
// verus-boundary a4400ef903d7f0fdf39d5c34d494dd0dec00c9e411107bf98865944ae390682c Run invoke_binding with substituted arguments, feeding native response bytes to response_result.
fn invoke_bytes(
    req: &Request,
    b: &Binding,
    env: &BTreeMap<String, String>,
    timeout: u64,
    limit: usize,
    stdin: &[u8],
) -> Result<(Response, ProcessResult), TransportFailure> {
    let p = invoke_binding(
        &b.id,
        &req.judge_id,
        || TransportFailure::from("E_PROTOCOL: binding identity"),
        || {
            let args = binding_args(&b.argv, &req.base.commit, &req.candidate.commit);
            run_judge(&req.candidate.root, b, env, timeout, limit, args, stdin)
        },
    )?;
    let result = response_result(
        p.failure.clone(),
        || {
            let response = decode::<Response>(&p.stdout_bytes)?;
            validate_response(req, &response, p.exit_code)?;
            Ok(response)
        },
        |message| {
            format!(
                "E_PROTOCOL: {message}; exit={}; stderr={}",
                p.exit_code, p.stderr
            )
        },
    );
    match result {
        Ok(response) => Ok((response, p)),
        Err(message) => Err(TransportFailure::with_process(message, p)),
    }
}

#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub(crate) fn pointer_check<E,F>(first: Option<u8>, check: F) -> (out: Result<(),E>)
    where F: FnOnce() -> Result<(),E>,
    requires first == Some(47u8) ==> check.requires(()),
    ensures if first == Some(47u8) { check.ensures((), out) } else { out == Ok::<(),E>(()) },
{
    if matches!(first, Some(47)) { check() } else { Ok(()) }
}

pub(crate) fn evaluator_error<'a>(route: Delivery, prefix: Option<&'a str>, fallback: &'a str)
    -> (out: (bool, &'a str))
    ensures out.0 == (route == Delivery::Inherited),
        out.1@ == (if route == Delivery::Inherited && prefix is Some {
            prefix->Some_0@
        } else { fallback@ }),
{
    match (route, prefix) {
        (Delivery::Inherited, Some(code)) => (true, code),
        (Delivery::Inherited, None) => (true, fallback),
        _ => (false, fallback),
    }
}

pub(crate) fn installation_receipt(in_bin: bool, local: bool, absolute: bool, name: bool,
    image: bool, digest: bool, argv: bool, environment: bool, cwd: bool,
    empty_stdin: bool, nested: bool, completed: bool) -> (ok: bool)
    ensures ok == (in_bin && !local && absolute && name && image && digest && argv
        && environment && cwd && empty_stdin && !nested && completed),
{
    if local || !absolute || !in_bin || !name { return false; }
    if !image || !digest || !argv || !environment || !cwd { return false; }
    empty_stdin && !nested && completed
}

pub(crate) fn version_probe<T,E,F>(installed: bool, probe: F) -> (out: Result<Option<T>,E>)
    where F: FnOnce() -> Result<T,E>,
    requires installed ==> probe.requires(()),
    ensures if !installed { out == Ok::<Option<T>, E>(None) } else {
        match out {
            Ok(receipt) => receipt is Some && probe.ensures((), Ok(receipt->Some_0)),
            Err(error) => probe.ensures((), Err(error)),
        }
    },
{
    if !installed { return Ok(None); }
    Ok(Some(probe()?))
}

pub(crate) fn probe_result<T,E,F>(receipt: T, completed: bool, failure: F) -> (out: Result<T,E>)
    where F: FnOnce(T) -> E,
    requires !completed ==> failure.requires((receipt,)),
    ensures if completed { out == Ok::<T,E>(receipt) }
        else { out is Err && failure.ensures((receipt,), out->Err_0) },
{
    if completed { Ok(receipt) } else { Err(failure(receipt)) }
}

pub(crate) fn command_output<T,E,F>(exit: i32, stdout: T, error: F) -> (out: Result<T,E>)
    where F: FnOnce() -> E,
    requires exit != 0 ==> error.requires(()),
    ensures if exit == 0 { out == Ok::<T,E>(stdout) }
        else { out is Err && error.ensures((), out->Err_0) },
{
    if exit == 0 { Ok(stdout) } else { Err(error()) }
}

pub(crate) fn response_result<T,E,F,D>(failure: Option<E>, decode: F, detail: D)
    -> (out: Result<T,E>)
    where F: FnOnce() -> Result<T,E>, D: FnOnce(E) -> E,
    requires failure is None ==> decode.requires(()),
        forall|e: E| #[trigger] decode.ensures((), Err(e)) ==> detail.requires((e,)),
    ensures match failure {
        Some(e) => out == Err::<T,E>(e),
        None => match out {
            Ok(value) => decode.ensures((), Ok(value)),
            Err(error) => exists|e: E| #[trigger] decode.ensures((), Err(e))
                && detail.ensures((e,), error),
        },
    },
{
    if let Some(error) = failure { return Err(error); }
    match decode() {
        Ok(response) => Ok(response),
        Err(message) => Err(detail(message)),
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Cause { Native, Recorded, Missing }

pub(crate) fn failure_source(live: bool, recorded: bool) -> (out: Cause)
    ensures (out == Cause::Native) == live,
        (out == Cause::Recorded) == (!live && recorded),
        (out == Cause::Missing) == (!live && !recorded),
{
    if live { Cause::Native } else if recorded { Cause::Recorded } else { Cause::Missing }
}

pub(crate) fn registry_field(field: &str) -> (ok: bool)
    ensures ok == (field@ == "schema_version"@ || field@ == "status"@
        || field@ == "migration_validator"@ || field@ == "judges"@),
{
    str::eq(field, "schema_version") || str::eq(field, "status")
        || str::eq(field, "migration_validator") || str::eq(field, "judges")
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Delivery { Admission, Inherited, Sealed }

pub(crate) fn delivery(mode: &str) -> (out: Delivery)
    ensures (out == Delivery::Admission) == (mode@ == "admission-result"@),
        (out == Delivery::Inherited) == (mode@ == "inherited"@),
        (out == Delivery::Sealed) == (mode@ != "inherited"@ && mode@ != "admission-result"@),
{
    proof {
        reveal_strlit("admission-result");
        reveal_strlit("inherited");
    }
    if str::eq(mode, "admission-result") { Delivery::Admission }
    else if str::eq(mode, "inherited") { Delivery::Inherited }
    else { Delivery::Sealed }
}

pub(crate) fn evaluate<T,E,V,A,I,S>(route: Delivery, validate: V, admission: A, inherited: I, sealed: S)
    -> (out: Result<T,E>)
    where V: FnOnce() -> Result<(),E>, A: FnOnce(Result<(),E>) -> Result<T,E>,
        I: FnOnce() -> Result<T,E>, S: FnOnce() -> Result<T,E>,
    requires route != Delivery::Sealed ==> validate.requires(()),
        route == Delivery::Sealed ==> sealed.requires(()),
        route == Delivery::Admission ==> forall|v: Result<(),E>|
            #[trigger] validate.ensures((), v) ==> admission.requires((v,)),
        route == Delivery::Inherited && validate.ensures((), Ok(())) ==> inherited.requires(()),
    ensures match route {
        Delivery::Sealed => sealed.ensures((), out),
        Delivery::Admission => exists|v: Result<(),E>| #[trigger] validate.ensures((), v)
            && admission.ensures((v,), out),
        Delivery::Inherited => (out is Err && validate.ensures((), Err(out->Err_0)))
            || (validate.ensures((), Ok(())) && inherited.ensures((), out)),
    },
{
    match route {
        Delivery::Sealed => sealed(),
        Delivery::Admission => admission(validate()),
        Delivery::Inherited => { validate()?; inherited() }
    }
}

pub(crate) fn data_operation(operation: &str, preparation: bool) -> (name: &str)
    ensures name@ == if preparation { "prepare-command-v1"@ } else { operation@ },
{
    if preparation { "prepare-command-v1" } else { operation }
}

pub(crate) fn bounded_input(bytes: usize) -> (ok: bool)
    ensures ok == (bytes <= 67_108_864),
{
    bytes <= 64 * 1024 * 1024
}

pub(crate) fn prepared_input<T>(id: &String, expected: &String, bytes: T)
    -> (out: Result<T,String>)
    ensures out.is_ok() == (id@ == expected@), out is Ok ==> out->Ok_0 == bytes,
        out is Err ==> out->Err_0@ == "E_PROTOCOL: prepared input identity"@,
{
    if *id == *expected { Ok(bytes) }
    else { Err("E_PROTOCOL: prepared input identity".to_string()) }
}

pub(crate) open spec fn bound_text(arg: Seq<char>, base: Seq<char>, candidate: Seq<char>) -> Seq<char> {
    if arg == "{base}"@ { base }
    else if arg == "{candidate}"@ { candidate }
    else { arg }
}

pub(crate) fn binding_args(template: &[String], base: &str, candidate: &str) -> (out: Vec<String>)
    ensures out.len() == template.len(),
        forall|j: int| 0 <= j < template.len() ==>
            (#[trigger] out@[j])@ == bound_text(template@[j]@, base@, candidate@),
{
    let mut out = Vec::with_capacity(template.len());
    let mut i = 0;
    while i < template.len()
        invariant i <= template.len(), out.len() == i,
            forall|j: int| 0 <= j < i ==>
                (#[trigger] out@[j])@ == bound_text(template@[j]@, base@, candidate@),
        decreases template.len() - i,
    {
        let arg = template[i].as_str();
        let value = if str::eq(arg, "{base}") { base.to_string() }
            else if str::eq(arg, "{candidate}") { candidate.to_string() }
            else { arg.to_string() };
        out.push(value);
        i += 1;
    }
    out
}

pub(crate) enum InvocationBase { Cwd, Root }

/// The entry program and config are relative to the caller. Context is host-relative.
pub(crate) fn invocation_path(index: usize, expected: &[String]) -> (base: Option<InvocationBase>)
    requires index < expected.len(),
    ensures base == (if index == 0 || expected@[index - 1]@ == "--config"@ { Some(InvocationBase::Cwd) }
        else if expected@[index - 1]@ == "--context"@ { Some(InvocationBase::Root) }
        else { None }),
{
    if index == 0 { return Some(InvocationBase::Cwd); }
    let previous = expected[index - 1].as_str();
    if str::eq(previous, "--config") { Some(InvocationBase::Cwd) }
    else if str::eq(previous, "--context") { Some(InvocationBase::Root) }
    else { None }
}

pub(crate) fn invoke_binding<T,E,F,B>(id: &String, expected: &String, error: B, invoke: F)
    -> (out: Result<T,E>)
    where F: FnOnce() -> Result<T,E>, B: FnOnce() -> E,
    requires id@ == expected@ ==> invoke.requires(()), id@ != expected@ ==> error.requires(()),
    ensures if id@ != expected@ { out is Err && error.ensures((), out->Err_0) } else { invoke.ensures((), out) },
{
    if *id != *expected { Err(error()) } else { invoke() }
}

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
