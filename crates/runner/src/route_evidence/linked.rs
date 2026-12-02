//! Observe a native link and the registered caller's requests over an inherited socket.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// A previous candidate or proof artifact cannot supply the linked input.
pub fn same_link_input(
    candidate: bool, library_path: bool, library_digest: bool, library_length: bool,
) -> (same: bool)
    ensures same == (candidate && library_path && library_digest && library_length),
{
    candidate && library_path && library_digest && library_length
}
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{Plan, admit, run_file};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::same_link_input;
    use crate::verified_verifier::{CompiledArtifact, sources};
    use crate::{CommandSpec, ProcessResult, file_identity, observation, sha256};
    use serde::{Deserialize, Serialize};
    use std::{
        collections::BTreeMap,
        fs::{self, File},
        io::{BufRead, BufReader, Read, Write},
        net::Shutdown,
        os::{fd::AsFd, unix::net::UnixStream},
        path::{Path, PathBuf},
        time::{Duration, Instant},
    };

    const SOCKET_ENV: &str = "CHRONO_LINKED_CALLER";
    const MAX_ARGUMENT: u64 = 4096;

    #[derive(Debug, Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    pub(crate) struct Tool {
        path: PathBuf,
        sha256: String,
    }

    /// Authored by the candidate's registered method, with tool pins resolved by the judge.
    #[derive(Debug, Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    pub(crate) struct Plan {
        pub proof: String,
        crate_name: String,
        state_directory: String,
        link_source: String,
        caller_source: String,
        caller_args: Vec<String>,
        caller_inputs: Vec<String>,
        linker: Tool,
        verus_support_directory: PathBuf,
        caller: Tool,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Run {
        plan: Plan,
        candidate: String,
        library: CompiledArtifact,
        environment: BTreeMap<String, String>,
        timeout_seconds: u64,
        output_limit_bytes: usize,
    }

    #[derive(Debug, Deserialize, Serialize, PartialEq, Eq)]
    #[serde(deny_unknown_fields)]
    struct Identity {
        sha256: String,
        length: u64,
    }

    impl Identity {
        fn read(root: &Path, path: &str) -> Result<Self, String> {
            let (sha256, length) = file_identity(&crate::no_symlink_parents(root, path)?)?;
            Ok(Self { sha256, length })
        }

        fn bytes(bytes: &[u8]) -> Self {
            Self {
                sha256: sha256(bytes),
                length: bytes.len() as u64,
            }
        }
    }

    #[derive(Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    struct Receipt {
        schema: String,
        candidate: String,
        library: CompiledArtifact,
        binary: Identity,
        dependency: Vec<u8>,
        caller_sources: Vec<Identity>,
        link: ProcessResult,
        caller: ProcessResult,
        invocations: Vec<ProcessResult>,
        invocation_error: Option<String>,
    }

    struct Outputs {
        directory: String,
        binary: String,
        dependency: String,
    }

    impl Plan {
        fn outputs(&self, library: &CompiledArtifact) -> Result<Outputs, String> {
            let path = std::str::from_utf8(&library.path).map_err(|e| e.to_string())?;
            crate::relative_path(path)?;
            for source in self.sources() {
                crate::relative_path(source)?;
            }
            let name = &self.crate_name;
            let expected = format!("{}/lib{name}.rlib", self.state_directory);
            if name.is_empty()
                || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                || !self.verus_support_directory.is_absolute()
                || path.contains([',', '='])
                || path != expected
            {
                return Err("invalid linked crate name or library path".into());
            }
            let directory = format!("{}/linked-{name}", self.state_directory);
            let binary = format!("{directory}/program");
            let dependency = format!("{binary}.d");
            Ok(Outputs {
                directory,
                binary,
                dependency,
            })
        }

        pub(crate) fn method_args(&self) -> Vec<String> {
            vec![
                "compiler-output-v1".into(),
                "run-linked".into(),
                format!("{}/linked-{}.json", self.state_directory, self.crate_name),
            ]
        }

        pub(crate) fn matches_verus(&self, executable: &Path) -> bool {
            executable.parent() == Some(self.verus_support_directory.as_path())
        }

        fn link_args(&self, library: &CompiledArtifact, outputs: &Outputs) -> Vec<String> {
            vec![
                "--crate-type=bin".into(),
                "--extern".into(),
                format!(
                    "{}={}",
                    self.crate_name,
                    String::from_utf8_lossy(&library.path)
                ),
                "-L".into(),
                format!("dependency={}", self.verus_support_directory.display()),
                format!(
                    "--emit=link={},dep-info={}",
                    outputs.binary, outputs.dependency
                ),
                "-Zchecksum-hash-algorithm=sha256".into(),
                self.link_source.clone(),
            ]
        }

        fn caller_args(&self) -> Vec<String> {
            let mut args = vec!["-B".into(), self.caller_source.clone()];
            args.extend_from_slice(&self.caller_args);
            args
        }

        pub(crate) fn sources(&self) -> impl Iterator<Item = &str> {
            [self.link_source.as_str(), self.caller_source.as_str()]
                .into_iter()
                .chain(self.caller_inputs.iter().map(String::as_str))
        }

        fn observe_caller_sources(&self, root: &Path) -> Result<Vec<Identity>, String> {
            self.sources()
                .skip(1)
                .map(|p| Identity::read(root, p))
                .collect()
        }
    }

    fn check_process(
        process: &ProcessResult,
        root: &Path,
        tool: &Tool,
        args: &[String],
    ) -> Result<(), String> {
        observation::process_success(process)?;
        if process.cwd != root
            || !root.is_absolute()
            || !tool.path.is_absolute()
            || process.executable != tool.path
            || process.sha256 != tool.sha256
            || !crate::verified_verifier::identifiers::valid_digest(process.sha256.as_bytes())
            || process.argv.first().map(Path::new) != Some(tool.path.as_path())
            || process.argv.get(1..) != Some(args)
            || process.stdin_sha256 != sha256(&[])
            || !process.stdout_complete
            || !process.stderr_complete
            || !process.owned_work_joined
            || process.exit_signal.is_some()
            || process.child_pid.is_none_or(|pid| pid == 0)
            || process.launcher_pid.is_none_or(|pid| pid == 0)
        {
            return Err("process does not match its registered launch".into());
        }
        Ok(())
    }

    pub(crate) fn admit(
        original: &[u8],
        plan: &Plan,
        candidate: &str,
        library: &CompiledArtifact,
        contents: &[Vec<u8>],
        limit: usize,
    ) -> Result<(), String> {
        if original.len() > limit {
            return Err("linked receipt exceeds the registered output bound".into());
        }
        let receipt: Receipt =
            crate::decode(original).map_err(|e| format!("linked receipt: {e}"))?;
        if receipt.schema != "chrono-linked-artifact/v1"
            || !same_link_input(
                receipt.candidate == candidate,
                receipt.library.path == library.path,
                receipt.library.sha256 == library.sha256,
                receipt.library.length == library.length,
            )
        {
            return Err("stale or mismatched candidate or admitted library".into());
        }
        let outputs = plan.outputs(library)?;
        let root = &receipt.link.cwd;
        check_process(
            &receipt.link,
            root,
            &plan.linker,
            &plan.link_args(library, &outputs),
        )?;
        let [source, caller_sources @ ..] = contents else {
            return Err("missing fixed candidate sources".into());
        };
        let targets = vec![
            outputs.dependency.into_bytes(),
            outputs.binary.as_bytes().to_vec(),
        ];
        let sources = vec![sources::SourceBinding {
            path: plan.link_source.as_bytes().to_vec(),
            sha256: sha256(source).into_bytes(),
            length: source.len() as u64,
        }];
        if !sources::matches_cargo_dependency(&receipt.dependency, &targets, &sources) {
            return Err("link compiler dependencies differ from fixed candidate sources".into());
        }
        if !receipt.caller_sources.into_iter().eq(caller_sources
            .iter()
            .map(|original| Identity::bytes(original)))
        {
            return Err("caller source differs from fixed candidate".into());
        }
        if let Some(error) = receipt.invocation_error {
            return Err(error);
        }
        if receipt.invocations.is_empty() {
            return Err("registered caller did not invoke the linked executable".into());
        }
        check_process(&receipt.caller, root, &plan.caller, &plan.caller_args())?;
        if receipt
            .caller
            .environment
            .get(SOCKET_ENV)
            .map(String::as_str)
            != Some("1")
            || receipt.caller.ownership_fds.is_none()
            || receipt.caller.launcher_pid != receipt.link.launcher_pid
        {
            return Err("caller lacks the registered invocation channel".into());
        }
        let binary = Tool {
            path: root.join(outputs.binary),
            sha256: receipt.binary.sha256,
        };
        if receipt.binary.length == 0 {
            return Err("linked executable has empty identity".into());
        }
        for invocation in receipt.invocations {
            let [_, argument] = invocation.argv.as_slice() else {
                return Err("invalid linked executable arguments".into());
            };
            if argument.len() as u64 >= MAX_ARGUMENT
                || argument.contains(['\n', '\0'])
                || invocation.launcher_pid != receipt.caller.launcher_pid
            {
                return Err("invocation does not belong to the registered caller launch".into());
            }
            check_process(&invocation, root, &binary, std::slice::from_ref(argument))?;
        }
        Ok(())
    }

    pub(crate) fn run_file(root: &Path, path: &str, mut output: impl Write) -> Result<(), String> {
        let file = File::open(crate::no_symlink_parents(root, path)?).map_err(|e| e.to_string())?;
        let mut bytes = Vec::new();
        let bound = crate::command_stream::COMMAND_HEADER_BYTES;
        file.take(bound as u64 + 1)
            .read_to_end(&mut bytes)
            .map_err(|e| e.to_string())?;
        if bytes.len() > bound {
            return Err("linked operation request exceeds 1 MiB".into());
        }
        let run: Run = crate::decode(&bytes)?;
        if run.plan.method_args()[2] != path {
            return Err("linked operation request differs from its execution path".into());
        }
        let limit = run.output_limit_bytes;
        let receipt = observe_with(root, run, crate::run_process_observed_for)?;
        let original = serde_json::to_vec(&receipt).map_err(|e| e.to_string())?;
        if original.len() > limit {
            return Err("linked receipt exceeds the registered output bound".into());
        }
        output.write_all(&original).map_err(|e| e.to_string())
    }

    fn observe_with(
        root: &Path,
        run: Run,
        invoke: impl Fn(&Path, &CommandSpec, &[u8], &str, Duration) -> Result<ProcessResult, String>
        + Sync,
    ) -> Result<Receipt, String> {
        let plan = &run.plan;
        let outputs = plan.outputs(&run.library)?;
        let library_path = std::str::from_utf8(&run.library.path).map_err(|e| e.to_string())?;
        let observed_library = Identity::read(root, library_path)?;
        if observed_library.sha256.as_bytes() != run.library.sha256
            || observed_library.length != run.library.length
        {
            return Err("library bytes differ from the admitted proof artifact".into());
        }
        if !crate::verified_verifier::identifiers::valid_oid(run.candidate.as_bytes())
            || !crate::verified_limits::valid_execution_bounds(
                run.timeout_seconds,
                run.output_limit_bytes,
            )
        {
            return Err("invalid linked operation candidate or execution limits".into());
        }
        let caller_sources = plan.observe_caller_sources(root)?;
        let directory = crate::no_symlink_parents(root, &outputs.directory)?;
        fs::create_dir(&directory)
            .map_err(|e| format!("fresh linked output {}: {e}", directory.display()))?;
        let command = |tool: &Tool, args, env| CommandSpec {
            program: tool.path.to_string_lossy().into_owned(),
            args,
            env,
            timeout_seconds: run.timeout_seconds,
            output_limit_bytes: run.output_limit_bytes,
        };
        let timeout = Duration::from_secs(run.timeout_seconds);
        let mut linker_env = run.environment.clone();
        linker_env.insert("RUSTC_BOOTSTRAP".into(), "1".into());
        let link_args = plan.link_args(&run.library, &outputs);
        let link = invoke(
            root,
            &command(&plan.linker, link_args.clone(), linker_env),
            &[],
            &plan.linker.sha256,
            timeout,
        )?;
        check_process(&link, root, &plan.linker, &link_args)
            .map_err(|error| format!("link exited {}: {error}\n{}", link.exit_code, link.stderr))?;
        if Identity::read(root, library_path)? != observed_library {
            return Err("proof library changed while linking".into());
        }
        let dependency_path = crate::no_symlink_parents(root, &outputs.dependency)?;
        let mut dependency = Vec::new();
        File::open(dependency_path)
            .map_err(|e| e.to_string())?
            .take(run.output_limit_bytes as u64 + 1)
            .read_to_end(&mut dependency)
            .map_err(|e| e.to_string())?;
        if dependency.len() > run.output_limit_bytes {
            return Err("link compiler dependencies exceed the registered output bound".into());
        }
        let binary = Identity::read(root, &outputs.binary)?;
        let program = Tool {
            path: root.join(&outputs.binary),
            sha256: binary.sha256.clone(),
        };
        let (socket, client) = UnixStream::pair().map_err(|e| e.to_string())?;
        let shutdown = socket.try_clone().map_err(|e| e.to_string())?;
        let mut caller_env = run.environment.clone();
        caller_env.insert(SOCKET_ENV.into(), "1".into());
        let caller_command = command(&plan.caller, plan.caller_args(), caller_env);
        let deadline = Instant::now()
            .checked_add(timeout)
            .ok_or("invalid caller deadline")?;
        let invoke = &invoke;
        let (caller, invocations, invocation_error) = std::thread::scope(|scope| {
            let broker = scope.spawn(|| {
                let mut socket = BufReader::new(socket);
                let mut invocations = Vec::new();
                let mut remaining = run.output_limit_bytes;
                let result = (|| {
                    loop {
                        let mut line = Vec::new();
                        (&mut socket)
                            .take(MAX_ARGUMENT + 1)
                            .read_until(b'\n', &mut line)
                            .map_err(|e| e.to_string())?;
                        if line.is_empty() {
                            return Ok(());
                        }
                        if line.len() as u64 > MAX_ARGUMENT
                            || line.pop() != Some(b'\n')
                            || line.contains(&0)
                        {
                            return Err("invalid linked caller argument".into());
                        }
                        if Identity::read(root, &outputs.binary)? != binary {
                            return Err("linked executable changed before invocation".into());
                        }
                        let argument = String::from_utf8(line).map_err(|e| e.to_string())?;
                        let child = invoke(
                            root,
                            &command(&program, vec![argument], run.environment.clone()),
                            &[],
                            &program.sha256,
                            deadline.saturating_duration_since(Instant::now()),
                        )?;
                        let mut response =
                            serde_json::to_vec(&child.stdout_bytes).map_err(|e| e.to_string())?;
                        response.push(b'\n');
                        let size = serde_json::to_vec(&child).map_err(|e| e.to_string())?.len();
                        remaining = remaining
                            .checked_sub(size)
                            .ok_or("linked invocations exceed the registered output bound")?;
                        let success = observation::process_success(&child);
                        invocations.push(child);
                        success?;
                        socket
                            .get_mut()
                            .write_all(&response)
                            .map_err(|e| e.to_string())?;
                    }
                })();
                let _ = socket.get_ref().shutdown(Shutdown::Both);
                (invocations, result.err())
            });
            let caller = crate::process_fds::Scope::new(&[client.as_fd()]).and_then(|_scope| {
                invoke(root, &caller_command, &[], &plan.caller.sha256, timeout)
            });
            let _ = shutdown.shutdown(Shutdown::Both);
            let (invocations, error) = broker
                .join()
                .map_err(|_| "linked invocation observer panicked")?;
            Ok::<_, String>((caller?, invocations, error))
        })?;
        if plan.observe_caller_sources(root)? != caller_sources {
            return Err("registered caller source changed during invocation".into());
        }
        Ok(Receipt {
            schema: "chrono-linked-artifact/v1".into(),
            candidate: run.candidate,
            library: run.library,
            binary,
            dependency,
            caller_sources,
            link,
            caller,
            invocations,
            invocation_error,
        })
    }
}
