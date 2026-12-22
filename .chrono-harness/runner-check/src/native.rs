//! Compile-bound native source checks and ordered Cargo proof collection for the runner.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use crate::{policy, roots};

use std::collections::BTreeMap;
use std::env;
use std::ffi::{OsStr, OsString};
use std::fs::{self, OpenOptions};
use std::io::{self, Write};
use std::os::fd::AsFd;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::os::unix::fs::symlink;
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, ExitStatus, Stdio};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// Terminate a record only after its original stream was successfully collected.
pub(crate) fn collect<E, F, G>(original: bool, run: F, terminate: G) -> (out: Result<(), E>)
    where F: FnOnce(&'static str, bool, usize) -> Result<(), E>, G: FnOnce() -> Result<(), E>,
    requires
        original ==> run.requires(("collect-cargo-proof-original", true, 62usize)) && terminate.requires(()),
        !original ==> run.requires(("collect-cargo-proof", false, 68usize)),
    ensures
        if original {
            let args = ("collect-cargo-proof-original", true, 62usize);
            (out is Err && run.ensures(args, out))
                || (run.ensures(args, Ok::<(), E>(())) && terminate.ensures((), out))
        } else {
            run.ensures(("collect-cargo-proof", false, 68usize), out)
        },
{
    if original {
        run("collect-cargo-proof-original", true, 62)?;
        terminate()
    } else {
        run("collect-cargo-proof", false, 68)
    }
}
}

#[cfg(not(verus_keep_ghost))]
const VERSION: &str = "0.2026.12.06.d8ac11a";
#[cfg(not(verus_keep_ghost))]
const COMMIT: &str = "d8ac11accc6e2977d3f2b528d81cca437b47f18f";

#[cfg(not(verus_keep_ghost))]
enum Failure {
    Child(u8),
    Io(io::Error),
}

#[cfg(not(verus_keep_ghost))]
impl From<io::Error> for Failure {
    fn from(error: io::Error) -> Self {
        Self::Io(error)
    }
}

// These diagnostics, including their original source locations, form part of
// the public check's failure output on incomplete developer installations.
#[cfg(not(verus_keep_ghost))]
trait Launch {
    fn spawn_at(&mut self, line: usize) -> Result<std::process::Child, Failure>;
    fn status_at(&mut self, line: usize) -> Result<ExitStatus, Failure> {
        Ok(self.spawn_at(line)?.wait()?)
    }
}

#[cfg(not(verus_keep_ghost))]
impl Launch for Command {
    fn spawn_at(&mut self, line: usize) -> Result<std::process::Child, Failure> {
        self.spawn().map_err(|error| {
            let program = self.get_program();
            let (description, status) = match error.kind() {
                io::ErrorKind::NotFound if !program.as_bytes().contains(&b'/') => {
                    ("command not found", 127)
                }
                io::ErrorKind::NotFound => ("No such file or directory", 127),
                io::ErrorKind::PermissionDenied => ("Permission denied", 126),
                _ => return Failure::Io(error),
            };
            let denied = if status == 126 && !program.as_bytes().contains(&b'/') {
                env::var_os("PATH").and_then(|path| {
                    env::split_paths(&path)
                        .map(|dir| dir.join(program))
                        .find(|p| p.exists())
                })
            } else {
                None
            };
            let name = denied.as_deref().map(Path::as_os_str).unwrap_or(program);
            eprintln!(
                ".chrono-harness/native-check.sh: line {line}: {}: {description}",
                name.to_string_lossy()
            );
            Failure::Child(status)
        })
    }
}

#[cfg(not(verus_keep_ghost))]
fn success(status: ExitStatus) -> Result<(), Failure> {
    let code = status
        .code()
        .unwrap_or_else(|| 128 + status.signal().unwrap_or(0));
    policy::command_result(code as u8).map_err(Failure::Child)
}

#[cfg(not(verus_keep_ghost))]
struct Commands {
    environment: BTreeMap<OsString, OsString>,
    contract: bool,
}

#[cfg(not(verus_keep_ghost))]
impl Commands {
    fn prepare(&self, program: impl AsRef<OsStr>) -> io::Result<Command> {
        let mut command = Command::new(program);
        command.envs(&self.environment);
        if matches!(
            policy::progress_stream(self.contract),
            policy::ProgressStream::Stderr
        ) {
            command.stdout(io::stderr().as_fd().try_clone_to_owned()?);
        }
        Ok(command)
    }
}

#[cfg(not(verus_keep_ghost))]
fn run(mut arguments: Vec<OsString>, legacy: bool) -> Result<(), Failure> {
    let scratch = PathBuf::from(
        env::var_os("CHRONO_NATIVE_SCRATCH")
            .filter(|v| !v.is_empty())
            .ok_or_else(|| io::Error::other("missing leased native check directory"))?,
    );
    let contract = arguments
        .first()
        .is_some_and(|v| v == "--cargo-verus-roots");
    if contract {
        arguments.remove(0);
    } else {
        arguments.clear();
    }
    let root = env::current_dir()?;
    let cargo_target = env::var_os("CARGO_TARGET_DIR")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| scratch.join("cargo"));
    let mut commands = Commands {
        environment: BTreeMap::from([
            (OsString::from("TMPDIR"), scratch.as_os_str().to_owned()),
            (
                OsString::from("CARGO_TARGET_DIR"),
                cargo_target.as_os_str().to_owned(),
            ),
        ]),
        contract,
    };
    if legacy {
        success(
            commands
                .prepare("python3")?
                .args(["-B", ".chrono-harness/test-native-check.py"])
                .status_at(14)?,
        )?;
    }
    success(
        commands
            .prepare("cargo")?
            .args(["fmt", "--check", "--all"])
            .status_at(15)?,
    )?;
    let mut build = commands.prepare("cargo")?;
    build
        .args([
            "build",
            "--locked",
            "--message-format=json-render-diagnostics",
            "--package",
            "chrono-harness",
        ])
        .stdout(fs::File::create(scratch.join("native.jsonl"))?);
    success(build.status_at(16)?)?;
    for (name, variable) in [
        ("chrono-test-git", "CHRONO_TEST_GIT"),
        ("chrono-test-git-profile", "CHRONO_TEST_GIT_PROFILE_BIN"),
    ] {
        let Some(tool) = super::find(OsStr::new(name)) else {
            eprintln!("{name} is required by runner tests");
            return Err(Failure::Child(1));
        };
        commands
            .environment
            .insert(variable.into(), tool.into_os_string());
    }
    success(
        commands
            .prepare("cargo")?
            .args([
                "build",
                "--locked",
                "--package",
                "chrono-harness-tests",
                "--bin",
                "chrono-test-diagnostics",
            ])
            .status_at(20)?,
    )?;
    let mock = scratch.join("mock-bin");
    fs::create_dir(&mock)?;
    symlink(
        &commands.environment[OsStr::new("CHRONO_TEST_GIT")],
        mock.join("git"),
    )?;
    symlink(
        cargo_target.join("debug/chrono-test-diagnostics"),
        mock.join("chrono-diagnostics"),
    )?;
    let mut path = mock.into_os_string();
    path.push(":");
    path.push(env::var_os("PATH").unwrap_or_default());
    commands.environment.insert("PATH".into(), path);
    success(
        commands
            .prepare("cargo")?
            .args([
                "test",
                "--locked",
                "--package",
                "chrono-harness-tests",
                "--",
                "--test-threads=2",
            ])
            .status_at(25)?,
    )?;
    let requests: Vec<Vec<u8>> = arguments.iter().map(|p| p.as_bytes().to_owned()).collect();
    let bootstrap = || commands.prepare("chrono-host-bootstrap");
    let sources: roots::Sources =
        serde_json::from_reader(fs::File::open(".chrono-harness/runner-check/sources.json")?)
            .map_err(io::Error::from)?;
    for entry in sources.native {
        let mut select = bootstrap()?;
        select
            .arg("select-native-cargo-library")
            .arg(root.join(entry.package).join("Cargo.toml"))
            .arg(scratch.join("native.jsonl"))
            .stdout(Stdio::piped());
        let child = select.spawn_at(32)?.wait_with_output()?;
        success(child.status)?;
        let mut stem = child.stdout;
        while stem.last() == Some(&b'\n') {
            stem.pop();
        }
        let status = bootstrap()?
            .args(["check-compiler-sources", "native"])
            .arg(OsString::from_vec(stem))
            .args(entry.sources)
            .status_at(33)?;
        success(status)?;
    }
    let verifier = env::var_os("VERUS")
        .filter(|v| !v.is_empty())
        .unwrap_or_else(|| "verus".into());
    let Some(verifier) = super::find(&verifier) else {
        return Err(Failure::Child(1));
    };
    let cargo_verus = verifier
        .parent()
        .unwrap_or(Path::new("."))
        .join("cargo-verus");
    let status = bootstrap()?
        .arg("run-cargo-proofs")
        .arg(&scratch)
        .arg("runner-proofs")
        .arg(&cargo_verus)
        .args([
            "Cargo.toml",
            "chrono-identifiers",
            "chrono-verifier",
            "chrono-runner-proof-expectations",
        ])
        .status_at(52)?;
    success(status)?;
    let records = scratch.join("cargo-roots.jsonl");
    for proof in sources.proofs {
        let (first, original) = proof
            .selection(&requests)
            .ok_or_else(|| io::Error::other("empty registered Cargo proof sources"))?;
        eprintln!("{} ({first})", proof.package);
        collect(
            original,
            |mode, record, line| {
                let mut command = bootstrap()?;
                command
                    .arg(mode)
                    .arg(&scratch)
                    .arg("runner-proofs")
                    .arg(&cargo_verus)
                    .args([
                        "Cargo.toml",
                        proof.package.as_str(),
                        VERSION,
                        COMMIT,
                        proof.manifest.as_str(),
                    ])
                    .args(&proof.sources);
                if record {
                    let output = OpenOptions::new()
                        .append(true)
                        .create(true)
                        .open(&records)?;
                    command.stdout(output);
                }
                success(command.status_at(line)?)
            },
            || {
                OpenOptions::new()
                    .append(true)
                    .open(&records)?
                    .write_all(b"\n")?;
                Ok(())
            },
        )?;
    }
    if !arguments.is_empty() {
        let status = Command::new(cargo_target.join("debug/chrono-harness"))
            .args(["compiler-output-v1", "pack-cargo-roots"])
            .arg(&records)
            .args(arguments)
            .envs(&commands.environment)
            .status_at(118)?;
        success(status)?;
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
pub fn native(arguments: Vec<OsString>) -> ExitCode {
    finish(run(arguments, false))
}

#[cfg(not(verus_keep_ghost))]
pub fn legacy_native(arguments: Vec<OsString>) -> ExitCode {
    finish(run(arguments, true))
}

#[cfg(not(verus_keep_ghost))]
fn finish(result: Result<(), Failure>) -> ExitCode {
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(Failure::Child(code)) => ExitCode::from(code),
        Err(Failure::Io(error)) => {
            eprintln!("native check: {error}");
            ExitCode::FAILURE
        }
    }
}
