//! Development, scoped CI, native proofs and scheduled maintenance for this checkout.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
mod github;
#[cfg(not(verus_keep_ghost))]
mod legacy;
#[cfg(not(verus_keep_ghost))]
mod native;
#[cfg(not(verus_keep_ghost))]
mod policy;
#[cfg(not(verus_keep_ghost))]
mod roots;

use std::env;
use std::ffi::{OsStr, OsString};
use std::fs;
use std::io;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{PermissionsExt, symlink};
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, ExitStatus};
#[cfg(not(verus_keep_ghost))]
use tempfile::Builder;

#[cfg(not(verus_keep_ghost))]
const USAGE: &str = "usage: ./check.sh [--native | --cargo-verus-roots ROOT ... | --scoped RUNNER BASE CANDIDATE | --maintain [--keep-seconds N]]";
#[cfg(not(verus_keep_ghost))]
const LINK: &str = "target/native-check-bootstrap";

#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub(crate) fn exec_failure_code(missing: bool) -> (code: u8)
    ensures code == if missing { 127u8 } else { 126u8 },
{
    if missing { 127 } else { 126 }
}

/// Unix child exits take precedence over signals. The caller reports the low byte.
pub(crate) fn child_code(exit: Option<i32>, signal: Option<i32>) -> (out: u8)
    ensures out == match exit {
        Some(n) => n as u8,
        None => match signal {
            Some(n) => (128 + n as int) as u8,
            None => 128u8,
        },
    },
{
    match exit {
        Some(n) => n as u8,
        None => (128i64 + signal.unwrap_or(0) as i64) as u8,
    }
}
}

#[cfg(not(verus_keep_ghost))]
type Failure = native::CheckFailure<io::Error>;

#[cfg(not(verus_keep_ghost))]
impl From<io::Error> for Failure {
    // verus-boundary 83dbb1fbe3703df53aec7d737c48725b06eda27a3ed9f0ad7df0e134821fcbbd Wrap the original OS error without changing its contents.
    fn from(value: io::Error) -> Self {
        Self::Io(value)
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e5e5e36e44e3b59a5edf4b7e39952c51427a64e348ad05466f07be7c96ef3d51 Supply Unix exit observations to child_code and command_result and wrap the rejected code.
fn succeeded(status: ExitStatus) -> Result<(), Failure> {
    policy::command_result(child_code(status.code(), status.signal())).map_err(Failure::Child)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5021be7d6bc99ceb3fd48737e8f22bacfea948353f37496ebb9deb414e84ae7d Print the supplied message and construct the platform exit code.
fn fail(message: &str, status: u8) -> ExitCode {
    eprintln!("{message}");
    ExitCode::from(status)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary dc66c952abd45688755dfada335ccee6b98de738c271dcd25f78a48675165a24 Supply the OS PATH directories and joined path observations in order to first_result.
fn search_path(program: &OsStr, accept: impl Fn(&Path) -> bool) -> Option<PathBuf> {
    let path = env::var_os("PATH")?;
    let directories: Vec<_> = env::split_paths(&path).collect();
    policy::first_result(&directories, |directory| {
        let candidate = directory.join(program);
        accept(&candidate).then_some(candidate)
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 15235644362ddbe3b11055e009d1abe80ef85c86ac3130981efcf8d24aa8d88a Bind Unix names and filesystem metadata to resolve_program and executable.
fn find(name: &OsStr) -> Option<PathBuf> {
    let path = Path::new(name);
    let executable = |file: &Path| {
        policy::executable(
            fs::metadata(file)
                .ok()
                .map(|m| (m.is_file(), m.permissions().mode())),
        )
    };
    policy::resolve_program(
        name.as_bytes(),
        || executable(path).then(|| path.to_owned()),
        || search_path(name, executable),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3ac6e2c6a61e274f68ac148baeb3eb4f98bef39de08ccd6097aa3b9e01baeb88 Invoke exec and pass its missing-file observation to exec_failure_code for the diagnostic.
fn start(command: &mut Command) -> ExitCode {
    let error = command.exec();
    let missing = error.kind() == io::ErrorKind::NotFound;
    fail(
        &format!("{}: {error}", command.get_program().to_string_lossy()),
        exec_failure_code(missing),
    )
}

#[cfg(not(verus_keep_ghost))]
fn native_dispatch(executable: &Path, arguments: &[OsString]) -> io::Result<ExitCode> {
    let Some(installed) = find(OsStr::new("chrono-host-bootstrap")) else {
        return Ok(ExitCode::FAILURE);
    };
    if !installed.is_absolute() {
        return Ok(fail(
            "expected the installed chrono-host-bootstrap on PATH",
            1,
        ));
    }
    let link = Path::new(LINK);
    if Path::new("target").is_symlink() || (link.exists() && !link.is_symlink()) {
        return Ok(fail(
            "expected a physical target directory and a managed bootstrap link",
            1,
        ));
    }
    fs::create_dir_all("target")?;
    let installed = fs::canonicalize(installed)?;
    if fs::read_link(link).ok().as_ref() != Some(&installed) {
        let temporary = Builder::new()
            .prefix("bootstrap-link.")
            .tempdir_in("target")?;
        let new_link = temporary.path().join("link");
        symlink(&installed, &new_link)?;
        fs::rename(new_link, link)?;
    }
    let mut command = Command::new(link);
    command
        .args(["native-scratch", "run"])
        .arg(executable)
        .arg("--in-native-scratch")
        .args(arguments);
    Ok(start(&mut command))
}

#[cfg(not(verus_keep_ghost))]
fn scoped(arguments: &[OsString]) -> io::Result<ExitCode> {
    let verifier = match env::var_os("VERUS").filter(|v| !v.is_empty()) {
        Some(v) => v,
        None => match find(OsStr::new("verus")) {
            Some(v) => v.into_os_string(),
            None => return Ok(ExitCode::FAILURE),
        },
    };
    fs::create_dir_all("target")?;
    let bin = Builder::new()
        .prefix("scoped-tools.")
        .rand_bytes(8)
        .tempdir_in(env::current_dir()?.join("target"))?;
    for tool in [
        "chrono-judge-ci",
        "chrono-judge-filemap",
        "chrono-judge-projects",
        "chrono-judge-registration",
        "chrono-judge-routes",
        "chrono-diagnostics",
        "chrono-host-bootstrap",
    ] {
        let path = find(OsStr::new(tool)).unwrap_or_default();
        if path.as_os_str().is_empty() {
            // An empty symlink target gives different results on BSD and GNU systems.
            let status = Command::new("ln")
                .arg("-s")
                .arg(path)
                .arg(bin.path().join(tool))
                .status()?;
            if !status.success() {
                return Ok(ExitCode::from(child_code(status.code(), status.signal())));
            }
        } else {
            symlink(path, bin.path().join(tool))?;
        }
    }
    let runner = bin.path().join("chrono-harness");
    symlink(&arguments[0], &runner)?;
    let mut path = bin.path().as_os_str().to_owned();
    path.push(":");
    path.push(env::var_os("PATH").unwrap_or_default());
    // The system env utility supplies the platform's original launch status and diagnostic.
    let mut command = Command::new("env");
    command.arg(&runner);
    command.env_clear().env("PATH", path).env("VERUS", verifier);
    for name in [
        "HOME",
        "TMPDIR",
        "CARGO_HOME",
        "RUSTUP_HOME",
        "CARGO_TARGET_DIR",
    ] {
        if let Some(v) = env::var_os(name) {
            command.env(name, v);
        }
    }
    let status = command
        .args(["check", "--config", ".chrono-harness/check.json", "--base"])
        .arg(&arguments[1])
        .arg("--candidate")
        .arg(&arguments[2])
        .status()?;
    Ok(ExitCode::from(child_code(status.code(), status.signal())))
}

#[cfg(not(verus_keep_ghost))]
fn run() -> io::Result<ExitCode> {
    let mut argv = env::args_os().skip(1);
    match argv.next().as_deref() {
        Some(value) if value == OsStr::new("--github-job") => {
            return Ok(match (argv.next(), argv.next()) {
                (Some(job), None) => github::github(&job),
                _ => ExitCode::from(2),
            });
        }

        Some(value) if value == OsStr::new("--legacy-mode") => {
            let arguments: Vec<_> = argv.collect();
            let first = arguments.first().and_then(|a| a.to_str()).unwrap_or("");
            let mode = match policy::native_script(arguments.len(), first) {
                policy::NativeScript::Development => "development",
                policy::NativeScript::CargoArchive => "archive",
                policy::NativeScript::Retention => "retention",
            };
            println!("{mode}");
            return Ok(ExitCode::SUCCESS);
        }
        Some(value) if value == OsStr::new("--legacy-native") => {
            return Ok(native::legacy_native(argv.collect()));
        }
        Some(value) if value == OsStr::new("--legacy-cargo") => {
            return Ok(legacy::pack(argv.collect()));
        }
        Some(value) if value == OsStr::new("--legacy-list") => {
            println!("NativeDirectoryTest.{}", legacy::PACK_CASE);
            return Ok(ExitCode::SUCCESS);
        }
        Some(value) if value == OsStr::new("--legacy-case") => {
            return Ok(legacy::case(argv.next().as_deref()));
        }
        Some(value) if value == OsStr::new("--in-native-scratch") => {
            return Ok(native::native(argv.collect()));
        }
        Some(value) if value == OsStr::new("--checkout-entry") => (),
        _ => return Ok(fail(USAGE, 2)),
    }
    let Some(machine) = argv.next() else {
        return Ok(fail(USAGE, 2));
    };
    let Some(script) = argv.next().map(PathBuf::from) else {
        return Ok(fail(USAGE, 2));
    };
    let dir = script
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    env::set_current_dir(dir)?;
    let arguments: Vec<OsString> = argv.collect();
    let argument = |index: usize| arguments.get(index).and_then(|v| v.to_str()).unwrap_or("");
    match policy::invocation(arguments.len(), argument(0), argument(1)) {
        policy::Invocation::Development => {
            let mut command = Command::new("chrono-host-bootstrap");
            command
                .arg("development-check")
                .arg(env::current_dir()?.join("check.sh"))
                .args(["refs/remotes/origin/dev", "chrono-harness"]);
            let with_base = env::var_os("CHRONO_CHECK_BASE");
            if let Some(base) = &with_base {
                command.arg(base);
            }
            let error = command.exec();
            if error.kind() == io::ErrorKind::NotFound {
                // The historical public entry reports its invoked path and distinguishes the explicit-base branch.
                let line = if with_base.is_some() { 9 } else { 11 };
                return Ok(fail(
                    &format!(
                        "{}: line {line}: exec: chrono-host-bootstrap: not found",
                        script.display()
                    ),
                    127,
                ));
            }
            Ok(fail(&format!("chrono-host-bootstrap: {error}"), 126))
        }
        policy::Invocation::Native => native_dispatch(&env::current_exe()?, &[]),
        policy::Invocation::Proofs => native_dispatch(&env::current_exe()?, &arguments),
        policy::Invocation::Scoped => scoped(&arguments[1..]),
        policy::Invocation::Maintenance => {
            let keep = arguments
                .get(2)
                .map(OsString::as_os_str)
                .filter(|v| !v.is_empty())
                .unwrap_or(OsStr::new("86400"));
            let platform = match (env::consts::OS, env::consts::ARCH) {
                ("macos", "aarch64") => "macos-aarch64",
                ("linux", "x86_64") => "linux-x86_64",
                _ => {
                    return Ok(fail(
                        &format!(
                            "Unsupported maintenance platform {}",
                            machine.to_string_lossy()
                        ),
                        2,
                    ));
                }
            };
            let status = Command::new(format!(
                ".chrono-harness/maintenance/chrono-native-maintain-{platform}"
            ))
            .arg(keep)
            .status()?;
            if !status.success() {
                return Ok(ExitCode::from(child_code(status.code(), status.signal())));
            }
            if fs::symlink_metadata(LINK).is_ok() {
                return Ok(start(
                    Command::new(LINK)
                        .args(["native-scratch", "maintain"])
                        .arg(keep),
                ));
            }
            Ok(ExitCode::SUCCESS)
        }
        policy::Invocation::Usage => Ok(fail(USAGE, 2)),
    }
}

#[cfg(not(verus_keep_ghost))]
fn main() -> ExitCode {
    match run() {
        Ok(status) => status,
        Err(error) => fail(&format!("runner check: {error}"), 1),
    }
}
