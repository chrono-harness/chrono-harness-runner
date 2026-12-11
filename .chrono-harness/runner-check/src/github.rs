//! GitHub's two-runner checkout check and tag/build/publish jobs.
use crate::policy;
use serde_json::Value;
use std::{
    env,
    ffi::{OsStr, OsString},
    fs::{self, File, OpenOptions},
    io::{self, Write},
    os::unix::{ffi::OsStringExt, process::ExitStatusExt},
    path::PathBuf,
    process::{Command, ExitCode, ExitStatus, Stdio},
};

const REPORT: &str = ".chrono-harness/state/check.json";
const RECEIPT_PATHS: &[&str] = &[
    "crates/runner/src/verified_paths.rs",
    "crates/runner-tests/tests/verified_paths.rs",
    "crates/runner/src/prepared.rs",
    "crates/runner/src/verified_git_binding.rs",
    "crates/runner-tests/tests/verified_git_binding.rs",
    "crates/runner/src/retained_artifacts/session/publication.rs",
    "crates/runner/src/retained_artifacts/verified_release.rs",
    "crates/runner-tests/tests/verified_release.rs",
];
const ASSETS: [&str; 3] = [
    "chrono-harness-macos-aarch64",
    "chrono-harness-linux-x86_64",
    "chrono-harness-linux-aarch64",
];

enum Failure {
    Child(u8),
    Io(io::Error),
}
impl From<io::Error> for Failure {
    fn from(value: io::Error) -> Self {
        Self::Io(value)
    }
}
type Job<T> = Result<T, Failure>;

fn variable(name: &str) -> io::Result<OsString> {
    env::var_os(name).ok_or_else(|| io::Error::other(format!("missing {name}")))
}
fn succeeded(status: ExitStatus) -> Job<()> {
    let code = status
        .code()
        .unwrap_or_else(|| 128 + status.signal().unwrap_or(0));
    policy::command_result(code as u8).map_err(Failure::Child)
}
fn capture(command: &mut Command) -> Job<OsString> {
    let output = command
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()?
        .wait_with_output()?;
    succeeded(output.status)?;
    let mut line = output.stdout;
    while line.last() == Some(&b'\n') {
        line.pop();
    }
    Ok(OsString::from_vec(line))
}
fn append(file: &str, key: &str, value: &OsStr) -> Job<()> {
    let mut out = OpenOptions::new()
        .create(true)
        .append(true)
        .open(variable(file)?)?;
    out.write_all(key.as_bytes())?;
    out.write_all(b"=")?;
    out.write_all(value.as_encoded_bytes())?;
    out.write_all(b"\n")?;
    Ok(())
}

fn print_report() -> Job<(bool, bool)> {
    // jq provides the existing CLI log projection, including its indentation and stderr.
    succeeded(
        Command::new("jq")
            .args([
                "{status: .response.status, results: .response.results}",
                REPORT,
            ])
            .status()?,
    )?;
    let report: Value = serde_json::from_reader(File::open(REPORT)?).map_err(io::Error::from)?;
    let response = &report["response"];
    let rows = response["results"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|row| {
            (
                row["id"].as_str().unwrap_or_default().to_owned(),
                row["status"].as_str().unwrap_or_default().to_owned(),
            )
        })
        .collect::<Vec<_>>();
    Ok(policy::report_actions(
        response["status"].as_str().unwrap_or_default(),
        &rows,
    ))
}

fn check() -> Job<()> {
    let git_revision = |name: &str| capture(Command::new("git").args(["rev-parse", name]));
    let candidate = git_revision("HEAD")?;
    let base = if variable("GITHUB_EVENT_NAME")? == "pull_request" {
        let first = git_revision("HEAD^1")?;
        if !policy::same_parent(
            git_revision("HEAD^2")?.as_encoded_bytes(),
            variable("PR_HEAD")?.as_encoded_bytes(),
        ) {
            return Err(Failure::Child(1));
        }
        first
    } else {
        variable("BEFORE")?
    };
    let released = variable("RELEASED_RUNNER")?;
    if released.is_empty() {
        return Err(io::Error::other("missing verified released runner").into());
    }
    let verifier = capture(Command::new("mise").args(["which", "verus"]))?;
    fs::create_dir_all("target")?;
    let target = tempfile::Builder::new()
        .prefix("runner-self.")
        .rand_bytes(8)
        .tempdir_in(env::current_dir()?.join("target"))?;
    let run = |runner: &OsStr| -> Job<(bool, bool)> {
        let stdout =
            File::create(PathBuf::from(variable("RUNNER_TEMP")?).join("check-output.json"))?;
        let status = Command::new("./check.sh")
            .arg("--scoped")
            .arg(runner)
            .arg(&base)
            .arg(&candidate)
            .env_clear()
            .env("HOME", variable("HOME")?)
            .env("PATH", variable("PATH")?)
            .env("TMPDIR", variable("TMPDIR")?)
            .env("VERUS", &verifier)
            .env("CARGO_TARGET_DIR", target.path())
            .stdout(stdout)
            .status()?;
        succeeded(status)?;
        print_report()
    };
    let (rerun, mut receipts) = run(&released)?;
    if rerun {
        receipts = run(target.path().join("debug/chrono-harness").as_os_str())?.1;
    }
    if !receipts {
        // Bash's '! git diff --quiet' also retains the evidence on a Git error.
        receipts = !Command::new("git")
            .args(["diff", "--quiet"])
            .arg(base)
            .arg(candidate)
            .arg("--")
            .args(RECEIPT_PATHS)
            .status()?
            .success();
    }
    if receipts {
        append("GITHUB_ENV", "RUNNER_CHECK_RECEIPTS", OsStr::new("true"))?;
    }
    Ok(())
}

fn release_source() -> Job<()> {
    let result = capture(
        Command::new("chrono-host-release")
            .arg("check-pushed-tag")
            .arg(variable("GITHUB_REF_NAME")?)
            .arg("--prerelease"),
    )?;
    append("GITHUB_OUTPUT", "prerelease", &result)
}

fn release_build() -> Job<()> {
    succeeded(
        Command::new("cargo")
            .args([
                "build",
                "--release",
                "--locked",
                "--package",
                "chrono-harness",
            ])
            .status()?,
    )?;
    let binary = PathBuf::from(variable("CARGO_TARGET_DIR")?).join("release/chrono-harness");
    let version = if variable("GITHUB_EVENT_NAME")? == "pull_request" {
        let bytes = capture(Command::new("cargo").args([
            "metadata",
            "--no-deps",
            "--locked",
            "--format-version",
            "1",
        ]))?;
        let manifest: Value =
            serde_json::from_slice(bytes.as_encoded_bytes()).map_err(io::Error::from)?;
        manifest["packages"]
            .as_array()
            .and_then(|packages| packages.iter().find(|p| p["name"] == "chrono-harness"))
            .and_then(|p| p["version"].as_str())
            .ok_or(Failure::Child(4))?
            .to_owned()
    } else {
        let tag = variable("GITHUB_REF_NAME")?.to_string_lossy().into_owned();
        tag[policy::tag_version_start(tag.as_bytes())..].to_owned()
    };
    let observation = capture(Command::new(&binary).arg("--version"))?;
    let temp = PathBuf::from(variable("RUNNER_TEMP")?);
    let help = temp.join("runner-help");
    succeeded(
        Command::new(&binary)
            .arg("--help")
            .stdout(File::create(&help)?)
            .status()?,
    )?;
    let version = &version[..policy::stable_version_end(version.as_bytes())];
    succeeded(
        Command::new("cargo")
            .args([
                "run",
                "--quiet",
                "--release",
                "--locked",
                "--package",
                "chrono-harness-tests",
                "--example",
                "release_observation",
                "--",
            ])
            .arg(format!("chrono-harness {version}"))
            .arg(observation)
            .arg(help)
            .status()?,
    )?;
    let dist = temp.join("dist");
    fs::create_dir(&dist)?;
    let mut asset = OsString::from("chrono-harness-");
    asset.push(variable("PLATFORM")?);
    fs::copy(binary, dist.join(asset))?;
    Ok(())
}

fn release_publish() -> Job<()> {
    let tag = variable("GITHUB_REF_NAME")?;
    let prerelease = variable("PRERELEASE")?;
    let mut flag = OsString::from("--prerelease=");
    flag.push(prerelease);
    succeeded(
        Command::new("sha256sum")
            .args(ASSETS)
            .stdout(File::create("SHA256SUMS")?)
            .status()?,
    )?;
    succeeded(
        Command::new("gh")
            .args(["release", "create"])
            .arg(&tag)
            .arg("--repo")
            .arg(variable("GITHUB_REPOSITORY")?)
            .args(["--verify-tag", "--title"])
            .arg(tag)
            .arg("--generate-notes")
            .arg(flag)
            .args(ASSETS)
            .arg("SHA256SUMS")
            .status()?,
    )
}

pub fn github(job: &OsStr) -> ExitCode {
    let result = match job.to_str() {
        Some("check") => check(),
        Some("release-source") => release_source(),
        Some("release-build") => release_build(),
        Some("release-publish") => release_publish(),
        _ => Err(Failure::Child(2)),
    };
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(Failure::Child(code)) => ExitCode::from(code),
        Err(Failure::Io(error)) => {
            eprintln!("runner workflow: {error}");
            ExitCode::FAILURE
        }
    }
}
