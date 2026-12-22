//! GitHub's two-runner checkout check and tag/build/publish jobs.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use crate::{Failure, policy, succeeded};
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
use std::{
    env,
    ffi::{OsStr, OsString},
    fs::{self, File, OpenOptions},
    io::{self, Write},
    os::unix::ffi::OsStringExt,
    path::PathBuf,
    process::{Command, ExitCode, Stdio},
};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// Only the released runner can request a replay. Its error or final report wins otherwise.
pub(crate) fn final_report<E, F>(released: Result<(bool, bool), E>, candidate: F)
    -> (out: Result<(bool, bool), E>)
    where F: FnOnce() -> Result<(bool, bool), E>,
    requires released matches Ok((true, _)) ==> candidate.requires(()),
    ensures match released {
        Ok((true, _)) => candidate.ensures((), out),
        _ => out == released,
    },
{
    match released {
        Ok((true, _)) => candidate(),
        other => other,
    }
}

/// Without a receipt, a nonzero git diff status also requests retention.
pub(crate) fn retain_receipts<E, D, P>(report: Result<(bool, bool), E>, quiet: D, publish: P)
    -> (out: Result<(), E>)
    where D: FnOnce() -> Result<bool, E>, P: FnOnce() -> Result<(), E>,
    requires report matches Ok((_, false)) ==> quiet.requires(()),
        report is Ok ==> publish.requires(()),
    ensures match report {
        Err(e) => out == Err::<(), E>(e),
        Ok((_, true)) => publish.ensures((), out),
        Ok((_, false)) =>
            (quiet.ensures((), Ok::<bool, E>(true)) && out is Ok)
            || (quiet.ensures((), Ok::<bool, E>(false)) && publish.ensures((), out))
            || (out is Err && quiet.ensures((), Err::<bool, E>(out->Err_0))),
    },
{
    if report?.1 || !quiet()? {
        publish()
    } else {
        Ok(())
    }
}
}

#[cfg(not(verus_keep_ghost))]
const REPORT: &str = ".chrono-harness/state/check.json";
#[cfg(not(verus_keep_ghost))]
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
#[cfg(not(verus_keep_ghost))]
const ASSETS: [&str; 3] = [
    "chrono-harness-macos-aarch64",
    "chrono-harness-linux-x86_64",
    "chrono-harness-linux-aarch64",
];

#[cfg(not(verus_keep_ghost))]
type Job<T> = Result<T, Failure>;

#[cfg(not(verus_keep_ghost))]
// verus-boundary 08ec810c3483e14a0cb9628a8a1ccb43afad32f3df6da789888415cd4a651071 Supply the native OS value and missing-variable diagnostic to required_value.
fn variable(name: &str) -> io::Result<OsString> {
    policy::required_value(env::var_os(name), || {
        io::Error::other(format!("missing {name}"))
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 3437d7b64a506c0dfdce8b89ceec5623c7f20b94d65b0eb15975a56485234676 Bind child handles and output bytes to wait_after_spawn and captured, retaining native OsString encoding.
fn capture(command: &mut Command) -> Job<OsString> {
    let started = command
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn();
    let output = super::native::wait_after_spawn(started, |child| child.wait_with_output())?;
    policy::captured(succeeded(output.status), output.stdout).map(OsString::from_vec)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 4b65d6d3670d6d3189798479e8ab6d80ba138a0f06fbf03cc5ce9a6d39896f72 Supply the append handle, native key/value encoding and write_all to write_fields.
fn append(file: &str, key: &str, value: &OsStr) -> Job<()> {
    let opened =
        variable(file).and_then(|path| OpenOptions::new().create(true).append(true).open(path));
    super::native::write_fields(
        opened,
        &[key.as_bytes(), b"=", value.as_encoded_bytes(), b"\n"],
        |mut file, bytes| file.write_all(bytes),
    )
    .map_err(Failure::Io)
}

#[cfg(not(verus_keep_ghost))]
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

#[cfg(not(verus_keep_ghost))]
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
    let report = final_report(run(&released), || {
        run(target.path().join("debug/chrono-harness").as_os_str())
    });
    retain_receipts(
        report,
        || {
            Ok(Command::new("git")
                .args(["diff", "--quiet"])
                .arg(base)
                .arg(candidate)
                .arg("--")
                .args(RECEIPT_PATHS)
                .status()?
                .success())
        },
        || {
            append("GITHUB_ENV", "RUNNER_CHECK_RECEIPTS", OsStr::new("true"))?;
            Ok(())
        },
    )
}

#[cfg(not(verus_keep_ghost))]
fn release_source() -> Job<()> {
    let result = capture(
        Command::new("chrono-host-release")
            .arg("check-pushed-tag")
            .arg(variable("GITHUB_REF_NAME")?)
            .arg("--prerelease"),
    )?;
    append("GITHUB_OUTPUT", "prerelease", &result)
}

#[cfg(not(verus_keep_ghost))]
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

#[cfg(not(verus_keep_ghost))]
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

#[cfg(not(verus_keep_ghost))]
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
