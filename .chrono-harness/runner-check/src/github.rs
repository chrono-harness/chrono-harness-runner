//! GitHub's two-runner checkout check and tag/build/publish jobs.
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::{identifiers, policy};
#[cfg(not(verus_keep_ghost))]
use crate::{Failure, policy, succeeded};
#[cfg(not(verus_keep_ghost))]
use chrono_identifiers as identifiers;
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
/// The log projection and report reader must never run after a failed scoped check.
pub(crate) fn print_report<E, P, R>(checked: Result<(), E>, project: P, read: R)
    -> (out: Result<(bool, bool), E>)
    where P: FnOnce() -> Result<(), E>, R: FnOnce() -> Result<(bool, bool), E>,
    requires checked is Ok ==> project.requires(()),
        checked is Ok && project.ensures((), Ok::<(), E>(())) ==> read.requires(()),
    ensures match checked {
        Err(e) => out == Err::<(bool, bool), E>(e),
        Ok(()) => (out is Err && project.ensures((), Err::<(), E>(out->Err_0)))
            || (project.ensures((), Ok::<(), E>(())) && read.ensures((), out)),
    },
{
    checked?;
    project()?;
    read()
}

/// Checkout and release version selection share the event discriminator.
pub(crate) fn from_event<T, E, P, B>(event: &str, pull: P, other: B) -> (out: Result<T, E>)
    where P: FnOnce() -> Result<T, E>, B: FnOnce() -> Result<T, E>,
    requires event@ == "pull_request"@ ==> pull.requires(()),
        event@ != "pull_request"@ ==> other.requires(()),
    ensures if event@ == "pull_request"@ { pull.ensures((), out) } else { other.ensures((), out) },
{
    if identifiers::equal_text(event, "pull_request") { pull() } else { other() }
}

/// First parent is the comparison base only for a merge of the expected PR head.
pub(crate) fn check_base<T, E, S, H>(first: Result<T, E>, second: S, head: H, mismatch: E)
    -> (out: Result<T, E>)
    where S: FnOnce() -> Result<Vec<u8>, E>, H: FnOnce() -> Result<Vec<u8>, E>,
    requires first is Ok ==> second.requires(()),
        forall|p: Vec<u8>| first is Ok && #[trigger] second.ensures((), Ok::<Vec<u8>, E>(p))
            ==> head.requires(()),
    ensures match first {
        Err(e) => out == Err::<T, E>(e),
        Ok(base) => (out is Err && second.ensures((), Err::<Vec<u8>, E>(out->Err_0)))
            || exists|p: Vec<u8>| #[trigger] second.ensures((), Ok::<Vec<u8>, E>(p)) && (
                (out is Err && head.ensures((), Err::<Vec<u8>, E>(out->Err_0)))
                || exists|h: Vec<u8>| #[trigger] head.ensures((), Ok::<Vec<u8>, E>(h))
                    && out == if p@ == h@ { Ok(base) } else { Err(mismatch) }
            ),
    },
{
    let base = first?;
    let observed = second()?;
    let expected = head()?;
    if policy::same_parent(&observed, &expected) { Ok(base) } else { Err(mismatch) }
}

/// Unknown jobs cannot start any checkout, build or publication operation.
pub(crate) fn dispatch_job<E, C, S, B, P>(name: &str, check: C, source: S, build: B, publish: P, unknown: E)
    -> (out: Result<(), E>)
    where C: FnOnce() -> Result<(), E>, S: FnOnce() -> Result<(), E>,
        B: FnOnce() -> Result<(), E>, P: FnOnce() -> Result<(), E>,
    requires name@ == "check"@ ==> check.requires(()),
        name@ == "release-source"@ ==> source.requires(()),
        name@ == "release-build"@ ==> build.requires(()),
        name@ == "release-publish"@ ==> publish.requires(()),
    ensures if name@ == "check"@ { check.ensures((), out) }
        else if name@ == "release-source"@ { source.ensures((), out) }
        else if name@ == "release-build"@ { build.ensures((), out) }
        else if name@ == "release-publish"@ { publish.ensures((), out) }
        else { out == Err::<(), E>(unknown) },
{
    if identifiers::equal_text(name, "check") { check() }
    else if identifiers::equal_text(name, "release-source") { source() }
    else if identifiers::equal_text(name, "release-build") { build() }
    else if identifiers::equal_text(name, "release-publish") { publish() }
    else { Err(unknown) }
}

pub(crate) const ASSETS: [&str; 3] = [
    "chrono-harness-macos-aarch64",
    "chrono-harness-linux-x86_64",
    "chrono-harness-linux-aarch64",
];

/// Keep the exact tag observation. A failed verifier produces no output field.
pub(crate) fn release_source<T, E, W>(observation: Result<T, E>, write: W) -> (out: Result<(), E>)
    where W: FnOnce(&'static str, &'static str, T) -> Result<(), E>,
    requires observation is Ok ==> write.requires(("GITHUB_OUTPUT", "prerelease", observation->Ok_0)),
    ensures match observation {
        Err(e) => out == Err::<(), E>(e),
        Ok(v) => write.ensures(("GITHUB_OUTPUT", "prerelease", v), out),
    },
{
    write("GITHUB_OUTPUT", "prerelease", observation?)
}

/// A missing version on the first named package must not select a later duplicate.
pub(crate) fn package_version<'a>(rows: &[(&str, Option<&'a str>)]) -> (out: Option<&'a str>)
    ensures
        (out is None && forall|j: int| 0 <= j < rows.len() ==>
            #[trigger] rows@[j].0@ != "chrono-harness"@)
        || exists|i: int| 0 <= i < rows.len() && #[trigger] rows@[i].0@ == "chrono-harness"@
            && out == rows@[i].1 && forall|j: int| 0 <= j < i ==>
                #[trigger] rows@[j].0@ != "chrono-harness"@,
{
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(), forall|j: int| 0 <= j < i ==>
            #[trigger] rows@[j].0@ != "chrono-harness"@,
        decreases rows.len() - i,
    {
        if identifiers::equal_text(rows[i].0, "chrono-harness") { return rows[i].1; }
        i += 1;
    }
    None
}

/// A failed --version command must not open the help output or start --help.
pub(crate) fn observe_binary<V, H, E, F>(version: Result<V, E>, help: F)
    -> (out: Result<(V, H), E>)
    where F: FnOnce() -> Result<H, E>,
    requires version is Ok ==> help.requires(()),
    ensures match version {
        Err(e) => out == Err::<(V,H), E>(e),
        Ok(v) => match out {
            Err(e) => help.ensures((), Err::<H,E>(e)),
            Ok((observed, path)) => observed == v && help.ensures((), Ok::<H,E>(path)),
        },
    },
{
    let observed = version?;
    Ok((observed, help()?))
}

/// Only the observed binary may reach dist, after successful validation.
pub(crate) fn release_build<B, V, O, E, I, R, A, S>(built: Result<(), E>, identify: I,
    observe: R, accept: A, stage: S) -> (out: Result<(), E>)
    where I: FnOnce() -> Result<(B, V), E>, R: FnOnce(&B) -> Result<O, E>,
        A: FnOnce(V, &O) -> Result<(), E>, S: FnOnce(B, O) -> Result<(), E>,
    requires built is Ok ==> identify.requires(()),
        forall|b: B, v: V| built is Ok && #[trigger] identify.ensures((), Ok::<(B,V),E>((b,v)))
            ==> observe.requires((&b,)),
        forall|b: B, v: V, o: O| built is Ok && #[trigger] identify.ensures((), Ok::<(B,V),E>((b,v)))
            && #[trigger] observe.ensures((&b,), Ok::<O,E>(o)) ==> accept.requires((v, &o)),
        forall|b: B, v: V, o: O| built is Ok && #[trigger] identify.ensures((), Ok::<(B,V),E>((b,v)))
            && #[trigger] observe.ensures((&b,), Ok::<O,E>(o))
            && accept.ensures((v, &o), Ok::<(),E>(())) ==> stage.requires((b, o)),
    ensures if built is Err { out == built } else {
        (out is Err && identify.ensures((), Err::<(B,V), E>(out->Err_0)))
        || exists|b: B, v: V| #[trigger] identify.ensures((), Ok::<(B,V),E>((b,v))) && (
            (out is Err && observe.ensures((&b,), Err::<O,E>(out->Err_0)))
            || exists|o: O| #[trigger] observe.ensures((&b,), Ok::<O,E>(o)) && (
                (out is Err && accept.ensures((v, &o), out))
                || (accept.ensures((v, &o), Ok::<(),E>(())) && stage.ensures((b,o), out))
            )
        )
    },
{
    built?;
    let (binary, version) = identify()?;
    let observation = observe(&binary)?;
    accept(version, &observation)?;
    stage(binary, observation)
}

/// Hash and publish the same ordered assets, with the same checksum filename.
pub(crate) fn release_publish<E, H, P>(hash: H, publish: P) -> (out: Result<(), E>)
    where H: FnOnce([&'static str; 3], &'static str) -> Result<(), E>,
        P: FnOnce([&'static str; 3], &'static str) -> Result<(), E>,
    requires hash.requires((ASSETS, "SHA256SUMS")),
        hash.ensures((ASSETS, "SHA256SUMS"), Ok::<(),E>(())) ==> publish.requires((ASSETS, "SHA256SUMS")),
    ensures (out is Err && hash.ensures((ASSETS, "SHA256SUMS"), out))
        || (hash.ensures((ASSETS, "SHA256SUMS"), Ok::<(),E>(()))
            && publish.ensures((ASSETS, "SHA256SUMS"), out)),
{
    hash(ASSETS, "SHA256SUMS")?;
    publish(ASSETS, "SHA256SUMS")
}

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

/// Replay the candidate with the exact same base and checkout as the released runner.
pub(crate) fn scoped_reports<T, R, E, F>(base: &T, checkout: &T, released: &R, candidate: &R, run: F)
    -> (out: Result<(bool, bool), E>)
    where F: Fn(&R, &T, &T) -> Result<(bool, bool), E>,
    requires run.requires((released, base, checkout)),
        forall|keep: bool| #[trigger] run.ensures((released, base, checkout), Ok::<(bool,bool), E>((true, keep)))
            ==> run.requires((candidate, base, checkout)),
    ensures ((out is Err || (out matches Ok((false, _)))) && run.ensures((released, base, checkout), out))
        || ((exists|keep: bool| #[trigger] run.ensures((released, base, checkout), Ok::<(bool,bool), E>((true, keep))))
            && run.ensures((candidate, base, checkout), out)),
{
    let first = run(released, base, checkout);
    let replay = || -> (r: Result<(bool,bool), E>)
        requires (&run).requires((candidate, base, checkout)),
        ensures (&run).ensures((candidate, base, checkout), r),
    { run(candidate, base, checkout) };
    proof {
        if let Ok((true, keep)) = first {
            assert(run.ensures((released, base, checkout), Ok::<(bool,bool), E>((true, keep))));
            assert(run.requires((candidate, base, checkout)));
        }
    }
    let ghost observed = first;
    let out = final_report(first, replay);
    proof {
        if let Ok((true, keep)) = observed {
            assert(run.ensures((released, base, checkout), Ok::<(bool,bool), E>((true, keep))));
            assert(replay.ensures((), out));
            assert(run.ensures((candidate, base, checkout), out));
        }
    }
    out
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
// verus-boundary 7bffe0efc9e5ca3d32e37b997481c753d41b89674b03ef27ffb5a7844eda5d78 Decode the stored JSON fields into the status and ordered rows consumed by report_actions.
fn read_report() -> Job<(bool, bool)> {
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
// verus-boundary 76770bf6591ab05eb1db2d315c2d82176d0e9f032a2f7c49acb7b0d90019662c Supply Git and environment observations to from_event and check_base, and bind the scoped commands, projection and diff to scoped_reports, print_report and retain_receipts.
fn check() -> Job<()> {
    let git_revision = |name: &str| capture(Command::new("git").args(["rev-parse", name]));
    let candidate = git_revision("HEAD")?;
    let base = from_event(
        variable("GITHUB_EVENT_NAME")?.to_str().unwrap_or_default(),
        || {
            check_base(
                git_revision("HEAD^1"),
                || git_revision("HEAD^2").map(OsString::into_encoded_bytes),
                || {
                    variable("PR_HEAD")
                        .map(OsString::into_encoded_bytes)
                        .map_err(Failure::Io)
                },
                Failure::Child(1),
            )
        },
        || variable("BEFORE").map_err(Failure::Io),
    )?;
    let released = policy::required_value(
        policy::nonempty_value(Some(variable("RELEASED_RUNNER")?), |path| path.is_empty()),
        || io::Error::other("missing verified released runner"),
    )?;
    let verifier = capture(Command::new("mise").args(["which", "verus"]))?;
    fs::create_dir_all("target")?;
    let target = tempfile::Builder::new()
        .prefix("runner-self.")
        .rand_bytes(8)
        .tempdir_in(env::current_dir()?.join("target"))?;
    let run = |runner: &OsString, base: &OsString, candidate: &OsString| -> Job<(bool, bool)> {
        let stdout =
            File::create(PathBuf::from(variable("RUNNER_TEMP")?).join("check-output.json"))?;
        let status = Command::new("./check.sh")
            .arg("--scoped")
            .arg(runner)
            .arg(base)
            .arg(candidate)
            .env_clear()
            .env("HOME", variable("HOME")?)
            .env("PATH", variable("PATH")?)
            .env("TMPDIR", variable("TMPDIR")?)
            .env("VERUS", &verifier)
            .env("CARGO_TARGET_DIR", target.path())
            .stdout(stdout)
            .status()?;
        print_report(
            succeeded(status),
            || {
                succeeded(
                    Command::new("jq")
                        .args([
                            "{status: .response.status, results: .response.results}",
                            REPORT,
                        ])
                        .status()?,
                )
            },
            read_report,
        )
    };
    let report = scoped_reports(
        &base,
        &candidate,
        &released,
        &target.path().join("debug/chrono-harness").into_os_string(),
        run,
    );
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
        || append("GITHUB_ENV", "RUNNER_CHECK_RECEIPTS", OsStr::new("true")),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9a705d776aedea12aba7439559b3a0372d739eee6ee113760ceeba2ddc05f03b Pass the captured tag observation and output-file writer to release_source.
fn source_job() -> Job<()> {
    release_source(
        capture(
            Command::new("chrono-host-release")
                .arg("check-pushed-tag")
                .arg(variable("GITHUB_REF_NAME")?)
                .arg("--prerelease"),
        ),
        |file, key, value| append(file, key, &value),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 01350223e89dd70bba6fc58b898e70abaee72142c408a3aeeff39b598a015e01 Decode Cargo metadata and supply the ordered package rows to package_version and required_value.
fn metadata_version() -> Job<String> {
    let bytes = capture(Command::new("cargo").args([
        "metadata",
        "--no-deps",
        "--locked",
        "--format-version",
        "1",
    ]))?;
    let manifest: Value =
        serde_json::from_slice(bytes.as_encoded_bytes()).map_err(io::Error::from)?;
    let rows = manifest["packages"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|p| {
            (
                p["name"].as_str().unwrap_or_default(),
                p["version"].as_str(),
            )
        })
        .collect::<Vec<_>>();
    policy::required_value(package_version(&rows), || Failure::Child(4)).map(str::to_owned)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary dfbb525c783fc37082c613790bcf4d28948ebb9fe282f73e390fa16a5fb1c104 Bind build, version lookup, binary observation, acceptance and file copy to release_build, from_event and observe_binary.
fn build_job() -> Job<()> {
    release_build(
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
        ),
        || {
            let binary =
                PathBuf::from(variable("CARGO_TARGET_DIR")?).join("release/chrono-harness");
            let version = from_event(
                variable("GITHUB_EVENT_NAME")?.to_str().unwrap_or_default(),
                metadata_version,
                || {
                    let tag = variable("GITHUB_REF_NAME")?.to_string_lossy().into_owned();
                    Ok(tag[policy::tag_version_start(tag.as_bytes())..].to_owned())
                },
            )?;
            Ok((binary, version))
        },
        |binary| {
            observe_binary(capture(Command::new(binary).arg("--version")), || {
                let temp = PathBuf::from(variable("RUNNER_TEMP")?);
                let help = temp.join("runner-help");
                succeeded(
                    Command::new(binary)
                        .arg("--help")
                        .stdout(File::create(&help)?)
                        .status()?,
                )?;
                Ok((temp, help))
            })
        },
        |version, (observation, (_, help))| {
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
            )
        },
        |binary, (_, (temp, _))| {
            let dist = temp.join("dist");
            fs::create_dir(&dist)?;
            let mut asset = OsString::from("chrono-harness-");
            asset.push(variable("PLATFORM")?);
            fs::copy(binary, dist.join(asset))?;
            Ok(())
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 97c167a0317b2583604427c9fa180cb56433538cec9fa5819b44293bc57c58d5 Bind checksum output and the release command to the asset list and order enforced by release_publish.
fn publish_job() -> Job<()> {
    let tag = variable("GITHUB_REF_NAME")?;
    let prerelease = variable("PRERELEASE")?;
    let mut flag = OsString::from("--prerelease=");
    flag.push(prerelease);
    release_publish(
        |assets, checksums| {
            succeeded(
                Command::new("sha256sum")
                    .args(assets)
                    .stdout(File::create(checksums)?)
                    .status()?,
            )
        },
        |assets, checksums| {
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
                    .args(assets)
                    .arg(checksums)
                    .status()?,
            )
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 49e38d863913e4a46d63df15b823c4a2e886def12538c59f257dc53f208f6a5e Decode the job name and render the OS status returned by dispatch_job and native_status.
pub fn github(job: &OsStr) -> ExitCode {
    let result = dispatch_job(
        job.to_str().unwrap_or_default(),
        check,
        source_job,
        build_job,
        publish_job,
        Failure::Child(2),
    );
    ExitCode::from(super::native::native_status(result, |error| {
        eprintln!("runner workflow: {error}");
    }))
}
