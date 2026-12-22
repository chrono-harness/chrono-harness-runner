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

#[cfg(verus_keep_ghost)]
use super::{identifiers, policy};
#[cfg(not(verus_keep_ghost))]
use chrono_identifiers as identifiers;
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
pub(crate) enum LinkError { Missing, Relative, Unmanaged }

/// Refuse an unowned target before creating a directory or probing through a symlink.
pub(crate) fn native_dispatch<P, T, X, S>(installed: Option<(P, bool)>, target_link: T,
    present: X, managed: S) -> (out: Result<P, LinkError>)
    where T: FnOnce() -> bool, X: FnOnce() -> bool, S: FnOnce() -> bool,
    requires
        (installed matches Some((_, true))) ==> target_link.requires(()),
        (installed matches Some((_, true))) && target_link.ensures((), false) ==> present.requires(()),
        (installed matches Some((_, true))) && target_link.ensures((), false)
            && present.ensures((), true) ==> managed.requires(()),
    ensures match installed {
        None => out == Err::<P, LinkError>(LinkError::Missing),
        Some((_, false)) => out == Err::<P, LinkError>(LinkError::Relative),
        Some((path, true)) => match out {
            Err(e) => e == LinkError::Unmanaged && (target_link.ensures((), true)
                || (target_link.ensures((), false) && present.ensures((), true)
                    && managed.ensures((), false))),
            Ok(value) => value == path && target_link.ensures((), false)
                && (present.ensures((), false) || (present.ensures((), true)
                    && managed.ensures((), true))),
        },
    },
{
    match installed {
        None => Err(LinkError::Missing),
        Some((_, false)) => Err(LinkError::Relative),
        Some((path, true)) => {
            if target_link() || (present() && !managed()) { Err(LinkError::Unmanaged) }
            else { Ok(path) }
        },
    }
}

/// Reuse a matching link. Otherwise publish the staged link before launching.
pub(crate) fn activate_link<T, L, R, E, C, S, P, A>(installed: T, current: Option<T>,
    same: C, stage: S, publish: P, launch: A) -> (out: Result<R, E>)
    where C: FnOnce(&T, &T) -> bool, S: FnOnce(T) -> Result<L, E>,
        P: FnOnce(L) -> Result<(), E>, A: FnOnce() -> R,
    requires
        current is Some ==> same.requires((&current->Some_0, &installed)),
        (current is None || same.ensures((&current->Some_0, &installed), false))
            ==> stage.requires((installed,)),
        forall|l: L| (current is None || same.ensures((&current->Some_0, &installed), false))
            && #[trigger] stage.ensures((installed,), Ok::<L, E>(l)) ==> publish.requires((l,)),
        current is Some && same.ensures((&current->Some_0, &installed), true) ==> launch.requires(()),
        forall|l: L| (current is None || same.ensures((&current->Some_0, &installed), false))
            && #[trigger] stage.ensures((installed,), Ok::<L, E>(l))
            && publish.ensures((l,), Ok::<(), E>(())) ==> launch.requires(()),
    ensures
        (current is Some && same.ensures((&current->Some_0, &installed), true)
            && out is Ok && launch.ensures((), out->Ok_0))
        || ((current is None || same.ensures((&current->Some_0, &installed), false))
            && match out {
                Err(e) => stage.ensures((installed,), Err::<L, E>(e))
                    || exists|l: L| #[trigger] stage.ensures((installed,), Ok::<L, E>(l))
                        && publish.ensures((l,), Err::<(), E>(e)),
                Ok(r) => launch.ensures((), r) && exists|l: L|
                    #[trigger] stage.ensures((installed,), Ok::<L, E>(l))
                        && publish.ensures((l,), Ok::<(), E>(())),
            }),
{
    let reuse = match current { Some(old) => same(&old, &installed), None => false };
    if !reuse { publish(stage(installed)?)?; }
    Ok(launch())
}

/// Only a missing verifier override may fall back to PATH.
pub(crate) fn scoped<T, E, F>(configured: Option<T>, lookup: F, missing: E)
    -> (out: Result<T, E>)
    where F: FnOnce() -> Option<T>,
    requires configured is None ==> lookup.requires(()),
    ensures match configured {
        Some(v) => out == Ok::<T, E>(v),
        None => match out {
            Ok(v) => lookup.ensures((), Some(v)),
            Err(e) => e == missing && lookup.ensures((), None),
        },
    },
{
    match configured {
        Some(v) => Ok(v),
        None => match lookup() { Some(v) => Ok(v), None => Err(missing) },
    }
}

/// Scoped checks expose the tools in installation order and only the declared caller settings.
pub(crate) fn scoped_tools() -> (tools: [&'static str; 7])
    ensures tools@ == seq!["chrono-judge-ci", "chrono-judge-filemap", "chrono-judge-projects",
        "chrono-judge-registration", "chrono-judge-routes", "chrono-diagnostics", "chrono-host-bootstrap"],
{
    ["chrono-judge-ci", "chrono-judge-filemap", "chrono-judge-projects",
        "chrono-judge-registration", "chrono-judge-routes", "chrono-diagnostics", "chrono-host-bootstrap"]
}

pub(crate) fn scoped_environment() -> (keys: [&'static str; 5])
    ensures keys@ == seq!["HOME", "TMPDIR", "CARGO_HOME", "RUSTUP_HOME", "CARGO_TARGET_DIR"],
{
    ["HOME", "TMPDIR", "CARGO_HOME", "RUSTUP_HOME", "CARGO_TARGET_DIR"]
}
/// Preserve the platform ln behavior for an empty target.
pub(crate) fn scoped_tool<T, E, M, L>(path: Option<T>, empty: M, link: L) -> (out: Result<(), E>)
    where M: FnOnce() -> Result<(), E>, L: FnOnce(T) -> Result<(), E>,
    requires path is None ==> empty.requires(()),
        path is Some ==> link.requires((path->Some_0,)),
    ensures match path {
        None => empty.ensures((), out),
        Some(p) => link.ensures((p,), out),
    },
{
    match path { None => empty(), Some(p) => link(p) }
}

pub(crate) enum Entry<T> {
    Github(T), InvalidJob, LegacyMode(Vec<T>), LegacyNative(Vec<T>), LegacyCargo(Vec<T>),
    LegacyList, LegacyCase(Option<T>), Scratch(Vec<T>), Checkout(T, T, Vec<T>), Usage,
}

/// Only the public checkout entry consumes a machine name and script path.
/// Private native and archive modes retain their original Unix arguments.
pub(crate) fn run<T>(mode: &str, mut args: Vec<T>) -> (out: Entry<T>)
    ensures
        if mode@ == "--github-job"@ {
            if args.len() == 1 { out == Entry::Github(args@[0]) } else { out is InvalidJob }
        } else if mode@ == "--legacy-mode"@ { out == Entry::LegacyMode(args) }
        else if mode@ == "--legacy-native"@ { out == Entry::LegacyNative(args) }
        else if mode@ == "--legacy-cargo"@ { out == Entry::LegacyCargo(args) }
        else if mode@ == "--legacy-list"@ { out is LegacyList }
        else if mode@ == "--legacy-case"@ {
            out == Entry::LegacyCase(if args.len() == 0 { None } else { Some(args@[0]) })
        } else if mode@ == "--in-native-scratch"@ { out == Entry::Scratch(args) }
        else if mode@ == "--checkout-entry"@ && args.len() >= 2 {
            match out {
                Entry::Checkout(machine, script, tail) => machine == args@[0] && script == args@[1]
                    && tail@ == args@.skip(2),
                _ => false,
            }
        } else { out is Usage },
{
    if identifiers::equal_text(mode, "--github-job") {
        if args.len() == 1 { Entry::Github(args.remove(0)) } else { Entry::InvalidJob }
    } else if identifiers::equal_text(mode, "--legacy-mode") { Entry::LegacyMode(args) }
    else if identifiers::equal_text(mode, "--legacy-native") { Entry::LegacyNative(args) }
    else if identifiers::equal_text(mode, "--legacy-cargo") { Entry::LegacyCargo(args) }
    else if identifiers::equal_text(mode, "--legacy-list") { Entry::LegacyList }
    else if identifiers::equal_text(mode, "--legacy-case") {
        Entry::LegacyCase(if args.is_empty() { None } else { Some(args.remove(0)) })
    } else if identifiers::equal_text(mode, "--in-native-scratch") { Entry::Scratch(args) }
    else if identifiers::equal_text(mode, "--checkout-entry") && args.len() >= 2 {
        let ghost original = args@;
        let machine = args.remove(0);
        let script = args.remove(0);
        assert(args@ =~= original.skip(2));
        Entry::Checkout(machine, script, args)
    } else { Entry::Usage }
}

pub(crate) enum Checkout<'a, T> {
    Development,
    Native(&'a [T]),
    Scoped(&'a T, &'a T, &'a T),
    Maintenance(Option<&'a T>),
    Usage,
}

/// Decode option names only. Forward paths, roots and revisions byte-for-byte.
pub(crate) fn checkout<'a, T>(args: &'a [T], first: &str, second: &str) -> (out: Checkout<'a, T>)
    ensures if args.len() == 0 { out is Development }
        else if args.len() == 1 && first@ == "--native"@ {
            out is Native && out->Native_0.len() == 0
        } else if args.len() >= 2 && first@ == "--cargo-verus-roots"@ {
            out == Checkout::Native(args)
        } else if args.len() == 4 && first@ == "--scoped"@ {
            out == Checkout::Scoped(&args@[1], &args@[2], &args@[3])
        } else if first@ == "--maintain"@ && args.len() == 1 { out == Checkout::<T>::Maintenance(None) }
        else if first@ == "--maintain"@ && args.len() == 3 && second@ == "--keep-seconds"@ {
            out == Checkout::Maintenance(Some(&args@[2]))
        } else { out is Usage },
{
    match policy::invocation(args.len(), first, second) {
        policy::Invocation::Development => Checkout::Development,
        policy::Invocation::Native => Checkout::Native(&[]),
        policy::Invocation::Proofs => Checkout::Native(args),
        policy::Invocation::Scoped => Checkout::Scoped(&args[1], &args[2], &args[3]),
        policy::Invocation::Maintenance =>
            Checkout::Maintenance(if args.len() == 3 { Some(&args[2]) } else { None }),
        policy::Invocation::Usage => Checkout::Usage,
    }
}

pub(crate) fn maintenance_platform(os: &str, arch: &str) -> (out: Option<&'static str>)
    ensures out == if os@ == "macos"@ && arch@ == "aarch64"@ { Some("macos-aarch64") }
        else if os@ == "linux"@ && arch@ == "x86_64"@ { Some("linux-x86_64") }
        else { None },
{
    if identifiers::equal_text(os, "macos") && identifiers::equal_text(arch, "aarch64") {
        Some("macos-aarch64")
    } else if identifiers::equal_text(os, "linux") && identifiers::equal_text(arch, "x86_64") {
        Some("linux-x86_64")
    } else { None }
}

/// Existing scratch allocations are visited only after successful bundled maintenance.
pub(crate) fn maintain<R, E, P, A>(bundled: Result<(), E>, present: P, launch: A, offline: R)
    -> (out: Result<R, E>)
    where P: FnOnce() -> bool, A: FnOnce() -> R,
    requires bundled is Ok ==> present.requires(()),
        bundled is Ok && present.ensures((), true) ==> launch.requires(()),
    ensures match bundled {
        Err(e) => out == Err::<R, E>(e),
        Ok(()) => out is Ok && ((present.ensures((), false) && out->Ok_0 == offline)
            || (present.ensures((), true) && launch.ensures((), out->Ok_0))),
    },
{
    bundled?;
    Ok(if present() { launch() } else { offline })
}

pub(crate) fn development_line(missing: bool, with_base: bool) -> (line: Option<usize>)
    ensures line == if missing { Some(if with_base { 9usize } else { 11usize }) } else { None },
{
    if missing { Some(if with_base { 9 } else { 11 }) } else { None }
}

pub(crate) fn complete<R, E, F>(result: Result<R, E>, report: F) -> (out: R)
    where F: FnOnce(E) -> R,
    requires result is Err ==> report.requires((result->Err_0,)),
    ensures match result {
        Ok(status) => out == status,
        Err(e) => report.ensures((e,), out),
    },
{
    match result { Ok(status) => status, Err(error) => report(error) }
}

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
// verus-boundary 9ed417a8def2cae2d32615db4d4806a443ed8b40a749ed0ba0dd2b970f4f20af Provide path observations to native_dispatch and bind activate_link to staging, rename and exec.
fn launch_native(executable: &Path, arguments: &[OsString]) -> io::Result<ExitCode> {
    let link = Path::new(LINK);
    let installed = find(OsStr::new("chrono-host-bootstrap")).map(|path| {
        let absolute = path.is_absolute();
        (path, absolute)
    });
    let installed = match native_dispatch(
        installed,
        || Path::new("target").is_symlink(),
        || link.exists(),
        || link.is_symlink(),
    ) {
        Err(LinkError::Missing) => return Ok(ExitCode::FAILURE),
        Err(LinkError::Relative) => {
            return Ok(fail(
                "expected the installed chrono-host-bootstrap on PATH",
                1,
            ));
        }
        Err(LinkError::Unmanaged) => {
            return Ok(fail(
                "expected a physical target directory and a managed bootstrap link",
                1,
            ));
        }
        Ok(path) => path,
    };
    fs::create_dir_all("target")?;
    let installed = fs::canonicalize(installed)?;
    activate_link(
        installed,
        fs::read_link(link).ok(),
        |old, expected| old == expected,
        |installed| {
            let temporary = Builder::new()
                .prefix("bootstrap-link.")
                .tempdir_in("target")?;
            symlink(&installed, temporary.path().join("link"))?;
            Ok(temporary)
        },
        |temporary| fs::rename(temporary.path().join("link"), link),
        || {
            let mut command = Command::new(link);
            command
                .args(["native-scratch", "run"])
                .arg(executable)
                .arg("--in-native-scratch")
                .args(arguments);
            start(&mut command)
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 33bef5a98c906b4da2e0e469550eafc2ad20a0cc452c3f8cecb5b46802d1c396 Bind scoped verifier lookup, ordered check_group and scoped_tool to symlinks, ln and the env command.
fn launch_scoped(program: &OsStr, base: &OsStr, candidate: &OsStr) -> Result<ExitCode, Failure> {
    let verifier = scoped(
        policy::nonempty_value(env::var_os("VERUS"), |v| v.is_empty()),
        || find(OsStr::new("verus")).map(PathBuf::into_os_string),
        Failure::Child(1),
    )?;
    fs::create_dir_all("target")?;
    let bin = Builder::new()
        .prefix("scoped-tools.")
        .rand_bytes(8)
        .tempdir_in(env::current_dir()?.join("target"))?;
    native::check_group(
        &scoped_tools(),
        |&tool| {
            let path = policy::nonempty_value(find(OsStr::new(tool)), |p| p.as_os_str().is_empty());
            let dest = bin.path().join(tool);
            scoped_tool(
                path,
                || {
                    // An empty symlink target gives different results on BSD and GNU systems.
                    succeeded(Command::new("ln").arg("-s").arg("").arg(&dest).status()?)
                },
                |path| symlink(path, &dest).map_err(Failure::Io),
            )
        },
        || {
            let runner = bin.path().join("chrono-harness");
            symlink(program, &runner)?;
            let mut path = bin.path().as_os_str().to_owned();
            path.push(":");
            path.push(env::var_os("PATH").unwrap_or_default());
            // The system env utility supplies the platform's original launch status and diagnostic.
            let mut command = Command::new("env");
            command.arg(&runner);
            command.env_clear().env("PATH", path).env("VERUS", verifier);
            command.envs(
                scoped_environment()
                    .into_iter()
                    .filter_map(|name| env::var_os(name).map(|value| (name, value))),
            );
            let status = command
                .args(["check", "--config", ".chrono-harness/check.json", "--base"])
                .arg(base)
                .arg("--candidate")
                .arg(candidate)
                .status()?;
            Ok(ExitCode::from(child_code(status.code(), status.signal())))
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f06daffb0c336a811033c1ff3c4639be9458ee95bd34d2b95bf341494ad52db0 Supply the development exec error and base presence to development_line and render the original diagnostic.
fn development(script: &Path) -> io::Result<ExitCode> {
    let with_base = env::var_os("CHRONO_CHECK_BASE");
    let error = Command::new("chrono-host-bootstrap")
        .arg("development-check")
        .arg(env::current_dir()?.join("check.sh"))
        .args(["refs/remotes/origin/dev", "chrono-harness"])
        .args(&with_base)
        .exec();
    Ok(
        match development_line(error.kind() == io::ErrorKind::NotFound, with_base.is_some()) {
            Some(line) => fail(
                &format!(
                    "{}: line {line}: exec: chrono-host-bootstrap: not found",
                    script.display()
                ),
                127,
            ),
            None => fail(&format!("chrono-host-bootstrap: {error}"), 126),
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 3e0d44999395150c04624598b12cba32c88c531672c442c455c4d80e1f033213 Pass platform, bundled process status and link metadata to maintenance_platform and maintain.
fn maintenance(machine: &OsStr, seconds: Option<&OsString>) -> Result<ExitCode, Failure> {
    let keep = policy::nonempty_value(seconds, |v| v.is_empty())
        .map(OsString::as_os_str)
        .unwrap_or(OsStr::new("86400"));
    let platform = policy::required_value(
        maintenance_platform(env::consts::OS, env::consts::ARCH),
        || {
            eprintln!(
                "Unsupported maintenance platform {}",
                machine.to_string_lossy()
            );
            Failure::Child(2)
        },
    )?;
    let status = Command::new(format!(
        ".chrono-harness/maintenance/chrono-native-maintain-{platform}"
    ))
    .arg(keep)
    .status()?;
    maintain(
        succeeded(status),
        || fs::symlink_metadata(LINK).is_ok(),
        || {
            start(
                Command::new(LINK)
                    .args(["native-scratch", "maintain"])
                    .arg(keep),
            )
        },
        ExitCode::SUCCESS,
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9ae44e21314d1b853c25463e4f802f375f686abbe1296a3b41901a4fc327f0eb Enter the script directory and pass checkout's typed arguments to their OS adapters.
fn launch_checkout(
    machine: OsString,
    script: PathBuf,
    arguments: Vec<OsString>,
) -> Result<ExitCode, Failure> {
    let dir = policy::nonempty_value(script.parent(), |p| p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    env::set_current_dir(dir)?;
    let argument = |index: usize| arguments.get(index).and_then(|v| v.to_str()).unwrap_or("");
    match checkout(&arguments, argument(0), argument(1)) {
        Checkout::Development => development(&script).map_err(Failure::Io),
        Checkout::Native(args) => launch_native(&env::current_exe()?, args).map_err(Failure::Io),
        Checkout::Scoped(program, base, candidate) => launch_scoped(program, base, candidate),
        Checkout::Maintenance(seconds) => maintenance(&machine, seconds),
        Checkout::Usage => Ok(fail(USAGE, 2)),
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9fd64aae5596f4c8e3433720fba722d65d6324714d5c0139c637c5970079f641 Read Unix arguments and invoke the adapter chosen by run, rendering legacy mode names and usage.
fn execute() -> Result<ExitCode, Failure> {
    let mut argv = env::args_os().skip(1);
    let mode = argv.next();
    let name = mode.as_deref().and_then(OsStr::to_str).unwrap_or("");
    Ok(match run(name, argv.collect()) {
        Entry::Github(job) => github::github(&job),
        Entry::InvalidJob => ExitCode::from(2),
        Entry::LegacyMode(args) => {
            let first = args.first().and_then(|a| a.to_str()).unwrap_or("");
            let mode = match policy::native_script(args.len(), first) {
                policy::NativeScript::Development => "development",
                policy::NativeScript::CargoArchive => "archive",
                policy::NativeScript::Retention => "retention",
            };
            println!("{mode}");
            ExitCode::SUCCESS
        }
        Entry::LegacyNative(args) => native::legacy_native(args),
        Entry::LegacyCargo(args) => legacy::pack(args),
        Entry::LegacyList => {
            println!("NativeDirectoryTest.{}", legacy::PACK_CASE);
            ExitCode::SUCCESS
        }
        Entry::LegacyCase(case) => legacy::case(case.as_deref()),
        Entry::Scratch(args) => native::native(args),
        Entry::Checkout(machine, script, args) => launch_checkout(machine, script.into(), args)?,
        Entry::Usage => fail(USAGE, 2),
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e32890e3c99814511485349a0806112661cbd95fcdc136bae865a40c0b129b06 Bind complete and native_status to the Unix exit byte and runner check error stream.
fn main() -> ExitCode {
    complete(execute(), |error| {
        ExitCode::from(native::native_status(Err(error), |io| {
            eprintln!("runner check: {io}")
        }))
    })
}
