//! Compile-bound native source checks and ordered Cargo proof collection for the runner.
#![allow(unexpected_cfgs)]
use super::policy;
#[cfg(not(verus_keep_ghost))]
use crate::{Failure, roots, succeeded as success};

use std::collections::BTreeMap;
use std::env;
use std::ffi::{OsStr, OsString};
use std::fs::{self, OpenOptions};
use std::io::{self, Write};
use std::os::fd::AsFd;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, ExitStatus, Stdio};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub(crate) enum CheckFailure<E> {
    Child(u8),
    Io(E),
}

/// Only a denied bare program consults PATH to expand the displayed name.
pub(crate) fn launch_failure<E, P, S, R>(error: E, missing: bool, denied: bool,
    program: &[u8], search: S, render: R) -> (out: CheckFailure<E>)
    where S: FnOnce() -> Option<P>, R: FnOnce(Option<P>, &'static str),
    requires !missing && denied && !program@.contains(47u8) ==> search.requires(()),
        forall|path: Option<P>, msg: &'static str| render.requires((path, msg)),
    ensures if missing {
        out == CheckFailure::<E>::Child(127) && render.ensures((None,
            if program@.contains(47u8) { "No such file or directory" } else { "command not found" }), ())
    } else if denied {
        out == CheckFailure::<E>::Child(126)
            && if program@.contains(47u8) { render.ensures((None, "Permission denied"), ()) }
            else { exists|path: Option<P>| #[trigger] search.ensures((), path)
                && render.ensures((path, "Permission denied"), ()) }
    } else { out == CheckFailure::Io(error) },
{
    if missing {
        let message = if policy::explicit_program(program) {
            "No such file or directory"
        } else { "command not found" };
        render(None, message);
        CheckFailure::Child(127)
    } else if denied {
        let path = if policy::explicit_program(program) { None } else { search() };
        render(path, "Permission denied");
        CheckFailure::Child(126)
    } else {
        CheckFailure::Io(error)
    }
}

pub(crate) fn native_status<E, F>(result: Result<(), CheckFailure<E>>, report: F) -> (code: u8)
    where F: FnOnce(E),
    requires forall|e: E| result == Err::<(), CheckFailure<E>>(CheckFailure::Io(e))
        ==> report.requires((e,)),
    ensures match result {
        Ok(()) => code == 0,
        Err(CheckFailure::Child(status)) => code == status,
        Err(CheckFailure::Io(error)) => code == 1 && report.ensures((error,), ()),
    },
{
    match result {
        Ok(()) => 0,
        Err(CheckFailure::Child(status)) => status,
        Err(CheckFailure::Io(error)) => {
            report(error);
            1
        }
    }
}

pub(crate) fn wait_after_spawn<C, T, E, F>(started: Result<C, E>, wait: F) -> (out: Result<T, E>)
    where F: FnOnce(C) -> Result<T, E>,
    requires started is Ok ==> wait.requires((started->Ok_0,)),
    ensures match started {
        Err(error) => out == Err::<T, E>(error),
        Ok(child) => wait.ensures((child,), out),
    },
{
    wait(started?)
}

/// Only the legacy entry runs its command fixture. Each failure stops the sequence.
pub(crate) fn preflight<E, L, F, B>(legacy: bool, fixture: L, fmt: F, build: B)
    -> (out: Result<(), E>)
    where L: FnOnce() -> Result<(), E>, F: FnOnce() -> Result<(), E>,
        B: FnOnce() -> Result<(), E>,
    requires
        legacy ==> fixture.requires(()),
        !legacy || fixture.ensures((), Ok::<(), E>(())) ==> fmt.requires(()),
        (!legacy || fixture.ensures((), Ok::<(), E>(()))) && fmt.ensures((), Ok::<(), E>(()))
            ==> build.requires(()),
    ensures
        (legacy && out is Err && fixture.ensures((), out))
        || ((!legacy || fixture.ensures((), Ok::<(), E>(())))
            && ((out is Err && fmt.ensures((), out))
                || (fmt.ensures((), Ok::<(), E>(())) && build.ensures((), out)))),
{
    if legacy { fixture()?; }
    fmt()?;
    build()
}

/// The directory must be new. Link failures leave the earlier entries intact
/// and prevent activation of the test PATH.
pub(crate) fn install_mocks<C, E, G, D, A>(created: Result<(), E>, git: G, diagnostics: D,
    activate: A) -> (out: Result<C, E>)
    where G: FnOnce(&'static str) -> Result<(), E>, D: FnOnce(&'static str) -> Result<(), E>,
        A: FnOnce() -> C,
    requires created is Ok ==> git.requires(("git",)),
        created is Ok && git.ensures(("git",), Ok::<(), E>(()))
            ==> diagnostics.requires(("chrono-diagnostics",)),
        created is Ok && git.ensures(("git",), Ok::<(), E>(()))
            && diagnostics.ensures(("chrono-diagnostics",), Ok::<(), E>(())) ==> activate.requires(()),
    ensures if created is Err { out == Err::<C, E>(created->Err_0) } else {
        (out is Err && git.ensures(("git",), Err::<(), E>(out->Err_0)))
        || (git.ensures(("git",), Ok::<(), E>(())) && (
            (out is Err && diagnostics.ensures(("chrono-diagnostics",), Err::<(), E>(out->Err_0)))
            || (diagnostics.ensures(("chrono-diagnostics",), Ok::<(), E>(()))
                && out is Ok && activate.ensures((), out->Ok_0))
        ))
    },
{
    created?;
    git("git")?;
    diagnostics("chrono-diagnostics")?;
    Ok(activate())
}

/// Check only the stem returned by a successful library selection.
pub(crate) fn check_library<E, F>(status: Result<(), E>, stdout: Vec<u8>, check: F)
    -> (out: Result<(), E>)
    where F: FnOnce(Vec<u8>) -> Result<(), E>,
    requires status is Ok ==> forall|stem: Vec<u8>| check.requires((stem,)),
    ensures if status is Err { out == status } else {
        exists|stem: Vec<u8>| #[trigger] check.ensures((stem,), out)
            && stem.len() <= stdout.len() && stem@ == stdout@.take(stem.len() as int)
            && (stem.len() == 0 || stem@.last() != 10)
            && forall|j: int| stem.len() <= j < stdout.len() ==> stdout@[j] == 10
    },
{
    let stem = policy::captured(status, stdout)?;
    check(stem)
}

/// Collection can use the selected executable only if its proof command succeeded.
pub(crate) fn run_verifier<V, E, F>(found: Result<V, E>, invoke: F) -> (out: Result<V, E>)
    where F: FnOnce(&V) -> Result<(), E>,
    requires found is Ok ==> invoke.requires((&found->Ok_0,)),
    ensures match found {
        Err(e) => out == Err::<V, E>(e),
        Ok(tool) => match out {
            Err(e) => invoke.ensures((&tool,), Err::<(), E>(e)),
            Ok(v) => v == tool && invoke.ensures((&tool,), Ok::<(), E>(())),
        },
    },
{
    let tool = found?;
    invoke(&tool)?;
    Ok(tool)
}

/// Hand off the same registered sources and the verifier selected by the
/// native group. A failed source read or native proof cannot start collection.
pub(crate) fn verify_sources<S, V, E, N, P>(sources: Result<S, E>, native: N, proofs: P)
    -> (out: Result<(), E>)
    where N: FnOnce(&S) -> Result<V, E>, P: FnOnce(S, V) -> Result<(), E>,
    requires sources is Ok ==> native.requires((&sources->Ok_0,)),
        forall|v: V| sources is Ok && #[trigger] native.ensures((&sources->Ok_0,), Ok::<V, E>(v))
            ==> proofs.requires((sources->Ok_0, v)),
    ensures match sources {
        Err(e) => out == Err::<(), E>(e),
        Ok(s) => (out is Err && native.ensures((&s,), Err::<V, E>(out->Err_0)))
            || (exists|v: V| #[trigger] native.ensures((&s,), Ok::<V, E>(v))
                && proofs.ensures((s, v), out)),
    },
{
    let sources = sources?;
    let verifier = native(&sources)?;
    proofs(sources, verifier)
}

/// Each successful producer supplies the exact input of the next stage.
/// Adapters own OS observations, external commands and filesystem effects.
pub(crate) fn run<T, B, C, E, L, D, M, A, V>(checked: Result<(), E>, lookup: L,
    build: D, install: M, tests: A, verify: V) -> (out: Result<(), E>)
    where L: FnOnce() -> Result<T, E>, D: FnOnce(T) -> Result<B, E>,
        M: FnOnce(B) -> Result<C, E>, A: FnOnce(&C) -> Result<(), E>,
        V: FnOnce(C) -> Result<(), E>,
    requires
        checked is Ok ==> lookup.requires(()),
        forall|t: T| checked is Ok && #[trigger] lookup.ensures((), Ok::<T, E>(t))
            ==> build.requires((t,)),
        forall|t: T, b: B| checked is Ok && lookup.ensures((), Ok::<T, E>(t))
            && #[trigger] build.ensures((t,), Ok::<B, E>(b)) ==> install.requires((b,)),
        forall|t: T, b: B, c: C| checked is Ok && lookup.ensures((), Ok::<T, E>(t))
            && #[trigger] build.ensures((t,), Ok::<B, E>(b))
            && #[trigger] install.ensures((b,), Ok::<C, E>(c))
            ==> tests.requires((&c,)),
        forall|t: T, b: B, c: C| checked is Ok && lookup.ensures((), Ok::<T, E>(t))
            && #[trigger] build.ensures((t,), Ok::<B, E>(b))
            && #[trigger] install.ensures((b,), Ok::<C, E>(c))
            && tests.ensures((&c,), Ok::<(), E>(())) ==> verify.requires((c,)),
    ensures if checked is Err { out == checked } else {
        (out is Err && lookup.ensures((), Err::<T, E>(out->Err_0)))
        || exists|t: T| #[trigger] lookup.ensures((), Ok::<T, E>(t)) && (
            (out is Err && build.ensures((t,), Err::<B, E>(out->Err_0)))
            || exists|b: B| #[trigger] build.ensures((t,), Ok::<B, E>(b)) && (
                (out is Err && install.ensures((b,), Err::<C, E>(out->Err_0)))
                || exists|c: C| #[trigger] install.ensures((b,), Ok::<C, E>(c)) && (
                    (out is Err && tests.ensures((&c,), out))
                    || (tests.ensures((&c,), Ok::<(), E>(())) && verify.ensures((c,), out))
                )
            )
        )
    },
{
    checked?;
    let tools = lookup()?;
    let built = build(tools)?;
    let ready = install(built)?;
    tests(&ready)?;
    verify(ready)
}

#[verifier::prophetic]
pub open spec fn passed_before<T, E, F>(rows: &[T], check: F, end: int) -> bool
    where F: Fn(&T) -> Result<(), E>,
{
    forall|i: int| 0 <= i < end ==> #[trigger] check.ensures((&rows@[i],), Ok::<(), E>(()))
}

pub(crate) fn check_group<T, E, V, F, G>(rows: &[T], check: F, finish: G) -> (out: Result<V, E>)
    where F: Fn(&T) -> Result<(), E>, G: FnOnce() -> Result<V, E>,
    requires forall|i: int| 0 <= i < rows.len() && passed_before(rows, check, i) ==>
            #[trigger] check.requires((&rows@[i],)),
        passed_before(rows, check, rows.len() as int) ==> finish.requires(()),
    ensures (out is Err && exists|i: int| 0 <= i < rows.len()
        && passed_before(rows, check, i) && #[trigger] check.ensures((&rows@[i],), Err::<(), E>(out->Err_0)))
        || (passed_before(rows, check, rows.len() as int) && finish.ensures((), out)),
{
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(), passed_before(rows, check, i as int),
            forall|j: int| 0 <= j < rows.len() && passed_before(rows, check, j) ==>
                #[trigger] check.requires((&rows@[j],)),
        decreases rows.len() - i,
    {
        check(&rows[i])?;
        i += 1;
    }
    finish()
}

pub(crate) fn pack_requested<E, F>(requests: usize, pack: F) -> (out: Result<(), E>)
    where F: FnOnce() -> Result<(), E>,
    requires requests > 0 ==> pack.requires(()),
    ensures if requests > 0 { pack.ensures((), out) } else { out is Ok },
{
    if requests > 0 { pack() } else { Ok(()) }
}

/// Only the requested Cargo roots survive the leading protocol switch.
pub(crate) fn proof_arguments<T, F>(mut args: Vec<T>, switch: F) -> (out: (bool, Vec<T>))
    where F: FnOnce(&T) -> bool,
    requires args.len() > 0 ==> switch.requires((&args@[0],)),
    ensures
        if args.len() == 0 { !out.0 && out.1.len() == 0 }
        else { switch.ensures((&args@[0],), out.0)
            && out.1@ == if out.0 { args@.skip(1) } else { Seq::<T>::empty() } },
{
    if args.len() > 0 && switch(&args[0]) {
        args.remove(0);
        (true, args)
    } else { (false, Vec::new()) }
}

pub(crate) fn test_tools<T, E, F>(lookup: F) -> (out: Result<(T, T), E>)
    where F: Fn(&'static str) -> Result<T, E>,
    requires lookup.requires(("chrono-test-git",)),
        (exists|path: T| #[trigger] lookup.ensures(("chrono-test-git",), Ok::<T, E>(path)))
            ==> lookup.requires(("chrono-test-git-profile",)),
    ensures match out {
        Ok(pair) => lookup.ensures(("chrono-test-git",), Ok::<T, E>(pair.0))
            && lookup.ensures(("chrono-test-git-profile",), Ok::<T, E>(pair.1)),
        Err(e) => lookup.ensures(("chrono-test-git",), Err::<T, E>(e))
            || ((exists|path: T| #[trigger] lookup.ensures(("chrono-test-git",), Ok::<T, E>(path)))
                && lookup.ensures(("chrono-test-git-profile",), Err::<T, E>(e))),
    },
{
    let git = lookup("chrono-test-git")?;
    let profile = lookup("chrono-test-git-profile")?;
    Ok((git, profile))
}

pub(crate) fn record_command<C, E, A, R>(command: C, record: bool, line: usize,
    attach: A, run: R) -> (out: Result<(), E>)
    where A: FnOnce(C) -> Result<C, E>, R: FnOnce(C, usize) -> Result<(), E>,
    requires record ==> attach.requires((command,)),
        !record ==> run.requires((command, line)),
        forall|next: C| record && #[trigger] attach.ensures((command,), Ok::<C, E>(next))
            ==> run.requires((next, line)),
    ensures if record {
        (out is Err && attach.ensures((command,), Err::<C, E>(out->Err_0)))
            || exists|next: C| #[trigger] attach.ensures((command,), Ok::<C, E>(next))
                && run.ensures((next, line), out)
    } else { run.ensures((command, line), out) },
{
    let ready = if record { attach(command)? } else { command };
    run(ready, line)
}

/// An open error wins before any field is written.
pub(crate) fn write_fields<W, E, F>(opened: Result<W, E>, fields: &[&[u8]], write: F)
    -> (out: Result<(), E>)
    where F: Fn(&W, &[u8]) -> Result<(), E>,
    requires opened is Ok ==> forall|part: &[u8]| write.requires((&opened->Ok_0, part)),
    ensures match opened {
        Err(e) => out == Err::<(), E>(e),
        Ok(file) => if out is Ok {
            forall|i: int| 0 <= i < fields.len() ==>
                #[trigger] write.ensures((&file, fields@[i]), Ok::<(), E>(()))
        } else { exists|i: int| 0 <= i < fields.len()
            && #[trigger] write.ensures((&file, fields@[i]), out)
            && forall|j: int| 0 <= j < i ==>
                #[trigger] write.ensures((&file, fields@[j]), Ok::<(), E>(())) },
    },
{
    let file = opened?;
    let send = |part: &&[u8]| -> (r: Result<(), E>)
        requires (&write).requires((&file, *part)),
        ensures (&write).ensures((&file, *part), r),
    { write(&file, *part) };
    let result = check_group(fields, send, || -> (r: Result<(), E>) ensures r is Ok, { Ok(()) });
    proof {
        if result is Ok {
            assert forall|i: int| 0 <= i < fields.len() implies
                #[trigger] write.ensures((&file, fields@[i]), Ok::<(), E>(())) by {
                assert(send.ensures((&fields@[i],), Ok::<(), E>(())));
            }
        } else {
            let i = choose|i: int| 0 <= i < fields.len() && passed_before(fields, send, i)
                && #[trigger] send.ensures((&fields@[i],), Err::<(), E>(result->Err_0));
            assert(write.ensures((&file, fields@[i]), result));
            assert forall|j: int| 0 <= j < i implies
                #[trigger] write.ensures((&file, fields@[j]), Ok::<(), E>(())) by {
                assert(send.ensures((&fields@[j],), Ok::<(), E>(())));
            }
        }
    }
    result
}

/// Terminate a record only after its original stream was successfully collected.
pub(crate) fn collect<E, F, G>(original: bool, run: F, terminate: G) -> (out: Result<(), E>)
    where F: FnOnce(&'static str, bool, usize) -> Result<(), E>, G: FnOnce() -> Result<(), E>,
    requires
        original ==> run.requires(("collect-cargo-proof-original", true, 62usize)),
        original && run.ensures(("collect-cargo-proof-original", true, 62usize), Ok::<(), E>(()))
            ==> terminate.requires(()),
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

// These diagnostics, including their original source locations, form part of
// the public check's failure output on incomplete developer installations.
#[cfg(not(verus_keep_ghost))]
trait Launch {
    fn spawn_at(&mut self, line: usize) -> Result<std::process::Child, Failure>;
    // verus-boundary e2192ab8d0746091eef271bd92ba85bbde6c9e59c5cb032429599ae6762773bf Bind the process spawn and native wait calls to wait_after_spawn.
    fn status_at(&mut self, line: usize) -> Result<ExitStatus, Failure> {
        wait_after_spawn(self.spawn_at(line), |mut child| {
            child.wait().map_err(Failure::Io)
        })
    }
}

#[cfg(not(verus_keep_ghost))]
impl Launch for Command {
    // verus-boundary 62adc7102307668c8160307bbed31148b8730312b5df3c7fff35c6f4df7568ed Supply the spawn error, native program bytes, existence probes and diagnostic renderer to launch_failure.
    fn spawn_at(&mut self, line: usize) -> Result<std::process::Child, Failure> {
        self.spawn().map_err(|error| {
            let program = self.get_program();
            let kind = error.kind();
            launch_failure(
                error,
                kind == io::ErrorKind::NotFound,
                kind == io::ErrorKind::PermissionDenied,
                program.as_bytes(),
                || super::search_path(program, Path::exists),
                |denied, description| {
                    let name = denied.as_deref().map(Path::as_os_str).unwrap_or(program);
                    eprintln!(
                        ".chrono-harness/native-check.sh: line {line}: {}: {description}",
                        name.to_string_lossy()
                    );
                },
            )
        })
    }
}

#[cfg(not(verus_keep_ghost))]
struct Commands {
    environment: BTreeMap<OsString, OsString>,
    contract: bool,
}

#[cfg(not(verus_keep_ghost))]
impl Commands {
    // verus-boundary 5c255c9d7e89b1d2fd0814f704c90b9696e87b91ce927f22d2036d6da5f45e76 Supply command environment and native stderr descriptor duplication to route_progress.
    fn prepare(&self, program: impl AsRef<OsStr>) -> io::Result<Command> {
        let mut command = Command::new(program);
        command.envs(&self.environment);
        policy::route_progress(self.contract, command, |mut command| {
            command.stdout(io::stderr().as_fd().try_clone_to_owned()?);
            Ok(command)
        })
    }
}

#[cfg(not(verus_keep_ghost))]
struct NativeCheck {
    scratch: PathBuf,
    root: PathBuf,
    cargo_target: PathBuf,
    commands: Commands,
    arguments: Vec<OsString>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary af7d9c7b6e241a8e800a50873bf116b09697ce052ced78657d62e67b02d15485 Bind OS settings, preflight commands, test tool lookup and registry decoding to preflight, run and verify_sources.
fn execute(arguments: Vec<OsString>, legacy: bool) -> Result<(), Failure> {
    let setting = |key: &str| policy::nonempty_value(env::var_os(key), |v| v.is_empty());
    let scratch = PathBuf::from(policy::required_value(
        setting("CHRONO_NATIVE_SCRATCH"),
        || io::Error::other("missing leased native check directory"),
    )?);
    let (contract, arguments) = proof_arguments(arguments, |arg| arg == "--cargo-verus-roots");
    let root = env::current_dir()?;
    let cargo_target = setting("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| scratch.join("cargo"));
    let commands = Commands {
        environment: BTreeMap::from([
            (OsString::from("TMPDIR"), scratch.as_os_str().to_owned()),
            (
                OsString::from("CARGO_TARGET_DIR"),
                cargo_target.as_os_str().to_owned(),
            ),
        ]),
        contract,
    };
    let checked = preflight(
        legacy,
        || {
            success(
                commands
                    .prepare("python3")?
                    .args(["-B", ".chrono-harness/test-native-check.py"])
                    .status_at(14)?,
            )
        },
        || {
            success(
                commands
                    .prepare("cargo")?
                    .args(["fmt", "--check", "--all"])
                    .status_at(15)?,
            )
        },
        || {
            let mut build = commands.prepare("cargo")?;
            build.args([
                "build",
                "--locked",
                "--message-format=json-render-diagnostics",
                "--package",
                "chrono-harness",
            ]);
            record_command(
                build,
                true,
                16,
                |mut command| {
                    command.stdout(fs::File::create(scratch.join("native.jsonl"))?);
                    Ok(command)
                },
                |mut command, line| success(command.status_at(line)?),
            )
        },
    );
    let check = NativeCheck {
        scratch,
        root,
        cargo_target,
        commands,
        arguments,
    };
    run(
        checked,
        || {
            test_tools(|name| {
                policy::required_value(super::find(OsStr::new(name)), || {
                    eprintln!("{name} is required by runner tests");
                    Failure::Child(1)
                })
            })
        },
        |tools| check.build_diagnostics(tools),
        |(built, git)| built.install(git),
        NativeCheck::test,
        |ready| {
            let sources = fs::File::open(".chrono-harness/runner-check/sources.json")
                .and_then(|file| serde_json::from_reader(file).map_err(io::Error::from))
                .map_err(Failure::Io);
            verify_sources(
                sources,
                |sources| ready.verify_native(sources),
                |sources, verifier| ready.collect_proofs(sources, verifier),
            )
        },
    )
}

#[cfg(not(verus_keep_ghost))]
impl NativeCheck {
    // verus-boundary cc07f2d59f2fb471fa96404cd978a22f118c7702fd2b7c016423343c6f2dc6c7 Set the two tool paths on the diagnostics build command and pass the resolved Git path with its successful result.
    fn build_diagnostics(
        mut self,
        (git, profile): (PathBuf, PathBuf),
    ) -> Result<(Self, PathBuf), Failure> {
        let commands = &mut self.commands;
        commands
            .environment
            .insert("CHRONO_TEST_GIT".into(), git.as_os_str().to_owned());
        commands.environment.insert(
            "CHRONO_TEST_GIT_PROFILE_BIN".into(),
            profile.into_os_string(),
        );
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
        )
        .map(|()| (self, git))
    }

    // verus-boundary c371960859cf2514b69900a9d273c1e2c44b4e020b2b7eaa1c2d453c1b12f1e1 Supply the leased directory, OS symlinks and PATH bytes to install_mocks.
    fn install(mut self, git: PathBuf) -> Result<Self, Failure> {
        let mock = self.scratch.join("mock-bin");
        install_mocks(
            fs::create_dir(&mock),
            |name| symlink(git, mock.join(name)),
            |name| {
                symlink(
                    self.cargo_target.join("debug/chrono-test-diagnostics"),
                    mock.join(name),
                )
            },
            || {
                let mut path = mock.as_os_str().to_owned();
                path.push(":");
                path.push(env::var_os("PATH").unwrap_or_default());
                path
            },
        )
        .map_err(Failure::Io)
        .map(|path| {
            self.commands.environment.insert("PATH".into(), path);
            self
        })
    }

    // verus-boundary ad57a1b145abfe5e037afe0a0eefa82bb7e4130983cee8dcbf4e45c2b49896d8 Invoke the registered native test command with the installed environment.
    fn test(&self) -> Result<(), Failure> {
        let commands = &self.commands;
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
        )
    }

    // verus-boundary 40416b02f8ab1f9af33f21cb597952ca5874e98b85f686820aad5cf670a4af6a Supply bootstrap processes and lookup results to check_group, check_library and run_verifier.
    fn verify_native(&self, sources: &roots::Sources) -> Result<PathBuf, Failure> {
        let Self {
            commands,
            scratch,
            root,
            ..
        } = self;
        let bootstrap = || commands.prepare("chrono-host-bootstrap");
        check_group(
            &sources.native,
            |entry| {
                let mut select = bootstrap()?;
                select
                    .arg("select-native-cargo-library")
                    .arg(root.join(&entry.package).join("Cargo.toml"))
                    .arg(scratch.join("native.jsonl"))
                    .stdout(Stdio::piped());
                let child = wait_after_spawn(select.spawn_at(32), |process| {
                    process.wait_with_output().map_err(Failure::Io)
                })?;
                check_library(success(child.status), child.stdout, |stem| {
                    let status = bootstrap()?
                        .args(["check-compiler-sources", "native"])
                        .arg(OsString::from_vec(stem))
                        .args(&entry.sources)
                        .status_at(33)?;
                    success(status)
                })
            },
            || {
                let verifier = policy::nonempty_value(env::var_os("VERUS"), |v| v.is_empty())
                    .unwrap_or_else(|| "verus".into());
                let found = policy::required_value(super::find(&verifier), || Failure::Child(1))
                    .map(|v| v.parent().unwrap_or(Path::new(".")).join("cargo-verus"));
                run_verifier(found, |cargo_verus| {
                    let status = bootstrap()?
                        .arg("run-cargo-proofs")
                        .arg(scratch)
                        .arg("runner-proofs")
                        .arg(cargo_verus)
                        .args([
                            "Cargo.toml",
                            "chrono-identifiers",
                            "chrono-verifier",
                            "chrono-runner-proof-expectations",
                        ])
                        .status_at(52)?;
                    success(status)
                })
            },
        )
    }

    // verus-boundary 9016a71f1989735ab763e88ba8b3ec9554d00b805b0cff7c2a44cd35a9e81a64 Bind proof argv, record file descriptors and the pack command to check_group, collect, record_command, write_fields and pack_requested.
    fn collect_proofs(&self, sources: roots::Sources, cargo_verus: PathBuf) -> Result<(), Failure> {
        let Self {
            commands,
            scratch,
            arguments,
            cargo_target,
            ..
        } = self;
        let requests: Vec<Vec<u8>> = arguments.iter().map(|p| p.as_bytes().to_owned()).collect();
        let bootstrap = || commands.prepare("chrono-host-bootstrap");
        let records = scratch.join("cargo-roots.jsonl");
        check_group(
            &sources.proofs,
            |proof| {
                let (first, original) = policy::required_value(proof.selection(&requests), || {
                    io::Error::other("empty registered Cargo proof sources")
                })?;
                eprintln!("{} ({first})", proof.package);
                collect(
                    original,
                    |mode, record, line| {
                        let mut command = bootstrap()?;
                        command
                            .arg(mode)
                            .arg(scratch)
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
                        record_command(
                            command,
                            record,
                            line,
                            |mut cmd| {
                                cmd.stdout(
                                    OpenOptions::new()
                                        .append(true)
                                        .create(true)
                                        .open(&records)?,
                                );
                                Ok(cmd)
                            },
                            |mut cmd, location| success(cmd.status_at(location)?),
                        )
                    },
                    || {
                        write_fields(
                            OpenOptions::new().append(true).open(&records),
                            &[b"\n"],
                            |mut file, bytes| file.write_all(bytes),
                        )
                        .map_err(Failure::Io)
                    },
                )
            },
            || {
                pack_requested(arguments.len(), || {
                    let status = Command::new(cargo_target.join("debug/chrono-harness"))
                        .args(["compiler-output-v1", "pack-cargo-roots"])
                        .arg(&records)
                        .args(arguments)
                        .envs(&commands.environment)
                        .status_at(118)?;
                    success(status)
                })
            },
        )
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1f7a87feda725073f74640a59e24500c5fb5045ad360a5491a6109856c6665c2 Pass the current OS arguments to execute and render its status.
pub fn native(arguments: Vec<OsString>) -> ExitCode {
    finish(execute(arguments, false))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c9f43d9d184d08934933ff3d1b32117c84f358cdb01358e04647bddb2553e05f Pass the legacy OS arguments to execute and render its status.
pub fn legacy_native(arguments: Vec<OsString>) -> ExitCode {
    finish(execute(arguments, true))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 4500dfd701484f711abdec826edd99f3be5599121f63f21afd904bedb134f478 Render the I/O error selected by native_status and convert its exit byte.
fn finish(result: Result<(), Failure>) -> ExitCode {
    ExitCode::from(native_status(result, |error| {
        eprintln!("native check: {error}");
    }))
}
