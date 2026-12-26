#![allow(unexpected_cfgs)]
#[cfg(not(any(verus_keep_ghost, test)))]
mod cases;
#[cfg(not(any(verus_keep_ghost, test)))]
use chrono_host_bootstrap::{native_scratch, verified_bindings::development};
#[cfg(not(any(verus_keep_ghost, test)))]
use std::{env, ffi::OsStr, path::Path, process::ExitCode};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(crate) enum Action<T> {
    List,
    Case(T),
    Development(T),
    Maintain(T, T),
    Usage,
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == match argument {
        None => if command@ == "--legacy-list"@ { Action::List } else { Action::Usage },
        Some(arg) => if command@ == "--legacy-case"@ { Action::Case(arg) }
            else if command@ == "development"@ { Action::Development(arg) }
            else if command@ == "maintain"@ {
                match seconds { Some(s) => Action::Maintain(arg, s), None => Action::Usage }
            } else { Action::Usage },
    },
))]
pub(crate) fn dispatch<T>(command: &str, argument: Option<T>, seconds: Option<T>) -> Action<T> {
    match argument {
        None if command == "--legacy-list" => Action::List,
        Some(arg) if command == "--legacy-case" => Action::Case(arg),
        Some(root) if command == "development" => Action::Development(root),
        Some(root) if command == "maintain" => match seconds {
            Some(s) => Action::Maintain(root, s),
            None => Action::Usage,
        },
        _ => Action::Usage,
    }
}

// A Git fixture invocation has already written its response. Do not read command arguments.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires mock is None ==> normal.requires(()),
    ensures match mock { Some(status) => out == status, None => normal.ensures((), out) },
))]
pub(crate) fn entry<S, N: FnOnce() -> S>(mock: Option<S>, normal: N) -> S {
    match mock {
        Some(status) => status,
        None => normal(),
    }
}

// Keep OS strings opaque. Only the command name has been decoded by the caller.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires
        match action {
            Action::List => list.requires(()),
            Action::Case(name) => case.requires((name,)),
            Action::Development(root) => enter.requires((&root,))
                && (enter.ensures((&root,), None::<E>)
                    ==> (read.requires(("CHRONO_CHECK_BASE",))
                        && forall|base: Option<T>| #[trigger] read.ensures(("CHRONO_CHECK_BASE",), base)
                            ==> develop.requires((root, "check.sh", "refs/remotes/origin/dev",
                                "chrono-harness", base)))),
            Action::Maintain(root, seconds) => maintain.requires((root, seconds, "git")),
            Action::Usage => true,
        },
        forall|prefix: &'static str, error: E| report.requires((prefix, error)),
        forall|n: u8| code.requires((n,)),
    ensures match action {
        Action::List => list.ensures((), ()) && code.ensures((0u8,), out),
        Action::Case(name) => case.ensures((name,), out),
        Action::Development(root) =>
            (exists|error: E| #[trigger] enter.ensures((&root,), Some(error))
                && report.ensures(("development check: ", error), ()) && code.ensures((1u8,), out))
            || (enter.ensures((&root,), None::<E>)
                && exists|base: Option<T>, result: Result<(), E>|
                    read.ensures(("CHRONO_CHECK_BASE",), base)
                    && #[trigger] develop.ensures((root, "check.sh", "refs/remotes/origin/dev",
                        "chrono-harness", base), result)
                    && match result {
                        Ok(()) => code.ensures((0u8,), out),
                        Err(error) => report.ensures(("development check: ", error), ())
                            && code.ensures((1u8,), out),
                    }),
        Action::Maintain(root, seconds) =>
            exists|result: Result<u8, E>| #[trigger] maintain.ensures((root, seconds, "git"), result)
                && match result {
                    Ok(n) => code.ensures((n,), out),
                    Err(error) => report.ensures(("", error), ()) && code.ensures((1u8,), out),
                },
        Action::Usage => code.ensures((2u8,), out),
    },
))]
pub(crate) fn execute<T, S, E, L, C, D, B, R, M, F, X>(
    action: Action<T>,
    list: L,
    case: C,
    enter: D,
    read: B,
    develop: R,
    maintain: M,
    report: F,
    code: X,
) -> S
where
    L: FnOnce(),
    C: FnOnce(T) -> S,
    D: FnOnce(&T) -> Option<E>,
    B: FnOnce(&'static str) -> Option<T>,
    R: FnOnce(T, &'static str, &'static str, &'static str, Option<T>) -> Result<(), E>,
    M: FnOnce(T, T, &'static str) -> Result<u8, E>,
    F: FnOnce(&'static str, E),
    X: FnOnce(u8) -> S,
{
    let status = match action {
        Action::List => {
            list();
            0
        }
        Action::Case(name) => return case(name),
        Action::Development(root) => {
            let result = match enter(&root) {
                Some(error) => Err(error),
                None => develop(
                    root,
                    "check.sh",
                    "refs/remotes/origin/dev",
                    "chrono-harness",
                    read("CHRONO_CHECK_BASE"),
                ),
            };
            match result {
                Ok(()) => 0,
                Err(error) => {
                    report("development check: ", error);
                    1
                }
            }
        }
        Action::Maintain(root, seconds) => match maintain(root, seconds, "git") {
            Ok(n) => n,
            Err(error) => {
                report("", error);
                1
            }
        },
        Action::Usage => 2,
    };
    code(status)
}

#[cfg(not(any(verus_keep_ghost, test)))]
// verus-boundary b9e3fdfa82a2d3cf36b88ea5f2ba96f6b4c030cb3993cd0fbc374f1853a56242 Bind entry, dispatch and execute to OS arguments, paths, environment, host calls, diagnostics and ExitCode.
fn main() -> ExitCode {
    entry(cases::git_mock(), || {
        let mut args = env::args_os().skip(1);
        let command = args.next();
        let name = command.as_deref().and_then(OsStr::to_str).unwrap_or("");
        execute(
            dispatch(name, args.next(), args.next()),
            cases::list,
            |name| cases::run(&name),
            |root| env::set_current_dir(root).err().map(|e| e.to_string()),
            env::var_os,
            |root, script, target, runner, base| {
                development::run(
                    &Path::new(&root).join(script).into_os_string(),
                    OsStr::new(target),
                    OsStr::new(runner),
                    base.as_deref(),
                )
            },
            |root, seconds, git| {
                native_scratch::legacy_cli(Path::new(&root), &seconds, OsStr::new(git))
                    .map_err(|e| e.to_string())
            },
            |prefix, error| eprintln!("{prefix}{error}"),
            ExitCode::from,
        )
    })
}
