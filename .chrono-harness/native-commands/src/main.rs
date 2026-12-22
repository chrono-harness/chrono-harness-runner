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

#[cfg(not(any(verus_keep_ghost, test)))]
fn main() -> ExitCode {
    if let Some(status) = cases::git_mock() {
        return status;
    }
    let mut args = env::args_os().skip(1);
    let command = args.next();
    let name = command.as_deref().and_then(OsStr::to_str).unwrap_or("");
    match dispatch(name, args.next(), args.next()) {
        Action::List => {
            cases::list();
            ExitCode::SUCCESS
        }
        Action::Case(name) => cases::run(&name),
        Action::Development(root) => {
            let result = env::set_current_dir(&root)
                .map_err(|e| e.to_string())
                .and_then(|_| {
                    development::run(
                        &Path::new(&root).join("check.sh").into_os_string(),
                        OsStr::new("refs/remotes/origin/dev"),
                        OsStr::new("chrono-harness"),
                        env::var_os("CHRONO_CHECK_BASE").as_deref(),
                    )
                });
            match result {
                Ok(()) => ExitCode::SUCCESS,
                Err(error) => {
                    eprintln!("development check: {error}");
                    ExitCode::FAILURE
                }
            }
        }
        Action::Maintain(root, seconds) => {
            match native_scratch::legacy_cli(Path::new(&root), &seconds, OsStr::new("git")) {
                Ok(code) => ExitCode::from(code),
                Err(error) => {
                    eprintln!("{error}");
                    ExitCode::FAILURE
                }
            }
        }
        Action::Usage => ExitCode::from(2),
    }
}
