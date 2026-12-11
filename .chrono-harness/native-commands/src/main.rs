mod cases;
use chrono_host_bootstrap::{native_scratch, verified_bindings::development};
use std::{env, ffi::OsStr, path::Path, process::ExitCode};

fn main() -> ExitCode {
    if let Some(status) = cases::git_mock() {
        return status;
    }
    let mut args = env::args_os().skip(1);
    match (args.next().as_deref().and_then(OsStr::to_str), args.next()) {
        (Some("--legacy-list"), None) => {
            cases::list();
            ExitCode::SUCCESS
        }
        (Some("--legacy-case"), Some(name)) => cases::run(&name),
        (Some("development"), Some(root)) => {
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
        (Some("maintain"), Some(root)) => {
            let Some(seconds) = args.next() else {
                return ExitCode::from(2);
            };
            match native_scratch::legacy_cli(Path::new(&root), &seconds, OsStr::new("git")) {
                Ok(code) => ExitCode::from(code),
                Err(error) => {
                    eprintln!("{error}");
                    ExitCode::FAILURE
                }
            }
        }
        _ => ExitCode::from(2),
    }
}
