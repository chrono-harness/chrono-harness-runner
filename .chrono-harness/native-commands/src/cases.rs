//! Selectable real native maintenance and development cases from the former unittest entry.
use chrono_host_bootstrap::{
    native_scratch::maintain_legacy, verified_bindings::development::revisions,
};
use std::{
    env,
    ffi::OsStr,
    fs::{self, File},
    io::Write,
    os::unix::fs::symlink,
    path::Path,
    process::ExitCode,
    time::SystemTime,
};

const DEVELOPMENT: [&str; 5] = [
    "test_clean_branch_passes_its_whole_delta_to_scoped_check",
    "test_working_copy_uses_the_existing_native_check",
    "test_baseline_selected_by_caller_is_resolved_to_its_commit",
    "test_integrated_commit_uses_its_first_parent",
    "test_failed_git_observation_stops_before_running_any_check",
];
const MAINTENANCE: &str = "test_only_expired_idle_untracked_directories";

pub fn list() {
    for name in DEVELOPMENT {
        println!("DevelopmentCheckTest.{name}");
    }
    println!("NativeDirectoryTest.{MAINTENANCE}");
}

fn development_case(name: &str, dirty: &str) {
    let status = vec!["status", "--porcelain", "--untracked-files=normal"];
    let head = vec!["rev-parse", "--verify", "HEAD^{commit}"];
    let ancestor = vec!["merge-base", "refs/remotes/origin/dev", "head"];
    let (base, expected, result) = if name == DEVELOPMENT[0] {
        (
            None,
            vec![
                (status, Ok("")),
                (head, Ok("head")),
                (ancestor, Ok("ancestor")),
            ],
            Ok(Some(("ancestor", "head"))),
        )
    } else if name == DEVELOPMENT[1] {
        (None, vec![(status, Ok(dirty))], Ok(None))
    } else if name == DEVELOPMENT[2] {
        (
            Some("fix/start"),
            vec![
                (status, Ok("")),
                (head, Ok("head")),
                (
                    vec![
                        "rev-parse",
                        "--verify",
                        "--end-of-options",
                        "fix/start^{commit}",
                    ],
                    Ok("chosen"),
                ),
            ],
            Ok(Some(("chosen", "head"))),
        )
    } else if name == DEVELOPMENT[3] {
        (
            None,
            vec![
                (status, Ok("")),
                (head, Ok("head")),
                (ancestor, Ok("head")),
                (vec!["rev-parse", "--verify", "head^1"], Ok("parent")),
            ],
            Ok(Some(("parent", "head"))),
        )
    } else {
        (
            None,
            vec![(status, Err("git status failed"))],
            Err("git status failed"),
        )
    };
    let mut calls = expected.into_iter();
    let actual = revisions(
        OsStr::new("refs/remotes/origin/dev"),
        base.map(OsStr::new),
        |args| {
            let (wanted, reply) = calls.next().expect("unexpected Git observation");
            assert_eq!(args, wanted.iter().map(OsStr::new).collect::<Vec<_>>());
            reply.map(str::to_owned).map_err(str::to_owned)
        },
    );
    assert!(calls.next().is_none());
    assert_eq!(
        actual
            .as_ref()
            .map(|v| v.as_ref().map(|(b, h)| (b.as_str(), h.as_str())))
            .map_err(String::as_str),
        result
    );
}

// The production sweep receives this stand-in as its Git executable.
pub fn git_mock() -> Option<ExitCode> {
    if Path::new(&env::args_os().next()?).file_name()? != "git" {
        return None;
    }
    assert_eq!(
        env::args().skip(1).collect::<Vec<_>>(),
        [
            "ls-files",
            "--cached",
            "--with-tree=HEAD",
            "-z",
            "--",
            "target/native-checks"
        ]
    );
    std::io::stdout()
        .write_all(&fs::read("tracked-fixture").unwrap())
        .unwrap();
    Some(ExitCode::SUCCESS)
}

fn maintenance_case() {
    let tmp = tempfile::Builder::new().prefix("tmp").tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let business = root.join("target/native-checks");
    fs::create_dir_all(&business).unwrap();
    let git = root.join("git");
    symlink(env::current_exe().unwrap(), &git).unwrap();
    let make = |name: &str| {
        let path = business.join(name);
        fs::create_dir(&path).unwrap();
        fs::write(path.join("output"), b"native data").unwrap();
        File::open(&path)
            .unwrap()
            .set_modified(SystemTime::UNIX_EPOCH)
            .unwrap();
        path
    };
    let idle = make(&format!("check-{}", "0".repeat(32)));
    let live = make(&format!("check-{}", "1".repeat(32)));
    let tracked = make(&format!("check-{}", "2".repeat(32)));
    let new = make(&format!("check-{}", "3".repeat(32)));
    File::open(&new)
        .unwrap()
        .set_modified(SystemTime::now())
        .unwrap();
    let shared = make(&format!("check-{}", "5".repeat(16)));
    let foreign = make("external");
    let link = business.join(format!("check-{}", "4".repeat(32)));
    symlink(&foreign, &link).unwrap();
    let outside = root.join("outside");
    fs::write(&outside, b"persist").unwrap();
    symlink(&outside, idle.join("external-link")).unwrap();
    File::open(&idle)
        .unwrap()
        .set_modified(SystemTime::UNIX_EPOCH)
        .unwrap();
    fs::write(
        root.join("tracked-fixture"),
        format!(
            "{}\0",
            tracked
                .join("output")
                .strip_prefix(&root)
                .unwrap()
                .display()
        ),
    )
    .unwrap();
    let lease = File::open(&live).unwrap();
    lease.lock_shared().unwrap();
    let sweep =
        || maintain_legacy(&root, 86400, git.as_os_str(), &mut std::io::stdout().lock()).unwrap();
    sweep();
    assert!(!idle.exists());
    assert!(
        [&live, &tracked, &new, &foreign, &link, &shared]
            .iter()
            .all(|p| p.exists())
    );
    drop(lease);
    sweep();
    assert!(!live.exists());
    assert_eq!(fs::read(outside).unwrap(), b"persist");
}

pub fn run(name: &OsStr) -> ExitCode {
    if name == MAINTENANCE {
        maintenance_case();
    } else if name == DEVELOPMENT[1] {
        for dirty in [" M crates/runner/src/lib.rs", "M  Cargo.toml", "?? new.rs"] {
            development_case(DEVELOPMENT[1], dirty);
        }
    } else if let Some(case) = DEVELOPMENT.iter().find(|case| name == OsStr::new(**case)) {
        development_case(case, "");
    } else {
        return ExitCode::from(2);
    }
    ExitCode::SUCCESS
}
