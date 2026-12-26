#![cfg(unix)]
#[cfg(test)]
use verus_builtin_macros::verus;
#[cfg(not(test))]
use vstd::prelude::*;

verus! {
// With 256 slots, 202..=254 holds 53 carriers including the old numbers.
// The new high count is maximal subject to both the lease count and capacity.
fn high_replacements(inherited: usize) -> (n: usize)
    ensures
        n <= inherited,
        inherited > 53 ==> n == 0,
        inherited <= 53 ==> n + inherited <= 53 && (n == inherited || n + inherited == 53),
{
    if inherited > 53 { 0 } else if inherited <= 26 { inherited } else { 53 - inherited }
}
}

#[cfg(test)]
#[path = "support/native_executable.rs"]
mod native_executable;

#[test]
fn descriptor_capacity_at_256() {
    use std::os::unix::process::CommandExt;
    let mut failures = Vec::new();
    for count in [24, 25, 27, 31, 0] {
        let leases: Vec<i32> = std::env::var("CHRONO_PROCESS_FDS")
            .ok()
            .map(|s| s.split(',').map(|n| n.parse().unwrap()).collect())
            .unwrap_or_default();
        let mut cmd = std::process::Command::new(std::env::current_exe().unwrap());
        cmd.args(["--exact", "capacity_helper", "--nocapture"])
            .env("CHRONO_FD_CAPACITY", count.to_string());
        if count == 0 {
            cmd.env_remove("CHRONO_PROCESS_FDS");
        } else {
            cmd.env(
                "CHRONO_PROCESS_FDS",
                (202..202 + count)
                    .map(|fd| fd.to_string())
                    .collect::<Vec<_>>()
                    .join(","),
            );
        }
        unsafe {
            cmd.pre_exec(move || {
                // Keep enclosing test leases alive outside the isolated namespace.
                for fd in &leases {
                    if libc::fcntl(*fd, libc::F_DUPFD, 256) < 0 {
                        return Err(std::io::Error::last_os_error());
                    }
                }
                for fd in leases.iter().copied().chain([198, 199, 200]) {
                    if libc::close(fd) < 0 {
                        let error = std::io::Error::last_os_error();
                        if error.raw_os_error() != Some(libc::EBADF) {
                            return Err(error);
                        }
                    }
                }
                Ok(())
            });
        }
        let out = cmd.output().unwrap();
        println!(
            "{count}: {} {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        if !chrono_test_process::isolated_test_passed(out.status.success(), &out.stdout) {
            failures.push(count);
        }
    }
    assert!(failures.is_empty(), "failed counts: {failures:?}");
}

#[test]
fn capacity_helper() {
    use std::os::fd::{FromRawFd, OwnedFd};
    let Ok(count) = std::env::var("CHRONO_FD_CAPACITY") else {
        return;
    };
    let count: usize = count.parse().unwrap();
    let mut limit = libc::rlimit {
        rlim_cur: 0,
        rlim_max: 0,
    };
    assert_eq!(
        unsafe { libc::getrlimit(libc::RLIMIT_NOFILE, &mut limit) },
        0
    );
    assert!(limit.rlim_cur >= 256);
    limit.rlim_cur = 256;
    assert_eq!(unsafe { libc::setrlimit(libc::RLIMIT_NOFILE, &limit) }, 0);
    if count == 0 {
        return private_capacity_boundaries(limit);
    }
    let leases: Vec<_> = (0..count)
        .map(|i| {
            let file = tempfile::tempfile().unwrap();
            use std::io::Seek;
            (&file).seek(std::io::SeekFrom::Start(i as u64)).unwrap();
            let fd = unsafe { libc::fcntl(file.as_raw_fd(), libc::F_DUPFD, 202) };
            assert_eq!(fd, 202 + i as i32);
            unsafe { OwnedFd::from_raw_fd(fd) }
        })
        .collect();
    let temporary = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(temporary.path()).unwrap();
    let tools = root.join("tools");
    for path in [
        tools.clone(),
        root.join(".git"),
        root.join(".chrono-harness"),
    ] {
        fs::create_dir(path).unwrap();
    }
    native_executable::install(
        env!("CARGO_BIN_EXE_chrono-test-git-input"),
        tools.join("git-wrapper"),
    )
    .unwrap();
    fs::write(
        tools.join("git-case.json"),
        serde_json::json!({
            "root":root,"mode":"fixed-response","stdout":"","stderr":"","exit_code":0
        })
        .to_string(),
    )
    .unwrap();
    fs::write(root.join(".chrono-harness/config.json"), serde_json::json!({
        "schema_version":5,"facts_git":{"tool":"git"},
        "tools":[{"id":"git","program":"git-wrapper","resolution":"PATH-once","version_argv":["--version"]}],
        "environment":{"inherit":[],"values":{"PATH":tools},"inputs":[]},
        "protocol":{"timeout_seconds":30,"stdout_limit_bytes":1048576}
    }).to_string()).unwrap();
    let start = std::time::Instant::now();
    let check = chrono_harness::artifact_disposal::source_safe(&root, "output");
    println!(
        "limit=256 inherited={count} source={:?} result={check:?}",
        start.elapsed()
    );
    check.unwrap();
    let git = format!(
        "--no-optional-locks --no-replace-objects -C {} --literal-pathspecs",
        root.display()
    );
    assert_eq!(
        fs::read_to_string(root.join("trace")).unwrap(),
        format!(
            "--version\n{git} ls-files -z -- output\n{git} diff --cached --name-only -z --no-renames --ignore-submodules=none --diff-filter=D -- output\n"
        )
    );
    let mut probe = capability_probe(count);
    probe.args[1] = "check_and_close_carriers".into();
    probe.env.insert(
        "CHRONO_FD_SUPERSEDED".into(),
        std::env::var("CHRONO_PROCESS_FDS").unwrap(),
    );
    let child = run_process_observed(
        &root,
        &probe,
        &[],
        &sha256(&fs::read(&probe.program).unwrap()),
    )
    .unwrap();
    assert_eq!(child.exit_code, 0, "{} {}", child.stdout, child.stderr);
    let carrier = child
        .stdout
        .lines()
        .find_map(|line| line.strip_prefix("FORWARDED_FDS="))
        .unwrap();
    let mut high = 0;
    for fd in carrier.split(',').map(|s| s.parse::<i32>().unwrap()) {
        assert!((10..198).contains(&fd) || (202..255).contains(&fd), "{fd}");
        high += usize::from(fd >= 202);
    }
    println!("high={high} low={}", count - high);
    assert_eq!(high, high_replacements(count));
    for (i, fd) in leases.iter().enumerate() {
        assert_eq!(unsafe { libc::fcntl(fd.as_raw_fd(), libc::F_GETFD) }, 0);
        assert_eq!(
            unsafe { libc::lseek(fd.as_raw_fd(), 0, libc::SEEK_CUR) },
            i as libc::off_t
        );
    }
    if count == 31 {
        assert_eq!(
            unsafe { libc::lseek(leases.last().unwrap().as_raw_fd(), 0, libc::SEEK_SET) },
            0
        );
        nested_capacity(&root, leases.last().unwrap());
    }
    drop(leases);
    let error = chrono_harness::process_fds::inherited_available().unwrap_err();
    assert_eq!(
        error,
        format!(
            "inherited ownership descriptor 202: {}",
            std::io::Error::from_raw_os_error(libc::EBADF)
        )
    );
}

#[test]
fn check_and_close_carriers() {
    if std::env::var_os("CHRONO_FD_SUPERSEDED").is_none() {
        return;
    }
    capability_child_helper();
    for (i, value) in std::env::var("CHRONO_PROCESS_FDS")
        .unwrap()
        .split(',')
        .enumerate()
    {
        let fd: i32 = value.parse().unwrap();
        assert_eq!(
            unsafe { libc::lseek(fd, 0, libc::SEEK_CUR) },
            i as libc::off_t
        );
        assert_eq!(unsafe { libc::close(fd) }, 0);
    }
}

#[cfg(test)]
fn private_capacity_boundaries(mut limit: libc::rlimit) {
    use chrono_harness::process_fds::forward_command;
    use std::os::fd::{FromRawFd, OwnedFd};
    let file = tempfile::tempfile().unwrap();
    let flags = |fd| unsafe { libc::fcntl(fd, libc::F_GETFD) };
    let occupied = || (10..256).filter(|&fd| flags(fd) >= 0).collect::<Vec<_>>();
    let initial = occupied();
    let start = std::time::Instant::now();
    // Independent borrows of the same open file must all survive. Binding
    // overlapping commands must not multiply the scope's native handles.
    let scope = Scope::new(&[file.as_fd(); 27]).unwrap();
    let mut commands = Vec::new();
    for _ in 0..2 {
        let mut command = std::process::Command::new(std::env::current_exe().unwrap());
        forward_command(&mut command, &[]).unwrap();
        commands.push(command);
    }
    let peak = occupied();
    println!(
        "27 borrows, two commands: extra={} bind={:?}",
        peak.len() - initial.len(),
        start.elapsed()
    );
    assert_eq!(peak.len() - initial.len(), 27);
    assert!((202..229).all(|fd| flags(fd) == libc::FD_CLOEXEC));
    drop(scope);
    drop(commands.pop());
    assert_eq!(occupied(), peak);
    drop(commands);
    assert_eq!(occupied(), initial);

    let fill = |minimum: i32| {
        let fd = unsafe { libc::fcntl(file.as_raw_fd(), libc::F_DUPFD_CLOEXEC, minimum) };
        assert!(fd >= minimum);
        unsafe { OwnedFd::from_raw_fd(fd) }
    };
    // Cargo and other callers may already hold low descriptors.
    let existing = fill(10);
    assert!(existing.as_raw_fd() < 197);
    let mut held = Vec::new();
    for slot in (202..255).chain(10..197) {
        if flags(slot) < 0 {
            assert_eq!(
                std::io::Error::last_os_error().raw_os_error(),
                Some(libc::EBADF)
            );
            let filler = fill(slot);
            assert_eq!(filler.as_raw_fd(), slot);
            held.push(filler);
        }
    }
    assert_eq!(flags(197), -1);
    let scope = Scope::new(&[file.as_fd()]).unwrap();
    assert_eq!(flags(197), libc::FD_CLOEXEC);
    let exhausted = || {
        let before = occupied();
        let error = Scope::new(&[file.as_fd()]).err().expect("exhausted");
        assert_eq!(
            error,
            format!(
                "ownership descriptor: {}",
                std::io::Error::from_raw_os_error(libc::EMFILE)
            )
        );
        assert_eq!(occupied(), before, "failed allocation leaked a handle");
    };
    for slot in [198, 199, 200, 201, 255] {
        assert_eq!(flags(slot), -1);
        exhausted();
        let filler = fill(slot);
        assert_eq!(filler.as_raw_fd(), slot);
        held.push(filler);
    }
    exhausted();
    drop(scope);
    drop(held);
    assert_eq!(flags(existing.as_raw_fd()), libc::FD_CLOEXEC);
    drop(existing);
    assert_eq!(occupied(), initial);

    // A high minimum outside the limit is EINVAL. Free low slots do not
    // justify converting an unrelated native error into a successful bind.
    limit.rlim_cur = 202;
    assert_eq!(unsafe { libc::setrlimit(libc::RLIMIT_NOFILE, &limit) }, 0);
    assert_eq!(
        Scope::new(&[file.as_fd()]).err().unwrap(),
        format!(
            "ownership descriptor: {}",
            std::io::Error::from_raw_os_error(libc::EINVAL)
        )
    );
}

#[cfg(test)]
fn nested_capacity(root: &Path, last: &std::os::fd::OwnedFd) {
    let mut nested = spec(
        std::env::current_exe().unwrap().to_str().unwrap(),
        vec![
            "--exact".into(),
            "nested_runner_helper".into(),
            "--nocapture".into(),
        ],
    );
    nested.env.insert("CHRONO_FD_NESTED".into(), "1".into());
    let result = run_process_observed(
        root,
        &nested,
        &[],
        &sha256(&fs::read(&nested.program).unwrap()),
    )
    .unwrap();
    assert_eq!(result.exit_code, 0, "{} {}", result.stdout, result.stderr);
    assert!(result.stdout.contains("nested-forwarded"));
    use std::os::unix::fs::FileExt;
    let mut bytes = [0; 64];
    let n = fs::File::from(last.try_clone().unwrap())
        .read_at(&mut bytes, 0)
        .unwrap();
    assert_eq!(&bytes[..n], b"nested-env-clearnative-after-engine");
}

#[cfg(test)]
use chrono_harness::{CommandSpec, process_fds::Scope, run_process_observed, sha256};
#[cfg(test)]
use std::{
    collections::BTreeMap,
    fs,
    os::fd::{AsFd, AsRawFd},
    path::Path,
};
#[cfg(test)]
fn spec(program: &str, args: Vec<String>) -> CommandSpec {
    CommandSpec {
        program: program.into(),
        args,
        env: BTreeMap::new(),
        timeout_seconds: 10,
        output_limit_bytes: 65536,
    }
}
#[cfg(test)]
fn inherited_count() -> usize {
    std::env::var("CHRONO_PROCESS_FDS")
        .map(|value| value.split(',').count())
        .unwrap_or(0)
}
#[cfg(test)]
fn capability_probe(count: usize) -> CommandSpec {
    let mut command = spec(
        std::env::current_exe().unwrap().to_str().unwrap(),
        vec![
            "--exact".into(),
            "capability_child_helper".into(),
            "--nocapture".into(),
        ],
    );
    command
        .env
        .insert("CHRONO_FD_EXPECT".into(), count.to_string());
    command
}
#[test]
fn capability_child_helper() {
    let Ok(expected) = std::env::var("CHRONO_FD_EXPECT") else {
        return;
    };
    let carrier = std::env::var("CHRONO_PROCESS_FDS").ok();
    let fds: Vec<i32> = carrier
        .as_deref()
        .map(|v| v.split(',').map(|fd| fd.parse().unwrap()).collect())
        .unwrap_or_default();
    assert_eq!(fds.len(), expected.parse::<usize>().unwrap());
    for fd in &fds {
        let flags = unsafe { libc::fcntl(*fd, libc::F_GETFD) };
        assert!(flags >= 0, "{}", std::io::Error::last_os_error());
        assert_eq!(flags & libc::FD_CLOEXEC, 0);
    }
    if let Ok(previous) = std::env::var("CHRONO_FD_SUPERSEDED") {
        for fd in previous.split(',').map(|fd| fd.parse::<i32>().unwrap()) {
            assert_eq!(
                unsafe { libc::fcntl(fd, libc::F_GETFD) },
                -1,
                "superseded capability descriptor still inherited: {fd}"
            );
            assert_eq!(
                std::io::Error::last_os_error().raw_os_error(),
                Some(libc::EBADF)
            );
        }
    }
    if let Ok(bytes) = std::env::var("CHRONO_FD_WRITE") {
        assert_eq!(
            unsafe { libc::write(*fds.last().unwrap(), bytes.as_ptr().cast(), bytes.len()) },
            bytes.len() as isize,
            "{}",
            std::io::Error::last_os_error()
        );
    }
    if let Ok(expected) = std::env::var("CHRONO_FD_CONTENT") {
        for fd in &fds {
            let mut bytes = [0u8; 64];
            let len = unsafe { libc::pread(*fd, bytes.as_mut_ptr().cast(), bytes.len(), 0) };
            assert!(len >= 0, "{}", std::io::Error::last_os_error());
            assert_eq!(&bytes[..len as usize], expected.as_bytes());
        }
    }
    println!("FORWARDED_FDS={}", carrier.as_deref().unwrap_or(""));
}
#[test]
fn scoped_descriptor_survives_bound_env_clear_and_parent_keeps_cloexec() {
    let dir = tempfile::tempdir().unwrap();
    let file = tempfile::tempfile().unwrap();
    let raw = file.as_raw_fd();
    assert_ne!(
        unsafe { libc::fcntl(raw, libc::F_GETFD) } & libc::FD_CLOEXEC,
        0
    );
    let scope = Scope::new(&[file.as_fd()]).unwrap();
    let mut command = capability_probe(inherited_count() + 1);
    command
        .env
        .insert("CHRONO_FD_WRITE".into(), "child-capability".into());
    command
        .env
        .insert("CHRONO_PROCESS_FDS".into(), "not-a-descriptor".into());
    let result = run_process_observed(
        dir.path(),
        &command,
        &[],
        &sha256(&fs::read(&command.program).unwrap()),
    )
    .unwrap();
    assert_eq!(result.exit_code, 0, "{}", result.stderr);
    assert!(!result.environment.contains_key("CHRONO_PROCESS_FDS"));
    let observed = serde_json::to_value(&result).unwrap();
    assert!(observed["ownership_fds"].is_string());
    let forwarded = result
        .stdout
        .lines()
        .find_map(|line| line.strip_prefix("FORWARDED_FDS="))
        .unwrap();
    assert_eq!(observed["ownership_fds"], forwarded);
    assert_eq!(
        result.environment_digest,
        chrono_harness::wire::digest(&result.environment).unwrap()
    );
    assert_ne!(
        unsafe { libc::fcntl(raw, libc::F_GETFD) } & libc::FD_CLOEXEC,
        0,
        "owner descriptor flags must stay local"
    );
    drop(scope);
    let command = capability_probe(inherited_count());
    assert_eq!(
        run_process_observed(
            dir.path(),
            &command,
            &[],
            &sha256(&fs::read(&command.program).unwrap())
        )
        .unwrap()
        .exit_code,
        0
    );
}
#[test]
fn nested_runner_helper() {
    if std::env::var_os("CHRONO_FD_NESTED").is_none() {
        return;
    }
    let inherited = std::env::var("CHRONO_PROCESS_FDS").unwrap();
    let descriptors: Vec<i32> = inherited.split(',').map(|v| v.parse().unwrap()).collect();
    let flags: Vec<i32> = descriptors
        .iter()
        .map(|fd| unsafe { libc::fcntl(*fd, libc::F_GETFD) })
        .collect();
    let mut command = capability_probe(inherited_count());
    command.env.insert("CHRONO_FD_SUPERSEDED".into(), inherited);
    command
        .env
        .insert("CHRONO_FD_WRITE".into(), "nested-env-clear".into());
    let result = run_process_observed(
        Path::new("/"),
        &command,
        &[],
        &sha256(&fs::read(&command.program).unwrap()),
    )
    .unwrap();
    assert_eq!(result.exit_code, 0, "{} {}", result.stdout, result.stderr);
    assert_eq!(
        descriptors
            .iter()
            .map(|fd| unsafe { libc::fcntl(*fd, libc::F_GETFD) })
            .collect::<Vec<_>>(),
        flags,
        "engine calls must not mutate inherited descriptors used by other threads or native children"
    );
    let native = capability_probe(inherited_count());
    let direct = std::process::Command::new(&native.program)
        .args(&native.args)
        .envs(&native.env)
        .env("CHRONO_FD_WRITE", "native-after-engine")
        .output()
        .unwrap();
    assert!(
        direct.status.success(),
        "{}",
        String::from_utf8_lossy(&direct.stderr)
    );
    println!("nested-forwarded");
}
#[test]
fn nested_engine_forwards_opaque_capability_after_environment_clear() {
    use std::io::{Read, Seek};
    let dir = tempfile::tempdir().unwrap();
    let mut file = tempfile::tempfile().unwrap();
    let _scope = Scope::new(&[file.as_fd()]).unwrap();
    let exe = std::env::current_exe().unwrap();
    let mut command = spec(
        exe.to_str().unwrap(),
        vec![
            "--exact".into(),
            "nested_runner_helper".into(),
            "--nocapture".into(),
        ],
    );
    command.env.insert("CHRONO_FD_NESTED".into(), "1".into());
    let result =
        run_process_observed(dir.path(), &command, &[], &sha256(&fs::read(&exe).unwrap())).unwrap();
    assert_eq!(result.exit_code, 0, "{} {}", result.stdout, result.stderr);
    assert!(result.stdout.contains("nested-forwarded"));
    file.rewind().unwrap();
    let mut bytes = String::new();
    file.read_to_string(&mut bytes).unwrap();
    assert_eq!(bytes, "nested-env-clearnative-after-engine");
}

#[test]
fn reserved_descriptor_helper() {
    let Ok(slot) = std::env::var("CHRONO_FD_RESERVED_SLOT") else {
        return;
    };
    let slot: i32 = slot.parse().unwrap();
    assert!((198..=200).contains(&slot));
    let dir = tempfile::tempdir().unwrap();
    let warm = spec(
        env!("CARGO_BIN_EXE_chrono-test-process-lifecycle"),
        vec!["exit".into(), "0".into()],
    );
    let result = run_process_observed(
        dir.path(),
        &warm,
        &[],
        &sha256(&fs::read(&warm.program).unwrap()),
    )
    .unwrap();
    assert_eq!(result.exit_code, 0);
    assert!(result.failure.is_none());
    let file = tempfile::tempfile().unwrap();
    use std::os::unix::fs::FileExt;
    file.write_all_at(b"declared-ownership-capability", 0)
        .unwrap();
    let mut held = Vec::new();
    loop {
        let filler = fs::File::open("/dev/null").unwrap();
        let fd = filler.as_raw_fd();
        held.push(filler);
        if fd >= slot - 2 {
            assert_eq!(fd, slot - 2);
            break;
        }
    }
    let _scope = Scope::new(&[file.as_fd()]).unwrap();
    let mut command = capability_probe(1);
    command.env.insert(
        "CHRONO_FD_CONTENT".into(),
        "declared-ownership-capability".into(),
    );
    let result = run_process_observed(
        dir.path(),
        &command,
        &[],
        &sha256(&fs::read(&command.program).unwrap()),
    )
    .unwrap();
    assert_eq!(
        result.exit_code, 0,
        "slot {slot}: {} {}",
        result.stdout, result.stderr
    );
    assert!(result.failure.is_none(), "{:?}", result.failure);
}

#[test]
fn first_launch_descriptor_helper() {
    let Ok(mode) = std::env::var("CHRONO_FIRST_LAUNCH_DESCRIPTOR") else {
        return;
    };
    let (socket, _peer) = std::os::unix::net::UnixStream::pair().unwrap();
    assert_ne!(socket.as_raw_fd(), 198);
    assert_eq!(unsafe { libc::dup2(socket.as_raw_fd(), 198) }, 198);
    let flags = if mode == "cloexec" {
        libc::FD_CLOEXEC
    } else {
        0
    };
    assert_eq!(unsafe { libc::fcntl(198, libc::F_SETFD, flags) }, 0);
    let dir = tempfile::tempdir().unwrap();
    let command = spec(
        env!("CARGO_BIN_EXE_chrono-test-process-lifecycle"),
        vec!["exit".into(), "0".into()],
    );
    let result = run_process_observed(
        dir.path(),
        &command,
        &[],
        &sha256(&fs::read(&command.program).unwrap()),
    );
    if mode == "cloexec" {
        let result = result.unwrap();
        assert_eq!(result.exit_code, 0);
        assert!(result.failure.is_none(), "{:?}", result.failure);
    } else {
        assert_eq!(result.unwrap_err(), "process ownership descriptor read");
    }
    assert_eq!(unsafe { libc::fcntl(198, libc::F_GETFD) }, flags);
    assert_eq!(unsafe { libc::close(198) }, 0);
}

#[test]
fn first_launch_distinguishes_local_cloexec_socket_from_inherited_transport() {
    use std::os::unix::process::CommandExt;
    for mode in ["cloexec", "inherited"] {
        let mut command = std::process::Command::new(std::env::current_exe().unwrap());
        command
            .args(["--exact", "first_launch_descriptor_helper", "--nocapture"])
            .env("CHRONO_FIRST_LAUNCH_DESCRIPTOR", mode)
            .env_remove("CHRONO_PROCESS_FDS");
        unsafe {
            command.pre_exec(|| {
                for fd in [198, 199, 200] {
                    if libc::close(fd) < 0 {
                        let error = std::io::Error::last_os_error();
                        if error.raw_os_error() != Some(libc::EBADF) {
                            return Err(error);
                        }
                    }
                }
                Ok(())
            });
        }
        let output = command.output().unwrap();
        assert!(
            output.status.success(),
            "{mode}: {} {}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
    }
}

#[test]
fn forwarded_capabilities_preserve_identity_across_reserved_descriptor_slots() {
    for slot in [198, 199, 200] {
        // Isolate this namespace experiment from the enclosing launch tree.
        // Inherited lease descriptors remain open; only their carrier is absent.
        use std::os::unix::process::CommandExt;
        let mut command = std::process::Command::new(std::env::current_exe().unwrap());
        command
            .args(["--exact", "reserved_descriptor_helper", "--nocapture"])
            .env("CHRONO_FD_RESERVED_SLOT", slot.to_string())
            .env_remove("CHRONO_PROCESS_FDS");
        unsafe {
            command.pre_exec(|| {
                for fd in [198, 199, 200] {
                    if libc::close(fd) < 0 {
                        let error = std::io::Error::last_os_error();
                        if error.raw_os_error() != Some(libc::EBADF) {
                            return Err(error);
                        }
                    }
                }
                Ok(())
            });
        }
        let output = command.output().unwrap();
        assert!(
            output.status.success(),
            "slot {slot}: {} {}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
    }
}

#[test]
fn declared_native_command_owns_capability_after_scope_release() {
    use std::io::{Read, Seek};
    let mut file = tempfile::tempfile().unwrap();
    let scope = Scope::new(&[file.as_fd()]).unwrap();
    let probe = capability_probe(inherited_count() + 1);
    let mut command = std::process::Command::new(&probe.program);
    command
        .args(&probe.args)
        .env_clear()
        .envs(&probe.env)
        .env("CHRONO_FD_WRITE", "native-owned-copy");
    chrono_harness::process_fds::forward_command(&mut command, &[]).unwrap();
    assert!(chrono_harness::process_fds::forward_command(&mut command, &[]).is_err());
    drop(scope);
    let output = command.output().unwrap();
    assert!(
        output.status.success(),
        "{} {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert_ne!(
        unsafe { libc::fcntl(file.as_raw_fd(), libc::F_GETFD) } & libc::FD_CLOEXEC,
        0
    );
    file.rewind().unwrap();
    let mut bytes = String::new();
    file.read_to_string(&mut bytes).unwrap();
    assert_eq!(bytes, "native-owned-copy");
}

#[test]
fn held_native_capability_helper() {
    if std::env::var_os("CHRONO_FD_HELD").is_none() {
        return;
    }
    capability_child_helper();
    use std::io::{Read, Write};
    println!("READY");
    std::io::stdout().flush().unwrap();
    std::io::stdin().read_exact(&mut [0]).unwrap();
}

#[test]
fn overlapping_native_commands_hold_exclusion_after_killed_wrapper_and_thread_handoff() {
    use std::io::{BufRead, Write};
    if std::env::var_os("CHRONO_FD_OVERLAP_ISOLATED").is_none() {
        // Other tests can fork while this test owns its lock. Until exec, those
        // unrelated children also hold the process-wide descriptor table.
        let mut command = std::process::Command::new(std::env::current_exe().unwrap());
        command
            .args([
                "--exact",
                "overlapping_native_commands_hold_exclusion_after_killed_wrapper_and_thread_handoff",
                "--nocapture",
            ])
            .env("CHRONO_FD_OVERLAP_ISOLATED", "1");
        chrono_harness::process_fds::forward_command(&mut command, &[]).unwrap();
        let output = command.output().unwrap();
        assert!(
            output.status.success(),
            "{} {}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        return;
    }
    for signal in [libc::SIGTERM, libc::SIGKILL] {
        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join("capability");
        let file = fs::File::create(&path).unwrap();
        assert_eq!(unsafe { libc::flock(file.as_raw_fd(), libc::LOCK_SH) }, 0);
        let scope = Scope::new(&[file.as_fd()]).unwrap();
        let mut commands = Vec::new();
        for _ in 0..2 {
            let mut command = std::process::Command::new(std::env::current_exe().unwrap());
            command
                .args(["--exact", "held_native_capability_helper", "--nocapture"])
                .env_clear()
                .env("CHRONO_FD_HELD", "1")
                .env("CHRONO_FD_EXPECT", (inherited_count() + 1).to_string())
                .stdin(std::process::Stdio::piped())
                .stdout(std::process::Stdio::piped());
            chrono_harness::process_fds::forward_command(&mut command, &[]).unwrap();
            commands.push(command);
        }
        drop(scope);
        drop(file);
        let mut first = commands.remove(0);
        let mut first = std::thread::spawn(move || first.spawn().unwrap())
            .join()
            .unwrap();
        let mut second_command = commands.remove(0);
        let mut second = second_command.spawn().unwrap();
        drop(second_command);
        let mut readers = Vec::new();
        for child in [&mut first, &mut second] {
            let mut reader = std::io::BufReader::new(child.stdout.take().unwrap());
            let mut line = String::new();
            loop {
                assert_ne!(reader.read_line(&mut line).unwrap(), 0);
                if line.contains("READY") {
                    break;
                }
                line.clear();
            }
            readers.push(reader);
        }
        let exclusion = fs::File::open(&path).unwrap();
        assert_ne!(
            unsafe { libc::flock(exclusion.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB) },
            0
        );
        assert_eq!(unsafe { libc::kill(first.id() as i32, signal) }, 0);
        assert!(!first.wait().unwrap().success());
        assert_ne!(
            unsafe { libc::flock(exclusion.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB) },
            0
        );
        second.stdin.take().unwrap().write_all(b"r").unwrap();
        assert!(second.wait().unwrap().success());
        assert_eq!(
            unsafe { libc::flock(exclusion.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB) },
            0,
            "{}",
            std::io::Error::last_os_error()
        );
    }
}
