use serde_json::Value;
use std::{
    fs,
    os::unix::fs::symlink,
    path::{Path, PathBuf},
    process::{Command, Output},
};
use tempfile::{TempDir, tempdir};

struct Host {
    root: TempDir,
    bin: PathBuf,
    scratch: PathBuf,
    target: PathBuf,
}

impl Host {
    fn new() -> Self {
        let root = tempdir().unwrap();
        let bin = root.path().join("tools");
        let scratch = root.path().join("leased directory");
        let target = root.path().join("cargo target");
        for path in [
            &bin,
            &scratch,
            &target.join("debug"),
            &root.path().join(".chrono-harness/runner-check"),
        ] {
            fs::create_dir_all(path).unwrap();
        }
        for name in [
            "cargo",
            "env",
            "chrono-test-git",
            "chrono-test-git-profile",
            "chrono-host-bootstrap",
            "verus",
            "chrono-judge-ci",
            "chrono-judge-filemap",
            "chrono-judge-projects",
            "chrono-judge-registration",
            "chrono-judge-routes",
            "chrono-diagnostics",
        ] {
            symlink(
                env!("CARGO_BIN_EXE_chrono-test-check-command"),
                bin.join(name),
            )
            .unwrap();
        }
        symlink(
            env!("CARGO_BIN_EXE_chrono-test-check-command"),
            target.join("debug/chrono-harness"),
        )
        .unwrap();
        fs::write(
            root.path()
                .join(".chrono-harness/runner-check/sources.json"),
            include_bytes!("../../../.chrono-harness/runner-check/sources.json"),
        )
        .unwrap();
        Self {
            root,
            bin,
            scratch,
            target,
        }
    }

    fn invoke(&self, arguments: &[&str]) -> Output {
        self.invoke_on(arguments, &self.bin)
    }

    fn invoke_on(&self, arguments: &[&str], path: &Path) -> Output {
        self.native_command(path).args(arguments).output().unwrap()
    }

    fn native_command(&self, path: &Path) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_chrono-test-runner-check"));
        command
            .current_dir(self.root.path())
            .env_clear()
            .env("HOME", self.root.path())
            .env("PATH", path)
            .env("CHECK_TEST_SENTINEL", "caller")
            .env("CHRONO_NATIVE_SCRATCH", &self.scratch)
            .env("CARGO_TARGET_DIR", &self.target);
        command
    }

    fn calls(&self) -> Vec<Value> {
        fs::read_to_string(self.root.path().join("calls.jsonl"))
            .unwrap()
            .lines()
            .map(|row| serde_json::from_str(row).unwrap())
            .collect()
    }
}

#[test]
fn legacy_archive_distinguishes_selection_failure_from_other_errors() {
    let host = Host::new();
    let records = host.root.path().join("records");
    fs::write(&records, b"").unwrap();
    let result = host.invoke(&["--legacy-cargo", "records", "missing.rs"]);
    assert_eq!(result.status.code(), Some(65));
    assert!(result.stdout.is_empty());
    let error: Value = serde_json::from_slice(&result.stderr).unwrap();
    assert_eq!(
        error["message"],
        "Cargo proof root selection differs from its registration"
    );
    let frame = &error["frames"][1];
    assert_eq!(frame[0], 102);
    assert_eq!(frame[1], "pack_cargo_roots");
    assert_eq!(frame[3], 8);
    assert!(error["relative_to"].is_null());

    fs::write(records, b"[]\n").unwrap();
    let other = host.invoke(&["--legacy-cargo", "records", "missing.rs"]);
    assert_eq!(other.status.code(), Some(1));
    assert!(other.stdout.is_empty());
    assert_eq!(other.stderr, b"expected Cargo original object\n");
}

#[test]
fn contracted_collection_routes_only_the_bundle_to_stdout() {
    let host = Host::new();
    let root = "crates/proofs/verifier/src/lib.rs";
    let out = host.invoke(&["--in-native-scratch", "--cargo-verus-roots", root]);
    assert_eq!(
        out.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let bundle: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(bundle["requested"][0], root);
    assert_eq!(bundle["records"].as_array().unwrap().len(), 1);
    assert_eq!(bundle["records"][0]["root"], root);
    let calls = host.calls();
    let command = |i: usize| (&calls[i]["name"], &calls[i]["args"][0]);
    for (i, (name, arg)) in [
        ("cargo", "fmt"),
        ("cargo", "build"),
        ("cargo", "build"),
        ("cargo", "test"),
        ("chrono-host-bootstrap", "select-native-cargo-library"),
        ("chrono-host-bootstrap", "check-compiler-sources"),
    ]
    .iter()
    .enumerate()
    {
        let (program, first) = command(i);
        assert_eq!(program, *name);
        assert_eq!(first, *arg);
    }
    assert_eq!(calls[3]["tmp"], host.scratch.to_str().unwrap());
    assert_eq!(
        calls[3]["git"],
        host.bin.join("chrono-test-git").to_str().unwrap()
    );
    assert_eq!(
        calls[3]["profile"],
        host.bin.join("chrono-test-git-profile").to_str().unwrap()
    );
    assert_eq!(calls.len(), 33);
    assert_eq!(
        calls[4]["args"][2],
        host.scratch.join("native.jsonl").to_str().unwrap()
    );
    assert_eq!(calls[5]["args"][2], "candidate stem");
    assert_eq!(calls[10]["args"][0], "run-cargo-proofs");
    assert_eq!(
        calls[10]["args"][3],
        host.bin.join("cargo-verus").to_str().unwrap()
    );
    for collected in &calls[11..32] {
        assert_eq!(collected["args"][3], calls[10]["args"][3]);
    }
    assert_eq!(calls[32]["args"][0], "compiler-output-v1");
    assert!(String::from_utf8_lossy(&out.stderr).contains("command stdout: cargo fmt"));
    assert_eq!(
        fs::read_to_string(host.scratch.join("native.jsonl")).unwrap(),
        "command stdout: cargo build\n"
    );
}

#[test]
fn collection_failure_does_not_terminate_or_pack_a_partial_record() {
    let host = Host::new();
    let root = "crates/proofs/verifier/src/lib.rs";
    fs::write(
        host.root.path().join("reject"),
        "chrono-host-bootstrap collect-cargo-proof-original",
    )
    .unwrap();
    let out = host.invoke(&["--in-native-scratch", "--cargo-verus-roots", root]);
    assert_eq!(out.status.code(), Some(37));
    assert!(out.stdout.is_empty());
    assert!(out.stderr.ends_with(b"original command failure\n"));
    let calls = host.calls();
    let last = &calls.last().unwrap()["args"];
    assert_eq!(last[0], "collect-cargo-proof-original");
    assert_eq!(last[9], root);
    assert!(
        fs::read(host.scratch.join("cargo-roots.jsonl"))
            .unwrap()
            .is_empty()
    );
}

#[test]
fn empty_proof_sources_stop_before_collection() {
    let host = Host::new();
    let path = host
        .root
        .path()
        .join(".chrono-harness/runner-check/sources.json");
    let mut sources: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    sources["proofs"][0]["sources"] = serde_json::json!([]);
    fs::write(path, serde_json::to_vec(&sources).unwrap()).unwrap();
    let out = host.invoke(&["--in-native-scratch", "--cargo-verus-roots", "x"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(out.stdout.is_empty());
    assert!(
        out.stderr
            .ends_with(b"empty registered Cargo proof sources\n")
    );
    assert_eq!(host.calls().last().unwrap()["args"][0], "run-cargo-proofs");
    assert!(!host.scratch.join("cargo-roots.jsonl").exists());
}

#[test]
fn native_settings_reject_missing_scratch_and_stop_at_the_first_missing_tool() {
    let host = Host::new();
    for present in [false, true] {
        let mut command = host.native_command(&host.bin);
        if present {
            command.env("CHRONO_NATIVE_SCRATCH", "");
        } else {
            command.env_remove("CHRONO_NATIVE_SCRATCH");
        }
        let out = command.arg("--in-native-scratch").output().unwrap();
        assert_eq!(out.status.code(), Some(1));
        assert_eq!(
            out.stderr,
            b"native check: missing leased native check directory\n"
        );
        assert!(out.stdout.is_empty());
        assert!(!host.root.path().join("calls.jsonl").exists());
    }
    for tool in ["chrono-test-git", "chrono-test-git-profile"] {
        fs::remove_file(host.bin.join(tool)).unwrap();
    }
    let out = host.invoke(&["--in-native-scratch", "--cargo-verus-roots"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(
        out.stderr
            .ends_with(b"chrono-test-git is required by runner tests\n")
    );
    assert!(out.stdout.is_empty());
    assert_eq!(host.calls().len(), 2);
    assert!(!host.scratch.join("mock-bin").exists());
}

#[test]
fn native_empty_overrides_use_defaults_and_record_open_failure_skips_collection() {
    let host = Host::new();
    let records = host.scratch.join("cargo-roots.jsonl");
    fs::create_dir(&records).unwrap();
    let source = host
        .root
        .path()
        .join(".chrono-harness/runner-check/sources.json");
    let sources: Value = serde_json::from_slice(&fs::read(source).unwrap()).unwrap();
    let first = sources["proofs"][0]["sources"][0].as_str().unwrap();
    let out = host
        .native_command(&host.bin)
        .env("CARGO_TARGET_DIR", "")
        .env("VERUS", "")
        .args(["--in-native-scratch", "--cargo-verus-roots", first])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1));
    assert!(out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("native check: "));
    assert_eq!(
        fs::read_link(host.scratch.join("mock-bin/chrono-diagnostics")).unwrap(),
        host.scratch.join("cargo/debug/chrono-test-diagnostics")
    );
    let calls = host.calls();
    let last = calls.last().unwrap();
    assert_eq!(last["args"][0], "run-cargo-proofs");
    assert_eq!(
        last["args"][3],
        host.bin.join("cargo-verus").to_str().unwrap()
    );
    assert_eq!(fs::read_dir(records).unwrap().count(), 0);
}

#[test]
fn failed_library_selection_never_checks_the_untrusted_stem() {
    let host = Host::new();
    fs::write(
        host.root.path().join("reject"),
        "chrono-host-bootstrap select-native-cargo-library",
    )
    .unwrap();
    let out = host.invoke(&["--in-native-scratch", "--cargo-verus-roots", "unused"]);
    assert_eq!(out.status.code(), Some(37));
    assert!(out.stdout.is_empty());
    assert!(out.stderr.ends_with(b"original command failure\n"));
    assert_eq!(
        host.calls().last().unwrap()["args"][0],
        "select-native-cargo-library"
    );
    assert!(!host.scratch.join("cargo-roots.jsonl").exists());
}

#[test]
fn native_preflight_stops_before_next_command_and_preserves_diagnostics() {
    let legacy = Host::new();
    symlink(
        env!("CARGO_BIN_EXE_chrono-test-check-command"),
        legacy.bin.join("python3"),
    )
    .unwrap();
    fs::write(legacy.root.path().join("reject"), "python3 -B").unwrap();
    let out = legacy.invoke(&["--legacy-native"]);
    assert_eq!(out.status.code(), Some(37));
    assert!(out.stdout.is_empty());
    assert_eq!(out.stderr, b"original command failure\n");
    let calls = legacy.calls();
    assert_eq!(calls.len(), 1);
    assert_eq!(
        calls[0]["args"],
        serde_json::json!(["-B", ".chrono-harness/test-native-check.py"])
    );
    assert!(!legacy.scratch.join("native.jsonl").exists());

    for (rejected, count) in [("fmt", 1), ("build", 2)] {
        let host = Host::new();
        fs::write(host.root.path().join("reject"), format!("cargo {rejected}")).unwrap();
        let out = host.invoke(&["--in-native-scratch", "--cargo-verus-roots", "a"]);
        assert_eq!(out.status.code(), Some(37));
        assert!(out.stdout.is_empty());
        assert!(out.stderr.ends_with(b"original command failure\n"));
        let calls = host.calls();
        assert_eq!(calls.len(), count);
        assert_eq!(
            calls[0]["args"],
            serde_json::json!(["fmt", "--check", "--all"])
        );
        assert_eq!(calls[count - 1]["args"][0], rejected);
        assert_eq!(host.scratch.join("native.jsonl").exists(), count == 2);
        assert!(!host.scratch.join("cargo-roots.jsonl").exists());
    }
}

#[test]
fn native_scratch_conflicts_stop_before_the_dependent_command() {
    for (blocked, expected) in [("native.jsonl", 1), ("mock-bin", 3)] {
        let host = Host::new();
        let directory = host.scratch.join(blocked);
        fs::create_dir(&directory).unwrap();
        fs::write(directory.join("retained"), b"original").unwrap();
        let out = host.invoke(&["--in-native-scratch", "--cargo-verus-roots", "a"]);
        assert_eq!(out.status.code(), Some(1));
        assert!(out.stdout.is_empty());
        assert!(String::from_utf8_lossy(&out.stderr).contains("native check: "));
        assert_eq!(fs::read(directory.join("retained")).unwrap(), b"original");
        let calls = host.calls();
        assert_eq!(calls.len(), expected);
        assert_eq!(calls[0]["args"][0], "fmt");
        if blocked == "mock-bin" {
            assert_eq!(calls[2]["args"][5], "chrono-test-diagnostics");
        }
        assert!(!host.scratch.join("mock-bin/git").is_symlink());
        assert!(
            !host
                .scratch
                .join("mock-bin/chrono-diagnostics")
                .is_symlink()
        );
        assert!(!host.scratch.join("cargo-roots.jsonl").exists());
    }
}

#[test]
fn native_test_error_wins_over_bad_registry_and_bad_registry_prevents_bootstrap() {
    for reject_test in [true, false] {
        let host = Host::new();
        fs::write(
            host.root
                .path()
                .join(".chrono-harness/runner-check/sources.json"),
            b"{",
        )
        .unwrap();
        if reject_test {
            fs::write(host.root.path().join("reject"), "cargo test").unwrap();
        }
        let out = host.invoke(&["--in-native-scratch", "--cargo-verus-roots", "a"]);
        assert!(out.stdout.is_empty());
        if reject_test {
            assert_eq!(out.status.code(), Some(37));
            assert!(out.stderr.ends_with(b"original command failure\n"));
        } else {
            assert_eq!(out.status.code(), Some(1));
            assert!(String::from_utf8_lossy(&out.stderr).contains("native check: EOF"));
        }
        let calls = host.calls();
        assert_eq!(calls.len(), 4);
        assert_eq!(calls[3]["args"][0], "test");
        assert_eq!(
            fs::read_link(host.scratch.join("mock-bin/git")).unwrap(),
            host.bin.join("chrono-test-git")
        );
        assert_eq!(
            fs::read_link(host.scratch.join("mock-bin/chrono-diagnostics")).unwrap(),
            host.target.join("debug/chrono-test-diagnostics")
        );
        assert!(!host.scratch.join("cargo-roots.jsonl").exists());
    }
}

#[test]
fn native_verifier_failure_prevents_collection_and_pack() {
    let host = Host::new();
    fs::write(
        host.root.path().join("reject"),
        "chrono-host-bootstrap run-cargo-proofs",
    )
    .unwrap();
    let out = host.invoke(&["--in-native-scratch", "--cargo-verus-roots", "a"]);
    assert_eq!(out.status.code(), Some(37));
    assert!(out.stdout.is_empty());
    assert!(out.stderr.ends_with(b"original command failure\n"));
    let calls = host.calls();
    assert_eq!(calls.len(), 11);
    assert_eq!(calls[10]["args"][0], "run-cargo-proofs");
    assert!(!host.scratch.join("cargo-roots.jsonl").exists());
}

#[test]
fn native_child_failure_preserves_exit_stream_and_stops_collection() {
    let host = Host::new();
    fs::write(
        host.root.path().join("reject"),
        "chrono-host-bootstrap check-compiler-sources",
    )
    .unwrap();
    let out = host.invoke(&["--in-native-scratch", "--cargo-verus-roots", "a"]);
    assert_eq!(out.status.code(), Some(37));
    assert!(out.stdout.is_empty());
    assert!(out.stderr.ends_with(b"original command failure\n"));
    assert_eq!(host.calls().len(), 6);
    assert!(!host.scratch.join("cargo-roots.jsonl").exists());
}

#[test]
fn scoped_runner_receives_only_the_registered_environment_and_scoped_arguments() {
    let host = Host::new();
    let program = env!("CARGO_BIN_EXE_chrono-test-check-command");
    let out = host.invoke(&[
        "--checkout-entry",
        "test-machine",
        "./check.sh",
        "--scoped",
        program,
        "base",
        "candidate",
    ]);
    assert_eq!(
        out.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let calls = host.calls();
    assert_eq!(calls.len(), 1);
    assert_eq!(
        calls[0]["args"],
        serde_json::json!([
            "check",
            "--config",
            ".chrono-harness/check.json",
            "--base",
            "base",
            "--candidate",
            "candidate"
        ])
    );
    assert_eq!(calls[0]["sentinel"], Value::Null);
    assert_eq!(
        fs::read_dir(host.root.path().join(Path::new("target")))
            .unwrap()
            .count(),
        0
    );
}

#[test]
fn scoped_runner_start_failure_preserves_the_environment_utilitys_status_and_stderr() {
    let host = Host::new();
    let out = host.invoke(&[
        "--checkout-entry",
        "test-machine",
        "./check.sh",
        "--scoped",
        "/missing/scoped-runner",
        "base",
        "candidate",
    ]);
    assert_eq!(out.status.code(), Some(127));
    assert_eq!(out.stderr, b"mock env: executable not found\n");
    assert!(out.stdout.is_empty());
    assert_eq!(
        fs::read_dir(host.root.path().join("target"))
            .unwrap()
            .count(),
        0
    );
}

#[test]
fn private_scratch_invocation_is_not_a_public_argument() {
    let host = Host::new();
    let out = host.invoke(&[
        "--checkout-entry",
        "test-machine",
        "./check.sh",
        "--in-native-scratch",
    ]);
    assert_eq!(out.status.code(), Some(2));
    assert!(out.stdout.is_empty());
    assert!(out.stderr.starts_with(b"usage: ./check.sh"));
    assert!(!host.root.path().join("calls.jsonl").exists());
}

#[test]
fn denied_command_names_the_first_existing_path_but_tool_lookup_skips_it() {
    let host = Host::new();
    let first = host.root.path().join("first directory");
    fs::create_dir(&first).unwrap();
    let path = PathBuf::from(std::env::join_paths([&first, &host.bin]).unwrap());
    fs::write(first.join("chrono-test-git"), b"not executable").unwrap();
    fs::write(host.root.path().join("reject"), "cargo test").unwrap();
    let out = host.invoke_on(&["--in-native-scratch"], &path);
    assert_eq!(out.status.code(), Some(37));
    let calls = host.calls();
    assert_eq!(
        calls.last().unwrap()["git"],
        host.bin.join("chrono-test-git").to_str().unwrap()
    );

    fs::remove_file(host.bin.join("cargo")).unwrap();
    for dir in [&first, &host.bin] {
        fs::write(dir.join("cargo"), b"not executable").unwrap();
    }
    let out = host.invoke_on(&["--in-native-scratch"], &path);
    assert_eq!(out.status.code(), Some(126));
    assert!(out.stdout.is_empty());
    assert_eq!(
        out.stderr,
        format!(
            ".chrono-harness/native-check.sh: line 15: {}: Permission denied\n",
            first.join("cargo").display()
        )
        .as_bytes()
    );
    assert_eq!(calls, host.calls());
}

#[test]
fn second_proof_error_keeps_the_first_record_and_stops_before_pack() {
    let host = Host::new();
    let path = host
        .root
        .path()
        .join(".chrono-harness/runner-check/sources.json");
    let mut sources: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    let root = sources["proofs"][0]["sources"][0]
        .as_str()
        .unwrap()
        .to_owned();
    sources["proofs"][1]["sources"] = serde_json::json!([]);
    fs::write(path, serde_json::to_vec(&sources).unwrap()).unwrap();
    let out = host.invoke(&["--in-native-scratch", "--cargo-verus-roots", &root]);
    assert_eq!(out.status.code(), Some(1));
    assert!(out.stdout.is_empty());
    assert!(
        out.stderr
            .ends_with(b"empty registered Cargo proof sources\n")
    );
    assert_eq!(
        host.calls().last().unwrap()["args"][0],
        "collect-cargo-proof-original"
    );
    assert_eq!(
        fs::read_to_string(host.scratch.join("cargo-roots.jsonl")).unwrap(),
        format!("{}\n", serde_json::json!({"root":root}))
    );
}

#[test]
fn missing_cargo_returns_the_deployed_command_lookup_error() {
    let host = Host::new();
    fs::remove_file(host.bin.join("cargo")).unwrap();
    let out = host.invoke(&["--in-native-scratch"]);
    assert_eq!(out.status.code(), Some(127));
    assert!(out.stdout.is_empty());
    assert_eq!(
        out.stderr,
        b".chrono-harness/native-check.sh: line 15: cargo: command not found\n"
    );
    assert!(!host.root.path().join("calls.jsonl").exists());
}

impl Host {
    fn workflow(&self, job: &str, event: &str, head: &str) -> Output {
        Command::new(env!("CARGO_BIN_EXE_chrono-test-runner-check"))
            .current_dir(self.root.path())
            .env_clear()
            .env("PATH", &self.bin)
            .env("HOME", self.root.path())
            .env("TMPDIR", &self.scratch)
            .env("RUNNER_TEMP", &self.scratch)
            .env("CARGO_TARGET_DIR", &self.target)
            .env("GITHUB_EVENT_NAME", event)
            .env("PR_HEAD", head)
            .env("BEFORE", "prior")
            .env("RELEASED_RUNNER", "released")
            .env("GITHUB_ENV", self.root.path().join("outputs"))
            .env("GITHUB_OUTPUT", self.root.path().join("outputs"))
            .env("GITHUB_REF_NAME", "v1.2.3")
            .env("GITHUB_REPOSITORY", "owner/project")
            .env("PRERELEASE", "false")
            .env("PLATFORM", "linux-x86_64")
            .args(["--github-job", job])
            .output()
            .unwrap()
    }

    fn workflow_tools(&self) {
        let executable = env!("CARGO_BIN_EXE_chrono-test-check-command");
        for tool in [
            "git",
            "jq",
            "mise",
            "chrono-host-release",
            "gh",
            "sha256sum",
        ] {
            symlink(executable, self.bin.join(tool)).unwrap();
        }
        symlink(executable, self.root.path().join("check.sh")).unwrap();
        fs::create_dir_all(self.target.join("release")).unwrap();
        symlink(executable, self.target.join("release/chrono-harness")).unwrap();
        fs::create_dir_all(self.root.path().join(".chrono-harness/state")).unwrap();
    }

    fn report(&self, file: &str, id: &str, status: &str) {
        let report = serde_json::json!({"response":{"status":"passed","results":[{"id":id,"status":status}]}});
        fs::write(
            self.root.path().join(file),
            serde_json::to_vec(&report).unwrap(),
        )
        .unwrap();
    }
}

#[test]
fn github_pr_checks_both_runners_and_uses_the_last_reports_receipt_decision() {
    let host = Host::new();
    host.workflow_tools();
    host.report("released.json", "runner.verify", "passed");
    host.report("candidate.json", "different", "passed");
    let output = host.workflow("check", "pull_request", "pull-head");
    assert_eq!(
        output.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let calls = host.calls();
    let checks: Vec<_> = calls
        .iter()
        .filter(|row| row["name"] == "check.sh")
        .collect();
    assert_eq!(checks.len(), 2);
    assert_eq!(
        checks[0]["args"],
        serde_json::json!(["--scoped", "released", "base", "checkout"])
    );
    assert!(
        checks[1]["args"][1]
            .as_str()
            .unwrap()
            .ends_with("/debug/chrono-harness")
    );
    assert_eq!(calls.last().unwrap()["args"][0], "diff");
    assert!(!host.root.path().join("outputs").exists());
    assert_eq!(
        fs::read_dir(host.root.path().join("target"))
            .unwrap()
            .count(),
        0
    );
}

#[test]
fn github_failed_replay_stops_before_diff_and_receipt_publication() {
    let host = Host::new();
    host.workflow_tools();
    host.report("released.json", "runner.verify", "passed");
    fs::write(host.root.path().join("reject"), "check.sh candidate").unwrap();
    let output = host.workflow("check", "pull_request", "pull-head");
    assert_eq!(output.status.code(), Some(37));
    assert!(output.stderr.ends_with(b"original command failure\n"));
    let calls = host.calls();
    let last = calls.last().unwrap();
    assert_eq!(last["name"], "check.sh");
    assert!(
        last["args"][1]
            .as_str()
            .unwrap()
            .ends_with("/debug/chrono-harness")
    );
    assert!(!host.root.path().join("outputs").exists());
}

#[test]
fn github_nonzero_diff_preserves_receipts_without_replaying() {
    let host = Host::new();
    host.workflow_tools();
    host.report("released.json", "different", "passed");
    fs::write(host.root.path().join("reject"), "git diff").unwrap();
    let output = host.workflow("check", "push", "unused");
    assert_eq!(output.status.code(), Some(0));
    let calls = host.calls();
    assert_eq!(
        calls.iter().filter(|row| row["name"] == "check.sh").count(),
        1
    );
    let last = calls.last().unwrap();
    assert_eq!(last["name"], "git");
    assert_eq!(last["args"][0], "diff");
    assert_eq!(last["args"][1], "--quiet");
    assert_eq!(last["args"][2], "prior");
    assert_eq!(last["args"][3], "checkout");
    assert_eq!(
        fs::read(host.root.path().join("outputs")).unwrap(),
        b"RUNNER_CHECK_RECEIPTS=true\n"
    );
}

#[test]
fn github_parent_mismatch_stops_and_push_receipts_use_the_original_before_commit() {
    let host = Host::new();
    host.workflow_tools();
    let rejected = host.workflow("check", "pull_request", "different");
    assert_eq!(rejected.status.code(), Some(1));
    assert_eq!(host.calls().len(), 3);
    host.report("released.json", "verify.shallow-reads-tests", "passed");
    let output = host.workflow("check", "push", "unused");
    assert_eq!(output.status.code(), Some(0));
    let calls = host.calls();
    let check = calls.iter().find(|row| row["name"] == "check.sh").unwrap();
    assert_eq!(
        check["args"],
        serde_json::json!(["--scoped", "released", "prior", "checkout"])
    );
    assert_eq!(
        fs::read(host.root.path().join("outputs")).unwrap(),
        b"RUNNER_CHECK_RECEIPTS=true\n"
    );
    assert_eq!(calls.last().unwrap()["name"], "jq");
}

#[test]
fn release_jobs_deliver_the_tag_observation_assets_and_original_publication_args() {
    let host = Host::new();
    host.workflow_tools();
    assert_eq!(
        host.workflow("release-source", "push", "").status.code(),
        Some(0)
    );
    assert_eq!(
        fs::read(host.root.path().join("outputs")).unwrap(),
        b"prerelease=false\n"
    );
    assert_eq!(
        host.workflow("release-build", "pull_request", "")
            .status
            .code(),
        Some(0)
    );
    assert!(
        host.scratch
            .join("dist/chrono-harness-linux-x86_64")
            .is_file()
    );
    let calls = host.calls();
    let observation = calls
        .iter()
        .find(|r| r["name"] == "cargo" && r["args"][0] == "run")
        .unwrap();
    assert_eq!(observation["args"][9], "chrono-harness 1.2.3");
    assert_eq!(observation["args"][10], "chrono-harness 1.2.3");
    assert_eq!(
        host.workflow("release-publish", "push", "").status.code(),
        Some(0)
    );
    assert_eq!(
        fs::read(host.root.path().join("SHA256SUMS")).unwrap(),
        b"original checksums\n"
    );
    assert_eq!(
        host.calls().last().unwrap()["args"],
        serde_json::json!([
            "release",
            "create",
            "v1.2.3",
            "--repo",
            "owner/project",
            "--verify-tag",
            "--title",
            "v1.2.3",
            "--generate-notes",
            "--prerelease=false",
            "chrono-harness-macos-aarch64",
            "chrono-harness-linux-x86_64",
            "chrono-harness-linux-aarch64",
            "SHA256SUMS"
        ])
    );
}

#[test]
fn release_hash_failure_returns_the_original_status_before_publishing() {
    let host = Host::new();
    host.workflow_tools();
    fs::write(
        host.root.path().join("reject"),
        "sha256sum chrono-harness-macos-aarch64",
    )
    .unwrap();
    let result = host.workflow("release-publish", "push", "");
    assert_eq!(result.status.code(), Some(37));
    assert_eq!(result.stderr, b"original command failure\n");
    assert_eq!(host.calls().len(), 1);
}
