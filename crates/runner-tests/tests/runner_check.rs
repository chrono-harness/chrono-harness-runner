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
        Command::new(env!("CARGO_BIN_EXE_chrono-test-runner-check"))
            .current_dir(self.root.path())
            .env_clear()
            .env("HOME", self.root.path())
            .env("PATH", &self.bin)
            .env("CHECK_TEST_SENTINEL", "caller")
            .env("CHRONO_NATIVE_SCRATCH", &self.scratch)
            .env("CARGO_TARGET_DIR", &self.target)
            .args(arguments)
            .output()
            .unwrap()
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
    assert_eq!(calls[10]["args"][0], "run-cargo-proofs");
    assert_eq!(calls[32]["args"][0], "compiler-output-v1");
    assert!(String::from_utf8_lossy(&out.stderr).contains("command stdout: cargo fmt"));
    assert_eq!(
        fs::read_to_string(host.scratch.join("native.jsonl")).unwrap(),
        "command stdout: cargo build\n"
    );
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
