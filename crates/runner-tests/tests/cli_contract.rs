#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::{
    policy::{CheckResult, Status as ReportStatus},
    scope_text as text,
};
#[cfg(not(verus_keep_ghost))]
use chrono_harness::{CheckResult, Status as ReportStatus, verified_identifiers as text};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// Only the judge's response determines whether the original failure survived.
pub(crate) fn original_failure(status: &ReportStatus, results: &[CheckResult]) -> (ok: bool)
    ensures ok == (matches!(status, ReportStatus::Failed) && results.len() == 1
        && results@[0].id@ == "external"@ && (results@[0].status is Failed)
        && results@[0].cause@ == "real execution"@ && results@[0].exit_code == Some(7i32)),
{
    matches!(status, ReportStatus::Failed) && results.len() == 1
        && text::equal_text(results[0].id.as_str(), "external")
        && matches!(results[0].status, ReportStatus::Failed)
        && text::equal_text(results[0].cause.as_str(), "real execution")
        && results[0].exit_code == Some(7i32)
}
}
#[cfg(not(verus_keep_ghost))]
#[path = "support/native_executable.rs"]
mod native_executable;

#[cfg(not(verus_keep_ghost))]
use chrono_harness::{CommandSpec, Status, dispatch, run_process};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};

#[cfg(not(verus_keep_ghost))]
use std::{fs, path::Path, process::Command};
#[cfg(not(verus_keep_ghost))]
use tempfile::TempDir;

#[cfg(not(verus_keep_ghost))]
const CHILD: &str = env!("CARGO_BIN_EXE_chrono-test-cli-child");

#[test]
fn scoped_report_path_requires_a_nonempty_state_suffix() {
    let dir = tempfile::tempdir().unwrap();
    let config_path = dir.path().join("check.json");
    for (report_path, accepted) in [
        (".chrono-harness/state/check.json", true),
        (".chrono-harness/state/中文.json", true),
        (".chrono-harness/state/a/./check.json", true),
        (".chrono-harness/state//check.json", true),
        (".chrono-harness/state/a/", true),
        (".chrono-harness/state/", false),
        (".chrono-harness/state", false),
        (".chrono-harness/states/check.json", false),
        (".chrono-harness/state-old/check.json", false),
        (".chrono-harness/state/../check.json", false),
        ("/.chrono-harness/state/check.json", false),
        (".chrono-harness/state/bad\0path", false),
    ] {
        let profile = json!({
            "schema": "chrono-ci-check/v3",
            "judge": {"program": CHILD, "args": [], "timeout_seconds": 15,
                      "output_limit_bytes": 4096},
            "policy": {},
            "report_path": report_path
        });
        fs::write(&config_path, serde_json::to_vec(&profile).unwrap()).unwrap();
        let loaded = chrono_harness::load_config(&config_path);
        assert_eq!(loaded.is_ok(), accepted, "{report_path:?}: {loaded:?}");
    }
}

#[test]
fn ci_result_status_keeps_exact_wire_names_and_variant_identity() {
    let cases = [
        (Status::Passed, "passed"),
        (Status::Failed, "failed"),
        (Status::NotRequired, "not-required"),
        (Status::Blocked, "blocked"),
    ];
    for (i, (status, name)) in cases.iter().enumerate() {
        assert_eq!(serde_json::to_value(status).unwrap(), json!(name));
        let decoded: Status = serde_json::from_value(json!(name)).unwrap();
        assert_eq!(&decoded, status);
        assert_eq!(&status.clone(), status);
        for (j, (other, _)) in cases.iter().enumerate() {
            assert_eq!(status == other, i == j);
        }
    }
    for invalid in ["pass", "Passed", "not_required", "", "blocked "] {
        assert!(serde_json::from_value::<Status>(json!(invalid)).is_err());
    }
    for invalid in [Value::Null, json!(0), json!(["passed"])] {
        assert!(serde_json::from_value::<Status>(invalid).is_err());
    }
}

#[test]
fn report_reference_publication_is_an_explicit_scoped_v3_contract() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("check.json");
    let mut config = serde_json::json!({"schema":"chrono-ci-check/v3","judge":{"program":CHILD,"args":[],"timeout_seconds":15,"output_limit_bytes":4096},"policy":{},"report_path":".chrono-harness/state/check.json"});
    fs::write(&path, serde_json::to_vec(&config).unwrap()).unwrap();
    assert!(
        !chrono_harness::units::reference_publication(&chrono_harness::load_config(&path).unwrap())
            .unwrap()
    );
    for schema in [
        "chrono-ci-check/v1",
        "chrono-ci-check/v2",
        "chrono-ci-check/v3",
    ] {
        for value in [
            Value::Null,
            Value::Bool(true),
            serde_json::json!("unknown"),
            serde_json::json!("retained-reference/v1"),
            serde_json::json!("retained-reference/v2"),
        ] {
            config["schema"] = schema.into();
            config["policy"]["report_publication"] = value.clone();
            fs::write(&path, serde_json::to_vec(&config).unwrap()).unwrap();
            let loaded = chrono_harness::load_config(&path);
            assert_eq!(
                loaded.is_ok(),
                schema == "chrono-ci-check/v3" && value.as_str() == Some("retained-reference/v2")
            );
            if let Ok(config) = loaded {
                assert!(chrono_harness::units::reference_publication(&config).unwrap());
            }
        }
    }
    // The policy is already JSON. A field name that Serde uses internally
    // must not turn an object into an authorized publication mode.
    config["policy"]["report_publication"] =
        json!({"$serde_json::private::RawValue":"\"retained-reference/v2\""});
    let load = |profile: &Value| {
        fs::write(&path, serde_json::to_vec(profile).unwrap()).unwrap();
        chrono_harness::load_config(&path)
    };
    assert_eq!(
        load(&config).unwrap_err(),
        "report_publication requires scoped v3 retained-reference/v2"
    );
    config["policy"] = json!({"extra":{"$serde_json::private::RawValue":"0"}});
    for schema in [
        "chrono-ci-check/v1",
        "chrono-ci-check/v2",
        "chrono-ci-check/v3",
    ] {
        config["schema"] = schema.into();
        let parsed = load(&config).unwrap();
        assert_eq!(parsed.policy, config["policy"]);
        assert!(!chrono_harness::units::reference_publication(&parsed).unwrap());
    }
    config["schema"] = "chrono-ci-check/v3 ".into();
    config["judge"]["timeout_seconds"] = 0.into();
    config["report_path"] = "../outside".into();
    config["policy"]["report_publication"] = false.into();
    assert_eq!(
        load(&config).unwrap_err(),
        "expected a chrono-ci-check/v1, v2, or v3 profile"
    );
    config["schema"] = "chrono-ci-check/v3".into();
    assert_eq!(load(&config).unwrap_err(), "invalid command/bounds");
    config["judge"]["timeout_seconds"] = 15.into();
    assert_eq!(
        load(&config).unwrap_err(),
        "invalid relative path: \"../outside\""
    );
    config["report_path"] = "outside".into();
    assert_eq!(
        load(&config).unwrap_err(),
        "report_path must reside in .chrono-harness/state/"
    );
}

#[test]
fn scoped_stream_storage_preserves_raw_process_identity_and_detects_bad_originals() {
    use chrono_harness::{prepared, scoped_report};
    let dir = tempfile::tempdir().unwrap();
    let process = run_process(
        dir.path(),
        &CommandSpec {
            program: CHILD.into(),
            args: vec!["pipe".into()],
            env: Default::default(),
            timeout_seconds: 15,
            output_limit_bytes: 4096,
        },
        b"\x00\xff\xf0\x80",
    )
    .unwrap();
    assert_eq!(process.stdout_bytes, b"EOF:\x00\xff\xf0\x80");
    assert_eq!(process.stderr_bytes, b"joined");
    let record =
        scoped_report::retain_process(dir.path(), ".chrono-harness/state/preparation/", &process)
            .unwrap();
    for key in ["stdout", "stderr", "stdout_bytes", "stderr_bytes"] {
        assert!(record.get(key).is_none());
    }
    let restored =
        scoped_report::restore_process(&record, |o| prepared::read_original(dir.path(), o, None))
            .unwrap();
    assert_eq!(
        serde_json::to_value(&restored).unwrap(),
        serde_json::to_value(&process).unwrap()
    );
    let repeated =
        scoped_report::retain_process(dir.path(), ".chrono-harness/state/preparation/", &process)
            .unwrap();
    assert_eq!(record, repeated);
    for stream in ["stdout", "stderr"] {
        let key = format!("{stream}_original");
        let path = dir.path().join(record[&key]["path"].as_str().unwrap());
        let original = fs::read(&path).unwrap();
        fs::write(&path, b"damaged bytes").unwrap();
        assert!(
            scoped_report::restore_process(&record, |o| prepared::read_original(
                dir.path(),
                o,
                None
            ))
            .is_err()
        );
        let error = scoped_report::retain_process(
            dir.path(),
            ".chrono-harness/state/preparation/",
            &process,
        )
        .unwrap_err();
        assert!(
            error.contains(&format!("cannot retain judge {stream}")) && error.contains("exit 0"),
            "{error}"
        );
        let evidence: Value =
            serde_json::from_str(error.strip_prefix("E_PROCESS_EVIDENCE: ").unwrap()).unwrap();
        assert_eq!(
            chrono_harness::full::expand_process(&evidence["process"]).unwrap(),
            serde_json::to_value(&process).unwrap(),
            "publication failure must preserve both byte streams and every process identity"
        );
        if stream == "stderr" {
            assert_eq!(evidence["stdout_original"], record["stdout_original"]);
        }
        fs::write(&path, &original).unwrap();
        let mut changed = record.clone();
        changed[format!("{stream}_sha256")] = json!("0".repeat(64));
        assert!(
            scoped_report::restore_process(&changed, |o| prepared::read_original(
                dir.path(),
                o,
                None
            ))
            .unwrap_err()
            .contains("digest mismatch")
        );
        let mut changed = record.clone();
        changed[format!("{stream}_bytes")] = json!([]);
        assert!(
            scoped_report::restore_process(&changed, |o| prepared::read_original(
                dir.path(),
                o,
                None
            ))
            .unwrap_err()
            .contains("cannot contain inline streams")
        );
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn scoped_evidence_preserves_the_first_read_failure_and_the_exact_receipt() {
    use chrono_harness::scoped_report::{retain_process, retain_process_evidence};
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let process = run_process(
        root,
        &CommandSpec {
            program: CHILD.into(),
            args: vec!["pipe".into()],
            env: Default::default(),
            timeout_seconds: 15,
            output_limit_bytes: 4096,
        },
        b"raw\xff",
    )
    .unwrap();
    assert_eq!(process.stdout_bytes, b"EOF:raw\xff");
    let record = retain_process(root, ".chrono-harness/state/preparation/", &process).unwrap();
    let out = record["stdout_original"]["path"].as_str().unwrap();
    let err = record["stderr_original"]["path"].as_str().unwrap();
    let mut with_launch = record.clone();
    with_launch["launch_original"] = json!({
        "path": "launch", "sha256": chrono_harness::sha256(b"{}")
    });
    for (raw, expected) in [
        (
            &b"damaged"[..],
            "judge launch original digest mismatch: launch",
        ),
        (&b"{}"[..], "launch evidence decode"),
    ] {
        let mut paths = Vec::new();
        let error = chrono_harness::scoped_report::restore_process(&with_launch, |original| {
            paths.push(original.path.clone());
            match original.path.as_str() {
                "launch" => Ok(raw.to_vec()),
                _ => chrono_harness::prepared::read_original(root, original, None),
            }
        })
        .unwrap_err();
        assert!(error.starts_with(expected), "{error}");
        assert_eq!(paths, [out, err, "launch"]);
    }
    let failure = |receipt: &chrono_harness::ProcessResult, stderr: &str| -> Value {
        let error = retain_process_evidence(
            root,
            receipt,
            out,
            stderr,
            ".chrono-harness/state/missing.launch",
        )
        .unwrap_err();
        serde_json::from_str(error.strip_prefix("E_PROCESS_EVIDENCE: ").unwrap()).unwrap()
    };

    let mut wrong = process.clone();
    wrong.stdout_sha256 = "0".repeat(64);
    wrong.stderr_sha256 = "1".repeat(64);
    let missing = failure(&wrong, ".chrono-harness/state/missing.stderr");
    assert!(
        missing["message"]
            .as_str()
            .unwrap()
            .starts_with("cannot retain judge stderr")
    );
    assert_eq!(missing["stdout_original"], record["stdout_original"]);
    assert_eq!(
        missing["process"],
        json!(wrong),
        "a codec error cannot replace the original"
    );

    let both = failure(&wrong, err);
    assert!(
        both["message"]
            .as_str()
            .unwrap()
            .contains("pre-registered stdout digest")
    );
    assert!(both["stdout_original"].is_null());
    wrong.stdout_sha256 = process.stdout_sha256.clone();
    let second = failure(&wrong, err);
    assert!(
        second["message"]
            .as_str()
            .unwrap()
            .contains("pre-registered stderr digest")
    );
    assert_eq!(second["stdout_original"], record["stdout_original"]);
    let launch = failure(&process, err);
    assert!(
        launch["message"]
            .as_str()
            .unwrap()
            .starts_with("cannot retain judge launch")
    );
    assert_eq!(launch["stdout_original"], record["stdout_original"]);
    assert_eq!(launch["evidence_paths"]["stderr"], err);
    assert_eq!(
        launch["evidence_paths"]["launch"],
        ".chrono-harness/state/missing.launch"
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn scoped_restore_reads_in_order_and_stops_on_the_first_invalid_original() {
    use chrono_harness::scoped_report::restore_process;
    use chrono_harness::sha256;
    let mut record = json!({
        "stdout_original": {"path": "out", "sha256": sha256(b"out")},
        "stderr_original": {"path": "err", "sha256": sha256(b"err")},
        "stdout_sha256": sha256(b"out"),
        "stderr_sha256": sha256(b"err")
    });
    for key in ["stdout", "stderr", "stdout_bytes", "stderr_bytes"] {
        record[key] = Value::Null;
        let error =
            restore_process(&record, |_| panic!("inline stream caused a read")).unwrap_err();
        assert_eq!(
            error,
            "retained judge process cannot contain inline streams"
        );
        record.as_object_mut().unwrap().remove(key);
    }
    let mut calls = Vec::new();
    let error = restore_process(&record, |o| {
        calls.push(o.path.clone());
        Err("read failed".into())
    })
    .unwrap_err();
    assert_eq!(error, "read failed");
    assert_eq!(calls, ["out"]);
    calls.clear();
    let error = restore_process(&record, |o| {
        calls.push(o.path.clone());
        Ok(b"out".to_vec())
    })
    .unwrap_err();
    assert_eq!(error, "judge stderr original digest mismatch: err");
    assert_eq!(calls, ["out", "err"]);
    calls.clear();
    record["stdout_sha256"] = json!(123);
    let error = restore_process(&record, |o| {
        calls.push(o.path.clone());
        Ok(b"out".to_vec())
    })
    .unwrap_err();
    assert_eq!(error, "judge stdout original digest mismatch: out");
    assert_eq!(calls, ["out"]);
}

#[test]
fn collection_reader_admits_original_lengths_before_consuming_binary_frames() {
    use chrono_harness::{prepared, retained_artifacts::session, scoped_report};
    let dir = tempfile::tempdir().unwrap();
    let process = run_process(
        dir.path(),
        &CommandSpec {
            program: CHILD.into(),
            args: vec!["pipe".into()],
            env: Default::default(),
            timeout_seconds: 15,
            output_limit_bytes: 4096,
        },
        b"\xff\n\0",
    )
    .unwrap();
    let record =
        scoped_report::retain_process(dir.path(), ".chrono-harness/state/preparation/", &process)
            .unwrap();
    let stdout = &process.stdout_bytes;
    let stderr = &process.stderr_bytes;
    let restore =
        |limit: usize| json!({"operation":"restore-scoped-process","process":record,"limit":limit});
    fn line(input: &mut Vec<u8>, value: &Value) {
        serde_json::to_writer(&mut *input, value).unwrap();
        input.push(b'\n');
    }
    let protocol = |input: Vec<u8>| {
        let mut output = Vec::new();
        session::serve(dir.path(), input.as_slice(), &mut output).unwrap();
        String::from_utf8(output)
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str::<Value>(line).unwrap())
            .collect::<Vec<_>>()
    };
    let mut input = Vec::new();
    line(&mut input, &restore(stdout.len() + stderr.len()));
    for bytes in [stdout, stderr] {
        line(&mut input, &json!({"Ok":bytes.len()}));
        input.extend(bytes);
    }
    assert_eq!(
        protocol(input),
        vec![
            json!({"read_original":record["stdout_original"]}),
            json!({"send_original":true}),
            json!({"read_original":record["stderr_original"]}),
            json!({"send_original":true}),
            json!({"Ok":process}),
        ]
    );

    let mut input = Vec::new();
    line(&mut input, &restore(stdout.len() + stderr.len() - 1));
    line(&mut input, &json!({"Ok":stdout.len()}));
    input.extend(stdout);
    line(&mut input, &json!({"Ok":stderr.len()}));
    line(&mut input, &restore(100));
    line(&mut input, &json!({"Err":"reader lost its original"}));
    line(
        &mut input,
        &json!({"operation":"validate-portable-binding","binding":{},"transport":null}),
    );
    line(
        &mut input,
        &json!({"operation":"scoped-descriptors","offset":0}),
    );
    let replies = protocol(input);
    assert_eq!(
        replies[3],
        json!({"Err":"original exceeds collection bound"})
    );
    assert_eq!(replies[5], json!({"Err":"reader lost its original"}));
    assert!(
        replies[6]["Err"]
            .as_str()
            .is_some_and(|error| !error.contains("unknown variant"))
    );
    assert_eq!(replies[7], json!({"Ok":0}));

    let mut truncated = Vec::new();
    line(&mut truncated, &restore(100));
    line(&mut truncated, &json!({"Ok":stdout.len()}));
    truncated.extend(&stdout[1..]);
    assert_eq!(
        protocol(truncated)[2],
        json!({"Err":"truncated collection original"})
    );
    let mut damaged = Vec::new();
    line(&mut damaged, &restore(100));
    line(&mut damaged, &json!({"Ok":stdout.len()}));
    damaged.extend(vec![b'x'; stdout.len()]);
    assert!(
        protocol(damaged)[2]["Err"]
            .as_str()
            .unwrap()
            .contains("stdout original digest mismatch")
    );
    let original: prepared::Original =
        serde_json::from_value(record["stdout_original"].clone()).unwrap();
    assert_eq!(
        &prepared::read_original(dir.path(), &original, None).unwrap(),
        stdout
    );
}

#[test]
#[cfg(unix)]
fn cli_entry_rejects_invalid_arguments_before_opening_inputs() {
    use std::os::unix::ffi::OsStrExt;
    let binary = env!("CARGO_BIN_EXE_chrono-harness-test-cli");
    let cases: &[(&[&str], bool, i32, &str)] = &[
        (
            &["compiler-output-v1", "pack-cargo-roots", "records"],
            false,
            2,
            "E_USAGE: compiler-output-v1 pack-cargo-roots RECORDS ROOT ...",
        ),
        (
            &["compiler-output-v1", "pack-cargo-roots", "records"],
            true,
            1,
            "non-UTF-8 Cargo root",
        ),
        (
            &["compiler-output-v1", "select-cargo-bin", "manifest"],
            true,
            2,
            "E_USAGE: compiler-output-v1 select-cargo-bin MANIFEST [SOURCE]",
        ),
        (
            &["observed-tool-v1", "pack-cargo-roots"],
            false,
            2,
            "E_USAGE: observed-tool-v1",
        ),
        (
            &["prepare-command-v1"],
            true,
            2,
            "E_USAGE: prepare-command-v1 PROGRAM OPERATION",
        ),
        (
            &["prepare-command-v1", "program"],
            true,
            2,
            "E_USAGE: non UTF-8 command",
        ),
        (
            &["inherited-descriptors-v1", "extra"],
            false,
            2,
            "E_USAGE: inherited-descriptors-v1",
        ),
        (
            &["native-source-v1", "python-case"],
            false,
            2,
            "E_USAGE: native-source-v1 python-case SOURCE CONSUMER CLASS.METHOD",
        ),
    ];
    for &(args, invalid_tail, status, error) in cases {
        let mut command = Command::new(binary);
        command.args(args);
        if invalid_tail {
            command.arg(std::ffi::OsStr::from_bytes(&[0xff]));
        }
        let output = command.output().unwrap();
        assert_eq!(output.status.code(), Some(status), "{args:?}");
        assert!(output.stdout.is_empty(), "{args:?}");
        assert_eq!(output.stderr, format!("{error}\n").as_bytes(), "{args:?}");
    }
}

#[test]
#[cfg(unix)]
fn invalid_utf8_cli_argument_emits_structured_domain_error_on_stderr() {
    use std::os::unix::ffi::OsStringExt;
    let binary = Path::new(env!("CARGO_BIN_EXE_chrono-harness-test-cli"));
    let output = std::process::Command::new(binary)
        .arg(std::ffi::OsString::from_vec(vec![0xff]))
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert!(output.stdout.is_empty());
    let text = std::str::from_utf8(&output.stderr).unwrap();
    assert_eq!(text.lines().count(), 1);
    let record: serde_json::Value = serde_json::from_str(text).unwrap();
    assert_eq!(record["schema"], "chrono-log/v1");
    assert_eq!(record["event"], "cli.invalid_argument");
    assert_eq!(record["error"]["schema"], "chrono-error/v1");
    assert_eq!(record["error"]["error"]["code"], "E_USAGE");
    assert_eq!(record["error"]["error"]["source"], serde_json::Value::Null);
    assert_eq!(record["error"]["error"]["context"]["argument_index"], 0);
    assert_eq!(record["error"]["error"]["context"]["argv_index"], 1);
    assert_eq!(
        record["error"]["error"]["context"]["argument_bytes"],
        json!([255])
    );
}

#[test]
#[cfg(unix)]
fn invalid_utf8_program_name_is_a_domain_error_before_help_dispatch() {
    use std::os::unix::{ffi::OsStringExt, process::CommandExt};
    let root = TempDir::new().unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_chrono-harness-test-cli"))
        .arg0(std::ffi::OsString::from_vec(vec![0xff]))
        .arg("--help")
        .current_dir(root.path())
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert!(output.stdout.is_empty());
    let record: serde_json::Value = serde_json::from_slice(&output.stderr).unwrap();
    assert_eq!(record["producer"], "chrono-harness");
    assert_eq!(record["event"], "cli.invalid_argument");
    assert_eq!(record["error"]["error"]["code"], "E_USAGE");
    assert_eq!(record["error"]["error"]["context"]["argv_index"], 0);
    assert_eq!(
        record["error"]["error"]["context"]["argument_index"],
        json!(null)
    );
    assert_eq!(
        record["error"]["error"]["context"]["argument_bytes"],
        json!([255])
    );
}

#[test]
#[cfg(unix)]
fn runner_binary_read_only_stdout_is_a_native_publication_failure() {
    use std::process::Stdio;

    let binary = Path::new(env!("CARGO_BIN_EXE_chrono-harness-test-cli"));
    let expected = dispatch(&["--help"]);
    assert_eq!(expected.exit_code, 0);
    assert!(!expected.stdout.is_empty());
    assert!(expected.stderr.is_empty());
    let dir = TempDir::new().unwrap();
    let descriptor = dir.path().join("read-only-output");
    let original = b"launcher supplied a read-only output descriptor\n";
    fs::write(&descriptor, original).unwrap();
    let actual = Command::new(&binary)
        .arg("--help")
        .stdout(Stdio::from(fs::File::open(&descriptor).unwrap()))
        .output()
        .unwrap();
    fs::write(dir.path().join("stdout.bin"), &actual.stdout).unwrap();
    fs::write(dir.path().join("stderr.bin"), &actual.stderr).unwrap();
    fs::write(
        dir.path().join("observation.json"),
        serde_json::to_vec_pretty(&json!({
            "argv": [binary, "--help"],
            "descriptor_scenario": {"stdout": "open O_RDONLY regular file", "stderr": "writable capture pipe"},
            "binary_sha256": chrono_harness::sha256(&fs::read(&binary).unwrap()),
            "expected_exit": 2,
            "actual_exit": actual.status.code(),
            "expected_stdout_bytes": expected.stdout.len(),
            "stdout_bytes": actual.stdout.len(),
            "stderr_bytes": actual.stderr.len(),
            "native_error": libc::EBADF
        }))
        .unwrap(),
    )
    .unwrap();
    if actual.status.code() != Some(2) {
        let retained = dir.keep();
        panic!(
            "native output failure was suppressed; original evidence: {}",
            retained.display()
        );
    }
    assert!(actual.stdout.is_empty());
    assert_eq!(fs::read(descriptor).unwrap(), original);
    assert!(actual.stderr.ends_with(b"\n"));
    assert_eq!(
        std::str::from_utf8(&actual.stderr).unwrap().lines().count(),
        1
    );
    let event: Value = serde_json::from_slice(&actual.stderr).unwrap();
    assert_eq!(event["schema"], "chrono-log/v1");
    assert_eq!(event["event"], "runner.output_publication_failed");
    let error = &event["error"]["error"];
    assert_eq!(error["code"], "E_OUTPUT_PUBLISH");
    assert_eq!(error["context"]["stream"], "stdout");
    assert_eq!(error["context"]["phase"], "write");
    assert_eq!(error["context"]["operation_exit_code"], 0);
    assert_eq!(error["context"]["operation_succeeded"], true);
    assert_eq!(error["context"]["published_bytes"], 0);
    assert_eq!(error["source"]["source"]["native_code"], libc::EBADF);
}

#[test]
#[cfg(unix)]
fn native_output_preserves_bad_descriptor_primary_related_and_diagnostic_causes() {
    use chrono_harness::NativeOutput;
    use std::{error::Error, io};

    let output = chrono_harness::CliOutput {
        exit_code: 0,
        stdout: "machine\n".into(),
        stderr: "explanation".into(),
    };
    // These are the two independent channels and their combination, using the
    // actual adapter rather than an injected IO error from a mock writer.
    for (stdout_read_only, stderr_read_only) in [(true, false), (false, true), (true, true)] {
        let dir = TempDir::new().unwrap();
        let open = |name, read_only| {
            let path = dir.path().join(name);
            fs::write(&path, b"original descriptor bytes").unwrap();
            if read_only {
                fs::File::open(path).unwrap()
            } else {
                fs::OpenOptions::new()
                    .write(true)
                    .truncate(true)
                    .open(path)
                    .unwrap()
            }
        };
        let mut stdout = NativeOutput::new(open("stdout", stdout_read_only));
        let stderr = NativeOutput::new(open("stderr", stderr_read_only));
        let failure = chrono_harness::publish_output(&output, &mut stdout, stderr).unwrap_err();
        let native = failure.source().unwrap().source().unwrap();
        let native = native.downcast_ref::<io::Error>().unwrap();
        assert_eq!(native.raw_os_error(), Some(libc::EBADF));
        let record = failure.record();
        assert_eq!(
            record.error.context["stream"],
            if stdout_read_only { "stdout" } else { "stderr" }
        );
        assert_eq!(record.error.context["phase"], "write");
        assert_eq!(record.error.context["operation_exit_code"], 0);
        assert_eq!(record.error.context["published_bytes"], 0);
        assert_eq!(
            record
                .error
                .source
                .as_ref()
                .unwrap()
                .source
                .as_ref()
                .unwrap()
                .native_code,
            Some(i64::from(libc::EBADF))
        );
        let related = failure.related().collect::<Vec<_>>();
        assert_eq!(
            related.len(),
            usize::from(stdout_read_only && stderr_read_only) + usize::from(stderr_read_only)
        );
        if stdout_read_only && stderr_read_only {
            assert_eq!(related[0].0, "secondary_output_publication");
            let native = related[0].1.source().unwrap().source().unwrap();
            assert_eq!(
                native.downcast_ref::<io::Error>().unwrap().raw_os_error(),
                Some(libc::EBADF)
            );
            assert_eq!(record.error.related[0].error.context["stream"], "stderr");
        }
        if stderr_read_only {
            let diagnostic = related.last().unwrap();
            assert_eq!(diagnostic.0, "diagnostic_publication");
            let native = diagnostic.1.source().unwrap();
            assert_eq!(
                native.downcast_ref::<io::Error>().unwrap().raw_os_error(),
                Some(libc::EBADF)
            );
            assert_eq!(
                fs::read(dir.path().join("stderr")).unwrap(),
                b"original descriptor bytes"
            );
        } else {
            let bytes = fs::read(dir.path().join("stderr")).unwrap();
            assert!(bytes.starts_with(b"explanation\n"));
            let diagnostic = &bytes[b"explanation\n".len()..];
            assert_eq!(std::str::from_utf8(diagnostic).unwrap().lines().count(), 1);
            let event: Value = serde_json::from_slice(diagnostic).unwrap();
            assert_eq!(event["event"], "runner.output_publication_failed");
            assert_eq!(event["error"], serde_json::to_value(record).unwrap());
        }
        assert_eq!(
            fs::read(dir.path().join("stdout")).unwrap(),
            if stdout_read_only {
                b"original descriptor bytes".as_slice()
            } else {
                output.stdout.as_bytes()
            }
        );
    }
}

#[cfg(all(unix, not(verus_keep_ghost)))]
fn closed_peer_stdio() -> std::process::Stdio {
    let (writer, reader) = std::os::unix::net::UnixStream::pair().unwrap();
    drop(reader);
    std::process::Stdio::from(std::os::fd::OwnedFd::from(writer))
}

#[test]
#[cfg(unix)]
fn runner_binary_publication_preserves_bytes_and_reports_broken_stdout() {
    let binary = Path::new(env!("CARGO_BIN_EXE_chrono-harness-test-cli"));
    for args in [vec!["--help"], vec!["--version"], vec!["unknown-command"]] {
        let expected = dispatch(&args);
        let actual = Command::new(&binary).args(&args).output().unwrap();
        assert_eq!(actual.status.code(), Some(i32::from(expected.exit_code)));
        assert_eq!(actual.stdout, expected.stdout.as_bytes());
        assert_eq!(actual.stderr, expected.stderr.as_bytes());
    }
    let args = ["--help"];
    let expected = dispatch(&args);
    assert_eq!(expected.exit_code, 0);
    assert!(!expected.stdout.is_empty());
    assert!(expected.stderr.is_empty());

    // The peer is already closed, so publication fails without a timing race.
    let actual = Command::new(&binary)
        .args(args)
        .stdout(closed_peer_stdio())
        .output()
        .unwrap();
    assert_eq!(actual.status.code(), Some(2));
    assert!(actual.stdout.is_empty());
    let diagnostic = &actual.stderr;
    assert_eq!(std::str::from_utf8(diagnostic).unwrap().lines().count(), 1);
    let event: Value = serde_json::from_slice(diagnostic).unwrap();
    assert_eq!(event["schema"], "chrono-log/v1");
    assert_eq!(event["event"], "runner.output_publication_failed");
    assert_eq!(event["error"]["error"]["context"]["stream"], "stdout");
    assert_eq!(event["error"]["error"]["context"]["operation_exit_code"], 0);
    assert_eq!(
        event["error"]["error"]["source"]["source"]["native_code"],
        libc::EPIPE
    );

    let unavailable = Command::new(&binary)
        .args(args)
        .stdout(closed_peer_stdio())
        .stderr(closed_peer_stdio())
        .output()
        .unwrap();
    assert_eq!(unavailable.status.code(), Some(2));
    assert!(unavailable.stdout.is_empty() && unavailable.stderr.is_empty());
}

#[test]
fn runner_output_publication_attempts_independent_channels_and_keeps_typed_failures() {
    use std::io::{self, Write};
    use std::sync::{
        Arc,
        atomic::{AtomicUsize, Ordering},
    };

    struct Failing(io::ErrorKind, Arc<AtomicUsize>);
    impl Write for Failing {
        fn write(&mut self, _bytes: &[u8]) -> io::Result<usize> {
            self.1.fetch_add(1, Ordering::SeqCst);
            Err(io::Error::new(self.0, "publication failed"))
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    let output = chrono_harness::CliOutput {
        exit_code: 7,
        stdout: "machine output\n".into(),
        stderr: "operation explanation\n".into(),
    };
    let stdout_calls = Arc::new(AtomicUsize::new(0));
    let mut stdout = Failing(io::ErrorKind::BrokenPipe, stdout_calls.clone());
    let mut stderr = Vec::new();
    let failure = chrono_harness::publish_output_to(&output, &mut stdout, &mut stderr)
        .expect_err("stdout failure must be returned");
    assert_eq!(stdout_calls.load(Ordering::SeqCst), 1);
    assert_eq!(stderr, output.stderr.as_bytes());
    let record = failure.record();
    assert_eq!(record.error.code, "E_OUTPUT_PUBLISH");
    assert_eq!(record.error.context["stream"], "stdout");
    assert_eq!(record.error.context["operation_exit_code"], 7);
    assert_eq!(record.error.context["operation_succeeded"], false);
    assert_eq!(record.error.source.as_ref().unwrap().code, "E_NATIVE_IO");
    assert_eq!(
        record
            .error
            .source
            .as_ref()
            .unwrap()
            .source
            .as_ref()
            .unwrap()
            .code,
        "io::BrokenPipe"
    );
}

#[test]
fn runner_output_publication_keeps_both_failures_and_does_not_replay_partial_payload() {
    use std::io::{self, Write};
    use std::sync::{
        Arc,
        atomic::{AtomicUsize, Ordering},
    };

    struct PartialThenFail(Arc<AtomicUsize>);
    impl Write for PartialThenFail {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            if self.0.fetch_add(1, Ordering::SeqCst) == 0 {
                Ok(bytes.len().min(2))
            } else {
                Err(io::Error::new(
                    io::ErrorKind::WriteZero,
                    "partial publication",
                ))
            }
        }
        fn flush(&mut self) -> io::Result<()> {
            panic!("flush must not run after a failed write_all")
        }
    }
    struct FlushFails(Vec<u8>);
    impl Write for FlushFails {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            self.0.extend_from_slice(bytes);
            Ok(bytes.len())
        }
        fn flush(&mut self) -> io::Result<()> {
            Err(io::Error::new(io::ErrorKind::Other, "flush publication"))
        }
    }

    let output = chrono_harness::CliOutput {
        exit_code: 2,
        stdout: "abcdef".into(),
        stderr: "stderr bytes".into(),
    };
    let calls = Arc::new(AtomicUsize::new(0));
    let mut stdout = PartialThenFail(calls.clone());
    let mut stderr = FlushFails(Vec::new());
    let failure = chrono_harness::publish_output_to(&output, &mut stdout, &mut stderr)
        .expect_err("both channel failures must be returned");
    assert_eq!(calls.load(Ordering::SeqCst), 2);
    assert_eq!(stderr.0, output.stderr.as_bytes());
    let record = failure.record();
    assert_eq!(record.error.context["stream"], "stdout");
    assert_eq!(record.error.context["operation_exit_code"], 2);
    assert_eq!(record.error.context["phase"], "write");
    assert_eq!(record.error.context["published_bytes"], 2);
    assert_eq!(record.error.related.len(), 1);
    assert_eq!(record.error.related[0].role, "secondary_output_publication");
    assert_eq!(record.error.related[0].error.context["stream"], "stderr");
    assert_eq!(record.error.related[0].error.context["phase"], "flush");
    assert_eq!(
        record.error.related[0].error.context["published_bytes"],
        output.stderr.len()
    );
    assert_eq!(
        record.error.related[0].error.source.as_ref().unwrap().code,
        "E_NATIVE_IO"
    );
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Default)]
struct PublicationCapture(std::sync::Arc<std::sync::Mutex<Vec<u8>>>);
#[cfg(not(verus_keep_ghost))]
impl std::io::Write for PublicationCapture {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.0.lock().unwrap().extend_from_slice(bytes);
        Ok(bytes.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

#[test]
fn publication_boundary_recovers_interrupted_writes_without_replaying_accepted_bytes() {
    use std::io::{self, Write};
    use std::sync::{Arc, Mutex};

    #[derive(Clone, Default)]
    struct InterruptedWriter {
        accepted: PublicationCapture,
        requests: Arc<Mutex<Vec<Vec<u8>>>>,
        flushes: Arc<Mutex<usize>>,
    }
    impl Write for InterruptedWriter {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            let mut requests = self.requests.lock().unwrap();
            requests.push(bytes.to_vec());
            match requests.len() {
                1 | 3 => Err(io::Error::from(io::ErrorKind::Interrupted)),
                2 => self.accepted.write(&bytes[..2]),
                _ => self.accepted.write(bytes),
            }
        }
        fn flush(&mut self) -> io::Result<()> {
            *self.flushes.lock().unwrap() += 1;
            Ok(())
        }
    }

    for exit_code in [0, 7] {
        let output = chrono_harness::CliOutput {
            exit_code,
            stdout: "abcdef".into(),
            stderr: "uvwxyz".into(),
        };
        let mut stdout = InterruptedWriter::default();
        let stderr = InterruptedWriter::default();
        assert_eq!(
            chrono_harness::publish_output(&output, &mut stdout, stderr.clone()).unwrap(),
            exit_code
        );
        assert_eq!(*stdout.accepted.0.lock().unwrap(), b"abcdef");
        assert_eq!(*stderr.accepted.0.lock().unwrap(), b"uvwxyz");
        assert_eq!(
            *stdout.requests.lock().unwrap(),
            [
                b"abcdef".to_vec(),
                b"abcdef".to_vec(),
                b"cdef".to_vec(),
                b"cdef".to_vec()
            ]
        );
        assert_eq!(
            *stderr.requests.lock().unwrap(),
            [
                b"uvwxyz".to_vec(),
                b"uvwxyz".to_vec(),
                b"wxyz".to_vec(),
                b"wxyz".to_vec()
            ]
        );
        assert_eq!(*stdout.flushes.lock().unwrap(), 1);
        assert_eq!(*stderr.flushes.lock().unwrap(), 1);
    }
}

#[test]
fn publication_boundary_turns_zero_writes_into_native_failure_and_attempts_stderr() {
    use std::error::Error;
    use std::io::{self, Write};

    struct ZeroWriter {
        prefix: usize,
        accepted: Vec<u8>,
        requests: Vec<Vec<u8>>,
    }
    impl Write for ZeroWriter {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            self.requests.push(bytes.to_vec());
            if self.requests.len() == 1 && self.prefix > 0 {
                self.accepted.extend_from_slice(&bytes[..self.prefix]);
                Ok(self.prefix)
            } else {
                Ok(0)
            }
        }
        fn flush(&mut self) -> io::Result<()> {
            panic!("a zero write must fail before stdout flush")
        }
    }

    for prefix in [0, 2] {
        let output = chrono_harness::CliOutput {
            exit_code: 7,
            stdout: "abcdef".into(),
            stderr: "explanation\n".into(),
        };
        let mut stdout = ZeroWriter {
            prefix,
            accepted: Vec::new(),
            requests: Vec::new(),
        };
        let stderr = PublicationCapture::default();
        let failure =
            chrono_harness::publish_output(&output, &mut stdout, stderr.clone()).unwrap_err();
        assert_eq!(stdout.accepted, &b"abcdef"[..prefix]);
        let expected_requests = if prefix == 0 {
            vec![b"abcdef".to_vec()]
        } else {
            vec![b"abcdef".to_vec(), b"cdef".to_vec()]
        };
        assert_eq!(stdout.requests, expected_requests);
        let native = failure.source().unwrap().source().unwrap();
        let native = native.downcast_ref::<io::Error>().unwrap();
        assert_eq!(native.kind(), io::ErrorKind::WriteZero);
        assert_eq!(native.raw_os_error(), None);
        assert!(
            native.get_ref().is_none(),
            "the error must come from write_all"
        );
        let record = failure.record();
        assert_eq!(record.error.code, "E_OUTPUT_PUBLISH");
        assert_eq!(record.error.context["stream"], "stdout");
        assert_eq!(record.error.context["phase"], "write");
        assert_eq!(record.error.context["operation_exit_code"], 7);
        assert_eq!(record.error.context["operation_succeeded"], false);
        assert_eq!(record.error.context["output_bytes"], 6);
        assert_eq!(record.error.context["published_bytes"], prefix);
        assert!(record.error.related.is_empty());
        let cause = record
            .error
            .source
            .as_ref()
            .unwrap()
            .source
            .as_ref()
            .unwrap();
        assert_eq!(cause.code, "io::WriteZero");
        assert_eq!(cause.message, native.to_string());
        assert_eq!(cause.native_code, None);
        let bytes = stderr.0.lock().unwrap();
        assert!(bytes.starts_with(b"explanation\n"));
        let event_bytes = &bytes[b"explanation\n".len()..];
        assert_eq!(std::str::from_utf8(event_bytes).unwrap().lines().count(), 1);
        let event: Value = serde_json::from_slice(event_bytes).unwrap();
        assert_eq!(event["event"], "runner.output_publication_failed");
        assert_eq!(event["error"], serde_json::to_value(record).unwrap());
    }
}

#[test]
fn publication_flushes_empty_channels_from_existing_cli_outputs() {
    use std::io::{self, Write};

    struct EmptyFlushFails(usize);
    impl Write for EmptyFlushFails {
        fn write(&mut self, _: &[u8]) -> io::Result<usize> {
            panic!("an empty channel has no payload to write")
        }
        fn flush(&mut self) -> io::Result<()> {
            self.0 += 1;
            Err(io::Error::from(io::ErrorKind::BrokenPipe))
        }
    }

    // The binary regression already covers healthy empty channels. Here the
    // same real CLI outputs must still observe an empty channel's flush error.
    for (args, empty_stream) in [
        (vec!["--help"], "stderr"),
        (vec!["unknown-command"], "stdout"),
    ] {
        let output = dispatch(&args);
        let mut empty = EmptyFlushFails(0);
        let mut other = Vec::new();
        let failure = if empty_stream == "stdout" {
            assert!(output.stdout.is_empty());
            assert!(!output.stderr.is_empty());
            chrono_harness::publish_output_to(&output, &mut empty, &mut other).unwrap_err()
        } else {
            assert!(output.stderr.is_empty());
            assert!(!output.stdout.is_empty());
            chrono_harness::publish_output_to(&output, &mut other, &mut empty).unwrap_err()
        };
        assert_eq!(empty.0, 1);
        let expected_other = if empty_stream == "stdout" {
            &output.stderr
        } else {
            &output.stdout
        };
        assert_eq!(other, expected_other.as_bytes());
        let record = failure.record();
        assert_eq!(record.error.context["stream"], empty_stream);
        assert_eq!(record.error.context["phase"], "flush");
        assert_eq!(record.error.context["output_bytes"], 0);
        assert_eq!(record.error.context["published_bytes"], 0);
        assert_eq!(
            record.error.context["operation_exit_code"],
            output.exit_code
        );
        assert!(record.error.related.is_empty());
        assert_eq!(
            record
                .error
                .source
                .as_ref()
                .unwrap()
                .source
                .as_ref()
                .unwrap()
                .code,
            "io::BrokenPipe"
        );
    }
}

#[test]
fn publication_boundary_preserves_success_and_frames_one_event_after_unterminated_stderr() {
    use std::io::{self, Write};
    struct Fails;
    impl Write for Fails {
        fn write(&mut self, _: &[u8]) -> io::Result<usize> {
            Err(io::Error::new(
                io::ErrorKind::BrokenPipe,
                "original output cause",
            ))
        }
        fn flush(&mut self) -> io::Result<()> {
            panic!("failed write is not flushed")
        }
    }
    for exit_code in [0, 1, 2, 7] {
        let output = chrono_harness::CliOutput {
            exit_code,
            stdout: "λ\n\0machine".into(),
            stderr: "explanation".into(),
        };
        let stderr = PublicationCapture::default();
        let mut stdout = Vec::new();
        assert_eq!(
            chrono_harness::publish_output(&output, &mut stdout, stderr.clone()).unwrap(),
            exit_code
        );
        assert_eq!(stdout, output.stdout.as_bytes());
        assert_eq!(*stderr.0.lock().unwrap(), output.stderr.as_bytes());

        let stderr = PublicationCapture::default();
        let failure =
            chrono_harness::publish_output(&output, &mut Fails, stderr.clone()).unwrap_err();
        assert_eq!(
            failure.record().error.context["operation_exit_code"],
            exit_code
        );
        assert_eq!(
            failure.record().error.context["operation_succeeded"],
            exit_code == 0
        );
        assert!(failure.related().next().is_none());
        let bytes = stderr.0.lock().unwrap();
        assert!(bytes.starts_with(b"explanation\n"));
        let event_bytes = &bytes[b"explanation\n".len()..];
        assert_eq!(std::str::from_utf8(event_bytes).unwrap().lines().count(), 1);
        let event: Value = serde_json::from_slice(event_bytes).unwrap();
        assert_eq!(event["event"], "runner.output_publication_failed");
        assert_eq!(
            event["error"],
            serde_json::to_value(failure.record()).unwrap()
        );
    }
}

#[test]
fn publication_boundary_retains_both_output_causes_and_unavailable_diagnostic_sink() {
    use std::io::{self, Write};
    struct Stdout;
    impl Write for Stdout {
        fn write(&mut self, _: &[u8]) -> io::Result<usize> {
            Err(io::Error::from_raw_os_error(libc::EPIPE))
        }
        fn flush(&mut self) -> io::Result<()> {
            panic!("failed write")
        }
    }
    struct Stderr(PublicationCapture, usize);
    impl Write for Stderr {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            self.0.write_all(bytes)?;
            self.1 += 1;
            Err(io::Error::from_raw_os_error(if self.1 == 1 {
                libc::EBADF
            } else {
                libc::ENOSPC
            }))
        }
        fn flush(&mut self) -> io::Result<()> {
            panic!("failed sink is not flushed")
        }
    }
    let attempts = PublicationCapture::default();
    let output = chrono_harness::CliOutput {
        exit_code: 1,
        stdout: "machine".into(),
        stderr: "business".into(),
    };
    let failure = chrono_harness::publish_output(&output, &mut Stdout, Stderr(attempts.clone(), 0))
        .unwrap_err();
    let record = failure.record();
    assert_eq!(
        record
            .error
            .source
            .as_ref()
            .unwrap()
            .source
            .as_ref()
            .unwrap()
            .native_code,
        Some(i64::from(libc::EPIPE))
    );
    assert_eq!(record.error.related.len(), 2);
    assert_eq!(record.error.related[0].role, "secondary_output_publication");
    assert_eq!(
        record.error.related[0]
            .error
            .source
            .as_ref()
            .unwrap()
            .source
            .as_ref()
            .unwrap()
            .native_code,
        Some(i64::from(libc::EBADF))
    );
    assert_eq!(record.error.related[1].role, "diagnostic_publication");
    assert_eq!(
        record.error.related[1]
            .error
            .source
            .as_ref()
            .unwrap()
            .native_code,
        Some(i64::from(libc::ENOSPC))
    );
    let diagnostic = failure.related().nth(1).unwrap().1.source().unwrap();
    assert_eq!(
        diagnostic
            .downcast_ref::<io::Error>()
            .unwrap()
            .raw_os_error(),
        Some(libc::ENOSPC)
    );
    let attempts = attempts.0.lock().unwrap();
    assert!(attempts.starts_with(b"business{"));
    assert_eq!(
        attempts
            .windows(b"business".len())
            .filter(|bytes| *bytes == b"business")
            .count(),
        1
    );
}

#[test]
fn partial_stderr_controls_the_separator_and_keeps_the_first_native_error() {
    use std::io::{self, Write};
    struct Partial(PublicationCapture, usize, usize);
    impl Write for Partial {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            self.2 += 1;
            match self.2 {
                1 => self.0.write(&bytes[..self.1]),
                2 => Err(io::Error::from_raw_os_error(libc::ENOSPC)),
                _ => self.0.write(bytes),
            }
        }
        fn flush(&mut self) -> io::Result<()> {
            self.0.flush()
        }
    }
    let output = chrono_harness::CliOutput {
        exit_code: 7,
        stdout: "result".into(),
        stderr: "abc\ntrailing".into(),
    };
    for prefix in [3, 4] {
        let bytes = PublicationCapture::default();
        let mut stdout = Vec::new();
        let failure =
            chrono_harness::publish_output(&output, &mut stdout, Partial(bytes.clone(), prefix, 0))
                .unwrap_err();
        assert_eq!(stdout, b"result");
        let record = failure.record();
        assert_eq!(record.error.context["stream"], "stderr");
        assert_eq!(record.error.context["operation_succeeded"], false);
        assert_eq!(record.error.context["published_bytes"], prefix);
        assert_eq!(record.error.context["output_bytes"], output.stderr.len());
        assert_eq!(
            record.error.source.as_ref().unwrap().native_code,
            Some(i64::from(libc::ENOSPC))
        );
        assert!(record.error.related.is_empty());
        let captured = bytes.0.lock().unwrap();
        assert!(captured.starts_with(b"abc\n{"));
        let event: Value = serde_json::from_slice(&captured[4..]).unwrap();
        assert_eq!(event["error"], serde_json::to_value(record).unwrap());
    }
}

#[test]
fn publication_boundary_keeps_stderr_flush_and_partial_diagnostic_write_failures() {
    use std::io::{self, Write};
    struct Sink(PublicationCapture, usize);
    impl Write for Sink {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            self.1 += 1;
            match self.1 {
                1 => {
                    self.0.write_all(bytes)?;
                    Ok(bytes.len())
                }
                2 => {
                    self.0.write_all(&bytes[..3])?;
                    Ok(3)
                }
                3 => Err(io::Error::new(
                    io::ErrorKind::BrokenPipe,
                    "diagnostic partial write",
                )),
                _ => panic!("diagnostic payload replayed"),
            }
        }
        fn flush(&mut self) -> io::Result<()> {
            assert_eq!(self.1, 1, "failed diagnostic is not flushed");
            Err(io::Error::new(
                io::ErrorKind::Other,
                "original stderr flush",
            ))
        }
    }
    let stderr = PublicationCapture::default();
    let mut stdout = Vec::new();
    let output = chrono_harness::CliOutput {
        exit_code: 0,
        stdout: "machine".into(),
        stderr: "original\n".into(),
    };
    let failure =
        chrono_harness::publish_output(&output, &mut stdout, Sink(stderr.clone(), 0)).unwrap_err();
    assert_eq!(stdout, b"machine");
    assert_eq!(*stderr.0.lock().unwrap(), b"original\n{\"s");
    let record = failure.record();
    assert_eq!(record.error.context["stream"], "stderr");
    assert_eq!(record.error.context["phase"], "flush");
    assert_eq!(
        record
            .error
            .source
            .as_ref()
            .unwrap()
            .source
            .as_ref()
            .unwrap()
            .message,
        "original stderr flush"
    );
    assert_eq!(record.error.related.len(), 1);
    assert_eq!(record.error.related[0].error.context["phase"], "write");
    assert_eq!(
        record.error.related[0]
            .error
            .source
            .as_ref()
            .unwrap()
            .message,
        "diagnostic partial write"
    );
}

#[test]
fn publication_boundary_keeps_event_and_finish_flush_failures_with_original_output_cause() {
    use std::error::Error as _;
    use std::io::{self, Write};
    struct Stdout;
    impl Write for Stdout {
        fn write(&mut self, _: &[u8]) -> io::Result<usize> {
            Err(io::Error::from_raw_os_error(libc::EPIPE))
        }
        fn flush(&mut self) -> io::Result<()> {
            panic!("failed output is not flushed")
        }
    }
    struct Stderr(PublicationCapture, usize, usize);
    impl Write for Stderr {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            self.0.write(bytes)
        }
        fn flush(&mut self) -> io::Result<()> {
            self.1 += 1;
            if self.1 < self.2 {
                Ok(())
            } else if self.1 == self.2 {
                Err(io::Error::from_raw_os_error(libc::ENOSPC))
            } else {
                panic!("diagnostic flush was retried")
            }
        }
    }
    let output = chrono_harness::CliOutput {
        exit_code: 0,
        stdout: "machine".into(),
        stderr: "explanation\n".into(),
    };
    for fail_at in [2, 3] {
        let captured = PublicationCapture::default();
        let failure = chrono_harness::publish_output(
            &output,
            &mut Stdout,
            Stderr(captured.clone(), 0, fail_at),
        )
        .unwrap_err();
        let original = failure.source().unwrap().source().unwrap();
        assert_eq!(
            original.downcast_ref::<io::Error>().unwrap().raw_os_error(),
            Some(libc::EPIPE)
        );
        let record = failure.record();
        assert_eq!(record.error.context["stream"], "stdout");
        assert_eq!(record.error.related.len(), 1);
        let related = &record.error.related[0];
        assert_eq!(related.role, "diagnostic_publication");
        assert_eq!(related.error.context["phase"], "flush");
        assert_eq!(
            related.error.context.contains_key("attempted_record"),
            fail_at == 2
        );
        assert_eq!(
            related.error.source.as_ref().unwrap().native_code,
            Some(i64::from(libc::ENOSPC))
        );
        let diagnostic = failure.related().next().unwrap().1.source().unwrap();
        assert_eq!(
            diagnostic
                .downcast_ref::<io::Error>()
                .unwrap()
                .raw_os_error(),
            Some(libc::ENOSPC)
        );
        let bytes = captured.0.lock().unwrap();
        assert!(bytes.starts_with(output.stderr.as_bytes()));
        let event_bytes = &bytes[output.stderr.len()..];
        assert_eq!(std::str::from_utf8(event_bytes).unwrap().lines().count(), 1);
        let event: Value = serde_json::from_slice(event_bytes).unwrap();
        assert_eq!(event["event"], "runner.output_publication_failed");
        assert_eq!(event["error"]["error"]["context"]["operation_exit_code"], 0);
    }
}

#[test]
fn standard_sha256_vectors_match_memory_stream_and_file() {
    use std::io::{Cursor, Read};
    struct Chunks(Cursor<Vec<u8>>);
    impl Read for Chunks {
        fn read(&mut self, buffer: &mut [u8]) -> std::io::Result<usize> {
            let length = buffer.len().min(63);
            self.0.read(&mut buffer[..length])
        }
    }
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("input");
    for (bytes, expected) in [
        (
            vec![],
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
        ),
        (
            b"abc".to_vec(),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
        ),
        (
            b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".to_vec(),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
        ),
        (
            vec![b'a'; 1_000_000],
            "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0",
        ),
    ] {
        assert_eq!(chrono_harness::sha256(&bytes), expected);
        fs::write(&path, &bytes).unwrap();
        assert_eq!(
            chrono_harness::file_identity(&path).unwrap(),
            (expected.into(), bytes.len() as u64)
        );
        let mut copied = Vec::new();
        let identity =
            chrono_harness::copy_hashed(Chunks(Cursor::new(bytes.clone())), &mut copied).unwrap();
        assert_eq!(identity, (expected.into(), bytes.len() as u64));
        assert_eq!(copied, bytes);
    }
}

#[cfg(not(verus_keep_ghost))]
fn fixture(case: Value) -> (TempDir, String) {
    let dir = tempfile::tempdir_in(std::path::Path::new(CHILD).parent().unwrap()).unwrap();
    fs::create_dir_all(dir.path().join(".chrono-harness/ci")).unwrap();
    fs::write(
        dir.path().join("cli-case.json"),
        serde_json::to_vec(&case).unwrap(),
    )
    .unwrap();
    let path = dir.path().join(".chrono-harness/ci/check.json");
    fs::write(&path,serde_json::to_vec(&json!({"schema":"chrono-ci-check/v1","judge":{"program":CHILD,"args":["judge"],"timeout_seconds":15,"output_limit_bytes":4096},"policy":{},"report_path":".chrono-harness/state/check.json"})).unwrap()).unwrap();
    let name = path.to_str().unwrap().to_string();
    (dir, name)
}
#[cfg(not(verus_keep_ghost))]
fn run(path: &str) -> chrono_harness::CliOutput {
    dispatch(&[
        "check",
        "--config",
        path,
        "--base",
        &"a".repeat(40),
        "--candidate",
        &"b".repeat(40),
    ])
}

#[test]
fn real_child_and_report_publish() {
    let (dir, p) = fixture(json!({}));
    let r = run(&p);
    assert_eq!(r.exit_code, 0, "{}", r.stderr);
    let v: serde_json::Value = serde_json::from_str(&r.stdout).unwrap();
    assert_eq!(v["judge"]["exit_code"], 0);
    assert_eq!(v["response"]["results"][0]["id"], "external");
    assert!(
        dir.path()
            .join(".chrono-harness/state/check.json")
            .is_file()
    );
}

#[test]
fn explicit_unit_reports_bind_candidates_from_the_producer_search_path() {
    let (dir, config) = fixture(json!({"echo_protocol":true}));
    let mut profile: Value = serde_json::from_slice(&fs::read(&config).unwrap()).unwrap();
    let child = std::path::Path::new(CHILD);
    let name = child.file_name().unwrap().to_str().unwrap();
    profile["schema"] = json!("chrono-ci-check/v3");
    profile["judge"]["program"] = json!(name);
    profile["policy"]["units"] =
        json!({"build":{"tests":["test"],"report_path":".chrono-harness/state/build.json"}});
    fs::write(&config, serde_json::to_vec(&profile).unwrap()).unwrap();
    let missing = dir.path().join("inert-search-directory");
    let path = std::env::join_paths([missing.as_path(), child.parent().unwrap()]).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_chrono-harness-test-cli"))
        .env_clear()
        .env("PATH", &path)
        .args([
            "check",
            "--config",
            &config,
            "--base",
            &"a".repeat(40),
            "--candidate",
            &"b".repeat(40),
            "--unit",
            "build",
        ])
        .current_dir(dir.path())
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(0));
    let stored = fs::read(dir.path().join(".chrono-harness/state/build.json")).unwrap();
    for bytes in [&output.stdout, &stored] {
        let report: Value = serde_json::from_slice(bytes).unwrap();
        let judge = &report["judge"];
        assert_eq!(
            judge["environment"]["PATH"],
            chrono_harness::sha256(path.to_str().unwrap().as_bytes())
        );
        assert_eq!(
            judge["unit_environment_digest"],
            chrono_harness::wire::digest(&json!([
                judge["environment_digest"],
                judge["environment"],
                judge["program_candidates_sha256"]
            ]))
            .unwrap()
        );
        assert_eq!(
            judge["program_candidates_sha256"],
            json!([
                chrono_harness::wire::digest(&missing.join(name)).unwrap(),
                chrono_harness::wire::digest(&child).unwrap()
            ])
        );
        assert!(
            !std::str::from_utf8(bytes)
                .unwrap()
                .contains("inert-search-directory")
        );
    }
}

#[test]
fn direct_scoped_reports_publish_inherited_input_identities() {
    let value = "inert scoped input λ";
    let hash = chrono_harness::sha256(value.as_bytes());
    for (mut case, status) in [
        (json!({}), 0),
        (
            json!({"exit":7,"fields":{"status":"failed","results":[{
                "id":"external","status":"failed","cause":"real execution","exit_code":7
            }]}}),
            1,
        ),
        (json!({"kind":"raw","text":"bad response"}), 2),
    ] {
        case["inherited_sha256"] = json!(hash);
        let (dir, config) = fixture(case);
        let output = Command::new(env!("CARGO_BIN_EXE_chrono-harness-test-cli"))
            .env_clear()
            .env("CHRONO_TEST_SCOPED_INPUT", value)
            .args([
                "check",
                "--config",
                &config,
                "--base",
                &"a".repeat(40),
                "--candidate",
                &"b".repeat(40),
            ])
            .current_dir(dir.path())
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(status));
        let stored = fs::read(dir.path().join(".chrono-harness/state/check.json")).unwrap();
        for bytes in [&output.stdout, &stored] {
            assert!(
                !bytes
                    .windows(value.len())
                    .any(|window| window == value.as_bytes())
            );
            let report: Value = serde_json::from_slice(bytes).unwrap();
            let judge = &report["judge"];
            assert_eq!(judge["environment_representation"], "sha256");
            assert_eq!(judge["environment"]["CHRONO_TEST_SCOPED_INPUT"], hash);
            let original = json!({"CHRONO_TEST_SCOPED_INPUT":value});
            assert_eq!(
                judge["environment_digest"],
                chrono_harness::wire::digest(&original).unwrap()
            );
        }
    }
}

#[test]
#[ignore]
fn retained_reference_cli_subprocess_helper() {
    let output = dispatch(&["check"]);
    println!(
        "CHRONO_CLI_HELPER_RESULT:{}",
        serde_json::to_string(&json!({
            "exit_code": output.exit_code,
            "stdout": output.stdout,
            "stderr": output.stderr,
        }))
        .unwrap()
    );
}

#[cfg(not(verus_keep_ghost))]
fn run_retained_cli_child(root: &Path, source: &str) -> Value {
    run_preparation_helper(root, source, "retained_reference_cli_subprocess_helper")
}

#[cfg(not(verus_keep_ghost))]
fn run_preparation_helper(root: &Path, source: &str, helper: &str) -> Value {
    let output = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", helper, "--ignored", "--nocapture"])
        .current_dir(root)
        .env(chrono_harness::prepared::SOURCE, source)
        .env(
            "CHRONO_TEST_AUTHENTICATION",
            "inert authentication fixture λ",
        )
        .env_remove("CHRONO_TEST_AUTHENTICATION_ABSENT")
        .env("CHRONO_TEST_PREPARATION_JOB", "job-example")
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    let line = stdout
        .lines()
        .find_map(|line| line.strip_prefix("CHRONO_CLI_HELPER_RESULT:"))
        .expect("CLI helper result");
    serde_json::from_str(line).unwrap()
}

#[test]
#[ignore]
fn collect_preparation_subprocess_helper() {
    use chrono_harness::prepared::{Selection, prepare};
    let root = std::env::current_dir().unwrap().canonicalize().unwrap();
    let observed = match prepare(&root, Selection::Collect) {
        Ok((request, result, binding)) => {
            json!({"request":request,"result":result,"binding":binding})
        }
        Err(error) => json!({"error":error}),
    };
    println!("CHRONO_CLI_HELPER_RESULT:{observed}");
}

#[test]
fn collection_preparation_retains_the_two_original_requests_in_order() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let host = ".chrono-harness/config.json";
    let selected = ".chrono-harness/ci/check.json";
    fs::create_dir_all(root.join(".chrono-harness/ci")).unwrap();
    let mut config = retained_cli_config();
    config["canonical_check"]["inputs"]["local"]["argv"] = json!(["collect-local"]);
    let profile = json!({
        "schema":"chrono-ci-check/v3",
        "policy":{"registration_config":host,"facts_config":host},
    });
    let write =
        |path: &str, v: &Value| fs::write(root.join(path), serde_json::to_vec(v).unwrap()).unwrap();
    write(host, &config);
    write(selected, &profile);
    let prepare =
        |source| run_preparation_helper(&root, source, "collect_preparation_subprocess_helper");
    let absent = prepare("wrong");
    assert_eq!(absent["error"], "CHRONO_CHECK_SOURCE must be local or ci");
    assert!(!root.join(".chrono-harness/state/preparation").exists());

    let mut wrong_profile = profile.clone();
    wrong_profile["policy"]["facts_config"] = json!(".chrono-harness/nearby.json");
    write(selected, &wrong_profile);
    assert_eq!(
        prepare("local")["error"],
        "short scoped profile requires matching registration_config and bound facts_config",
    );
    assert!(!root.join(".chrono-harness/state/preparation").exists());
    write(selected, &profile);
    assert_eq!(
        prepare("local")["error"],
        "collection requires the registered CI producer binding",
    );
    let originals = || {
        fs::read_dir(root.join(".chrono-harness/state/preparation"))
            .unwrap()
            .filter_map(|entry| {
                let path = entry.unwrap().path();
                path.file_name()
                    .unwrap()
                    .to_str()
                    .unwrap()
                    .starts_with("acquisition-")
                    .then_some(path)
            })
            .collect::<Vec<_>>()
    };
    let incomplete = originals();
    assert_eq!(incomplete.len(), 1);
    let receipt: Value = serde_json::from_slice(&fs::read(&incomplete[0]).unwrap()).unwrap();
    assert_eq!(receipt["action"]["operation"], "prepare.local");
    assert!(receipt["request"]["prepared"].is_null());

    let mut ci_tool = config["tools"][1].clone();
    ci_tool["id"] = json!("producer-ci");
    ci_tool["version_argv"] = json!(["version-ci"]);
    config["tools"].as_array_mut().unwrap().push(ci_tool);
    config["canonical_check"]["inputs"]["ci"] = json!({
        "operation":"prepare.ci","tool":"producer-ci","argv":["collect-ci"],
    });
    write(host, &config);
    let completed = prepare("local");
    assert!(completed.get("error").is_none(), "{completed}");
    let binding = &completed["binding"];
    assert_eq!(binding["request"], completed["request"]);
    assert_eq!(binding["result"], completed["result"]);
    let addresses = binding["receipts"].as_array().unwrap();
    assert_eq!(addresses.len(), 2);
    let read_receipt = |address: &Value| {
        let bytes = fs::read(root.join(address["path"].as_str().unwrap())).unwrap();
        assert_eq!(address["sha256"], chrono_harness::sha256(&bytes));
        serde_json::from_slice::<Value>(&bytes).unwrap()
    };
    let first = read_receipt(&addresses[0]);
    let last = read_receipt(&addresses[1]);
    assert_eq!(first["action"]["operation"], "prepare.local");
    assert_eq!(last["action"]["operation"], "prepare.ci");
    assert_eq!(
        first["tool"]["version"]["stdout"],
        "prepared-producer 0.1.0\n"
    );
    assert_eq!(
        last["tool"]["version"]["stdout"],
        "prepared-producer-ci 0.1.0\n"
    );
    assert!(first["request"]["prepared"].is_null());
    let result = |receipt: &Value| {
        let raw: Vec<u8> =
            serde_json::from_value(receipt["process"]["stdout_bytes"].clone()).unwrap();
        serde_json::from_slice::<Value>(&raw).unwrap()
    };
    assert_eq!(last["request"]["prepared"], result(&first));
    assert_eq!(last["request"], completed["request"]);
    assert_eq!(result(&last), completed["result"]);
    assert_eq!(originals().len(), 3);
}

#[test]
fn preparation_retention_preserves_payload_and_rejects_symlink_parent() {
    use chrono_harness::prepared::{retain, retain_bytes, retain_directory};
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let preparation = ".chrono-harness/state/preparation";
    let other = root.join("unselected");
    fs::create_dir_all(root.join(".chrono-harness/state")).unwrap();
    fs::create_dir(&other).unwrap();
    let link = root.join(preparation);
    std::os::unix::fs::symlink(&other, &link).unwrap();
    let path_error = format!("symlink path is not allowed: {}", link.display());
    assert_eq!(
        retain_directory(&root, preparation, "session-").unwrap_err(),
        path_error
    );
    assert_eq!(
        retain_bytes(&root, "payload-", b"raw\0bytes").unwrap_err(),
        path_error
    );
    assert!(fs::read_dir(other).unwrap().next().is_none());
    fs::remove_file(&link).unwrap();
    let directory = retain_directory(&root, preparation, "session-").unwrap();
    assert_eq!(directory.parent().unwrap(), link.as_path());
    assert!(
        directory
            .file_name()
            .unwrap()
            .to_str()
            .unwrap()
            .starts_with("session-")
    );
    let raw = retain_bytes(&root, "payload-", b"raw\0bytes").unwrap();
    assert_eq!(fs::read(root.join(raw)).unwrap(), b"raw\0bytes");
    let value = json!({"value":["original",4]});
    let retained = retain(&root, "document-", &value).unwrap();
    assert_eq!(
        fs::read(root.join(retained)).unwrap(),
        serde_json::to_vec(&value).unwrap()
    );
}

#[test]
fn retained_reference_local_fixture_preserves_assertions_under_each_enclosing_source() {
    for source in ["local", "ci"] {
        let output = Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "retained_reference_cli_registers_process_evidence_before_judge_spawn",
                "--nocapture",
            ])
            .env(chrono_harness::prepared::SOURCE, source)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "enclosing source {source}: {output:?}"
        );
    }
}

#[cfg(not(verus_keep_ghost))]
fn retained_cli_config() -> Value {
    let shell = env!("CARGO_BIN_EXE_chrono-test-cli-child");
    let producer = env!("CARGO_BIN_EXE_chrono-test-prepared-producer");
    json!({
        "schema_version": 5,
        "runner": {"path": "chrono-harness"},
        "canonical_check": {
            "operation": "validate.delta",
            "argv": ["chrono-harness", "check"],
            "profile": ".chrono-harness/ci/check.json",
            "inputs": {
                "inherit_environment": ["CHRONO_TEST_PREPARATION_JOB"],
                "local": {
                    "operation": "prepare.local",
                    "tool": "producer",
                    "argv": ["run"]
                }
            }
        },
        "facts_git": {"tool": "git", "input": "git-bytes"},
        "tools": [
            {"id": "git", "program": shell, "resolution": "PATH-once", "version_argv": ["git-version"]},
            {"id": "producer", "program": producer, "resolution": "PATH-once", "version_argv": ["version"]}
        ],
        "environment": {
            "inherit": ["PATH", "CHRONO_CHECK_SOURCE", "CHRONO_TEST_AUTHENTICATION", "CHRONO_TEST_AUTHENTICATION_ABSENT"],
            "credential_environment": ["CHRONO_TEST_AUTHENTICATION", "CHRONO_TEST_AUTHENTICATION_ABSENT"],
            "values": {},
            "inputs": [{"id": "git-bytes", "location": shell, "presence": "present"}]
        },
        "artifacts": [{"path": ".chrono-harness/state/", "owner": "host", "kind": "evidence", "tracked": false}],
        "protocol": {"timeout_seconds": 15, "stdout_limit_bytes": 65536}
    })
}

#[test]
fn wire_invocation_checks_seal_then_template_then_entry_then_preparation() {
    use chrono_harness::{units::Scope, wire};
    use std::process::Stdio;

    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let base_root = root.join("base");
    fs::create_dir(&base_root).unwrap();
    fs::write(root.join("chrono-harness"), b"registered entry").unwrap();

    let run_query = |frame: &Value, stdout: Stdio| {
        let mut child = Command::new(env!("CARGO_BIN_EXE_chrono-harness-test-cli"))
            .arg("check-invocation-v1")
            .current_dir(&root)
            .stdin(Stdio::piped())
            .stdout(stdout)
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        serde_json::to_writer(child.stdin.take().unwrap(), frame).unwrap();
        child.wait_with_output().unwrap()
    };
    let query_to = |request: &wire::Request, config: &Value, stdout: Stdio| {
        run_query(
            &json!({"mode":"request", "request":request, "config":config}),
            stdout,
        )
    };
    let query = |request: &wire::Request, config: &Value| query_to(request, config, Stdio::piped());
    let rejects = |request: &wire::Request, config: &Value, error: &[u8]| {
        let output = query(request, config);
        assert_eq!(output.status.code(), Some(2), "{output:?}");
        assert!(output.stdout.is_empty(), "{output:?}");
        assert_eq!(output.stderr, error);
    };
    let accepts = |request: &wire::Request, config: &Value| {
        let output = query(request, config);
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        assert_eq!(output.stdout, b"null");
        assert!(output.stderr.is_empty(), "{output:?}");
    };

    let base = "a".repeat(40);
    let candidate = "b".repeat(40);
    let mut request: wire::Request = serde_json::from_value(json!({
        "protocol":"chrono-judge/v1", "request_id":"", "judge_id":"fixture", "mode":"evaluate",
        "base":{"commit":base,"tree":"c".repeat(40),"root":base_root},
        "candidate":{"commit":candidate,"tree":"d".repeat(40),"root":root},
        "delta":[], "registries":{"base":base_root,"candidate":root,"digest":"e".repeat(64)},
        "context":{"path":root.join("context.json"),"sha256":"f".repeat(64)},
        "impact":{"seeds":[],"edges":[],"tests":[],"retired_tests":[]}, "prior_results":[],
        "config_path":".chrono-harness/ci/check.json",
        "checkout":{"head":candidate,"tracked":[],"untracked":[],"index_flags":[]},
        "runner":{"path":"chrono-harness","sha256":"e".repeat(64),"version":"0.1.0"},
        "observations":{"entry":{"cwd":root,"argv":[]}, "preparation":{}}
    }))
    .unwrap();
    let short = retained_cli_config();
    let mut bad_template = short.clone();
    bad_template["canonical_check"]["argv"] = json!([false]);
    rejects(
        &request,
        &bad_template,
        b"E_PROTOCOL: request identity/mode\n",
    );
    request.seal().unwrap();
    rejects(
        &request,
        &bad_template,
        b"invalid type: boolean `false`, expected a string\n",
    );
    rejects(
        &request,
        &short,
        b"E_ROUTE_MISSING: canonical argv differs\n",
    );
    request.observations["entry"]["argv"] = json!(["chrono-harness", "check"]);
    request.seal().unwrap();
    rejects(&request, &short, b"missing short preparation request\n");

    let mut regular = short.clone();
    regular["schema_version"] = json!(4);
    accepts(&request, &regular);

    #[cfg(unix)]
    {
        let output = query_to(&request, &regular, closed_peer_stdio());
        let error = std::io::Error::from_raw_os_error(libc::EPIPE);
        assert_eq!(output.status.code(), Some(2), "{output:?}");
        assert_eq!(output.stderr, format!("{error}\n").as_bytes());

        let output = query_to(&request, &short, closed_peer_stdio());
        assert_eq!(output.status.code(), Some(2), "{output:?}");
        assert_eq!(output.stderr, b"missing short preparation request\n");
    }

    regular["canonical_check"]["argv"] =
        json!(["chrono-harness", "check", "{base}", "{candidate}"]);
    request.scope = Some(Scope::Unit {
        unit: "unit-one".into(),
    });
    request.observations["entry"]["argv"] = json!([
        "chrono-harness",
        "check",
        &base,
        &candidate,
        "--unit",
        "unit-one"
    ]);
    request.seal().unwrap();
    accepts(&request, &regular);
    request.observations["entry"]["argv"][5] = json!("unit-two");
    request.seal().unwrap();
    rejects(
        &request,
        &regular,
        b"E_ROUTE_MISSING: canonical argv differs\n",
    );
    request.observations["entry"]["argv"][5] = json!("unit-one");
    request.seal().unwrap();
    accepts(&request, &regular);

    let manifest = ".chrono-harness/state/manifest.json";
    request.scope = Some(Scope::Collect {
        manifest: manifest.into(),
    });
    request.observations["entry"]["argv"] = json!(["chrono-harness", "check", "--collect"]);
    request.seal().unwrap();
    rejects(&request, &short, b"missing short preparation request\n");
    let mut non_short = short.clone();
    non_short["schema_version"] = json!("5");
    rejects(
        &request,
        &non_short,
        b"E_ROUTE_MISSING: canonical argv differs\n",
    );
    request.observations["entry"]["argv"] =
        json!(["chrono-harness", "check", "--collect", manifest]);
    request.seal().unwrap();
    accepts(&request, &non_short);
    for version in [json!(4), json!(5.0), Value::Null] {
        non_short["schema_version"] = version;
        accepts(&request, &non_short);
    }
    non_short
        .as_object_mut()
        .unwrap()
        .remove("schema_version")
        .unwrap();
    accepts(&request, &non_short);

    let mut template = json!({
        "mode":"template", "root":root,
        "entry":{"cwd":root,"argv":["chrono-harness","check",&base,&candidate]},
        "argv":["chrono-harness","check","{base}","{candidate}"],
        "binding":{"base":base,"candidate":candidate},
    });
    let accepted = |frame: &Value, expected: &[u8]| {
        let output = run_query(frame, Stdio::piped());
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        assert_eq!(output.stdout, expected);
        assert!(output.stderr.is_empty(), "{output:?}");
    };
    accepted(&template, b"null");
    template["binding"]["base"] = json!(candidate);
    let denied = run_query(&template, Stdio::piped());
    assert_eq!(denied.status.code(), Some(2), "{denied:?}");
    assert!(denied.stdout.is_empty(), "{denied:?}");
    assert_eq!(denied.stderr, b"E_ROUTE_MISSING: canonical argv differs\n");
    template["unexpected"] = json!(true);
    let malformed = run_query(&template, Stdio::piped());
    assert_eq!(malformed.status.code(), Some(2), "{malformed:?}");
    assert!(malformed.stdout.is_empty(), "{malformed:?}");
    assert!(
        malformed.stderr.starts_with(b"unknown field `unexpected`"),
        "{malformed:?}"
    );

    let mut participation = json!({"mode":"participation", "config":short});
    accepted(&participation, b"null");
    participation["config"]["canonical_check"]["participation"] = json!({
        "operation":"worktree.check", "tool":"producer", "argv":["check"],
    });
    accepted(
        &participation,
        br#"{"operation":"worktree.check","tool":"producer","argv":["check"]}"#,
    );
    let mut bad_action = participation.clone();
    bad_action["config"]["canonical_check"]["participation"]["tool"] = json!("absent");
    bad_action["config"]["canonical_check"]["participation"]["argv"] = json!(["bad\u{0}argv"]);
    let rejected = run_query(&bad_action, Stdio::piped());
    assert_eq!(rejected.status.code(), Some(2), "{rejected:?}");
    assert!(rejected.stdout.is_empty(), "{rejected:?}");
    assert_eq!(rejected.stderr, b"invalid check input action\n");
    bad_action["config"]["canonical_check"]["participation"]["argv"] = json!(["check"]);
    let rejected = run_query(&bad_action, Stdio::piped());
    assert_eq!(rejected.status.code(), Some(2), "{rejected:?}");
    assert!(rejected.stdout.is_empty(), "{rejected:?}");
    assert_eq!(
        rejected.stderr,
        b"missing/ambiguous input producer tool absent\n"
    );
    #[cfg(unix)]
    {
        // The declaration error must win before the streaming serializer sees stdout.
        participation["config"]["canonical_check"]["participation"]["operation"] =
            json!("prepare.local");
        let rejected = run_query(&participation, closed_peer_stdio());
        assert_eq!(rejected.status.code(), Some(2), "{rejected:?}");
        assert_eq!(rejected.stderr, b"invalid check input action\n");
    }
}

#[test]
fn tool_version_requires_one_complete_bounded_request() {
    use std::io::{self, Read, Seek, Write};

    const LIMIT: u64 = 64 * 1024 * 1024;
    let dir = tempfile::tempdir().unwrap();
    let run = |input: fs::File| {
        Command::new(env!("CARGO_BIN_EXE_chrono-harness-test-cli"))
            .arg("tool-version-v1")
            .current_dir(dir.path())
            .stdin(input)
            .output()
            .unwrap()
    };
    let rejected = |input, reason: &str| {
        let output = run(input);
        assert_eq!(output.status.code(), Some(2), "{output:?}");
        assert!(output.stdout.is_empty(), "{output:?}");
        assert!(
            String::from_utf8_lossy(&output.stderr).contains(reason),
            "{output:?}"
        );
    };
    let accepted = |input| {
        let output = run(input);
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, br#"{"ok":true}"#);
    };

    let mut file = tempfile::tempfile_in(dir.path()).unwrap();
    let request = br#"{"requirements":[{"consumer":"build","feature":"compile","minimum":"1.0.0"}],"consumers":["build"],"stdout":"1.2.3"}"#;
    file.write_all(request).unwrap();
    let size = request.len() as u64;
    io::copy(&mut io::repeat(b' ').take(LIMIT - size), &mut file).unwrap();
    file.rewind().unwrap();
    accepted(file.try_clone().unwrap());
    file.seek(io::SeekFrom::End(0)).unwrap();
    file.write_all(b" ").unwrap();
    file.rewind().unwrap();
    rejected(file.try_clone().unwrap(), "exceeds 64 MiB");
    file.seek(io::SeekFrom::End(0)).unwrap();
    file.write_all(b"{}").unwrap();
    file.set_len(2 * LIMIT).unwrap();
    file.rewind().unwrap();
    rejected(file.try_clone().unwrap(), "exceeds 64 MiB");
    // The standard input buffer can prefetch past the sentinel, but not drain the tail.
    assert!(file.stream_position().unwrap() < 2 * LIMIT);
    file.set_len(size).unwrap();
    file.seek(io::SeekFrom::End(0)).unwrap();
    file.write_all(b"{}").unwrap();
    file.rewind().unwrap();
    rejected(file.try_clone().unwrap(), "trailing characters");
    let mut directory = fs::File::open(dir.path()).unwrap();
    let original = directory.read(&mut [0]).unwrap_err();
    rejected(directory, &original.to_string());
    file.set_len(size).unwrap();
    file.rewind().unwrap();
    accepted(file);
}

#[test]
fn tool_version_query_applies_only_selected_minima_and_rejects_malformed_input() {
    let dir = tempfile::tempdir().unwrap();
    let send = |input: Value| {
        let mut child = Command::new(env!("CARGO_BIN_EXE_chrono-harness-test-cli"))
            .arg("tool-version-v1")
            .current_dir(dir.path())
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .unwrap();
        serde_json::to_writer(child.stdin.take().unwrap(), &input).unwrap();
        child.wait_with_output().unwrap()
    };
    let query = |minimum: &str, consumer: &str, observed: &str| {
        send(json!({
            "requirements":[{"consumer":"compile","feature":"new flag","minimum":minimum}],
            "consumers":[consumer],"stdout":observed
        }))
    };
    for (consumer, observed) in [
        ("compile", "tool 2.10.0\n"),
        ("compile", "2.9.0"),
        ("compile", "git version 2.39.5 (Apple Git-154)"),
        ("lint", "unparsed"),
        (
            "compile",
            "GNU bash, version 3.2.57(1)-release (arm64-apple-darwin24)\nCopyright (C) 2007 Free Software Foundation, Inc.\n",
        ),
    ] {
        let output = query("2.9.0", consumer, observed);
        assert!(output.status.success(), "{output:?}");
        assert_eq!(
            serde_json::from_slice::<Value>(&output.stdout).unwrap(),
            json!({"ok":true})
        );
    }
    for (version, ok) in [
        ("2.99.9", false),
        ("3.0.0", true),
        ("5.2.1", true),
        ("3.0.0-rc.1", false),
    ] {
        let line = format!(
            "GNU bash, version {version}(1)-release (x86_64-pc-linux-gnu)\nCopyright (C) 2026\n"
        );
        assert_eq!(
            query("3.0.0", "compile", &line).status.success(),
            ok,
            "{line}"
        );
    }
    for observed in [
        "2.8.9",
        "v2.9.0-rc.1",
        "2.10.0 2.9.0",
        "2.10.0.1",
        "unknown",
    ] {
        let output = query("2.9.0", "compile", observed);
        assert_eq!(output.status.code(), Some(2), "{output:?}");
        let error = String::from_utf8(output.stderr).unwrap();
        for field in ["compile", "new flag", "2.9.0", observed] {
            assert!(error.contains(field), "{error}");
        }
    }
    for minimum in ["2", "2.9", "2.9.0-rc.1", "2.+9.0", "02.9.0", "   "] {
        assert_eq!(query(minimum, "lint", "").status.code(), Some(2));
    }
    let row = json!({"consumer":"build","feature":"compile files","minimum":"2.9.0"});
    let other = json!({"consumer":"lint","feature":"compile files","minimum":"9.0.0"});
    let bad = json!({"consumer":"lint","feature":"","minimum":"02.0.0"});
    for (rows, selected, diagnostic) in [
        (json!([other, row]), json!(["lint-extra", "build"]), ""),
        (json!([row, other]), json!([]), ""),
        (json!([row, row]), json!([]), "invalid or duplicate"),
        (json!([row, bad]), json!([]), "invalid minimum"),
        (
            json!([other, bad]),
            json!(["build", "lint"]),
            "requires minimum 9.0.0",
        ),
        (
            json!([bad]),
            json!(["invalid\u{2003}consumer"]),
            "invalid selected",
        ),
        (
            json!([{"consumer":"build","feature":"x\u{7f}","minimum":"1.0.0"}]),
            json!(["build"]),
            "invalid or duplicate",
        ),
    ] {
        let out = send(json!({"requirements":rows,"consumers":selected,"stdout":"tool v2.9.0"}));
        if diagnostic.is_empty() {
            assert_eq!(out.status.code(), Some(0), "{out:?}");
            assert_eq!(out.stdout, br#"{"ok":true}"#);
        } else {
            assert_eq!(out.status.code(), Some(2), "{out:?}");
            assert!(out.stdout.is_empty(), "{out:?}");
            assert!(
                String::from_utf8_lossy(&out.stderr).contains(diagnostic),
                "{out:?}"
            );
        }
    }
    let max = "18446744073709551615.0.0";
    assert!(query(max, "compile", max).status.success());
    assert_eq!(
        query("18446744073709551616.0.0", "lint", "").status.code(),
        Some(2)
    );
    for (output, code) in [
        ("GNU bash, version 2.9.0(00)-release (arm)", 0),
        ("GNU bash, version 2.9.0()-release (arm)", 2),
        ("GNU bash, version 2.9.0(1)-release ()", 2),
        ("git version 2.9.0 (also 3.0.0)", 2),
        ("git version 2.9.0 extra", 2),
        ("2.9.0\r\nother", 2),
        ("x version 2.9.0", 2),
        ("git version v2.9.0", 0),
    ] {
        assert_eq!(
            query("2.9.0", "compile", output).status.code(),
            Some(code),
            "{output}"
        );
    }
}

#[test]
fn prepared_request_preserves_first_policy_failure_and_both_profiles() {
    use chrono_harness::prepared::{InputRequest, ProfileBinding, REQUEST, Selection};
    let host = tempfile::tempdir().unwrap();
    let root = host.path();
    fs::create_dir(root.join(".chrono-harness")).unwrap();
    let entry = ".chrono-harness/config.json";
    let regular = ".chrono-harness/check.json";
    let initial = ".chrono-harness/initial.json";
    let mut config = retained_cli_config();
    config["canonical_check"]["profile"] = json!(regular);
    let write = |path: &str, data: &Value| {
        let bytes = serde_json::to_vec(data).unwrap();
        fs::write(root.join(path), &bytes).unwrap();
        chrono_harness::sha256(&bytes)
    };
    let digest = write(entry, &config);
    let mut request = InputRequest {
        schema: REQUEST.into(),
        source: "local".into(),
        host_root: root.into(),
        host_config: entry.into(),
        host_config_sha256: digest.clone(),
        effective_config: entry.into(),
        effective_config_sha256: digest,
        profile: regular.into(),
        profile_sha256: write(regular, &json!({})),
        initial_profile: None,
        selection: Selection::All,
        native_artifacts: None,
        prepared: None,
    };
    request.validate().unwrap();
    let mut bad = request.clone();
    bad.host_config_sha256 = String::new();
    bad.profile = "../outside".into();
    bad.source = "remote".into();
    assert_eq!(
        bad.validate().unwrap_err(),
        "invalid check input request/source/root"
    );
    bad.source = "local".into();
    bad.host_root = "relative".into();
    assert_eq!(
        bad.validate().unwrap_err(),
        "invalid check input request/source/root"
    );
    bad.host_root = root.into();
    assert_eq!(
        bad.validate().unwrap_err(),
        "invalid relative path: \"../outside\""
    );
    bad.profile = ".chrono-harness/state/file".into();
    assert_eq!(
        bad.validate().unwrap_err(),
        "check input policy must be beneath .chrono-harness"
    );
    bad.profile = regular.into();
    assert_eq!(
        bad.validate().unwrap_err(),
        format!("check input policy drift: {entry}")
    );
    bad = request.clone();
    bad.profile_sha256 = String::new();
    assert_eq!(
        bad.validate().unwrap_err(),
        format!("check input policy drift: {regular}")
    );
    bad = request.clone();
    bad.profile = entry.into();
    bad.profile_sha256 = request.host_config_sha256.clone();
    assert_eq!(
        bad.validate().unwrap_err(),
        "check input profile disagrees with binding"
    );
    config["canonical_check"]["initial_profile"] = json!(initial);
    let digest = write(entry, &config);
    request.host_config_sha256 = digest.clone();
    request.effective_config_sha256 = digest;
    assert_eq!(
        request.validate().unwrap_err(),
        "initial profile disagrees with binding"
    );
    let initial_data = json!({"schema":"chrono-initial-check/v2","host_config":entry,"judges":[{"id":"registration","executable":".chrono-harness/bin/test-registration","argv":[],"selector":"every-initial","after":[],"modes":["inventory"]}],"timeout_seconds":1,"stdout_limit_bytes":1024});
    request.initial_profile = Some(ProfileBinding {
        path: initial.into(),
        sha256: write(initial, &initial_data),
    });
    request.validate().unwrap();
    assert_eq!(request.profile_for(true).unwrap(), initial);
    let mut scoped = json!({
        "schema": "chrono-ci-check/v3",
        "judge": {"program": "chrono-judge-ci", "args": [], "timeout_seconds": 10, "output_limit_bytes": 1024},
        "report_path": ".chrono-harness/state/check.json",
        "policy": {"units": {"setup": {"tests": ["test:setup"], "report_path": ".chrono-harness/state/setup.json"}},
                   "facts_config": entry, "registration_config": entry}
    });
    request.initial_profile.as_mut().unwrap().sha256 = write(initial, &scoped);
    request.validate().unwrap();
    for field in ["facts_config", "registration_config", "units"] {
        let original = scoped["policy"][field].take();
        request.initial_profile.as_mut().unwrap().sha256 = write(initial, &scoped);
        assert!(request.validate().is_err(), "unbound {field}");
        scoped["policy"][field] = original;
    }
    request.initial_profile.as_mut().unwrap().sha256.clear();
    assert_eq!(
        request.validate().unwrap_err(),
        "initial profile identity drift"
    );
    // An explicitly bound v2 provider routes only its standalone job to the scoped recipe.
    request.initial_profile.as_mut().unwrap().sha256 = write(initial, &scoped);
    let provider = ".chrono-harness/github.json";
    config["canonical_check"]["inputs"]["ci"] = json!({
        "operation": "prepare.ci", "tool": "producer", "argv": ["check-inputs", "--config", provider]
    });
    let digest = write(entry, &config);
    request.host_config_sha256 = digest.clone();
    request.effective_config_sha256 = digest;
    let upload = json!({"artifact_directory":".chrono-harness/state/setup/"});
    let provider_config = json!({
        "schema":"chrono-github-units/v2", "standalone_profile": initial,
        "units":{"setup":upload}, "collection":upload
    });
    write(provider, &provider_config);
    request.source = "ci".into();
    for selection in [
        Selection::All,
        Selection::Unit {
            unit: "setup".into(),
        },
        Selection::Collect,
    ] {
        request.selection = selection;
        request.native_artifacts =
            chrono_harness::prepared::native_artifacts(root, &config, "ci", &request.selection)
                .unwrap();
        let (selected, other) = if request.selection == Selection::All {
            (initial, regular)
        } else {
            (regular, initial)
        };
        for (path, valid) in [(selected, true), (other, false)] {
            request.profile = path.into();
            request.profile_sha256 = chrono_harness::sha256(&fs::read(root.join(path)).unwrap());
            assert_eq!(
                request.validate().is_ok(),
                valid,
                "{:?} {path}",
                request.selection
            );
        }
    }
}

#[test]
fn prepared_selection_distinguishes_request_and_manifest_arguments() {
    use chrono_harness::{prepared::Selection, units::Scope};
    let text = " 任务\0é ";
    let unit = Scope::Unit { unit: text.into() };
    let collect = Scope::Collect {
        manifest: text.into(),
    };
    for (wire, expected, args) in [
        (json!({"kind":"all"}), Selection::All, vec![]),
        (
            json!({"kind":"unit","unit":text}),
            Selection::Unit { unit: text.into() },
            vec!["--unit", text],
        ),
        (
            json!({"kind":"collect"}),
            Selection::Collect,
            vec!["--collect"],
        ),
    ] {
        let request: Selection = serde_json::from_value(wire.clone()).unwrap();
        assert_eq!(request, expected);
        assert_eq!(serde_json::to_value(&request).unwrap(), wire);
        assert_eq!(request.argv(), args);
        assert_eq!(request.matches(&None), request == Selection::All);
        assert_eq!(request.matches(&Some(unit.clone())), args.len() == 2);
        assert_eq!(
            request.matches(&Some(collect.clone())),
            request == Selection::Collect
        );
        assert!(!request.matches(&Some(Scope::Unit {
            unit: " 任务\0É ".into()
        })));
    }
    assert!(
        serde_json::from_value::<Selection>(json!({"kind":"unit","unit":"a","manifest":"b"}))
            .is_err()
    );
    for (profile, expected) in [
        (json!({"schema_version":5}), vec!["--collect"]),
        (json!({"schema_version":4}), vec!["--collect", text]),
        (json!({"schema_version":"5"}), vec!["--collect", text]),
        (json!({"schema_version":5.0}), vec!["--collect", text]),
        (json!({}), vec!["--collect", text]),
    ] {
        assert_eq!(unit.contract_argv(&profile), ["--unit", text]);
        assert_eq!(collect.contract_argv(&profile), expected);
    }
}

#[test]
fn prepared_selection_rejects_extra_arguments_before_reading_policy() {
    let usage = "short check accepts only check, check --unit ID, or check --collect";
    for (args, message) in [
        (&["check", "--unit"][..], usage),
        (&["check", "--unit", "x", "extra"], usage),
        (&["check", "--collect", "manifest"], usage),
        (
            &["check", "--config", "x", "--unit", "a", "--collect", "b"],
            "unit and collect are mutually exclusive",
        ),
        (
            &["check", "--config", "x", "--config"],
            "duplicate argument --config",
        ),
    ] {
        let result = chrono_harness::dispatch_observed(args, Value::Null);
        assert_eq!(result.exit_code, 2);
        assert!(result.stdout.is_empty());
        assert_eq!(result.stderr, format!("E_CHECK: {message}\n"));
    }
}

#[test]
fn short_scopes_read_units_from_the_selected_platform_policy() {
    let dir = tempfile::tempdir().unwrap();
    let policy_dir = dir.path().join(".chrono-harness");
    fs::create_dir(&policy_dir).unwrap();
    fs::copy(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/retention.json"),
        policy_dir.join("retention.json"),
    )
    .unwrap();
    let entry = ".chrono-harness/config.json";
    let platform = format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH);
    let target = ".chrono-harness/platform.json";
    fs::write(
        dir.path().join(entry),
        serde_json::to_vec(
            &json!({"schema":"chrono-git-configs/v1","platforms":{platform:target}}),
        )
        .unwrap(),
    )
    .unwrap();
    let mut config = retained_cli_config();
    config["canonical_check"]["profile"] = json!(entry);
    config["execution_units"] = json!({
        "units": {"example":{"tests":["test:example"],"report_path":".chrono-harness/state/example/check.json"}},
        "shared_operations":{},
        "report_path":".chrono-harness/state/collection/check.json",
        "collection_limits":{"manifest_bytes":1024,"report_bytes":1024}
    });
    for args in [
        &["check", "--unit", "example"][..],
        &["check", "--collect"][..],
    ] {
        let cli = || {
            Command::new(env!("CARGO_BIN_EXE_chrono-harness-test-cli"))
                .args(args)
                .current_dir(dir.path())
                .env(chrono_harness::prepared::SOURCE, "local")
                .env(
                    "CHRONO_TEST_AUTHENTICATION",
                    "inert authentication fixture λ",
                )
                .env_remove("CHRONO_TEST_AUTHENTICATION_ABSENT")
                .output()
                .unwrap()
        };
        fs::write(
            dir.path().join(target),
            serde_json::to_vec(&config).unwrap(),
        )
        .unwrap();
        let result = cli();
        // The bare-only mock receives the request and returns an incompatible scope.
        assert_eq!(result.status.code(), Some(2));
        assert!(
            String::from_utf8_lossy(&result.stderr)
                .contains("prepared check identity/scope mismatch"),
            "{result:?}"
        );
        let mut incomplete = config.clone();
        incomplete
            .as_object_mut()
            .unwrap()
            .remove("execution_units");
        fs::write(
            dir.path().join(target),
            serde_json::to_vec(&incomplete).unwrap(),
        )
        .unwrap();
        let result = cli();
        assert_eq!(result.status.code(), Some(2));
        assert!(
            String::from_utf8_lossy(&result.stderr)
                .contains("full independent scopes require registered execution units"),
            "{result:?}"
        );
    }
}

#[test]
fn prepare_enforces_only_the_selected_features_and_distinguishes_command_failure() {
    let dir = tempfile::tempdir().unwrap();
    fs::create_dir_all(dir.path().join(".chrono-harness/ci")).unwrap();
    fs::copy(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/retention.json"),
        dir.path().join(".chrono-harness/retention.json"),
    )
    .unwrap();
    let mut config = retained_cli_config();
    fs::write(
        dir.path().join(".chrono-harness/ci/check.json"),
        br#"{"schema":"chrono-ci-check/v3","policy":{"registration_config":".chrono-harness/config.json","facts_config":".chrono-harness/config.json"}}"#,
    )
    .unwrap();
    let run = |config: &Value| {
        fs::write(
            dir.path().join(".chrono-harness/config.json"),
            serde_json::to_vec(config).unwrap(),
        )
        .unwrap();
        let output = run_retained_cli_child(dir.path(), "local");
        assert_eq!(output["exit_code"], 2, "{output}");
        output["stderr"].as_str().unwrap().to_owned()
    };
    config["canonical_check"]["inputs"]["local"]["argv"] = json!(["fail"]);
    config["tools"][1]
        .as_object_mut()
        .unwrap()
        .remove("expected_version");
    config["tools"][1]["version_requirements"] = json!([]);
    assert!(run(&config).contains("version_requirements must be nonempty"));
    config["tools"][1]["version_requirements"] = Value::Null;
    assert!(run(&config).contains("invalid version_requirements"));
    config["tools"][1]["version_requirements"] = json!([
        {"consumer":"prepare.local","feature":"inputs","minimum":"0.1.1"},
        {"consumer":"prepare.ci","feature":"different","minimum":"5.0.0"}
    ]);
    let error = run(&config);
    for field in [
        "prepare.local",
        "inputs",
        "0.1.1",
        "0.1.0",
        "Original version probe",
    ] {
        assert!(error.contains(field), "{error}");
    }
    config["tools"][1]["version_requirements"][0]["minimum"] = json!("0.1.0");
    let error = run(&config);
    for field in [
        "exit 17",
        "producer original failure",
        "Original acquisition",
    ] {
        assert!(error.contains(field), "{error}");
    }
    // The summary selects a cause. Its locator must still lead to both complete streams.
    let envelope = |schema: &str, error: &str| {
        let report = json!({"schema":schema,"error":error,"processes":["not a cause"]});
        format!("E_WORKTREE_INPUTS: {report}")
    };
    let worktree = "chrono-worktree-report/v1";
    let git = r#"E_GIT_FACTS: {"message":"bad\ninput","stdout":"skipped stream"}"#;
    let process = format!("E_PROCESS_EVIDENCE: {}", "long receipt\n".repeat(25));
    let unknown = envelope("other", "wrong schema");
    for (stderr, expected) in [
        (
            envelope(worktree, git),
            "E_WORKTREE_INPUTS: E_GIT_FACTS: bad input [observation omitted; see original] [producer report omitted; see original]".into(),
        ),
        (
            envelope(worktree, &process),
            format!("E_WORKTREE_INPUTS: {process} [producer report omitted; see original]"),
        ),
        (unknown.clone(), unknown),
        (String::new(), "fallback text".into()),
    ] {
        let stdout = "fallback\ntext";
        config["canonical_check"]["inputs"]["local"]["argv"] = json!(["fail", stderr, stdout]);
        let error = run(&config);
        let (message, path) = error.split_once("\nOriginal acquisition: ").unwrap();
        assert_eq!(
            message,
            format!("E_CHECK: input producer failed: producer (exit 17, no transport failure) | {expected}")
        );
        let raw = fs::read(dir.path().join(path.trim_end())).unwrap();
        let original: Value = serde_json::from_slice(&raw).unwrap();
        assert_eq!(original["process"]["exit_code"], 17);
        assert_eq!(original["process"]["stderr"], stderr);
        assert_eq!(original["process"]["stdout"], stdout);
        assert_eq!(original["action"]["argv"], json!(["fail", stderr, stdout]));
    }
    config["canonical_check"]["inputs"]["local"]["argv"] = json!(["fail"]);
    config["tools"][1]["version_argv"] = json!(["fail"]);
    let error = run(&config);
    for field in [
        "version probe failed",
        "exit 17",
        "producer original failure",
    ] {
        assert!(error.contains(field), "{error}");
    }
    config["tools"][1]["expected_version"] = json!(false);
    assert!(run(&config).contains("expected_version"));
}

#[test]
fn retained_reference_cli_registers_process_evidence_before_judge_spawn() {
    let dir = tempfile::tempdir().unwrap();
    fs::create_dir_all(dir.path().join(".chrono-harness/ci")).unwrap();
    fs::create_dir_all(dir.path().join(".chrono-harness/state")).unwrap();
    fs::copy(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/retention.json"),
        dir.path().join(".chrono-harness/retention.json"),
    )
    .unwrap();
    fs::write(dir.path().join("cli-case.json"), b"{}").unwrap();
    let mut config = retained_cli_config();
    config["tools"][1]
        .as_object_mut()
        .unwrap()
        .remove("expected_version");
    config["tools"][1]["version_requirements"] = json!([
        {"consumer":"prepare.local","feature":"inputs","minimum":"0.0.9"},
        {"consumer":"prepare.ci","feature":"different","minimum":"5.0.0"}
    ]);
    let selector = chrono_harness::prepared::SOURCE;
    config["environment"]["inherit"]
        .as_array_mut()
        .unwrap()
        .retain(|name| name != selector);
    config["canonical_check"]["inputs"]["inherit_environment"]
        .as_array_mut()
        .unwrap()
        .push(json!(selector));
    let judge = env!("CARGO_BIN_EXE_chrono-test-cli-child");
    fs::write(
        dir.path().join(".chrono-harness/config.json"),
        serde_json::to_vec(&config).unwrap(),
    )
    .unwrap();
    let profile = json!({
        "schema": "chrono-ci-check/v3",
        "judge": {"program": judge, "args": ["judge"], "timeout_seconds": 15, "output_limit_bytes": 4096},
        "policy": {
            "registration_config": ".chrono-harness/config.json",
            "facts_config": ".chrono-harness/config.json",
            "report_publication": "retained-reference/v2"
        },
        "report_path": ".chrono-harness/state/check.json"
    });
    fs::write(
        dir.path().join(".chrono-harness/ci/check.json"),
        serde_json::to_vec(&profile).unwrap(),
    )
    .unwrap();
    // This fixture registers only a local producer. Native selection must still
    // reject that declaration before a judge or report can be published.
    let missing_native = run_retained_cli_child(dir.path(), "ci");
    assert_eq!(missing_native["exit_code"], 2);
    assert!(
        missing_native["stderr"]
            .as_str()
            .unwrap()
            .contains("native input binding missing"),
        "{}",
        missing_native["stderr"]
    );
    assert!(!dir.path().join(".chrono-harness/state/check.json").exists());

    let output = run_retained_cli_child(dir.path(), "local");
    assert_eq!(output["exit_code"], 0, "{}", output["stderr"]);
    let environment = std::collections::BTreeMap::from([
        ("PATH".to_owned(), std::env::var("PATH").unwrap()),
        ("CHRONO_CHECK_SOURCE".to_owned(), "local".to_owned()),
        (
            "CHRONO_TEST_PREPARATION_JOB".to_owned(),
            "job-example".to_owned(),
        ),
        (
            "CHRONO_TEST_AUTHENTICATION".to_owned(),
            "inert authentication fixture λ".to_owned(),
        ),
    ]);
    let mut acquisitions = 0;
    for entry in fs::read_dir(dir.path().join(".chrono-harness/state/preparation")).unwrap() {
        let path = entry.unwrap().path();
        if !path.is_file() {
            continue;
        }
        let raw = fs::read(path).unwrap();
        let Ok(receipt) = serde_json::from_slice::<Value>(&raw) else {
            continue;
        };
        if receipt["environment_representation"] == "sha256" {
            acquisitions += 1;
            assert_eq!(
                receipt["tool"]["version"]["stdout"],
                "prepared-producer 0.1.0\n"
            );
            assert_eq!(receipt["tool"]["sha256"], receipt["process"]["sha256"]);
            for process in [&receipt["process"], &receipt["tool"]["version"]] {
                assert_eq!(
                    process["environment"]["CHRONO_TEST_PREPARATION_JOB"],
                    chrono_harness::sha256(b"job-example")
                );
                assert_eq!(
                    process["environment"]["CHRONO_TEST_AUTHENTICATION"],
                    chrono_harness::sha256(b"inert authentication fixture \xce\xbb")
                );
                assert!(
                    process["environment"]
                        .get("CHRONO_TEST_AUTHENTICATION_ABSENT")
                        .is_none()
                );
                assert_eq!(
                    process["environment_digest"],
                    chrono_harness::wire::digest(&environment).unwrap()
                );
            }
        }
    }
    assert_eq!(acquisitions, 1);
    let reference: Value = serde_json::from_slice(
        &fs::read(dir.path().join(".chrono-harness/state/check.json")).unwrap(),
    )
    .unwrap();
    let report: Value = serde_json::from_slice(
        &fs::read(
            dir.path()
                .join(reference["original"]["path"].as_str().unwrap()),
        )
        .unwrap(),
    )
    .unwrap();
    assert_eq!(reference["schema"], "chrono-check-reference/v1");
    // A consumer can recheck the retained acquisition without inheriting the
    // producer's selector. Its own ambient value has no declared role here.
    std::os::unix::fs::symlink(
        std::env::current_exe().unwrap(),
        dir.path().join("chrono-harness"),
    )
    .unwrap();
    let run_query = |frame: &Value| {
        let mut consumer = Command::new(env!("CARGO_BIN_EXE_chrono-harness-test-cli"))
            .arg("check-invocation-v1")
            .current_dir(dir.path())
            .env(selector, "ci")
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .unwrap();
        serde_json::to_writer(consumer.stdin.take().unwrap(), frame).unwrap();
        consumer.wait_with_output().unwrap()
    };
    let query = |request: &Value, config: &Value, admit_entry: bool| {
        run_query(&json!({
            "mode": "scoped-request",
            "request": request,
            "config": config,
            "admit_entry": admit_entry,
        }))
    };
    let checked = query(&report["request"], &config, true);
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    assert_eq!(
        serde_json::from_slice::<Value>(&checked.stdout).unwrap(),
        Value::Null
    );

    use chrono_harness::prepared::{
        ArtifactTransport, Original, read_original, validate_portable_binding_with_reader,
    };
    let binding = &report["request"]["observations"]["preparation"];
    let receipts: Vec<Original> = serde_json::from_value(binding["receipts"].clone()).unwrap();
    assert_eq!(receipts.len(), 1);
    let transport = ArtifactTransport {
        source_directory: "../wrong-upload/".into(),
        directory: "transport/".into(),
    };
    assert_eq!(
        validate_portable_binding_with_reader(dir.path(), binding, Some(&transport), |_| {
            panic!("a rejected upload must not read any original")
        })
        .unwrap_err(),
        "original upload/transport root mismatch",
    );
    let mut seen = Vec::new();
    assert_eq!(
        validate_portable_binding_with_reader(dir.path(), binding, None, |o| {
            seen.push(o.clone());
            if o == &receipts[0] {
                return Err("fixture receipt unavailable".into());
            }
            read_original(dir.path(), o, None)
        })
        .unwrap_err(),
        "fixture receipt unavailable",
    );
    assert!(seen.len() > 1);
    assert_eq!(seen.last(), receipts.first());
    assert!(!seen[..seen.len() - 1].contains(&receipts[0]));
    validate_portable_binding_with_reader(dir.path(), binding, None, |o| {
        read_original(dir.path(), o, None)
    })
    .unwrap();

    let original = &binding["request"];
    let mut local = json!({"mode":"local-preparation", "request":original});
    let prepared = run_query(&local);
    assert_eq!(prepared.status.code(), Some(0), "{prepared:?}");
    assert_eq!(prepared.stdout, b"null");
    assert!(prepared.stderr.is_empty(), "{prepared:?}");
    local["request"]["source"] = json!("ci");
    local["request"]["host_config"] = json!("../wrong-policy");
    let rejected = run_query(&local);
    assert_eq!(rejected.status.code(), Some(2), "{rejected:?}");
    assert!(rejected.stdout.is_empty(), "{rejected:?}");
    assert_eq!(
        rejected.stderr,
        b"expected an unprepared local input request\n"
    );
    local["request"]["source"] = original["source"].clone();
    let rejected = run_query(&local);
    assert_eq!(rejected.status.code(), Some(2), "{rejected:?}");
    assert!(rejected.stdout.is_empty(), "{rejected:?}");
    assert_eq!(
        rejected.stderr,
        b"invalid relative path: \"../wrong-policy\"\n"
    );

    let rejects = |request: &Value, config: &Value, admit_entry, stderr: &[u8]| {
        let output = query(request, config, admit_entry);
        assert_eq!(output.status.code(), Some(2), "{output:?}");
        assert!(output.stdout.is_empty(), "{output:?}");
        assert_eq!(output.stderr, stderr);
    };
    let accepts = |request: &Value, config: &Value, admit_entry| {
        let output = query(request, config, admit_entry);
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        assert_eq!(output.stdout, b"null");
        assert!(output.stderr.is_empty(), "{output:?}");
    };

    let mut changed = report["request"].clone();
    let argv = std::mem::replace(&mut changed["observations"]["entry"]["argv"], json!([]));
    let preparation = changed["observations"]["preparation"]
        .as_object_mut()
        .unwrap()
        .remove("request")
        .unwrap();
    rejects(
        &changed,
        &config,
        true,
        b"E_ROUTE_MISSING: canonical argv differs\n",
    );
    accepts(&changed, &config, false);
    changed["observations"]["entry"]["argv"] = argv;
    rejects(
        &changed,
        &config,
        true,
        b"missing short preparation request\n",
    );
    changed["observations"]["preparation"]["request"] = preparation;
    assert_eq!(changed, report["request"]);
    accepts(&changed, &config, true);

    let host_path = ".chrono-harness/config.json";
    let inventory_path = ".chrono-harness/ci/inventory.json";
    let host_file = dir.path().join(host_path);
    let original_host = fs::read(&host_file).unwrap();
    let mut declared_inventory = config.clone();
    declared_inventory["canonical_check"]["initial_profile"] = json!(inventory_path);
    let host_bytes = serde_json::to_vec(&declared_inventory).unwrap();
    fs::write(&host_file, &host_bytes).unwrap();
    let mut inventory = profile.clone();
    inventory["policy"]["units"] = json!({
        "business": {"tests":["test:business"], "report_path":".chrono-harness/state/business.json"}
    });
    let bind_inventory = |inventory: &Value| {
        let bytes = serde_json::to_vec(inventory).unwrap();
        fs::write(dir.path().join(inventory_path), &bytes).unwrap();
        let mut request = original.clone();
        request["host_config_sha256"] = json!(chrono_harness::sha256(&host_bytes));
        request["effective_config_sha256"] = request["host_config_sha256"].clone();
        request["initial_profile"] =
            json!({"path":inventory_path, "sha256":chrono_harness::sha256(&bytes)});
        request
    };
    let expected_inventory = bind_inventory(&inventory);
    let query_inventory =
        |request: &Value| run_query(&json!({"mode":"local-preparation", "request":request}));
    let observed = query_inventory(&expected_inventory);
    assert_eq!(observed.status.code(), Some(0), "{observed:?}");
    assert_eq!(observed.stdout, b"null");
    assert!(observed.stderr.is_empty(), "{observed:?}");
    let typed: chrono_harness::prepared::InputRequest =
        serde_json::from_value(expected_inventory.clone()).unwrap();
    chrono_harness::prepared::validate_initial_contract(dir.path(), &typed).unwrap();
    let mut wrong_inventory = inventory.clone();
    wrong_inventory["policy"]["facts_config"] = json!(".chrono-harness/nearby.json");
    let wrong_binding = bind_inventory(&wrong_inventory);
    let observed = query_inventory(&expected_inventory);
    assert_eq!(observed.status.code(), Some(2), "{observed:?}");
    assert!(observed.stdout.is_empty(), "{observed:?}");
    assert_eq!(observed.stderr, b"initial profile identity drift\n");
    let observed = query_inventory(&wrong_binding);
    assert_eq!(observed.status.code(), Some(2), "{observed:?}");
    assert!(observed.stdout.is_empty(), "{observed:?}");
    assert_eq!(
        observed.stderr,
        b"scoped inventory requires nonempty units and matching host bindings\n"
    );
    let wrong_typed: chrono_harness::prepared::InputRequest =
        serde_json::from_value(wrong_binding).unwrap();
    assert_eq!(
        chrono_harness::prepared::validate_initial_contract(dir.path(), &wrong_typed).unwrap_err(),
        "scoped inventory requires nonempty units and matching host bindings",
    );
    assert_eq!(bind_inventory(&inventory), expected_inventory);
    let observed = query_inventory(&expected_inventory);
    assert_eq!(observed.status.code(), Some(0), "{observed:?}");
    assert_eq!(observed.stdout, b"null");
    assert!(observed.stderr.is_empty(), "{observed:?}");
    fs::write(&host_file, original_host).unwrap();

    let mut profile = config.clone();
    profile["canonical_check"]["profile"] = json!("outside.json");
    let base = std::mem::replace(&mut changed["base"], Value::Null);
    assert!(base.is_string());
    assert_eq!(changed["initial"], false);
    rejects(
        &changed,
        &profile,
        false,
        b"short profile must be a host policy\n",
    );
    changed["base"] = base.clone();
    changed["initial"] = json!(true);
    accepts(&changed, &profile, false);

    profile["schema_version"] = json!(4);
    profile["canonical_check"]["argv"] = json!([false]);
    rejects(
        &changed,
        &profile,
        false,
        b"invalid type: boolean `false`, expected a string\n",
    );
    changed["base"] = Value::Null;
    rejects(
        &changed,
        &profile,
        false,
        b"initial scoped invocation requires short configuration\n",
    );
    let mut non_short = profile.clone();
    for version in [json!("5"), json!(5.0), Value::Null] {
        non_short["schema_version"] = version;
        rejects(
            &changed,
            &non_short,
            false,
            b"initial scoped invocation requires short configuration\n",
        );
    }
    non_short.as_object_mut().unwrap().remove("schema_version");
    rejects(
        &changed,
        &non_short,
        false,
        b"initial scoped invocation requires short configuration\n",
    );

    let manifest = ".chrono-harness/state/manifest.json";
    changed["scope"] = json!({"kind":"collect", "manifest":manifest});
    changed["observations"]["entry"]["argv"] = json!(["chrono-harness", "check", "--collect"]);
    changed["observations"]["preparation"] = Value::Null;
    rejects(
        &changed,
        &config,
        true,
        b"missing short preparation request\n",
    );
    changed["base"] = base;
    profile["canonical_check"]["argv"] = config["canonical_check"]["argv"].clone();
    changed["observations"]["entry"]["argv"] =
        json!(["chrono-harness", "check", "--collect", manifest]);
    accepts(&changed, &profile, true);

    profile["canonical_check"]["argv"] =
        json!(["chrono-harness", "check", "{base}", "{candidate}"]);
    changed["observations"]["entry"]["argv"] = json!([
        "chrono-harness",
        "check",
        &changed["base"],
        &changed["candidate"],
        "--collect",
        manifest
    ]);
    accepts(&changed, &profile, true);
    changed["observations"]["entry"]["argv"][2] = changed["candidate"].clone();
    rejects(
        &changed,
        &profile,
        true,
        b"E_ROUTE_MISSING: canonical argv differs\n",
    );

    let judge = &report["judge"];
    for (field, digest) in [
        ("stdout_original", judge["stdout_sha256"].as_str().unwrap()),
        ("stderr_original", judge["stderr_sha256"].as_str().unwrap()),
    ] {
        let original = &judge[field];
        let path = dir.path().join(original["path"].as_str().unwrap());
        assert_eq!(chrono_harness::sha256(&fs::read(path).unwrap()), digest);
    }
    let launch = &judge["launch_original"];
    assert!(dir.path().join(launch["path"].as_str().unwrap()).is_file());
    assert!(judge.get("stdout_bytes").is_none());
    assert!(judge.get("stderr_bytes").is_none());

    // Fail the actual replacement after judge completion. The previous fixed
    // pointer and the new sealed result must both survive, and recovery must
    // use the same original through real CLI calls without a working judge.
    let slot = dir.path().join(".chrono-harness/state/check.json");
    let previous = fs::read(&slot).unwrap();
    let pending = ".chrono-harness/state/check.json.publication-pending";
    fs::write(
        dir.path().join("cli-case.json"),
        serde_json::to_vec(&json!({
            "block_pending":pending
        }))
        .unwrap(),
    )
    .unwrap();
    let failed = run_retained_cli_child(dir.path(), "local");
    assert_eq!(failed["exit_code"], 2, "{failed}");
    assert_eq!(fs::read(&slot).unwrap(), previous);
    let error_path = failed["stderr"]
        .as_str()
        .unwrap()
        .split("Original check error: ")
        .nth(1)
        .unwrap()
        .split_whitespace()
        .next()
        .unwrap();
    let error = fs::read_to_string(dir.path().join(error_path)).unwrap();
    let error: Value =
        serde_json::from_str(error.strip_prefix("E_REPORT_EVIDENCE: ").unwrap()).unwrap();
    let recovery = error["recovery"].clone();
    let original_path = recovery["report"]["path"].as_str().unwrap();
    let original_raw = fs::read(dir.path().join(original_path)).unwrap();
    let request_path = dir.path().join("recover-report.json");
    fs::write(&request_path, serde_json::to_vec(&recovery).unwrap()).unwrap();
    let recover = || {
        Command::new(env!("CARGO_BIN_EXE_chrono-harness-test-cli"))
            .args([
                "retention",
                "--host-root",
                dir.path().to_str().unwrap(),
                "--request",
                "recover-report.json",
            ])
            .output()
            .unwrap()
    };
    assert_eq!(
        recover().status.code(),
        Some(2),
        "blocked replacement stays failed"
    );
    fs::remove_dir(dir.path().join(pending)).unwrap();
    fs::write(
        dir.path().join("cli-case.json"),
        b"{\"kind\":\"raw\",\"text\":\"must not execute\"}",
    )
    .unwrap();
    let temporary = dir.path().join(pending);
    let other = dir.path().join("other-report");
    fs::write(&other, b"other producer").unwrap();
    std::os::unix::fs::symlink(&other, &temporary).unwrap();
    let linked = recover();
    assert_eq!(linked.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&linked.stderr)
            .contains("retention replacement slot identity/type changed"),
        "{linked:?}"
    );
    assert_eq!(fs::read_link(&temporary).unwrap(), other);
    assert_eq!(fs::read(&other).unwrap(), b"other producer");
    assert_eq!(fs::read(&slot).unwrap(), previous);
    assert_eq!(
        fs::read(dir.path().join(original_path)).unwrap(),
        original_raw
    );
    fs::remove_file(&temporary).unwrap();
    let mut wrong = recovery.clone();
    wrong["report"]["sha256"] = json!("0".repeat(64));
    fs::write(&request_path, serde_json::to_vec(&wrong).unwrap()).unwrap();
    assert_eq!(
        recover().status.code(),
        Some(2),
        "wrong original must not publish"
    );
    fs::write(&request_path, serde_json::to_vec(&recovery).unwrap()).unwrap();
    let original_file = dir.path().join(original_path);
    let saved_file = original_file.with_extension("original-inode");
    fs::rename(&original_file, &saved_file).unwrap();
    fs::write(&original_file, &original_raw).unwrap();
    assert_eq!(
        recover().status.code(),
        Some(2),
        "same bytes at another inode are not the sealed original"
    );
    fs::remove_file(&original_file).unwrap();
    fs::rename(&saved_file, &original_file).unwrap();
    let mut wrong_field = recovery.clone();
    wrong_field["recovery"] = wrong_field["report"].take();
    fs::write(&request_path, serde_json::to_vec(&wrong_field).unwrap()).unwrap();
    assert_eq!(recover().status.code(), Some(2));
    let mut bounded = serde_json::to_vec(&recovery).unwrap();
    assert!(bounded.len() < 65536);
    bounded.resize(65537, b' ');
    fs::write(&request_path, &bounded).unwrap();
    let oversized = recover();
    assert_eq!(oversized.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&oversized.stderr).contains("retention request bound"));
    assert_eq!(fs::read(&slot).unwrap(), previous);
    fs::write(&request_path, &bounded[..65536]).unwrap();
    // An interrupted write can leave a longer file in the one reusable slot.
    // Recovery must truncate it before publishing the shorter JSON reference.
    fs::write(&temporary, [b'!'; 4096]).unwrap();
    let recovered = recover();
    assert!(
        recovered.status.success(),
        "{}",
        String::from_utf8_lossy(&recovered.stderr)
    );
    let receipt: Value = serde_json::from_slice(&recovered.stdout).unwrap();
    assert_eq!(receipt["schema"], "chrono-report-recovery/v1");
    assert_eq!(receipt["status"], "recovered");
    assert_eq!(receipt["report"], recovery["report"]);
    assert_eq!(receipt["slot"], ".chrono-harness/state/check.json");
    assert_eq!(receipt["judge_dispatch"], "not-performed");
    assert_eq!(receipt["already_published"], false);
    assert_eq!(receipt["original_exit_code"], 0);
    assert_eq!(
        fs::symlink_metadata(&temporary).unwrap_err().kind(),
        std::io::ErrorKind::NotFound
    );
    let reference: Value = serde_json::from_slice(&fs::read(&slot).unwrap()).unwrap();
    assert_eq!(reference["original"], recovery["report"]);
    assert_eq!(
        fs::read(dir.path().join(original_path)).unwrap(),
        original_raw
    );
    let report: Value = serde_json::from_slice(&original_raw).unwrap();
    assert_eq!(receipt["request_id"], report["request"]["request_id"]);
    let stream = &report["judge"]["stdout_original"];
    let stream_path = dir.path().join(stream["path"].as_str().unwrap());
    let stream_raw = fs::read(&stream_path).unwrap();
    fs::write(&stream_path, b"changed stream").unwrap();
    assert_eq!(
        recover().status.code(),
        Some(2),
        "stream corruption rejects even an existing pointer"
    );
    fs::write(&stream_path, stream_raw).unwrap();
    let replay = recover();
    assert!(
        replay.status.success(),
        "same-original recovery is idempotent"
    );
    let repeated: Value = serde_json::from_slice(&replay.stdout).unwrap();
    assert_eq!(repeated["already_published"], true);
    assert_eq!(repeated["report"], receipt["report"]);
    assert_eq!(repeated["judge_dispatch"], "not-performed");
    let unfinished = ".chrono-harness/state/preparation/unfinished-report.json";
    let publication = chrono_harness::retained_artifacts::retention::create_adopted_for_consumer(
        dir.path(),
        "check-original",
        &dir.path().join(unfinished),
        false,
        json!({"outcome":"not-established"}),
        None,
        "report-recheck",
    )
    .unwrap()
    .unwrap();
    fs::write(dir.path().join(unfinished), &original_raw).unwrap();
    drop(publication);
    let mut unknown = recovery;
    unknown["report"]["path"] = json!(unfinished);
    fs::write(&request_path, serde_json::to_vec(&unknown).unwrap()).unwrap();
    let refused = recover();
    assert_eq!(refused.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&refused.stderr).contains("not sealed"));

    // The public check entry also exercises the lifecycle participation
    // parser.  A malformed lifecycle response must retain the outer process
    // receipt before returning its parse/status error.
    let mut participating = config;
    participating["canonical_check"]["participation"] = json!({
        "operation": "worktree.check",
        "tool": "producer",
        "argv": ["malformed"],
    });
    fs::write(
        dir.path().join(".chrono-harness/config.json"),
        serde_json::to_vec(&participating).unwrap(),
    )
    .unwrap();
    let refused = run_retained_cli_child(dir.path(), "local");
    assert_eq!(refused["exit_code"], 2);
    assert!(
        refused["stderr"]
            .as_str()
            .unwrap()
            .contains("original process"),
        "{}",
        refused["stderr"]
    );
    let receipt = fs::read_dir(dir.path().join(".chrono-harness/state/preparation"))
        .unwrap()
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .find(|path| {
            path.file_name()
                .and_then(|name| name.to_str())
                .is_some_and(|name| name.starts_with("participation-"))
        })
        .expect("participation failure receipt");
    let raw = fs::read(receipt).unwrap();
    assert!(!String::from_utf8_lossy(&raw).contains("inert authentication fixture λ"));
    let receipt: Value = serde_json::from_slice(&raw).unwrap();
    let receipt = chrono_harness::full::expand_process(&receipt).unwrap();
    assert_eq!(receipt["stdout"], "{}");
    assert_eq!(receipt["stdout_sha256"], chrono_harness::sha256(b"{}"));
    assert_eq!(receipt["environment_representation"], "sha256");
    assert_eq!(
        receipt["environment"]["CHRONO_TEST_AUTHENTICATION"],
        chrono_harness::sha256("inert authentication fixture λ".as_bytes())
    );
    assert!(
        receipt["environment"]
            .get("CHRONO_TEST_AUTHENTICATION_ABSENT")
            .is_none()
    );
    assert_eq!(
        receipt["environment_digest"],
        chrono_harness::wire::digest(&environment).unwrap()
    );

    participating["canonical_check"]["participation"]["argv"] = json!(["lifecycle"]);
    fs::write(
        dir.path().join(".chrono-harness/config.json"),
        serde_json::to_vec(&participating).unwrap(),
    )
    .unwrap();
    let lifecycle = |marker: Option<&Path>| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_chrono-harness-test-cli"));
        command
            .current_dir(dir.path())
            .args(["check", "--unit", "business"])
            .env(selector, "local")
            .env(
                "CHRONO_TEST_AUTHENTICATION",
                "inert authentication fixture λ",
            )
            .env_remove("CHRONO_TEST_AUTHENTICATION_ABSENT")
            .env("CHRONO_TEST_PREPARATION_JOB", "job-example");
        match marker {
            Some(path) => {
                command.env("CHRONO_WORKTREE_CHECK", path);
            }
            None => {
                command.env_remove("CHRONO_WORKTREE_CHECK");
            }
        }
        command.output().unwrap()
    };
    let wrong_root = dir.path().join("another-root");
    let refused = lifecycle(Some(&wrong_root));
    assert_eq!(refused.status.code(), Some(2), "{refused:?}");
    assert!(refused.stdout.is_empty(), "{refused:?}");
    assert_eq!(
        refused.stderr,
        b"E_CHECK: check participation root mismatch\n"
    );
    let result = lifecycle(None);
    assert_eq!(result.status.code(), Some(7), "{result:?}");
    assert_eq!(result.stdout, b"managed output\n");
    assert_eq!(result.stderr, b"managed error\nowner error\n");

    let local_root = tempfile::tempdir().unwrap();
    let keep = || {
        chrono_harness::prepared::retain_original(
            local_root.path(),
            ".chrono-harness/state/preparation/",
            "worktree-version",
            b"version\n",
        )
    };
    let first = keep().unwrap();
    let target = local_root.path().join(&first.path);
    assert_eq!(fs::read(&target).unwrap(), b"version\n");
    fs::write(&target, b"changed\n").unwrap();
    assert_eq!(keep().unwrap_err(), "addressed original bytes mismatch");
    assert_eq!(fs::read(&target).unwrap(), b"changed\n");
    fs::write(&target, b"version\n").unwrap();
    let reused = keep().unwrap();
    assert_eq!(reused.path, first.path);
    assert_eq!(reused.sha256, first.sha256);
}

#[test]
fn unit_report_compacts_formatting_and_preserves_original_process_bytes() {
    let (dir, p) = fixture(
        json!({"fields":{"protocol":"chrono-ci-judge/v2", "evidence":{
        "bytes":(0..=255).cycle().take(8192).collect::<Vec<u8>>()}}}),
    );
    let mut config: serde_json::Value = serde_json::from_slice(&fs::read(&p).unwrap()).unwrap();
    config["schema"] = json!("chrono-ci-check/v3");
    config["judge"]["output_limit_bytes"] = json!(1024 * 1024);
    config["policy"]["units"] =
        json!({"one":{"tests":["test:one"],"report_path":".chrono-harness/state/one/check.json"}});
    fs::write(&p, serde_json::to_vec(&config).unwrap()).unwrap();
    let r = dispatch(&[
        "check",
        "--config",
        &p,
        "--base",
        &"a".repeat(40),
        "--candidate",
        &"b".repeat(40),
        "--unit",
        "one",
    ]);
    assert_eq!(r.exit_code, 0, "{}", r.stderr);
    assert_eq!(
        r.stdout.lines().count(),
        1,
        "byte arrays must not acquire per-byte indentation"
    );
    assert_eq!(
        fs::read(dir.path().join(".chrono-harness/state/one/check.json")).unwrap(),
        r.stdout.as_bytes()
    );
    let report: serde_json::Value = serde_json::from_str(&r.stdout).unwrap();
    let original: Vec<u8> =
        serde_json::from_value(report["judge"]["stdout_bytes"].clone()).unwrap();
    assert_eq!(
        report["judge"]["stdout_sha256"],
        chrono_harness::sha256(&original)
    );
    assert_eq!(
        report["judge"]["stdout"],
        std::str::from_utf8(&original).unwrap()
    );
    assert_eq!(
        serde_json::from_slice::<serde_json::Value>(&original).unwrap(),
        report["response"]
    );
    let preserved: Vec<u8> =
        serde_json::from_value(report["response"]["evidence"]["bytes"].clone()).unwrap();
    assert_eq!(preserved, (0..=255).cycle().take(8192).collect::<Vec<u8>>());
}

#[test]
fn full_unit_selector_rejects_legacy_profile_before_launch() {
    let (_dir, p) = fixture(json!({}));
    let mut config: serde_json::Value = serde_json::from_slice(&fs::read(&p).unwrap()).unwrap();
    config["schema"] = serde_json::Value::Null;
    config["schema_version"] = json!(2);
    fs::write(&p, serde_json::to_vec(&config).unwrap()).unwrap();
    let r = dispatch(&[
        "check",
        "--config",
        &p,
        "--base",
        &"a".repeat(40),
        "--candidate",
        &"b".repeat(40),
        "--unit",
        "one",
    ]);
    assert_eq!(r.exit_code, 2);
    assert!(
        r.stderr.contains("migrate active config to v5"),
        "{}",
        r.stderr
    );
}

#[test]
fn full_execution_units_admit_registered_versions_and_order_limits() {
    use chrono_harness::units::full_execution_units;

    let mut profile = json!({"schema_version": 2, "execution_units": null});
    assert_eq!(full_execution_units(&profile), Ok(None));
    for disabled in [json!("5"), json!(5.0), json!(6), Value::Null] {
        profile["schema_version"] = disabled;
        assert_eq!(full_execution_units(&profile), Ok(None));
    }
    profile["schema_version"] = json!(5);
    assert_eq!(
        full_execution_units(&profile),
        Err("collection report path".into())
    );

    profile["execution_units"] = json!({
        "units": {"one": {"tests": ["test:one"], "report_path": ".chrono-harness/state/one.json"}},
        "shared_operations": {},
        "report_path": ".chrono-harness/state/collection.json",
        "collection_limits": {"manifest_bytes": 1, "report_bytes": 67108864}
    });
    for version in [3, 4, 5] {
        profile["schema_version"] = json!(version);
        assert_eq!(
            full_execution_units(&profile),
            Ok(Some(profile["execution_units"].clone()))
        );
    }
    profile["execution_units"]["collection_limits"]["manifest_bytes"] = json!(0);
    profile["execution_units"]["collection_limits"]["report_bytes"] = json!(67108865);
    assert_eq!(
        full_execution_units(&profile),
        Err("invalid execution_units limit manifest_bytes".into())
    );
    profile["execution_units"]["collection_limits"]["manifest_bytes"] = json!(67108864);
    assert_eq!(
        full_execution_units(&profile),
        Err("invalid execution_units limit report_bytes".into())
    );
    profile["execution_units"]["collection_limits"]["report_bytes"] = json!(1);
    assert_eq!(
        full_execution_units(&profile),
        Ok(Some(profile["execution_units"].clone()))
    );

    profile["execution_units"]["units"]["one"]["tests"] = json!([]);
    profile["execution_units"]["collection_limits"]["report_bytes"] = json!(0);
    assert_eq!(
        full_execution_units(&profile),
        Err("invalid execution_units limit report_bytes".into())
    );
    profile["execution_units"]["collection_limits"]["report_bytes"] = json!(1);
    assert_eq!(
        full_execution_units(&profile),
        Err("execution unit has no tests: one".into())
    );
}

#[test]
fn full_execution_units_reject_duplicate_report_paths() {
    let profile = json!({
        "schema_version": 3,
        "execution_units": {
            "units": {
                "one": {"tests": ["test:one"], "report_path": ".chrono-harness/state/unit.json"},
                "two": {"tests": ["test:two"], "report_path": ".chrono-harness/state/unit.json"}
            },
            "shared_operations": {},
            "collection_limits": {"manifest_bytes": 1024, "report_bytes": 1024},
            "report_path": ".chrono-harness/state/collection.json"
        }
    });
    let error = chrono_harness::units::full_execution_units(&profile).unwrap_err();
    assert!(error.contains("report paths overlap"), "{error}");
}

#[test]
fn full_execution_units_preserve_path_boundaries() {
    let profile = |collection: &str, one: &str, two: &str| {
        json!({
            "schema_version": 3,
            "execution_units": {
                "units": {
                    "one": {"tests": ["test:one"], "report_path": format!(".chrono-harness/state/{one}")},
                    "two": {"tests": ["test:two"], "report_path": format!(".chrono-harness/state/{two}")}
                },
                "shared_operations": {},
                "collection_limits": {"manifest_bytes": 1024, "report_bytes": 1024},
                "report_path": format!(".chrono-harness/state/{collection}")
            }
        })
    };
    let overlap = "execution report paths overlap reserved evidence or another report";
    let mut grouped = profile("collection.json", "one", "extra/child");
    let reserved = ".chrono-harness/state/extra";
    let neighbor = ".chrono-harness/state/extra-neighbor";
    for (first, second) in [(reserved, neighbor), (neighbor, reserved)] {
        grouped["canonical_check"] = json!({"argv": [
            "check", "--context", first, "--context", second
        ]});
        assert_eq!(
            chrono_harness::units::full_execution_units(&grouped),
            Err(overlap.to_owned())
        );
    }
    grouped["canonical_check"]["argv"] = json!([
        "check",
        "--config",
        reserved,
        "--context",
        null,
        "--context",
        neighbor,
        "--context"
    ]);
    let expected = grouped["execution_units"].clone();
    assert_eq!(
        chrono_harness::units::full_execution_units(&grouped),
        Ok(Some(expected))
    );

    // The workflow can reserve an additional input after the profile check.
    let query = |body: &serde_json::Value, evidence: Option<&str>| {
        let mut line =
            json!({"operation":"report-paths", "profile":body, "evidence":evidence}).to_string();
        line.push('\n');
        let mut output = Vec::new();
        chrono_harness::judge_evidence::serve(line.as_bytes(), &mut output).unwrap();
        serde_json::from_slice::<Result<serde_json::Value, String>>(&output).unwrap()
    };
    assert_eq!(query(&grouped, None), Ok(json!(null)));
    assert_eq!(query(&grouped, Some(neighbor)), Ok(json!(null)));
    assert_eq!(query(&grouped, Some(reserved)), Err(overlap.to_owned()));
    for protected in [
        "integration.json",
        "context.json",
        "inputs.json",
        "run-abc",
        "import-x",
        "base-0",
    ] {
        let forbidden = profile("collection.json", "one", protected);
        assert_eq!(query(&forbidden, None), Err(overlap.to_owned()));
    }
    let mut missing = profile("report.json", "one", "two");
    missing["execution_units"]["units"]["two"]["report_path"] = json!(null);
    assert_eq!(query(&missing, None), Err("unit report path".to_owned()));
    missing["execution_units"]["units"] = json!(null);
    assert_eq!(query(&missing, None), Err("unit definitions".to_owned()));
    missing["execution_units"]["report_path"] = json!(null);
    assert_eq!(
        query(&missing, None),
        Err("collection report path".to_owned())
    );
    assert_eq!(query(&json!({}), Some(reserved)), Ok(json!(null)));
    // A missing argument separates the flag from the unrelated path.
    grouped["canonical_check"]["argv"] = json!(["check", "--context", null, reserved]);
    assert_eq!(query(&grouped, None), Ok(json!(null)));
    // The second flag is both the previous value and the next flag.
    grouped["canonical_check"]["argv"] = json!(["--context", "--context", reserved]);
    assert_eq!(query(&grouped, None), Err(overlap.to_owned()));

    for (collection, one, two, accepted) in [
        ("collection.json", "one.json", "two.json", true),
        ("collection.json", "unit", "unit-other", true),
        ("汇总.json", "单元.json", "另一个.json", true),
        ("collection.json", "nested//one.json", "two.json", true),
        ("collection.json", "nested/./one.json", "two.json", true),
        ("collection.json", "nested/", "two.json", true),
        ("report.json", "one.json", "two.json", false),
        ("collection.json", "report.json", "two.json", false),
        ("same", "same", "two.json", false),
        ("parent", "parent/child", "two.json", false),
        ("parent/child", "parent", "two.json", false),
        ("collection.json", "same", "same", false),
        ("collection.json", "parent", "parent/child", false),
        ("collection.json", "parent/child", "parent", false),
        ("collection.json", "", "two.json", false),
        ("collected.json", "one.json", "two.json", true),
        ("collected.json", "unit", "unit-other", true),
        ("汇总.json", "单元一.json", "单元二.json", true),
        ("collected.json", "report.json", "two.json", false),
        ("one.json", "one.json", "two.json", false),
        ("reports", "reports/one.json", "two.json", false),
        ("reports/all.json", "reports", "two.json", false),
        ("collected.json", "one.json", "one.json", false),
        ("collected.json", "reports", "reports/two.json", false),
        ("collected.json", "reports/one.json", "reports", false),
        ("", "one.json", "two.json", false),
        ("collected.json", "", "two.json", false),
    ] {
        let profile = profile(collection, one, two);
        let result = chrono_harness::units::full_execution_units(&profile);
        if accepted {
            assert_eq!(result.unwrap(), Some(profile["execution_units"].clone()));
        } else {
            assert_eq!(
                result.unwrap_err(),
                "execution report paths overlap reserved evidence or another report",
                "{collection:?}, {one:?}, {two:?}"
            );
        }
    }
    for invalid in [
        ".chrono-harness/state/../outside.json",
        ".chrono-harness/state/nul\0.json",
        "outside.json",
    ] {
        let mut invalid_profile = profile("collection.json", "one.json", "two.json");
        invalid_profile["execution_units"]["units"]["one"]["report_path"] = json!(invalid);
        assert!(chrono_harness::units::full_execution_units(&invalid_profile).is_err());
    }
}

#[test]
fn bounded_collection_reads_the_actual_bytes_for_every_admitted_limit() {
    use chrono_harness::units::read_bounded;
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let path = ".chrono-harness/state/input";
    let file = root.join(path);
    fs::create_dir_all(file.parent().unwrap()).unwrap();
    fs::write(&file, b"").unwrap();
    assert_eq!(read_bounded(&root, path, 0).unwrap(), b"");
    fs::write(&file, b"\x00\xff").unwrap();
    assert_eq!(
        read_bounded(&root, path, 1).unwrap_err(),
        format!("bounded collection input rejected: {path}")
    );
    for limit in [2, 3, u64::MAX - 1, u64::MAX] {
        assert_eq!(read_bounded(&root, path, limit).unwrap(), b"\x00\xff");
    }
    assert_eq!(
        read_bounded(&root, ".chrono-harness/state/input/..", 99).unwrap_err(),
        "invalid relative path: \".chrono-harness/state/input/..\""
    );
    let directory = ".chrono-harness/state/folder";
    fs::create_dir(root.join(directory)).unwrap();
    assert_eq!(
        read_bounded(&root, directory, u64::MAX).unwrap_err(),
        format!("bounded collection input rejected: {directory}")
    );
}

#[test]
fn original_readers_keep_transport_limits_and_identity_separate() {
    use chrono_harness::{full, prepared, retained_artifacts as blobs, sha256};
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let transport = prepared::ArtifactTransport {
        source_directory: ".chrono-harness/state/source/".into(),
        directory: ".chrono-harness/state/received/".into(),
    };
    let raw = b"abc";
    let name = "nested/原件";
    let stored = format!("{}{name}", transport.directory);
    let logical = format!("{}{name}", transport.source_directory);
    let path = root.join(&stored);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(&path, raw).unwrap();
    let original = prepared::Original {
        path: logical.clone(),
        sha256: sha256(raw),
    };
    let via = Some(&transport);
    let mut map = json!({"x":{"schema":"chrono-retained-blob/v1","storage":logical,
        "length":3,"sha256":original.sha256}});
    let bytes = |map: &Value| blobs::bytes(&root, map, "x", via);
    let identity = |map: &Value| blobs::identity(&root, map, "x", via);
    let copy = |map: &Value, out: &mut Vec<u8>| blobs::copy_to(&root, map, "x", via, out);
    assert_eq!(prepared::read_original(&root, &original, via).unwrap(), raw);
    let mut inline = json!({"x":full::artifact(raw)});
    for source in [&map, &inline] {
        assert_eq!(bytes(source).unwrap(), raw);
        assert_eq!(identity(source).unwrap(), (sha256(raw), 3));
        let mut out = vec![];
        assert_eq!(copy(source, &mut out).unwrap(), (sha256(raw), 3));
        assert_eq!(out, raw);
    }
    for bad in [b"ab".as_slice(), b"abcd", b"xyz"] {
        fs::write(&path, bad).unwrap();
        assert_eq!(
            identity(&map).unwrap_err(),
            "original artifact digest/length: x"
        );
        assert_eq!(bytes(&map).unwrap_err(), "original artifact digest/length");
        let mut out = vec![];
        assert_eq!(
            copy(&map, &mut out).unwrap_err(),
            "original artifact digest/length"
        );
        assert_eq!(out, bad);
        assert_eq!(
            prepared::read_original(&root, &original, via).unwrap_err(),
            format!("original evidence digest mismatch: {stored}")
        );
    }
    fs::remove_file(&path).unwrap();
    fs::create_dir(&path).unwrap();
    assert_eq!(
        prepared::read_original(&root, &original, via).unwrap_err(),
        "original evidence is not a bounded regular file"
    );
    map["x"]["length"] = json!(67_108_864);
    assert_eq!(
        bytes(&map).unwrap_err(),
        "original artifact must be regular"
    );
    map["x"]["length"] = json!(67_108_865);
    assert_eq!(
        bytes(&map).unwrap_err(),
        "original JSON/process artifact bound"
    );
    assert_eq!(
        identity(&map).unwrap_err(),
        format!("not a regular input file: {}", path.display())
    );
    inline["x"]["schema"] = Value::Null;
    assert!(
        bytes(&inline)
            .unwrap_err()
            .starts_with("external artifact descriptor:")
    );
    let absent = json!({});
    assert_eq!(bytes(&absent).unwrap_err(), "missing original artifact x");
    assert_eq!(
        identity(&absent).unwrap_err(),
        "missing original artifact x"
    );
    assert_eq!(
        copy(&absent, &mut vec![]).unwrap_err(),
        "missing original artifact"
    );
}

#[test]
fn original_input_checks_paths_and_regular_files_before_copying() {
    use chrono_harness::{file_identity, no_symlink_parents};

    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let link = root.join("link");
    std::os::unix::fs::symlink("missing", &link).unwrap();
    assert_eq!(
        no_symlink_parents(root, "link/../item").unwrap_err(),
        "invalid relative path: \"link/../item\""
    );
    assert_eq!(
        no_symlink_parents(root, "link/item").unwrap_err(),
        format!("symlink path is not allowed: {}", link.display())
    );
    let path = no_symlink_parents(root, "missing/item").unwrap();
    assert_eq!(path, root.join("missing/item"));
    assert!(
        file_identity(&path)
            .unwrap_err()
            .starts_with(&format!("{}: ", path.display()))
    );
    assert_eq!(
        file_identity(root).unwrap_err(),
        format!("not a regular input file: {}", root.display())
    );
    fs::create_dir(root.join("missing")).unwrap();
    fs::write(&path, b"abc").unwrap();
    assert_eq!(
        file_identity(&path).unwrap(),
        (
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad".into(),
            3
        )
    );
}

#[test]
fn publication_preflight_rejects_symlink_and_parent_type_conflicts() {
    let dir = tempfile::tempdir().unwrap();
    fs::create_dir_all(dir.path().join(".chrono-harness/state")).unwrap();
    fs::write(dir.path().join(".chrono-harness/state/file"), b"blocked").unwrap();
    let error =
        chrono_harness::prepare_publication(dir.path(), ".chrono-harness/state/file/report.json")
            .unwrap_err();
    assert!(
        error.contains("publication parent is not a directory"),
        "{error}"
    );
    std::os::unix::fs::symlink(
        "report.json",
        dir.path().join(".chrono-harness/state/link.json"),
    )
    .unwrap();
    let error = chrono_harness::prepare_publication(dir.path(), ".chrono-harness/state/link.json")
        .unwrap_err();
    assert!(error.contains("symlink path is not allowed"), "{error}");
}

#[test]
fn actual_failure_is_preserved() {
    let (_dir, p) = fixture(json!({"exit":7,"fields":{"status":"failed","results":[{
        "id":"external","status":"failed","cause":"real execution","exit_code":7}]}}));
    let r = run(&p);
    assert_eq!(r.exit_code, 1);
    let report: Value = serde_json::from_str(&r.stdout).unwrap();
    let response: chrono_harness::Response =
        serde_json::from_value(report["response"].clone()).unwrap();
    assert!(
        original_failure(&response.status, &response.results),
        "{response:?}"
    );
}
#[test]
fn malformed_empty_and_identity_mismatch_fail() {
    for case in [
        json!({"kind":"raw","text":""}),
        json!({"kind":"raw","text":"{}\n"}),
        json!({"kind":"raw","text":"not-json\n"}),
        json!({"fields":{"request_id":"other"}}),
        json!({"fields":{"protocol":"wrong"}}),
        json!({"fields":{"results":[]}}),
        json!({"extra_json":true}),
    ] {
        let (_dir, p) = fixture(case.clone());
        let r = run(&p);
        assert_eq!(r.exit_code, 2, "{case}: {r:?}");
        assert!(r.stdout.contains("transport_failure"));
    }
}
#[test]
fn exit_status_mismatch_fails() {
    for case in [
        json!({"exit":9}),
        json!({"fields":{"status":"failed","results":[{
            "id":"external","status":"failed","cause":"real execution","exit_code":9}]}}),
    ] {
        let (_dir, p) = fixture(case);
        assert_eq!(run(&p).exit_code, 2);
    }
}
#[test]
fn scoped_config_enforces_execution_bounds_before_launch() {
    let (_root, path) = fixture(json!({}));
    let mut config: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    for (seconds, bytes, valid) in [
        (1, 1, true),
        (1, 67_108_864, true),
        (0, 1, false),
        (1, 0, false),
        (1, 67_108_865, false),
    ] {
        config["judge"]["timeout_seconds"] = json!(seconds);
        config["judge"]["output_limit_bytes"] = json!(bytes);
        fs::write(&path, serde_json::to_vec(&config).unwrap()).unwrap();
        let result = chrono_harness::load_config(Path::new(&path));
        if valid {
            result.unwrap();
        } else {
            assert_eq!(result.unwrap_err(), "invalid command/bounds");
        }
    }
}

#[test]
fn bounds_cover_timeout_and_output() {
    for (case, cause, timeout) in [
        (json!({"kind":"sleep"}), "process timed out", 1),
        (json!({"kind":"flood"}), "process output limit exceeded", 5),
    ] {
        let (_dir, p) = fixture(case);
        let mut cfg: serde_json::Value = serde_json::from_slice(&fs::read(&p).unwrap()).unwrap();
        cfg["judge"]["timeout_seconds"] = timeout.into();
        fs::write(&p, serde_json::to_vec(&cfg).unwrap()).unwrap();
        let start = std::time::Instant::now();
        let r = run(&p);
        assert_eq!(r.exit_code, 2);
        assert!(start.elapsed().as_secs() < 5);
        let report: serde_json::Value = serde_json::from_str(&r.stdout).unwrap();
        assert_eq!(
            report["transport_failure"],
            cause,
            "elapsed={:?}, exit={}, stdout_bytes={}, stderr_bytes={}",
            start.elapsed(),
            report["judge"]["exit_code"],
            report["judge"]["stdout_bytes"].as_array().unwrap().len(),
            report["judge"]["stderr_bytes"].as_array().unwrap().len()
        );
        assert_eq!(report["judge"]["failure"], cause);
        let bytes: Vec<u8> =
            serde_json::from_value(report["judge"]["stdout_bytes"].clone()).unwrap();
        assert!(bytes.len() <= 4096);
        assert_eq!(
            report["judge"]["stdout_sha256"],
            chrono_harness::sha256(&bytes)
        );
    }
}
#[test]
fn duplicate_json_and_arguments_fail() {
    let (_dir, p) = fixture(json!({}));
    let bytes = fs::read_to_string(&p)
        .unwrap()
        .replace("\"schema\":", "\"schema\":\"bad\",\"schema\":");
    fs::write(&p, bytes).unwrap();
    assert_eq!(run(&p).exit_code, 2);
    assert_eq!(
        dispatch(&[
            "check",
            "--initial",
            "--initial",
            "--candidate",
            "x",
            "--config",
            &p
        ])
        .exit_code,
        2
    );
}
#[test]
fn proposed_full_profile_remains_unsupported() {
    let (_dir, p) = fixture(json!({}));
    fs::write(&p, r#"{"schema_version":1,"status":"proposed"}"#).unwrap();
    assert_ne!(run(&p).exit_code, 0);
}
#[test]
fn unknown_and_malformed_commands_are_errors() {
    for args in [
        vec!["checks"],
        vec!["spec"],
        vec!["spec", "status"],
        vec!["parity"],
        vec!["spec", "status", "x"],
        vec!["--version", "check"],
        vec!["check"],
        vec!["check", "--help"],
    ] {
        assert_ne!(dispatch(&args).exit_code, 0);
    }
}
#[test]
fn help_and_version_are_information_only() {
    let help = dispatch(&[]).stdout;
    assert!(help.contains("configured-judges report"));
    assert!(help.contains("check --config PROFILE --base OID --candidate OID"));
    assert!(
        dispatch(&["--version"])
            .stdout
            .starts_with("chrono-harness ")
    );
}

#[test]
#[cfg(unix)]
fn real_help_and_usage_select_the_first_readable_nonempty_locale() {
    use std::{ffi::OsString, os::unix::ffi::OsStringExt};

    let root = TempDir::new().unwrap();
    let value = |text: &str| Some(OsString::from(text));
    let invalid = Some(OsString::from_vec(vec![0xff]));
    for (all, messages, lang, chinese) in [
        (None, None, None, false),
        (value("C"), value("zh-CN"), value("zh_CN.UTF-8"), false),
        (value(""), value("zh-CN"), value("C"), true),
        (invalid.clone(), value(""), value("zh_CN.UTF-8"), true),
        (None, invalid, value("zh"), true),
        (value("zh-CN.UTF-8"), value("zh"), None, false),
    ] {
        let run = |argument| {
            let mut command = Command::new(env!("CARGO_BIN_EXE_chrono-harness-test-cli"));
            command.env_clear().current_dir(root.path()).arg(argument);
            for (key, locale) in [
                ("LC_ALL", &all),
                ("LC_MESSAGES", &messages),
                ("LANG", &lang),
            ] {
                if let Some(locale) = locale {
                    command.env(key, locale);
                }
            }
            command.output().unwrap()
        };
        let help = run("--help");
        assert_eq!(help.status.code(), Some(0));
        assert!(help.stderr.is_empty());
        let text = String::from_utf8(help.stdout).unwrap();
        assert!(text.starts_with("chrono-harness check\nchrono-harness check --unit ID\n"));
        assert!(text.contains(if chinese {
            "短命令读取 .chrono-harness/config.json"
        } else {
            "Configured short checks read .chrono-harness/config.json"
        }));

        let usage = run("unknown-command");
        assert_eq!(usage.status.code(), Some(2));
        assert!(usage.stdout.is_empty());
        assert_eq!(
            String::from_utf8(usage.stderr).unwrap(),
            if chinese {
                "E_USAGE: 请用 --help 查看用法\n"
            } else {
                "E_USAGE: use --help\n"
            }
        );
    }
}

#[test]
fn exact_argv_and_spaced_cwd_reach_child() {
    let dir = tempfile::Builder::new()
        .prefix("host with spaces ")
        .tempdir()
        .unwrap();
    let text = "literal $HOME `whoami` ' \"";
    let r = run_process(
        dir.path(),
        &CommandSpec {
            program: CHILD.into(),
            env: Default::default(),
            args: vec!["echo".into(), text.into()],
            timeout_seconds: 15,
            output_limit_bytes: 4096,
        },
        &[],
    )
    .unwrap();
    assert_eq!(r.stdout.lines().next(), Some(text));
    assert!(r.stdout.contains(dir.path().to_str().unwrap()));
}

#[test]
fn input_pipe_delivers_exact_bytes_and_eof_for_empty_and_nonempty_requests() {
    let dir = tempfile::tempdir().unwrap();
    for input in [b"".as_slice(), b"\0\xffliteral input\n".as_slice()] {
        let result = run_process(
            dir.path(),
            &CommandSpec {
                program: CHILD.into(),
                env: Default::default(),
                args: vec!["pipe".into()],
                timeout_seconds: 15,
                output_limit_bytes: 4096,
            },
            input,
        )
        .unwrap();
        assert_eq!(result.exit_code, 0);
        assert_eq!(result.stdout_bytes, [b"EOF:".as_slice(), input].concat());
        assert_eq!(result.stderr_bytes, b"joined");
        assert_eq!(result.stdin_sha256, chrono_harness::sha256(input));
        assert!(result.failure.is_none());
    }
}
#[test]
fn not_required_is_a_typed_status() {
    assert_eq!(
        serde_json::to_string(&Status::NotRequired).unwrap(),
        "\"not-required\""
    );
}
#[test]
fn external_judge_result_exit_invariants() {
    let evidence = json!({"note":{"$serde_json::private::RawValue":"0"},"count":0});
    let bytes = serde_json::to_vec(&json!({
        "protocol":chrono_harness::PROTOCOL,"request_id":"r","status":"passed",
        "results":[{"id":"external","status":"passed","cause":"observed","exit_code":0}],
        "evidence":evidence
    }))
    .unwrap();
    let decoded: chrono_harness::Response = chrono_harness::decode(&bytes).unwrap();
    chrono_harness::validate_response_protocol(&decoded, "r", 0, chrono_harness::PROTOCOL).unwrap();
    assert_eq!(decoded.evidence, evidence);
    let check = |reply: &chrono_harness::Response, exit| {
        chrono_harness::validate_response_protocol(reply, "r", exit, chrono_harness::PROTOCOL)
    };
    let mut repeated = decoded.clone();
    let mut second = repeated.results[0].clone();
    second.exit_code = Some(7);
    repeated.results.push(second);
    assert_eq!(
        check(&repeated, 1).unwrap_err(),
        "invalid/duplicate judge result"
    );
    repeated.results[1].id = "another".into();
    assert_eq!(
        check(&repeated, 1).unwrap_err(),
        "passed result has failing exit"
    );
    repeated.results[1].status = Status::Blocked;
    repeated.status = Status::Failed;
    check(&repeated, 1).unwrap();
    assert_eq!(
        check(&repeated, 0).unwrap_err(),
        "judge exit/status/results disagreement"
    );
    repeated.results[0].cause.clear();
    assert_eq!(
        check(&repeated, 0).unwrap_err(),
        "invalid/duplicate judge result"
    );
    repeated.evidence = json!({});
    assert_eq!(
        check(&repeated, 0).unwrap_err(),
        "empty or mismatched judge response"
    );
    for (status, child_exit, judge_exit, expected) in [
        ("not-required", None, 0, 0),
        ("passed", None, 0, 0),
        ("failed", None, 1, 1),
        ("passed", Some(0), 0, 0),
        ("failed", Some(7), 7, 1),
        ("not-required", Some(7), 0, 2),
        ("not-required", Some(0), 0, 2),
        ("passed", Some(7), 0, 2),
        ("failed", Some(0), 1, 2),
    ] {
        let (_dir, path) = fixture(json!({"echo_protocol":true, "child_exit":child_exit,
            "exit":judge_exit,"fields":{"status":status,"results":[{"id":"external",
            "status":status,"cause":"fixture result","exit_code":null}],"evidence":{"fixture":true}}}));
        let result = run(&path);
        assert_eq!(
            result.exit_code, expected,
            "{status}/{child_exit:?}: {result:?}"
        );
        let report: serde_json::Value = serde_json::from_str(&result.stdout).unwrap();
        assert_eq!(report["judge"]["exit_code"], judge_exit);
        assert_eq!(report.get("transport_failure").is_some(), expected == 2);
        if status == "not-required" && child_exit.is_some() {
            assert!(
                report["transport_failure"]
                    .as_str()
                    .unwrap()
                    .contains("not-required")
            );
        }
    }
}

#[test]
fn aggregate_not_required_exactly_matches_unused_results() {
    for case in [
        json!({"fields":{"status":"not-required"}}),
        json!({"fields":{"results":[{"id":"external","status":"not-required",
            "cause":"real execution","exit_code":null}]}}),
    ] {
        let (_dir, path) = fixture(case);
        let result = run(&path);
        assert_eq!(result.exit_code, 2);
        let report: serde_json::Value = serde_json::from_str(&result.stdout).unwrap();
        assert_eq!(
            report["transport_failure"],
            "judge exit/status/results disagreement"
        );
    }
}

#[test]
fn command_path_override_selects_and_hashes_the_invoked_executable() {
    let dir = tempfile::Builder::new()
        .prefix("command cwd ")
        .tempdir_in(std::path::Path::new(CHILD).parent().unwrap())
        .unwrap();
    let tools = dir.path().join("tools");
    fs::create_dir(&tools).unwrap();
    let executable = tools.join("true");
    native_executable::install(CHILD, &executable).unwrap();
    let bytes = fs::read(CHILD).unwrap();
    let mut spec = CommandSpec {
        program: "true".into(),
        args: vec![],
        env: Default::default(),
        timeout_seconds: 15,
        output_limit_bytes: 4096,
    };
    let inherited = run_process(dir.path(), &spec, &[]).unwrap();
    assert_eq!(inherited.exit_code, 0);
    assert_ne!(inherited.executable, executable);
    assert_eq!(
        inherited.sha256,
        chrono_harness::sha256(&fs::read(&inherited.executable).unwrap())
    );
    for path in [tools.to_str().unwrap(), "tools", "missing:tools"] {
        spec.env.insert("PATH".into(), path.into());
        let result = run_process(dir.path(), &spec, &[]).unwrap();
        assert_eq!(result.exit_code, 9, "PATH={path}");
        assert_eq!(result.executable, executable);
        assert_eq!(result.sha256, chrono_harness::sha256(&bytes));
    }
    spec.env.insert("PATH".into(), "missing".into());
    assert!(
        run_process(dir.path(), &spec, &[])
            .unwrap_err()
            .contains("executable not found")
    );
}
#[test]
fn symlinked_tool_preserves_invocation_identity() {
    let dir = tempfile::tempdir().unwrap();
    let alias = dir.path().join("registered-tool");
    std::os::unix::fs::symlink(CHILD, &alias).unwrap();
    let result = run_process(
        dir.path(),
        &CommandSpec {
            program: alias.to_str().unwrap().into(),
            args: vec!["argv0".into()],
            env: Default::default(),
            timeout_seconds: 15,
            output_limit_bytes: 4096,
        },
        &[],
    )
    .unwrap();
    assert_eq!(result.exit_code, 0);
    assert_eq!(result.stdout, alias.to_str().unwrap());
    assert_eq!(result.executable, alias);
}

#[test]
fn scoped_cli_embedded_invalid_utf8_is_protocol_error_and_valid_replacement_passes() {
    for (bytes, expected_exit) in [(vec![239u8, 191, 189], 0), (vec![255], 2)] {
        let (_dir, p) = fixture(json!({"echo_protocol":true,"replacement_bytes":bytes,
            "fields":{"results":[{"id":"encoding","status":"passed","cause":"MARKER","exit_code":0}]}}));
        let output = std::process::Command::new(env!("CARGO_BIN_EXE_chrono-harness-test-cli"))
            .args([
                "check",
                "--config",
                &p,
                "--base",
                &"a".repeat(40),
                "--candidate",
                &"b".repeat(40),
            ])
            .output()
            .unwrap();
        assert_eq!(
            output.status.code(),
            Some(expected_exit),
            "scoped CLI must reject original invalid bytes"
        );
        let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        let raw: Vec<u8> = serde_json::from_value(report["judge"]["stdout_bytes"].clone()).unwrap();
        assert_eq!(std::str::from_utf8(&raw).is_ok(), expected_exit == 0);
        assert_eq!(report["judge"]["exit_code"], 0);
        if expected_exit == 0 {
            assert_eq!(report["response"]["results"][0]["cause"], "�");
        } else {
            assert!(report.get("transport_failure").is_some());
        }
    }
}

#[test]
fn retained_entry_validation_reaches_raw_paths_and_missing_members_offline() {
    let dir = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(dir.path()).unwrap();
    fs::write(root.join("runner"), "runner").unwrap();
    fs::write(root.join("config"), "config").unwrap();
    let template = vec![
        "runner".into(),
        "check".into(),
        "--config".into(),
        "config".into(),
    ];
    let mut entry = json!({"argv":template,"cwd":root});
    entry["resolved_paths"] =
        chrono_harness::resolve_invocation(&root, &entry, &template, &json!({})).unwrap();
    dir.close().unwrap();
    chrono_harness::validate_invocation_observation(&entry, &template, &json!({})).unwrap();
    let mut wrong = entry.clone();
    wrong["argv"][3] = "other".into();
    assert!(
        chrono_harness::validate_invocation_observation(&wrong, &template, &json!({}))
            .unwrap_err()
            .contains("raw entry identity")
    );
    let mut wrong = entry.clone();
    wrong["resolved_paths"]["paths"][3]["actual"] = "other".into();
    assert!(
        chrono_harness::validate_invocation_observation(&wrong, &template, &json!({}))
            .unwrap_err()
            .contains("canonical path")
    );
    for field in ["raw_digest", "paths"] {
        let mut missing = entry.clone();
        missing["resolved_paths"]
            .as_object_mut()
            .unwrap()
            .remove(field);
        assert!(
            chrono_harness::validate_invocation_observation(&missing, &template, &json!({}))
                .unwrap_err()
                .contains("E_ROUTE_MISSING")
        );
    }
    for field in ["actual", "expected"] {
        let mut missing = entry.clone();
        missing["resolved_paths"]["paths"][3]
            .as_object_mut()
            .unwrap()
            .remove(field);
        assert!(
            chrono_harness::validate_invocation_observation(&missing, &template, &json!({}))
                .unwrap_err()
                .contains("E_ROUTE_MISSING")
        );
    }
}

#[test]
fn collection_admission_preserves_first_error_and_checks_the_last_unit() {
    use chrono_harness::units::{artifact_path, id, validate_collection_paths};
    let manifest = ".chrono-harness/state/inputs";
    let report = ".chrono-harness/state/result";
    let units = [
        ".chrono-harness/state/unit".into(),
        ".chrono-harness/state/unit-other".into(),
        ".chrono-harness/state/nested/./one".into(),
    ];
    assert_eq!(validate_collection_paths(manifest, report, &units), Ok(()));
    let mut conflict = units;
    conflict[2] = ".chrono-harness/state//unit/./child".into();
    assert_eq!(
        validate_collection_paths(manifest, report, &conflict),
        Err("collection manifest overlaps publication path".into())
    );
    assert_eq!(
        validate_collection_paths("../manifest", "../report", &conflict),
        Err("invalid relative path: \"../manifest\"".into())
    );
    assert_eq!(
        validate_collection_paths("outside", "../report", &conflict),
        Err("unit reports and collection manifests must reside in .chrono-harness/state/".into())
    );
    assert_eq!(
        validate_collection_paths(manifest, "../report", &conflict),
        Err("invalid relative path: \"../report\"".into())
    );
    assert_eq!(artifact_path(".chrono-harness/state/"), Ok(()));
    assert!(artifact_path(".chrono-harness/state-other/report").is_err());
    assert!(artifact_path(".chrono-harness/state/../report").is_err());
    assert_eq!(id("ci-9._"), Ok(()));
    assert_eq!(id("a\nb"), Err("invalid CI unit ID: \"a\\nb\"".into()));
}

#[test]
fn collection_manifest_repeated_separators_are_filesystem_aliases() {
    use chrono_harness::units::{overlap, validate_collection_paths};
    for (a, b) in [
        (
            ".chrono-harness/state//report.json",
            ".chrono-harness/state/report.json",
        ),
        (
            ".chrono-harness//state/unit",
            ".chrono-harness/state/unit/report.json",
        ),
    ] {
        assert!(overlap(a, b));
        assert!(overlap(b, a));
    }
    assert!(
        validate_collection_paths(
            ".chrono-harness/state//collected.json",
            ".chrono-harness/state/collected.json",
            &[]
        )
        .is_err()
    );
    assert!(
        validate_collection_paths(
            ".chrono-harness/state//one.json",
            ".chrono-harness/state/collected.json",
            &[".chrono-harness/state/one.json".into()]
        )
        .is_err()
    );
}

#[cfg(unix)]
#[test]
fn selector_alias_and_parent_traversal_preserve_below_root_guards() {
    use std::os::unix::fs::symlink;
    let temporary = tempfile::tempdir().unwrap();
    let source = temporary.path();
    for parent in [
        source.join(".chrono-harness/state/implementation-repair/selector-fixtures"),
        source.join("crates/runner-tests/target/selector-fixtures"),
    ] {
        fs::create_dir_all(&parent).unwrap();
        let dir = tempfile::tempdir_in(parent).unwrap();
        let root = dir.path().join("host");
        fs::create_dir_all(root.join(".chrono-harness")).unwrap();
        let root = fs::canonicalize(root).unwrap();
        let alias = dir.path().join("alias");
        symlink(&root, &alias).unwrap();
        let marker = root.join(".chrono-harness/facts-launches");
        let tool = root.join(".chrono-harness/git-fixture");
        native_executable::install(CHILD, &tool).unwrap();
        let target = json!({"schema_version":5,"facts_git":{"tool":"git","input":"git-bytes"},"tools":[{"id":"git","program":tool,"resolution":"PATH-once","version_argv":["--version"]}],"environment":{"inherit":[],"values":{},"inputs":[{"id":"git-bytes","location":tool,"presence":"present"}]},"protocol":{"timeout_seconds":5,"stdout_limit_bytes":4096}});
        fs::write(
            root.join(".chrono-harness/direct.json"),
            serde_json::to_vec(&target).unwrap(),
        )
        .unwrap();
        let platform = format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH);
        fs::write(root.join(".chrono-harness/config.json"),serde_json::to_vec(&json!({"schema":"chrono-git-configs/v1","platforms":{platform:".chrono-harness/direct.json"}})).unwrap()).unwrap();
        symlink("config.json", root.join(".chrono-harness/linked.json")).unwrap();
        fs::create_dir(root.join(".chrono-harness/real-dir")).unwrap();
        symlink("real-dir", root.join(".chrono-harness/linked-dir")).unwrap();
        let runner = Path::new(env!("CARGO_BIN_EXE_chrono-harness-test-cli"));
        let invoke = |cwd: &std::path::Path, path: &std::path::Path| {
            std::process::Command::new(&runner)
                .current_dir(cwd)
                .args([
                    "check",
                    "--config",
                    path.to_str().unwrap(),
                    "--base",
                    &"a".repeat(40),
                    "--candidate",
                    &"b".repeat(40),
                    "--context",
                    ".chrono-harness/state/context.json",
                ])
                .output()
                .unwrap()
        };
        for path in [
            root.join(".chrono-harness/linked.json"),
            alias.join(".chrono-harness/linked.json"),
            alias.join(".chrono-harness/linked-dir/../config.json"),
        ] {
            let out = invoke(dir.path(), &path);
            assert_eq!(out.status.code(), Some(2));
            assert!(
                String::from_utf8_lossy(&out.stderr).contains("symlink path"),
                "{}: {}",
                path.display(),
                String::from_utf8_lossy(&out.stderr)
            );
            assert!(!marker.exists(), "facts launched for {}", path.display());
        }
        let nested = root.join("nested");
        fs::create_dir(&nested).unwrap();
        for (cwd, path) in [
            (
                dir.path().to_path_buf(),
                alias.join(".chrono-harness/config.json"),
            ),
            (
                nested.clone(),
                std::path::PathBuf::from("../.chrono-harness/config.json"),
            ),
            (
                nested,
                std::path::PathBuf::from("../../host/.chrono-harness/config.json"),
            ),
        ] {
            let out = invoke(&cwd, &path);
            assert_eq!(out.status.code(), Some(2));
            assert!(
                marker.exists(),
                "legal control did not reach selected producer: {}",
                String::from_utf8_lossy(&out.stderr)
            );
            fs::remove_file(&marker).unwrap();
        }
    }
}

#[test]
fn scoped_signal_termination_reports_the_process_failure_before_empty_json() {
    let (dir, path) = fixture(json!({}));
    let mut config: serde_json::Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    config["schema"] = json!("chrono-ci-check/v3");
    config["judge"]["program"] = json!(env!("CARGO_BIN_EXE_chrono-test-process-lifecycle"));
    config["judge"]["args"] = json!(["terminated", "empty"]);
    config["policy"]["units"] =
        json!({"one":{"tests":["test:one"],"report_path":".chrono-harness/state/one/check.json"}});
    fs::write(&path, serde_json::to_vec(&config).unwrap()).unwrap();
    let result = dispatch(&[
        "check",
        "--config",
        &path,
        "--base",
        &"a".repeat(40),
        "--candidate",
        &"b".repeat(40),
        "--unit",
        "one",
    ]);
    assert_eq!(result.exit_code, 2, "{result:?}");
    let report: serde_json::Value = serde_json::from_str(&result.stdout).unwrap();
    let pid = fs::read_to_string(dir.path().join("terminated.pid")).unwrap();
    let expected = format!("process terminated by signal 9 (pid {pid})");
    assert_eq!(report["transport_failure"], expected);
    assert_eq!(report["judge"]["failure"], expected);
    assert_eq!(report["judge"]["exit_code"], -1);
    assert_eq!(report["judge"]["stdout_bytes"], json!([]));
}

#[test]
fn prepared_context_original_checks_the_retained_bytes_and_canonical_document() {
    use chrono_harness::prepared::{self, Context, Original, PreparedCheck};
    use chrono_harness::sha256;

    let tmp = TempDir::new().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    fs::create_dir_all(root.join(".chrono-harness/state")).unwrap();
    let write = |name: &str, raw: &[u8]| {
        let path = format!(".chrono-harness/state/{name}");
        fs::write(root.join(&path), raw).unwrap();
        Original {
            path,
            sha256: sha256(raw),
        }
    };
    let raw = br#"{ "z": 0, "a": true }"#;
    let semantic = sha256(br#"{"a":true,"z":0}"#);
    let context = write("context.json", raw);
    assert_ne!(context.sha256, semantic);
    let report = write("report.json", br#"{"current_observation":{"stamp":"one"}}"#);
    let mut p = PreparedCheck {
        schema: prepared::RESPONSE.into(),
        request_sha256: "a".repeat(64),
        source: "local".into(),
        profile: "profile.json".into(),
        base: Some("b".repeat(40)),
        candidate: "c".repeat(40),
        initial: false,
        context: Some(Context {
            path: context.path.clone(),
            raw: raw.to_vec(),
            sha256: context.sha256.clone(),
            semantic_digest: semantic.clone(),
        }),
        scope: None,
        evidence: json!({"report_path": report.path, "report_sha256": report.sha256,
            "current_observation": {"stamp": "one"}}),
        originals: vec![report, context.clone()],
    };
    let check = |p: &PreparedCheck| prepared::validate_originals(&root, p, None);
    check(&p).unwrap();
    let mismatch = "prepared context raw/semantic identity mismatch";
    p.context.as_mut().unwrap().semantic_digest = context.sha256.clone();
    assert_eq!(check(&p).unwrap_err(), mismatch);
    p.context.as_mut().unwrap().semantic_digest = semantic;
    p.context.as_mut().unwrap().raw = br#"{"a":true,"z":0}"#.to_vec();
    assert_eq!(check(&p).unwrap_err(), mismatch);
    p.context.as_mut().unwrap().raw = raw.to_vec();
    p.evidence["current_observation"]["stamp"] = json!("two");
    assert_eq!(
        check(&p).unwrap_err(),
        "current observation differs from original producer report"
    );
    p.originals.pop();
    assert_eq!(check(&p).unwrap_err(), mismatch);
    p.originals.push(context);
    p.evidence["current_observation"]["stamp"] = json!("one");
    check(&p).unwrap();

    // A matching report path alone cannot authorize a different original.
    p.evidence["report_sha256"] = json!(p.originals[1].sha256);
    assert_eq!(
        check(&p).unwrap_err(),
        "producer report missing from original evidence closure"
    );
    p.evidence["report_sha256"] = Value::Null;
    assert_eq!(
        check(&p).unwrap_err(),
        "original producer report digest missing"
    );
    p.evidence["report_path"] = Value::Null;
    assert_eq!(check(&p).unwrap_err(), "original producer report missing");

    let mut absent = p.originals[1].clone();
    absent.sha256 = p.originals[0].sha256.clone();
    let report = write(
        "report.json",
        &serde_json::to_vec(&json!({
            "current_observation": {"stamp":"two"},
            "originals": [p.originals[1], absent]
        }))
        .unwrap(),
    );
    p.evidence["report_path"] = json!(report.path);
    p.evidence["report_sha256"] = json!(report.sha256);
    p.originals[0] = report;
    assert_eq!(
        check(&p).unwrap_err(),
        "current observation differs from original producer report"
    );
    p.evidence["current_observation"]["stamp"] = json!("two");
    assert_eq!(
        check(&p).unwrap_err(),
        "producer original evidence closure incomplete"
    );
    p.originals.push(absent);
    assert_eq!(check(&p).unwrap_err(), "duplicate original evidence path");
    p.originals[0].sha256 = "d".repeat(64);
    assert_eq!(
        check(&p).unwrap_err(),
        format!("original evidence digest mismatch: {}", p.originals[0].path)
    );

    // A missing list is allowed. An explicit null cannot be decoded as a list.
    p.context = None;
    p.originals.clear();
    let report = write("report.json", br#"{"current_observation":{"stamp":"two"}}"#);
    p.evidence["report_sha256"] = json!(report.sha256);
    p.originals.push(report);
    check(&p).unwrap();
    let report = write(
        "report.json",
        br#"{"current_observation":{"stamp":"two"},"originals":null}"#,
    );
    p.evidence["report_sha256"] = json!(report.sha256);
    p.originals[0] = report;
    let err = check(&p).unwrap_err();
    assert!(err.contains("null") && err.contains("sequence"), "{err}");
}

#[test]
fn prepared_initial_identity_requires_the_explicit_profile_and_standalone_scope() {
    use chrono_harness::prepared::{self, InputRequest, PreparedCheck, ProfileBinding, Selection};
    let mut request = InputRequest {
        schema: prepared::REQUEST.into(),
        host_root: Path::new("/host").into(),
        source: "local".into(),
        host_config: ".chrono-harness/config.json".into(),
        host_config_sha256: "1".repeat(64),
        effective_config: ".chrono-harness/config.json".into(),
        effective_config_sha256: "1".repeat(64),
        profile: ".chrono-harness/ci/delta.json".into(),
        profile_sha256: "2".repeat(64),
        initial_profile: Some(ProfileBinding {
            path: ".chrono-harness/ci/initial.json".into(),
            sha256: "3".repeat(64),
        }),
        selection: Selection::All,
        native_artifacts: None,
        prepared: None,
    };
    let mut result = PreparedCheck {
        schema: prepared::RESPONSE.into(),
        request_sha256: chrono_harness::sha256(&serde_json::to_vec(&request).unwrap()),
        source: "local".into(),
        profile: ".chrono-harness/ci/initial.json".into(),
        base: None,
        candidate: "a".repeat(40),
        initial: true,
        context: None,
        scope: None,
        evidence: json!({"report_path":"original"}),
        originals: vec![],
    };
    prepared::validate_result_identity(&request, &result).unwrap();
    result.profile = request.profile.clone();
    assert!(
        prepared::validate_result_identity(&request, &result).is_err(),
        "initial may not certify the DELTA profile"
    );
    result.profile = ".chrono-harness/ci/initial.json".into();
    request.initial_profile = None;
    result.request_sha256 = chrono_harness::sha256(&serde_json::to_vec(&request).unwrap());
    assert!(
        prepared::validate_result_identity(&request, &result).is_err(),
        "no implicit initial profile"
    );
    request.initial_profile = Some(ProfileBinding {
        path: result.profile.clone(),
        sha256: "3".repeat(64),
    });
    for selection in [
        Selection::Unit {
            unit: "business".into(),
        },
        Selection::Collect,
    ] {
        request.selection = selection;
        result.request_sha256 = chrono_harness::sha256(&serde_json::to_vec(&request).unwrap());
        assert_eq!(
            prepared::validate_result_identity(&request, &result).unwrap_err(),
            "initial inventory requires the standalone bare check"
        );
    }
    request.selection = Selection::All;
    result.request_sha256 = chrono_harness::sha256(&serde_json::to_vec(&request).unwrap());
    result.initial = false;
    result.base = Some("b".repeat(40));
    assert!(
        prepared::validate_result_identity(&request, &result).is_err(),
        "DELTA cannot use the inventory profile"
    );
    result.profile = request.profile.clone();
    prepared::validate_result_identity(&request, &result).unwrap();
    for candidate in [true, false] {
        let mut invalid = result.clone();
        if candidate {
            invalid.candidate = "0".repeat(40);
        } else {
            invalid.base = Some("A".repeat(40));
        }
        assert_eq!(
            prepared::validate_result(&request, &invalid).unwrap_err(),
            "expected full nonzero lowercase commit OID"
        );
        for evidence in [json!({}), json!([]), Value::Null] {
            invalid.evidence = evidence;
            assert_eq!(
                prepared::validate_result(&request, &invalid).unwrap_err(),
                "prepared check identity/scope mismatch"
            );
        }
    }
    let mut scoped = request.clone();
    scoped.selection = Selection::Unit { unit: "api".into() };
    let mut receipt = result.clone();
    receipt.request_sha256 = chrono_harness::sha256(&serde_json::to_vec(&scoped).unwrap());
    for name in ["api", "app"] {
        receipt.scope = Some(chrono_harness::units::Scope::Unit { unit: name.into() });
        assert_eq!(
            prepared::validate_result_identity(&scoped, &receipt).is_ok(),
            name == "api"
        );
    }
    request.initial_profile.as_mut().unwrap().sha256 = "4".repeat(64);
    assert!(
        prepared::validate_result_identity(&request, &result).is_err(),
        "both profile identities are request-bound"
    );
}

#[test]
fn disconnected_diagnostic_owner_cannot_discard_the_original_writer_error() {
    use std::io::{self, Write};
    struct Broken(&'static str);
    impl Write for Broken {
        fn write(&mut self, _: &[u8]) -> io::Result<usize> {
            Err(io::Error::other(self.0))
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }
    let output = chrono_harness::CliOutput {
        exit_code: 1,
        stdout: "business".into(),
        stderr: String::new(),
    };
    let failure = chrono_harness::publish_output(
        &output,
        &mut Broken("primary"),
        Broken("observed before session disconnect"),
    )
    .unwrap_err();
    assert_eq!(failure.record().error.code, "E_OUTPUT_PUBLISH");
    assert!(failure.related().any(|(role, cause)| {
        role == "diagnostic_publication"
            && cause
                .source()
                .and_then(|e| e.downcast_ref::<io::Error>())
                .is_some_and(|e| e.to_string() == "observed before session disconnect")
    }));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn cargo_bin_reads_complete_stream_and_keeps_selection_failure_order() {
    use chrono_harness::route_evidence::select_cargo_bin;
    use serde_json::json;

    let manifest = "/pkg/Cargo.toml";
    let source = "/pkg/src/main.rs";
    let path = "/custom target/debug/bin";
    let bin = json!({
        "reason": "compiler-artifact",
        "manifest_path": manifest,
        "target": {"kind": ["bin"], "src_path": source},
        "executable": path
    });
    let mut other_kind = bin.clone();
    other_kind["target"]["kind"] = json!(["bin", "lib"]);
    let mut null = bin.clone();
    null["executable"] = serde_json::Value::Null;
    let valid = format!("{other_kind}\n{bin}\n");

    let select = |rows: &str, expected_source: Option<&str>| {
        let mut output = Vec::new();
        let result = select_cargo_bin(rows.as_bytes(), &mut output, manifest, expected_source);
        (result, output)
    };
    assert_eq!(
        select(&valid, Some(source)),
        (Ok(()), path.as_bytes().to_vec())
    );
    let cases = [
        (valid.as_str(), Some("/pkg/./src/main.rs"), 5, "found none"),
        ("", None, 5, "found none"),
        (&null.to_string(), None, 1, "no executable"),
        (&format!("{null}\n{bin}"), None, 5, "found duplicates"),
        (&format!("{bin}\n{bin}"), None, 5, "found duplicates"),
        (
            &format!("{null}\n{bin}\n{{"),
            None,
            5,
            "invalid Cargo output",
        ),
    ];
    for (rows, source, expected_exit, expected_error) in cases {
        let (result, output) = select(rows, source);
        let (exit, error) = result.expect_err("expected rejection");
        assert_eq!(exit, expected_exit);
        assert!(error.contains(expected_error), "{error}");
        assert!(output.is_empty());
    }
    assert_eq!(select(&valid, None), (Ok(()), path.as_bytes().to_vec()));
}

#[test]
fn invocation_distinguishes_host_context_from_caller_paths_after_removal() {
    let dir = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(dir.path()).unwrap();
    let caller = root.join("caller");
    fs::create_dir(&caller).unwrap();
    for file in ["runner", "config", "context"] {
        fs::write(caller.join(file), file).unwrap();
    }
    fs::write(root.join("context"), "host context").unwrap();
    let declared: Vec<String> = [
        "caller/runner",
        "check",
        "--config",
        "caller/config",
        "--context",
        "context",
        "--base",
        "{base}",
        "--candidate",
        "{candidate}",
        "{base}",
        "x{candidate}",
    ]
    .map(str::to_owned)
    .into();
    let binding = json!({"base":"{candidate}", "candidate":"revision"});
    let mut distinct = json!({
        "cwd": caller,
        "argv": ["runner", "check", "--config", "config", "--context", "./context",
                 "--base", "{candidate}", "--candidate", "revision", "{candidate}", "x{candidate}"]
    });
    let resolved =
        chrono_harness::resolve_invocation(&root, &distinct, &declared, &binding).unwrap();
    let runner = caller.join("runner");
    let config = caller.join("config");
    let context = root.join("context");
    assert_eq!(
        resolved["paths"],
        json!([
            {"actual":runner,"expected":runner}, null, null,
            {"actual":config,"expected":config}, null,
            {"actual":context,"expected":context}, null, null, null, null, null, null
        ])
    );
    distinct["resolved_paths"] = resolved;
    let mut redirected = distinct.clone();
    redirected["argv"][5] = json!("caller/context");
    assert_eq!(
        chrono_harness::resolve_invocation(&root, &redirected, &declared, &binding).unwrap_err(),
        "E_ROUTE_MISSING: canonical path differs"
    );
    dir.close().unwrap();
    chrono_harness::validate_invocation_observation(&distinct, &declared, &binding).unwrap();
    for (index, field) in [(0usize, "actual"), (3, "expected"), (5, "actual")] {
        let mut changed = distinct.clone();
        changed["resolved_paths"]["paths"][index][field] = json!("other");
        assert_eq!(
            chrono_harness::validate_invocation_observation(&changed, &declared, &binding)
                .unwrap_err(),
            "E_ROUTE_MISSING: canonical path differs"
        );
    }
    let mut changed = distinct.clone();
    changed["resolved_paths"]["paths"][7] = json!({"actual":"same","expected":"same"});
    for (observed, endpoints) in [
        (
            &distinct,
            json!({"base":"revision", "candidate":"revision"}),
        ),
        (
            &distinct,
            json!({"base":"{candidate}", "candidate":"{base}"}),
        ),
        (&changed, binding),
    ] {
        assert_eq!(
            chrono_harness::validate_invocation_observation(observed, &declared, &endpoints)
                .unwrap_err(),
            "E_ROUTE_MISSING: canonical argv differs"
        );
    }
}
