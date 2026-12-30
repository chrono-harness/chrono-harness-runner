#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::policy as cli;
#[cfg(not(verus_keep_ghost))]
use chrono_harness::verified_cli as cli;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// The process error and a subsequent blocked operation are both visible.
pub(crate) fn visible_failure_pair(failed: &str, blocked: &str) -> (ok: bool)
    ensures ok == ((failed@ == "failed"@ || failed@ == "error"@) && blocked@ == "blocked"@),
{
    cli::display_operation(failed) && failed != "blocked" && blocked == "blocked"
        && cli::display_operation(blocked)
}
}

#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{fs, path::Path, process::Command};

#[cfg(not(verus_keep_ghost))]
fn binary() -> std::path::PathBuf {
    env!("CARGO_BIN_EXE_chrono-harness-test-cli").into()
}
#[cfg(not(verus_keep_ghost))]
fn policy(root: &Path, max_bytes: u64) {
    fs::create_dir_all(root.join(".chrono-harness")).unwrap();
    fs::write(
        root.join(".chrono-harness/logging.json"),
        serde_json::to_vec(&json!({
            "schema":"chrono-runtime-logging/v1","level":"info",
            "directory":".chrono-harness/state/logs/", "max_bytes":max_bytes,
            "max_files":3,"stderr":false,
        }))
        .unwrap(),
    )
    .unwrap();
}

#[test]
fn cli_forwards_lifecycle_and_diagnostics_without_changing_the_business_streams() {
    let fixture = tempfile::tempdir().unwrap();
    let root = fixture.path().canonicalize().unwrap();
    policy(&root, 1024);
    fs::write(root.join("mock-diagnostics.json"), br#"{"record":true}"#).unwrap();
    for arg in ["--version", "unknown-command"] {
        let expected = chrono_harness::dispatch(&[arg]);
        let actual = Command::new(binary())
            .arg(arg)
            .current_dir(&root)
            .output()
            .unwrap();
        assert_eq!(actual.status.code(), Some(i32::from(expected.exit_code)));
        assert_eq!(actual.stdout, expected.stdout.as_bytes());
        assert_eq!(actual.stderr, expected.stderr.as_bytes());
    }
    let lines = fs::read_to_string(root.join("mock-diagnostics.jsonl")).unwrap();
    let rows = lines
        .lines()
        .map(|l| serde_json::from_str::<Value>(l).unwrap())
        .collect::<Vec<_>>();
    let starts = rows
        .iter()
        .filter(|r| r.get("start").is_some())
        .collect::<Vec<_>>();
    assert_eq!(starts.len(), 2);
    assert_eq!(starts[0]["start"]["name"], "chrono-harness");
    assert_eq!(starts[0]["start"]["operation"], "--version");
    assert!(starts[0]["start"]["pid"].as_u64().unwrap() > 0);
    assert!(rows.iter().any(|r| r["exit_code"] == 0));
    assert!(rows.iter().any(|r| r["exit_code"] == 2));
    assert!(lines.contains("cli.diagnostic"));
    let messages: Vec<_> = rows
        .iter()
        .filter_map(|row| row.pointer("/event/new_event/values"))
        .filter(|fields| fields["event_id"]["string"] == "cli.diagnostic")
        .map(|fields| fields["message"]["string"].as_str().unwrap())
        .collect();
    assert_eq!(
        messages,
        [chrono_harness::dispatch(&["unknown-command"])
            .stderr
            .as_str()]
    );
}
#[test]
fn every_session_describes_each_site_before_using_its_ids() {
    let fixture = tempfile::tempdir().unwrap();
    let root = fixture.path().canonicalize().unwrap();
    policy(&root, 1024);
    fs::write(root.join("mock-diagnostics.json"), br#"{"record":true}"#).unwrap();

    for operation in ["first", "next"] {
        let code = chrono_harness::logged_main_at(&root, "runner", operation, || {
            let span = |attempt: u64| tracing::info_span!(target: "runner", "process", attempt, child_pid = tracing::field::Empty);
            let first = span(1);
            tracing::dispatcher::get_default(|dispatch| {
                assert!(dispatch.enabled(first.metadata().unwrap()));
            });
            let next = span(2);
            next.record("child_pid", 103_u64);
            next.follows_from(first.id());
            let copy = next.clone();
            let _guard = copy.enter();
            for text in ["before", "after"] {
                chrono_harness::log_cli_error(text);
            }
            7
        });
        assert_eq!(code, 7);
        let path = root.join("mock-diagnostics.jsonl");
        let lines = fs::read_to_string(&path).unwrap();
        let rows: Vec<Value> = lines
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        assert_eq!(rows[0]["start"]["operation"], operation);
        assert_eq!(rows.last().unwrap(), &json!({"exit_code":7}));
        let events: Vec<_> = rows[1..rows.len() - 1]
            .iter()
            .map(|row| &row["event"])
            .collect();
        let site = &events[0]["new_call_site"];
        assert_eq!(site["kind"], "span", "{lines}");
        assert_eq!(site["name"], "process");
        assert_eq!(site["target"], "runner");
        assert_eq!(site["fields"], json!(["attempt", "child_pid"]));
        let span_site = site["id"].as_u64().unwrap();
        let first = events[1]["new_span"]["id"].as_u64().unwrap();
        let next = events[2]["new_span"]["id"].as_u64().unwrap();
        assert_ne!(first, next);
        let message = &events[7]["new_call_site"];
        assert_eq!(message["kind"], "event", "{lines}");
        assert_eq!(message["level"], "error");
        assert_eq!(message["fields"], json!(["event_id", "message"]));
        let event_site = message["id"].as_u64().unwrap();
        assert_ne!(span_site, event_site);
        let diagnostic = |text: &str| {
            json!({"new_event":{"metadata_id":event_site,
            "values":{"event_id":{"string":"cli.diagnostic"},"message":{"string":text}}}})
        };
        assert_eq!(
            events[1..7],
            [
                &json!({"new_span":{"metadata_id":span_site,"id":first,"values":{"attempt":{"u_int":1}}}}),
                &json!({"new_span":{"metadata_id":span_site,"id":next,"values":{"attempt":{"u_int":2}}}}),
                &json!({"values_recorded":{"id":next,"values":{"child_pid":{"u_int":103}}}}),
                &json!({"follows_from":{"id":next,"follows_from":first}}),
                &json!({"span_cloned":{"id":next}}),
                &json!({"span_entered":{"id":next}}),
            ]
        );
        assert_eq!(
            events[8..],
            [
                &diagnostic("before"),
                &diagnostic("after"),
                &json!({"span_exited":{"id":next}}),
                &json!({"span_dropped":{"id":next}}),
                &json!({"span_dropped":{"id":next}}),
                &json!({"span_dropped":{"id":first}}),
            ]
        );
        fs::remove_file(path).unwrap();
    }
}

#[test]
fn trace_keeps_write_then_flush_errors_after_invalid_acknowledgment() {
    // The original protocol error takes precedence over the child exit code.
    // Require an independent observation from the double after it checks EOF.
    if !chrono_test_process::run_isolated_test(
        "trace_keeps_write_then_flush_errors_after_invalid_acknowledgment",
        "CHRONO_TEST_TRACE_ACK",
        &[],
        true,
    ) {
        return;
    }
    use std::io::{self, Write};
    struct Sink(bool);
    impl Write for Sink {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            let row: Value = serde_json::from_slice(bytes).unwrap();
            assert_eq!(row["event"], "runner.output_publication_failed");
            assert_eq!(row["error"]["error"]["code"], "E_OUTPUT_PUBLISH");
            assert!(!self.0);
            self.0 = true;
            Err(io::Error::other("write before invalid acknowledgment"))
        }
        fn flush(&mut self) -> io::Result<()> {
            if self.0 {
                return Err(io::Error::from_raw_os_error(5));
            }
            Ok(())
        }
    }
    let output = chrono_harness::CliOutput {
        exit_code: 1,
        stdout: "business".into(),
        stderr: String::new(),
    };
    let mut full = &mut [][..];
    let failure = chrono_harness::publish_output(&output, &mut full, Sink(false)).unwrap_err();
    assert_eq!(failure.record().error.code, "E_OUTPUT_PUBLISH");
    let related: Vec<_> = failure.related().collect();
    assert_eq!(related.len(), 3);
    let native = |i: usize| {
        let (role, cause) = related[i];
        assert_eq!(role, "diagnostic_publication");
        assert_eq!(cause.error_node().code, "E_LOG_PROTOCOL");
        cause.source().unwrap().downcast_ref::<io::Error>().unwrap()
    };
    assert_eq!(
        native(0).to_string(),
        "missing diagnostic trace acknowledgment"
    );
    assert_eq!(native(1).to_string(), "write before invalid acknowledgment");
    assert_eq!(native(2).raw_os_error(), Some(5));
}

#[test]
fn trace_exit_disagreement_follows_the_original_writer_error() {
    use std::io::{self, Write};
    use std::os::unix::process::ExitStatusExt;
    const MESSAGE: &str = "writer failed before conflicting exit";
    struct Sink;
    impl Write for Sink {
        fn write(&mut self, _: &[u8]) -> io::Result<usize> {
            Err(io::Error::other(MESSAGE))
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
    let mut full = &mut [][..];
    let failure = chrono_harness::publish_output(&output, &mut full, Sink).unwrap_err();
    assert_eq!(failure.record().error.code, "E_OUTPUT_PUBLISH");
    let related: Vec<_> = failure.related().collect();
    assert_eq!(related.len(), 2);
    for (role, _) in &related {
        assert_eq!(*role, "diagnostic_publication");
    }
    assert_eq!(related[0].1.error_node().code, "E_LOG_IO");
    assert_eq!(related[1].1.error_node().code, "E_LOG_PROTOCOL");
    let native = |i: usize| {
        related[i]
            .1
            .source()
            .unwrap()
            .downcast_ref::<io::Error>()
            .unwrap()
            .to_string()
    };
    assert_eq!(native(0), MESSAGE);
    assert_eq!(
        native(1),
        format!(
            "diagnostics exited {}",
            std::process::ExitStatus::from_raw(0)
        )
    );
}

#[test]
fn cli_preserves_owner_failure_before_ready_and_after_business_output() {
    let fixture = tempfile::tempdir().unwrap();
    let root = fixture.path().canonicalize().unwrap();
    policy(&root, 1024);
    for (mode, diagnostic, output) in [
        ("reject", "mock policy rejected", false),
        ("finish_failure", "mock cannot finish", true),
    ] {
        fs::write(
            root.join("mock-diagnostics.json"),
            serde_json::to_vec(&json!({mode:true})).unwrap(),
        )
        .unwrap();
        let cli = Command::new(binary())
            .arg("--version")
            .current_dir(&root)
            .output()
            .unwrap();
        assert_eq!(cli.status.code(), Some(2));
        assert_eq!(!cli.stdout.is_empty(), output);
        assert_eq!(std::str::from_utf8(&cli.stderr).unwrap().trim(), diagnostic);
    }
}
#[test]
fn absent_host_adoption_leaves_argument_errors_with_the_command() {
    let fixture = tempfile::tempdir().unwrap();
    let missing = fixture.path().join("missing-host");
    let args = ["unknown-command", "--host-root", missing.to_str().unwrap()];
    let expected = chrono_harness::dispatch(&args);
    let actual = Command::new(binary())
        .args(args)
        .current_dir(fixture.path())
        .output()
        .unwrap();
    assert_eq!(actual.status.code(), Some(i32::from(expected.exit_code)));
    assert_eq!(actual.stdout, expected.stdout.as_bytes());
    assert_eq!(actual.stderr, expected.stderr.as_bytes());
    assert!(!missing.exists());
}

#[test]
fn command_stream_preserves_raw_outputs_and_checks_the_original_executable_when_requested() {
    use chrono_harness::command_stream::serve;
    for identity in [None, Some("0123456789abcdef")] {
        let mut header = serde_json::json!({"program":"tool","args":["read"],"env":{"PATH":"/tools"},"timeout_seconds":3,"output_limit_bytes":64});
        if let Some(digest) = identity {
            header["expected_sha256"] = digest.into();
        }
        let mut request = serde_json::to_vec(&header).unwrap();
        request.extend_from_slice(b"\n\0\xff");
        let mut output = Vec::new();
        serve(request.as_slice(), &mut output, |command, bytes, digest| {
            assert_eq!(command.program, "tool");
            assert_eq!(command.args, ["read"]);
            assert_eq!(command.env["PATH"], "/tools");
            assert_eq!(
                (command.timeout_seconds, command.output_limit_bytes),
                (3, 64)
            );
            assert_eq!(bytes, b"\0\xff");
            assert_eq!(digest, identity);
            Ok((17, vec![0, 255], vec![13, 10, 128]))
        })
        .unwrap();
        assert_eq!(
            output,
            b"{\"exit_code\":17,\"stdout_length\":2,\"stderr_length\":3}\n\x00\xff\r\n\x80"
        );
        output.clear();
        let error = serve(request.as_slice(), &mut output, |_, _, _| {
            Err("original process timeout".into())
        })
        .unwrap_err();
        assert_eq!(error, "original process timeout");
        assert!(output.is_empty());
    }
    let error = serve(b"{}".as_slice(), Vec::new(), |_, _, _| {
        panic!("incomplete header reached the process")
    })
    .unwrap_err();
    assert!(error.contains("JSON line"));
}

#[test]
fn command_record_requires_identity_and_preserves_the_original_after_failure() {
    use chrono_harness::command_stream::serve_record;
    use serde_json::{Value, json};
    let mut header =
        json!({"program":"decoder","args":[],"env":{},"timeout_seconds":3,"output_limit_bytes":64});
    let encode = |h: &Value| {
        let mut request = serde_json::to_vec(h).unwrap();
        request.extend_from_slice(b"\n\x00\xff");
        request
    };
    let mut output = Vec::new();
    assert!(
        serve_record(&encode(&header)[..], &mut output, |_, _, _| panic!(
            "unbound command ran"
        ))
        .unwrap_err()
        .contains("expected_sha256")
    );
    assert!(output.is_empty());
    let digest = "ab".repeat(32);
    header["expected_sha256"] = json!(digest);
    let original = json!({"argv":["decoder"], "cwd":"/work", "environment":{}, "environment_digest":"env",
        "stdin_sha256":"in", "stdout_bytes":[255], "stderr_bytes":[0], "stdout_complete":false,
        "stderr_complete":true, "stdout_sha256":"out", "stderr_sha256":"err", "failure":"timeout",
        "exit_code":137, "owned_work_joined":true,"exit_signal":9,"stdout":"�","stderr":"\0",
        "executable":"/bin/decoder","sha256":digest,"launcher_pid":45,"child_pid":46,
        "launch_original":{"selected":"decoder"}});
    serve_record(&encode(&header)[..], &mut output, |spec, input, bound| {
        assert_eq!(spec.program, "decoder");
        assert_eq!(input, [0, 255]);
        assert_eq!(bound, digest);
        serde_json::from_value(original.clone()).map_err(|e| e.to_string())
    })
    .unwrap();
    assert_eq!(serde_json::from_slice::<Value>(&output).unwrap(), original);
}

#[test]
fn public_compiler_query_preserves_owner_paths_and_rejects_missing_originals() {
    use chrono_harness::route_evidence::serve;
    use serde_json::{Value, json};
    let name = "{operation_state}/receipt.rlib";
    let argv = json!([
        "--crate-type=lib",
        "--no-cheating",
        "--no-external-by-default",
        "--num-threads",
        "2",
        "--output-json",
        "--compile",
        format!("--emit=link={name},dep-info={name}.d"),
        "src.rs",
        "-o",
        name,
        "-Zchecksum-hash-algorithm=sha256"
    ]);
    let mut output = Vec::new();
    let bind = json!({"operation":"bind","argv":argv,"directory":"bound"});
    serve(
        "compiler-output-v1",
        bind.to_string().as_bytes(),
        &mut output,
    )
    .unwrap();
    let bound: Value = serde_json::from_slice(&output).unwrap();
    assert_eq!(bound[10], "bound/receipt.rlib");
    assert_eq!(
        bound[7],
        "--emit=link=bound/receipt.rlib,dep-info=bound/receipt.rlib.d"
    );
    for (member, canonical, expected) in [
        (
            "{operation_state}/构建 output.rlib",
            true,
            Some("bound/构建 output.rlib"),
        ),
        ("{operation_state}/dir/name.rlib", true, None),
        ("{operation_state}/item.d", true, None),
        ("other/item.rlib", true, None),
        ("{operation_state}/name.rlib", false, None),
    ] {
        let mut input = argv.clone();
        input[10] = json!(member);
        input[7] = json!(format!("--emit=link={member},dep-info={member}.d"));
        if !canonical {
            input[8] = json!("");
        }
        let mut expected_args = input.clone();
        if let Some(target) = expected {
            expected_args[10] = json!(target);
            expected_args[7] = json!(format!("--emit=link={target},dep-info={target}.d"));
        }
        let query = json!({"operation":"bind","argv":input,"directory":"bound"});
        let mut reply = Vec::new();
        serve(
            "compiler-output-v1",
            query.to_string().as_bytes(),
            &mut reply,
        )
        .unwrap();
        assert_eq!(
            serde_json::from_slice::<Value>(&reply).unwrap(),
            expected_args
        );
    }
    let proof = json!({
        "verus":{"version":"fixture","commit":"fixture"},
        "verification-results":{"success":true,"verified":1,"errors":0,"encountered-error":false,
            "encountered-vir-error":false,"is-verifying-entire-crate":true}
    });
    let valid = json!({"operation":"check","contract":{"version":"fixture","commit":"fixture"},
        "stdout":serde_json::to_vec(&proof).unwrap(),"argv":bound,"exit":0,"process_failed":false,
        "dependency":{"Ok":[0,255]},"limit":2,
        "artifact":{"Ok":{"path":b"bound/receipt.rlib".to_vec(),"sha256":vec![b'a';64],"length":1}}});
    let check = |query: &Value| {
        let mut result = Vec::new();
        serve(
            "compiler-output-v1",
            query.to_string().as_bytes(),
            &mut result,
        )
        .map(|()| result)
    };
    assert_eq!(check(&valid).unwrap(), b"null");
    // Capture Verus at the process boundary. The compiler checker receives
    // exactly the mock's exit and stdout, independently of private stderr.
    for (exit, stdout, expected) in [
        (1, Vec::new(), Some("E_VERUS_RESULT: nonzero process exit")),
        (
            0,
            b"invalid".to_vec(),
            Some("E_VERUS_RESULT: missing or malformed typed report"),
        ),
        (0, serde_json::to_vec(&proof).unwrap(), None),
    ] {
        let mut request = serde_json::to_vec(&json!({"program":"verus","args":bound,
            "env":{},"timeout_seconds":10,"output_limit_bytes":4096}))
        .unwrap();
        request.push(b'\n');
        let mut response = Vec::new();
        let stderr = b"private solver startup failure";
        chrono_harness::command_stream::serve(
            request.as_slice(),
            &mut response,
            |command, input, _| {
                assert_eq!(command.program, "verus");
                assert_eq!(json!(command.args), bound);
                assert!(input.is_empty());
                Ok((exit, stdout.clone(), stderr.to_vec()))
            },
        )
        .unwrap();
        let mut frames = response.splitn(2, |byte| *byte == b'\n');
        let header: Value = serde_json::from_slice(frames.next().unwrap()).unwrap();
        let (out, err) = frames
            .next()
            .unwrap()
            .split_at(header["stdout_length"].as_u64().unwrap() as usize);
        assert_eq!(out, stdout);
        assert_eq!(err, stderr);
        assert_eq!(header["exit_code"], exit);
        let mut query = valid.clone();
        query["exit"] = header["exit_code"].clone();
        query["stdout"] = json!(out);
        assert_eq!(check(&query).err().as_deref(), expected);
    }
    let mut q = valid.clone();
    q["stdout"] = json!([0, 255]);
    q["dependency"] = Value::Null;
    q["artifact"] = Value::Null;
    assert_eq!(
        check(&q).unwrap_err(),
        "E_VERUS_RESULT: missing or malformed typed report"
    );
    q["process_failed"] = json!(true);
    assert_eq!(
        check(&q).unwrap_err(),
        "E_VERUS_RESULT: process execution failed"
    );
    q["contract"]["commit"] = json!("");
    assert_eq!(
        check(&q).unwrap_err(),
        "E_VERUS_CONTRACT: version and commit must be nonempty"
    );
    q = valid.clone();
    q["exit"] = json!(1);
    assert_eq!(
        check(&q).unwrap_err(),
        "E_VERUS_RESULT: nonzero process exit"
    );
    let mut errors = proof.clone();
    errors["verification-results"]["errors"] = json!(1);
    errors["verification-results"]["success"] = json!(false);
    q["stdout"] = json!(serde_json::to_vec(&errors).unwrap());
    assert_eq!(
        check(&q).unwrap_err(),
        "E_VERUS_RESULT: proof errors reported"
    );
    q["argv"][1] = json!("--unexpected");
    assert_eq!(
        check(&q).unwrap_err(),
        "E_VERUS_RESULT: verifier arguments rejected"
    );
    q = valid.clone();
    let mut zero = proof.clone();
    zero["verification-results"]["verified"] = json!(0);
    q["stdout"] = json!(serde_json::to_vec(&zero).unwrap());
    assert_eq!(
        check(&q).unwrap_err(),
        "E_VERUS_RESULT: incomplete, failed or mismatched verification"
    );
    q = valid.clone();
    q["dependency"] = Value::Null;
    q["artifact"] = Value::Null;
    assert_eq!(
        check(&q).unwrap_err(),
        "E_VERUS_SOURCES: missing or failed original dependency observation"
    );
    q["dependency"] = valid["dependency"].clone();
    assert_eq!(
        check(&q).unwrap_err(),
        "E_VERUS_ARTIFACT: missing or failed original library observation"
    );
    q["contract"] = Value::Null;
    q["stdout"] = json!([255]);
    q["dependency"] = Value::Null;
    assert_eq!(check(&q).unwrap(), b"null");
    let mut original = Vec::new();
    let invalid = json!({"operation":"observe","contract":{"version":"1","commit":"x"},
        "argv":[],"exit":1,"process_failed":true,"limit":128});
    serve(
        "compiler-output-v1",
        invalid.to_string().as_bytes(),
        &mut original,
    )
    .unwrap();
    let observed: Value = serde_json::from_slice(&original).unwrap();
    assert!(
        observed["dependency"]["Err"]
            .as_str()
            .unwrap()
            .contains("E_VERUS_SOURCES")
    );
    assert!(
        observed["artifact"]["Err"]
            .as_str()
            .unwrap()
            .contains("E_VERUS_ARTIFACT")
    );
    let raw = json!({"root":".","program":"missing","version_argv":[],"environment":{},"timeout_seconds":1,"output_limit_bytes":100});
    assert_eq!(
        serve("observed-tool-v1", raw.to_string().as_bytes(), Vec::new()).unwrap_err(),
        "tool resolution requires declared PATH"
    );
}

#[test]
fn failed_verification_locates_original_without_disclosing_its_streams() {
    use chrono_harness::verified_cli::completed;
    let mock = |exit, error: &str| {
        json!({
            "operation":"verify.arithmetic", "status":"error", "error":error,
            "receipt":{"process":{"exit_code":exit,"stderr":"GLIBC_2.38 private stderr",
                "stdout":"private stdout","argv":["verus","private argv"]}},
            "original":{"path":"state/operation-1/result.json"}
        })
    };
    let mut report = json!({
        "status":"error","report_path":"current.json","retained_report":"original.json",
        "tests":{"executed":[
            {"operation":"build","status":"passed"},
            mock(1,"E_VERUS_RESULT: nonzero process exit"),
            {"operation":"verify.spawn","status":"error","receipt":null,
                "error":"E_PROCESS_SPAWN: private token"},
            mock(0,"E_VERUS_RESULT: missing or malformed typed report"),
            mock(0,"E_VERUS_RESULT: verifier arguments rejected"),
            mock(0,"E_VERUS_RESULT: incomplete, failed or mismatched verification"),
            mock(1,"E_VERUS_RESULT: proof errors reported"),
            mock(2,"E_VERUS_RESULT: process execution failed"),
            mock(1,"E_VERUS_RESULT: proof errors reported\nprivate detail"),
            mock(1,"E_VERUS_RESULT: private detail")],
            "blocked":[{"operation":"package","status":"blocked","receipt":null}]}
    });
    let summary = completed(2, &report.to_string()).unwrap();
    assert!(visible_failure_pair(
        report["tests"]["executed"][1]["status"].as_str().unwrap(),
        report["tests"]["blocked"][0]["status"].as_str().unwrap(),
    ));
    assert!(summary.contains("check: error (exit 2)"));
    assert!(summary.contains("error | verify.arithmetic | exit 1 | state/operation-1/result.json"));
    assert!(summary.contains("error | verify.spawn | no process receipt | /tests/executed/2"));
    assert!(summary.contains("blocked | package | not run | /tests/blocked/0"));
    assert!(summary.contains("missing or malformed typed report"));
    assert!(summary.contains("verifier arguments rejected"));
    assert!(summary.contains("incomplete, failed or mismatched verification"));
    assert!(summary.contains(
        "exit 1 | state/operation-1/result.json | E_VERUS_RESULT: proof errors reported\n"
    ));
    assert!(summary.contains(
        "exit 2 | state/operation-1/result.json | E_VERUS_RESULT: process execution failed\n"
    ));
    assert_eq!(
        summary
            .matches("state/operation-1/result.json | see original\n")
            .count(),
        2
    );
    assert!(summary.ends_with("Original report: original.json\n"));
    assert!(!summary.contains("private"));
    assert!(!summary.contains("GLIBC"));
    assert!(!summary.contains("build"));

    report["tests"]["executed"][3]["original"]["path"] = json!("x".repeat(512));
    report["judges"] = json!([{"id":"projects","state":"completed",
        "response":{"status":"error","outputs":{"tests":report["tests"]}}}]);
    chrono_harness::full::compact_scoped_report(&mut report).unwrap();
    assert!(report.get("tests").is_none());
    let compact = completed(2, &report.to_string()).unwrap();
    assert!(compact.contains("state/operation-1/result.json"));
    let restored = chrono_harness::full::expand_scoped_report(report).unwrap();
    for (name, pointer) in [
        ("verify.spawn", "/tests/executed/2"),
        ("verify.arithmetic", "/tests/executed/3"),
        ("package", "/tests/blocked/0"),
    ] {
        assert!(compact.contains(&format!("expand-scoped-report {pointer}")));
        assert_eq!(restored.pointer(pointer).unwrap()["operation"], name);
    }
}

#[test]
fn short_rows_share_one_limit_across_sources_and_count_every_omission() {
    use chrono_harness::verified_cli::completed;
    let mut data = json!({
        "report_path":"saved", "transport_failure":"transport issue",
        "judges":[{"id":"j1", "state":"blocked", "transport_failure":"spawn", "blocked_by":["dep"]},
                  {"id":"j2", "state":"completed", "response_from_stdout":"warn"}],
        "findings":[{"code":"E_PATH","message":"a\nb","level":"error","delta_refs":["here"],"causes":[]}],
        "response":{"results":[{"id":"skip","status":"passed","cause":"ignored"},
                               {"id":"run","status":"error","cause":"bad data"}]}
    });
    let failure = json!({"operation":"x","status":"failed","original":{"path":"x\tfile"}});
    for n in [0, 6, 7, 10, 12, 13] {
        data["tests"] = json!({"executed":vec![failure.clone();n]});
        let mut expected = (0..n)
            .map(|i| {
                format!("failed | x | no process receipt | /tests/executed/{i} | see original")
            })
            .collect::<Vec<_>>();
        expected.extend(
            [
                "transport | transport issue",
                "transport | j1 | spawn",
                "blocked | j1 | dep",
                "judge | j2 | warn",
                "error | E_PATH | a b | here",
                "error | run | bad data",
            ]
            .map(str::to_owned),
        );
        let omitted = (n + 6).saturating_sub(12usize);
        expected.truncate(12);
        if omitted != 0 {
            expected.push(format!(
                "{omitted} diagnostic rows omitted; see original report."
            ));
        }
        let body = expected.join("\n");
        assert_eq!(
            completed(1, &data.to_string()).unwrap(),
            format!("check: unavailable (exit 1)\n{body}\nOriginal report: saved\n")
        );
    }
}

#[test]
fn short_fields_bound_characters_but_keep_only_exact_paths_within_the_byte_limit() {
    let limit_path = "界".repeat(80);
    let long_path = "界".repeat(81);
    let exact = "🦀".repeat(240);
    let controls = "\0\u{1f} ~\u{7f}\u{80}\u{9f}\u{a0}";
    let report = json!({
        "status": &exact,
        "report_path": "saved",
        "tests": {"executed": [
            {"status":"error","operation": &long_path,"original":{"path":&limit_path}},
            {"status":"error","operation":format!("{exact}x"),"original":{"path":&long_path}},
            {"status":"error","operation":controls,"original":{"path":"a\u{9f}b"}},
            {"status":"error","operation":"empty","original":{"path":""}}
        ]}
    });
    let actual = cli::completed(2, &report.to_string()).unwrap();
    assert_eq!(
        actual,
        format!(
            "check: {exact} (exit 2)\n\
             error | {long_path} | no process receipt | {limit_path} | see original\n\
             error | {exact}… [text omitted; see original] | no process receipt | /tests/executed/1 | see original\n\
             error |    ~   \u{a0} | no process receipt | /tests/executed/2 | see original\n\
             error | empty | no process receipt | /tests/executed/3 | see original\n\
             Original report: saved\n"
        )
    );
}

#[test]
fn many_failed_operations_keep_the_first_failure_and_a_bounded_summary() {
    let mut rows = vec![
        json!({"operation":"verify.other", "status":"failed",
        "receipt":{"process":{"exit_code":1,"stderr":"x".repeat(1024)}}});
        1000
    ];
    rows[0] = json!({"operation":"verify.first", "status":"error",
        "receipt":{"process":{"exit_code":137,"exit_signal":9}},
        "original":{"path":"x".repeat(512)}});
    let report = json!({"status":"error","report_path":"original.json",
        "tests":{"executed":rows}})
    .to_string();
    let start = std::time::Instant::now();
    let summary = chrono_harness::verified_cli::completed(2, &report).unwrap();
    eprintln!(
        "1000 operations, {} input bytes, {} summary bytes, elapsed {:?}",
        report.len(),
        summary.len(),
        start.elapsed()
    );
    assert!(summary.contains("verify.first | signal 9 | /tests/executed/0"));
    assert!(summary.contains("988 diagnostic rows omitted"));
    assert_eq!(summary.lines().count(), 15);
}

#[test]
fn proof_rows_in_the_compiler_protocol_require_the_matching_whole_crate() {
    let report = json!({
        "verus": {"version": "v", "commit": "c"},
        "verification-results": {"success": true, "verified": 1, "errors": 0,
            "encountered-error": false, "encountered-vir-error": false,
            "is-verifying-entire-crate": true}
    });
    let mut partial = report.clone();
    partial["verification-results"]["is-verifying-entire-crate"] = json!(false);
    let mut different = report.clone();
    different["verus"]["commit"] = json!("other");
    let request = json!({"operation":"proof-rows","contract":{"version":"v","commit":"c"},
        "rows":[report.to_string(), "invalid", partial.to_string(), different.to_string(), report.to_string()]});
    let mut result = Vec::new();
    chrono_harness::route_evidence::serve(
        "compiler-output-v1",
        request.to_string().as_bytes(),
        &mut result,
    )
    .unwrap();
    let rows: Value = serde_json::from_slice(&result).unwrap();
    assert_eq!(rows, json!([true, null, false, false, true]));
}

#[test]
fn compiler_originals_use_the_operation_directory_and_its_byte_limit() {
    use chrono_harness::route_evidence::serve;
    use serde_json::{Value, json};
    let root = std::env::current_dir().unwrap();
    let dir = tempfile::tempdir_in(&root).unwrap();
    let output = dir
        .path()
        .join("library.rlib")
        .strip_prefix(&root)
        .unwrap()
        .to_str()
        .unwrap()
        .to_owned();
    let args = json!([
        "--crate-type=lib",
        "--no-cheating",
        "--no-external-by-default",
        "--num-threads",
        "2",
        "--output-json",
        "--compile",
        format!("--emit=link={output},dep-info={output}.d"),
        "bounded.rs",
        "-o",
        output,
        "-Zchecksum-hash-algorithm=sha256",
    ]);
    let observe = |exit: i32, failure: Option<&str>| {
        let input = json!({"operation":"observe","contract":{"version":"fixture","commit":"fixture"},
            "argv":args,"exit":exit,"process_failed":failure.is_some(),"limit":4});
        let mut bytes = Vec::new();
        serve(
            "compiler-output-v1",
            input.to_string().as_bytes(),
            &mut bytes,
        )
        .unwrap();
        serde_json::from_slice::<Value>(&bytes).unwrap()
    };
    let dependency = |exit, failure| {
        serde_json::from_value::<Result<Vec<u8>, String>>(
            observe(exit, failure)["dependency"].clone(),
        )
        .unwrap()
    };
    let artifact = || {
        serde_json::from_value::<Result<chrono_harness::verified_verifier::CompiledArtifact, String>>(observe(0, None)["artifact"].clone()).unwrap()
    };
    assert!(dependency(0, None).is_err());
    assert!(artifact().is_err());
    std::fs::write(dir.path().join("library.rlib.d"), [0u8, 255, 1, 127]).unwrap();
    let content = vec![255u8; 65537];
    std::fs::write(dir.path().join("library.rlib"), &content).unwrap();
    assert_eq!(dependency(0, None).unwrap(), [0, 255, 1, 127]);
    let original = artifact().unwrap();
    assert_eq!(original.path, output.as_bytes());
    assert_eq!(
        original.sha256,
        b"ef9993e97e36b66b65b16a741da437aecddffa22185e176a49f8cfe9ecc7a07c"
    );
    assert_eq!(original.length, 65537);
    assert!(dependency(9, None).is_err());
    assert!(dependency(0, Some("capture failed")).is_err());
    std::fs::write(dir.path().join("library.rlib.d"), [255u8; 5]).unwrap();
    assert!(
        dependency(0, None)
            .unwrap_err()
            .contains("exceeds its bound")
    );
    std::fs::remove_file(dir.path().join("library.rlib")).unwrap();
    std::os::unix::fs::symlink("library.rlib.d", dir.path().join("library.rlib")).unwrap();
    assert!(artifact().is_err());
}

#[test]
fn observed_command_forwards_binary_streams_and_original_terminal_evidence() {
    use chrono_harness::{observed_command::serve, sha256};
    use serde_json::{Value, json};
    use std::{io::Read, time::Duration};
    let mut request=serde_json::to_vec(&json!({"command":{"program":"/tool","args":[],"env":{},"timeout_seconds":3,"output_limit_bytes":128},"expected_sha256":"expected","timeout":{"secs":0,"nanos":312}})).unwrap();
    request.extend_from_slice(b"\n\x00\xff");
    let mut output = Vec::new();
    serve(request.as_slice(),&mut output,|spec,input,expected,deadline,fwd|{
        assert_eq!((spec.program.as_str(),input,expected,deadline),("/tool",b"\0\xff".as_slice(),"expected",Duration::from_nanos(312)));
        fwd.stderr.write_all(&[0,128]).unwrap();
        fwd.stdout.write_all(&[255]).unwrap();
        serde_json::from_value(json!({"argv":["/tool"],"cwd":"/root","environment":{},"environment_digest":"env","stdin_sha256":"input","stdout_bytes":[255],"stderr_bytes":[0,128],"stdout_complete":true,"stderr_complete":false,"stdout_sha256":sha256(&[255]),"stderr_sha256":sha256(&[0,128]),"failure":"stream limit","exit_code":-1,"exit_signal":9,"stdout":"","stderr":"","executable":"/tool","sha256":"expected","launcher_pid":42,"child_pid":43})).map_err(|e|e.to_string())
    }).unwrap();
    let mut raw = output.as_slice();
    let mut next = |tag: u8| {
        let mut header = [0; 9];
        raw.read_exact(&mut header).unwrap();
        assert_eq!(header[0], tag);
        let mut bytes = vec![0; u64::from_be_bytes(header[1..].try_into().unwrap()) as usize];
        raw.read_exact(&mut bytes).unwrap();
        bytes
    };
    assert_eq!(next(b'E'), [0, 128]);
    assert_eq!(next(b'O'), [255]);
    let result: Value = serde_json::from_slice(&next(b'T')).unwrap();
    assert_eq!(
        (
            result["launcher_pid"].as_u64(),
            result["child_pid"].as_u64()
        ),
        (Some(42), Some(43))
    );
    assert_eq!(result["failure"], "stream limit");
    assert_eq!(result["stderr_complete"], false);
    assert_eq!(result["exit_signal"], 9);
    assert_eq!(result["stdout_sha256"], sha256(&[255]));
    assert_eq!(result["stdout_size"], 1);
    assert_eq!(result["stderr_size"], 2);
    assert!(raw.is_empty());
    output.clear();
    let result = serve(request.as_slice(), &mut output, |_, _, _, _, _| {
        Err("prelaunch error".into())
    });
    assert_eq!(result, Err("prelaunch error".into()));
    assert!(output.is_empty());
    let oversized = b"{\"command\":{\"program\":\"/tool\",\"timeout_seconds\":1,\"output_limit_bytes\":1},\"expected_sha256\":\"d\",\"timeout\":{\"secs\":1,\"nanos\":1}}\n";
    let unread = [&oversized[..], b"untouched"].concat();
    let mut input = unread.as_slice();
    let result = serve(&mut input, &mut output, |_, _, _, _, _| {
        panic!("out-of-bounds command reached the launcher")
    });
    assert!(result.unwrap_err().contains("timeout exceeds"));
    assert_eq!(input, b"untouched");
    assert!(output.is_empty());
}

#[test]
fn declaration_query_checks_roots_and_preserves_reference_path_order() {
    use chrono_harness::route_evidence::serve;
    use serde_json::{Value, json};

    let file = json!({"path":"pkg/a.rs","verification":{"role":"program","roots":[{"path":"root.rs","operation":"verify"}]}});
    let query = |files: Value, operations: Value| {
        let input = json!({"operation":"source-declarations","files":files,"operations":operations,
            "reference_paths":["pkg/a.rs","./a.rs","two//parts","real"]});
        let mut output = Vec::new();
        serve(
            "compiler-output-v1",
            input.to_string().as_bytes(),
            &mut output,
        )?;
        serde_json::from_slice::<Vec<bool>>(&output).map_err(|e| e.to_string())
    };
    assert_eq!(
        query(json!([file]), json!(["verify"])).unwrap(),
        vec![true, false, false, true]
    );
    assert!(
        query(json!([file]), json!([]))
            .unwrap_err()
            .contains("pkg/a.rs: E_VERUS_COVERAGE: proof root operation is not registered")
    );
    let mut invalid = file.clone();
    invalid["verification"]["roots"][0]["path"] = json!("./root.rs");
    assert!(
        query(json!([invalid]), json!(["verify"]))
            .unwrap_err()
            .contains("pkg/a.rs: E_VERUS_COVERAGE: invalid file proof declaration")
    );
    let mut unregistered = file.clone();
    unregistered["path"] = json!("second.rs");
    unregistered["verification"]["roots"][0]["operation"] = json!("absent");
    invalid["path"] = json!("invalid.rs");
    invalid["verification"]["roots"][0]["operation"] = json!("also-absent");
    assert_eq!(
        query(json!([file, unregistered, invalid]), json!(["verify"])).unwrap_err(),
        "second.rs: E_VERUS_COVERAGE: proof root operation is not registered"
    );
    assert_eq!(
        query(json!([file, invalid, unregistered]), json!(["verify"])).unwrap_err(),
        "invalid.rs: E_VERUS_COVERAGE: invalid file proof declaration"
    );
    assert_eq!(
        query(json!([file, file]), json!(["verify"])).unwrap(),
        [true, false, false, true]
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn cli_logs_only_under_the_first_complete_host_root() {
    use std::process::Stdio;

    let workspace = tempfile::tempdir().unwrap();
    let cwd = workspace.path().canonicalize().unwrap();
    let first = cwd.join("first");
    let second = cwd.join("second");
    for root in [&first, &second, &cwd] {
        policy(root, 1024);
        fs::write(root.join("mock-diagnostics.json"), br#"{"record":true}"#).unwrap();
    }
    for (args, expected_root) in [
        (
            vec!["unknown", "--host-root", "first", "--host-root", "second"],
            &first,
        ),
        (
            vec!["unknown", "--host-root", "second", "--host-root"],
            &second,
        ),
        (vec!["unknown", "--host-root"], &cwd),
    ] {
        let expected = chrono_harness::dispatch(&args);
        let child = Command::new(binary())
            .args(args)
            .current_dir(&cwd)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let pid = child.id();
        let actual = child.wait_with_output().unwrap();
        assert_eq!(actual.status.code(), Some(2));
        assert_eq!(actual.stdout, expected.stdout.as_bytes());
        assert_eq!(actual.stderr, expected.stderr.as_bytes());
        for root in [&first, &second, &cwd] {
            let records = root.join("mock-diagnostics.jsonl");
            assert_eq!(records.exists(), root == expected_root, "{root:?}");
            if root == expected_root {
                let lines = fs::read_to_string(&records).unwrap();
                let rows: Vec<Value> = lines
                    .lines()
                    .map(|l| serde_json::from_str(l).unwrap())
                    .collect();
                assert_eq!(
                    rows[0],
                    json!({"start":{"name":"chrono-harness","operation":"unknown","pid":pid}})
                );
                assert_eq!(rows.last(), Some(&json!({"exit_code":2})));
                assert!(lines.contains("cli.diagnostic"));
                fs::remove_file(records).unwrap();
            }
        }
    }
}

#[cfg(all(unix, not(verus_keep_ghost)))]
#[test]
fn cli_invalid_argument_logs_exact_bytes_before_business_without_a_policy() {
    use std::os::unix::ffi::OsStringExt;
    use std::process::Stdio;

    for (args, index, name) in [
        (
            vec!["--version", "--host-root", "first", "--host-root", "last"],
            6,
            "--version",
        ),
        (vec![], 1, ""),
    ] {
        let workspace = tempfile::tempdir().unwrap();
        let cwd = workspace.path().canonicalize().unwrap();
        let first = cwd.join("first");
        fs::create_dir(&first).unwrap();
        let selected = if args.is_empty() { &cwd } else { &first };
        fs::write(
            selected.join("mock-diagnostics.json"),
            br#"{"record":true}"#,
        )
        .unwrap();
        let bytes = vec![0x61, 0xff, 0x80, 0x62];
        let child = Command::new(binary())
            .args(args)
            .arg(std::ffi::OsString::from_vec(bytes.clone()))
            .arg(std::ffi::OsString::from_vec(vec![0xfe]))
            .current_dir(&cwd)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let pid = child.id();
        let actual = child.wait_with_output().unwrap();
        assert_eq!(actual.status.code(), Some(2));
        assert!(actual.stdout.is_empty());
        let error: Value = serde_json::from_slice(&actual.stderr).unwrap();
        assert_eq!(error["event"], "cli.invalid_argument");
        assert_eq!(
            error["error"]["error"]["context"],
            json!({"argv_index":index,"argument_index":index-1,"argument_bytes":bytes})
        );
        let lines = fs::read_to_string(selected.join("mock-diagnostics.jsonl")).unwrap();
        let rows: Vec<Value> = lines
            .lines()
            .map(|l| serde_json::from_str(l).unwrap())
            .collect();
        assert_eq!(
            rows,
            [
                json!({"start":{"name":"chrono-harness","operation":name,"pid":pid}}),
                json!({"invalid_argument":{"argv_index":index,"bytes":bytes}}),
                json!({"exit_code":2}),
            ]
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn cli_requires_the_exact_ready_object_before_work() {
    for reply in [
        json!({"ready":true,"extra":1}),
        json!({"ready":false}),
        json!({"ready":1}),
        json!(true),
    ] {
        let fixture = tempfile::tempdir().unwrap();
        let root = fixture.path().canonicalize().unwrap();
        policy(&root, 1024);
        fs::write(
            root.join("mock-diagnostics.json"),
            json!({"record":true,"reply":reply}).to_string(),
        )
        .unwrap();
        let actual = Command::new(binary())
            .arg("--version")
            .current_dir(&root)
            .output()
            .unwrap();
        assert!(actual.stdout.is_empty(), "{reply}");
        assert_eq!(actual.status.code(), Some(2));
        assert_eq!(
            actual.stderr,
            b"chrono-diagnostics: invalid diagnostics ready reply\n"
        );
        let line = fs::read(root.join("mock-diagnostics.jsonl")).unwrap();
        let start: Value = serde_json::from_slice(&line).unwrap();
        assert_eq!(start["start"]["operation"], "--version");
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn cli_reports_a_conflicting_child_exit_after_publishing_the_business_result() {
    let fixture = tempfile::tempdir().unwrap();
    let root = fixture.path().canonicalize().unwrap();
    policy(&root, 1024);
    fs::write(
        root.join("mock-diagnostics.json"),
        br#"{"record":true,"status":37}"#,
    )
    .unwrap();
    let actual = Command::new(binary())
        .arg("--version")
        .current_dir(&root)
        .output()
        .unwrap();
    let expected = chrono_harness::dispatch(&["--version"]);
    assert_eq!(expected.exit_code, 0);
    assert_eq!(actual.stdout, expected.stdout.as_bytes());
    assert_eq!(actual.status.code(), Some(2));
    assert_eq!(
        actual.stderr,
        b"chrono-diagnostics: diagnostics exited exit status: 37 after business exit 0\n"
    );
    let lines = fs::read_to_string(root.join("mock-diagnostics.jsonl")).unwrap();
    assert_eq!(
        serde_json::from_str::<Value>(lines.lines().last().unwrap()).unwrap(),
        json!({"exit_code":0})
    );
}
