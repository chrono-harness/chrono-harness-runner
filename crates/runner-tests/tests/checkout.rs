#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use std::os::unix::fs::PermissionsExt;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
// One reply per request, including errors. An extra valid frame is still a failure.
fn reply_sequence<T,E>(rows: &Vec<Result<T,E>>, success: &[bool]) -> (matches: bool)
    ensures matches == (rows.len() == success.len() &&
        forall|i:int| 0 <= i < rows.len() ==> (rows[i] is Ok) == success[i]),
{
    if rows.len() != success.len() { return false; }
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(), rows.len() == success.len(),
            forall|k:int| 0 <= k < i ==> (rows[k] is Ok) == success[k],
        decreases rows.len() - i,
    {
        if rows[i].is_ok() != success[i] { return false; }
        i += 1;
    }
    true
}
}

#[cfg(not(verus_keep_ghost))]
fn replies(output: &[u8], success: &[bool]) -> Vec<Result<serde_json::Value, String>> {
    let rows = std::str::from_utf8(output)
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    assert!(reply_sequence(&rows, success), "{rows:?}");
    rows
}

#[cfg(not(verus_keep_ghost))]
fn payload() -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    git(dir.path(), &["init", "-q"]);
    fs::write(dir.path().join("payload"), b"canonical\n").unwrap();
    dir
}

#[test]
fn raw_checkout_rejects_mode_hidden_by_local_git_configuration() {
    if !git_fixture::isolated(
        "checkout::raw_checkout_rejects_mode_hidden_by_local_git_configuration",
    ) {
        return;
    }
    let dir = payload();
    let root = dir.path();
    let candidate = commit(root);
    git(root, &["config", "core.filemode", "false"]);
    fs::set_permissions(root.join("payload"), fs::Permissions::from_mode(0o755)).unwrap();
    assert!(git(root, &["diff", "--name-only", &candidate, "--"]).is_empty());
    let observed = facts::checkout(root, &candidate).unwrap();
    assert!(observed.tracked.contains(&"payload".into()), "{observed:?}");
}

#[test]
fn raw_checkout_rejects_bytes_hidden_by_clean_filter_without_running_filter() {
    if !git_fixture::isolated(
        "checkout::raw_checkout_rejects_bytes_hidden_by_clean_filter_without_running_filter",
    ) {
        return;
    }
    let dir = payload();
    let root = dir.path();
    fs::write(root.join(".gitattributes"), "payload filter=hide\n").unwrap();
    let filter = env!("CARGO_BIN_EXE_chrono-test-cli-child");
    let quote = |value: &str| format!("'{}'", value.replace('\'', "'\\''"));
    git(
        root,
        &[
            "config",
            "filter.hide.clean",
            &format!("{} filter-clean", quote(filter)),
        ],
    );
    let candidate = commit(root);
    fs::write(root.join("payload"), b"uncommitted actual bytes\0\xff").unwrap();
    assert!(git(root, &["diff", "--name-only", &candidate, "--"]).is_empty());
    // A snapshot check must not delegate byte identity to a clean filter.
    git(
        root,
        &[
            "config",
            "filter.hide.clean",
            &format!("{} filter-fail", quote(filter)),
        ],
    );
    git(root, &["config", "filter.hide.required", "true"]);
    let observed = facts::checkout(root, &candidate)
        .expect("raw facts must not run the configured clean filter");
    assert!(observed.tracked.contains(&"payload".into()), "{observed:?}");
}

#[test]
fn raw_checkout_rejects_line_endings_hidden_by_git_conversion() {
    if !git_fixture::isolated(
        "checkout::raw_checkout_rejects_line_endings_hidden_by_git_conversion",
    ) {
        return;
    }
    let dir = payload();
    let root = dir.path();
    fs::write(root.join(".gitattributes"), "payload text\n").unwrap();
    let candidate = commit(root);
    fs::write(root.join("payload"), b"canonical\r\n").unwrap();
    assert!(git(root, &["diff", "--name-only", &candidate, "--"]).is_empty());
    let observed = facts::checkout(root, &candidate).unwrap();
    assert!(observed.tracked.contains(&"payload".into()), "{observed:?}");
}

#[test]
fn raw_checkout_checks_symlinks_types_and_literal_parent_paths() {
    if !git_fixture::isolated(
        "checkout::raw_checkout_checks_symlinks_types_and_literal_parent_paths",
    ) {
        return;
    }
    use std::os::unix::fs::symlink;
    let dir = payload();
    let root = dir.path();
    fs::create_dir(root.join("parent")).unwrap();
    fs::write(root.join("parent/file"), b"contents\0\xff").unwrap();
    symlink("missing target", root.join("alias")).unwrap();
    let candidate = commit(root);
    assert!(
        facts::checkout(root, &candidate)
            .unwrap()
            .tracked
            .is_empty()
    );
    fs::remove_file(root.join("alias")).unwrap();
    fs::write(root.join("alias"), "missing target").unwrap();
    git(root, &["config", "core.symlinks", "false"]);
    assert!(git(root, &["diff", "--name-only", &candidate, "--"]).is_empty());
    assert!(
        facts::checkout(root, &candidate)
            .unwrap()
            .tracked
            .contains(&"alias".into())
    );
    fs::rename(root.join("parent"), root.join("elsewhere")).unwrap();
    symlink("elsewhere", root.join("parent")).unwrap();
    fs::remove_file(root.join("payload")).unwrap();
    fs::create_dir(root.join("payload")).unwrap();
    let observed = facts::checkout(root, &candidate).unwrap();
    for name in ["alias", "parent/file", "payload"] {
        assert!(observed.tracked.contains(&name.into()), "{observed:?}");
    }
}

#[test]
fn raw_checkout_supports_sha256_and_keeps_index_changes_separate() {
    if !git_fixture::isolated(
        "checkout::raw_checkout_supports_sha256_and_keeps_index_changes_separate",
    ) {
        return;
    }
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    git(root, &["init", "-q", "--object-format=sha256"]);
    let bytes = vec![0xabu8; 1024 * 1024 + 13];
    fs::write(root.join("payload"), &bytes).unwrap();
    let candidate = commit(root);
    assert_eq!(candidate.len(), 64);
    assert!(
        facts::checkout(root, &candidate)
            .unwrap()
            .tracked
            .is_empty()
    );
    fs::write(root.join("payload"), b"staged replacement").unwrap();
    git(root, &["add", "payload"]);
    fs::write(root.join("payload"), &bytes).unwrap();
    assert_eq!(
        facts::checkout(root, &candidate).unwrap().tracked,
        vec!["payload"]
    );
    git(root, &["reset", "--mixed", &candidate]);
    fs::remove_file(root.join("payload")).unwrap();
    assert_eq!(
        facts::checkout(root, &candidate).unwrap().tracked,
        vec!["payload"]
    );
}

#[test]
fn git_facts_session_rejects_invalid_open_and_incomplete_frames() {
    use chrono_harness::git_facts_session::serve;
    let root = std::path::Path::new(".");
    let invalid =
        b"{\"mode\":\"config\",\"config\":\"c\",\"base\":\"dev\",\"candidate\":\"main\"}\n";
    let mut stdout = Vec::new();
    serve(root, invalid.as_slice(), &mut stdout).unwrap();
    replies(&stdout, &[false]);
    assert!(
        serve(root, invalid[..invalid.len() - 1].as_ref(), Vec::new())
            .unwrap_err()
            .contains("frame")
    );
}

#[test]
fn history_sessions_reject_symbolic_inputs_and_endpoints_without_invoking_git() {
    let input = concat!(
        "{\"mode\":\"history\"}\n",
        "{\"op\":\"ancestors\",\"commit\":\"dev\"}\n",
        "{\"op\":\"verify-commit\",\"commit\":\"HEAD\"}\n",
        "{\"op\":\"registry-snapshot\",\"endpoint\":\"candidate\"}\n",
        "{\"op\":\"observation\"}\n"
    );
    let mut output = Vec::new();
    chrono_harness::git_facts_session::serve(
        std::path::Path::new("."),
        input.as_bytes(),
        &mut output,
    )
    .unwrap();
    let replies = replies(&output, &[true, false, false, false, true]);
    assert_eq!(replies[0], Ok(serde_json::json!({"bound":false})));
    assert!(
        replies[3]
            .as_ref()
            .unwrap_err()
            .contains("no configured history endpoints")
    );
    assert_eq!(replies[4], Ok(serde_json::Value::Null));
}

#[test]
fn evidence_frames_keep_original_decoding_and_transport_limits() {
    let input = concat!(
        "{\"operation\":\"decode-json\",\"text\":\"{\\\"a\\\":1,\\\"a\\\":2}\"}\n",
        "{\"operation\":\"report-transport-bytes\",\"report\":{\"judges\":[{\"process\":{\"encoding\":\"chrono-retained-process/v2\",\"stdout_length\":7,\"stderr_length\":2}}]},\"metadata_bytes\":17}\n",
        "{\"operation\":\"expand-record\",\"record\":{\"process\":{\"encoding\":\"chrono-retained-process/v2\",\"stdout_zlib_hex\":\"00\",\"stdout_length\":12}}}\n"
    );
    let mut output = Vec::new();
    chrono_harness::judge_evidence::serve(input.as_bytes(), &mut output).unwrap();
    let transport = replies(&output, &[false, true, false]);
    assert_eq!(transport[1], Ok(serde_json::json!(26)));
    assert_eq!(
        transport[0].as_ref().unwrap_err(),
        "duplicate JSON member a at line 1 column 10"
    );
    let mut output = Vec::new();
    let frames = concat!(
        "{\"operation\":\"decode-json\",\"text\":\"true false\"}\n",
        "{\"operation\":\"decode-json\",\"text\":\"[{\\\"a at line b\\\":0,\\\"a at line b\\\":1}] 2\"}\n",
        "{\"operation\":\"decode-json\",\"text\":\"[1,true] \\t\"}\n"
    );
    chrono_harness::judge_evidence::serve(frames.as_bytes(), &mut output).unwrap();
    let decoded = replies(&output, &[false, false, true]);
    assert_eq!(
        decoded[0].as_ref().unwrap_err(),
        "trailing characters at line 1 column 6"
    );
    assert_eq!(
        decoded[1].as_ref().unwrap_err(),
        "duplicate JSON member a at line b at line 1 column 31"
    );
    assert_eq!(decoded[2], Ok(json!([1, true])));
    assert_eq!(
        chrono_harness::json(br#"{"a":1,"a":]}"#).unwrap_err(),
        "duplicate JSON member a at line 1 column 10"
    );
    let fields = [("a at line b", 0), ("a at line b", 1)];
    let map =
        serde::de::value::MapDeserializer::<_, serde::de::value::Error>::new(fields.into_iter());
    assert_eq!(
        chrono_harness::strict_json_value(map)
            .unwrap_err()
            .to_string(),
        "duplicate JSON member a at line b"
    );
    assert_eq!(
        chrono_harness::decode::<Vec<u64>>(b"[8,3] ").unwrap(),
        [8, 3]
    );
    assert_eq!(
        chrono_harness::decode::<Vec<u64>>(b"true false").unwrap_err(),
        "trailing characters at line 1 column 6"
    );
    assert!(
        chrono_harness::decode::<Vec<u64>>(b"true")
            .unwrap_err()
            .contains("expected a sequence")
    );
    let mut output = Vec::new();
    let query = concat!(
        "{\"operation\":\"validate-schedule\",\"bindings\":[]}\n",
        "{\"operation\":\"full-execution-units\",\"profile\":{}}\n",
        "{\"operation\":\"full-execution-units\",\"profile\":{\"schema_version\":4,\"execution_units\":{}}}\n"
    );
    chrono_harness::judge_evidence::serve(query.as_bytes(), &mut output).unwrap();
    let replies = replies(&output, &[false, true, false]);
    assert!(
        replies[0]
            .as_ref()
            .unwrap_err()
            .contains("no configured judges")
    );
    assert_eq!(replies[1], Ok(serde_json::Value::Null));
    assert!(chrono_harness::judge_evidence::serve(b"{}".as_slice(), Vec::new()).is_err());
}

#[test]
fn registration_queries_bind_fixed_documents_and_keep_collection_and_environment_errors() {
    use serde_json::json;
    let entry = ".chrono-harness/config.json";
    let mut input = Vec::new();
    let definition = json!({
        "schema_version": 4,
        "environment": {"credential_environment": ["CI_TOKEN"], "inherit": ["CI_TOKEN"]}
    });
    for query in [
        json!({"operation":"registry-identity","entry":entry,"documents":{(entry):{"schema_version":1}}}),
        json!({"operation":"registry-identity","entry":entry,"documents":{}}),
        json!({"operation":"report-paths","profile":{"execution_units":{"units":{},"report_path":".chrono-harness/state/context.json"}}}),
        json!({"operation":"validate-git-declaration","config":{"schema_version":3}}),
        json!({"operation":"validate-preparation-declaration","config":{"schema_version":4}}),
        json!({"operation":"credential-environment","config":definition}),
    ] {
        serde_json::to_writer(&mut input, &query).unwrap();
        input.push(b'\n');
    }
    let mut output = Vec::new();
    chrono_harness::judge_evidence::serve(input.as_slice(), &mut output).unwrap();
    let rows = replies(&output, &[true, false, false, false, false, true]);
    assert_eq!(
        rows[0],
        Ok(json!({"entry_path":entry,"effective_path":entry,"selection":null}))
    );
    assert!(
        rows[1]
            .as_ref()
            .unwrap_err()
            .contains("missing configuration entry")
    );
    assert_eq!(rows[5], Ok(json!(["CI_TOKEN"])));
}

#[test]
fn scoped_git_endpoints_validate_collection_inputs_before_running_git() {
    use serde_json::{Value, json};
    fn exchange(requests: &[Value], success: &[bool]) -> Vec<Result<Value, String>> {
        let mut frames = Vec::new();
        for request in requests {
            serde_json::to_writer(&mut frames, request).unwrap();
            frames.push(b'\n');
        }
        let mut output = Vec::new();
        chrono_harness::git_facts_session::serve(
            std::path::Path::new("."),
            frames.as_slice(),
            &mut output,
        )
        .unwrap();
        replies(&output, success)
    }
    let candidate = "a".repeat(40);
    let results = exchange(
        &[
            json!({"mode":"scoped","config":null,"base":null,"candidate":candidate}),
            json!({"op":"tree-entries","endpoint":"base"}),
            json!({"op":"registry-at","endpoint":"candidate","config":"../outside"}),
            json!({"op":"blob-batch","endpoint":"candidate","paths":["../outside"]}),
            json!({"op":"blob-batch","endpoint":"base","paths":[]}),
            json!({"op":"observation"}),
        ],
        &[true, false, false, false, false, true],
    );
    assert_eq!(results[0], Ok(json!({"bound":false})));
    assert!(
        results[1]
            .as_ref()
            .unwrap_err()
            .contains("no base endpoint")
    );
    assert!(
        results[4]
            .as_ref()
            .unwrap_err()
            .contains("no base endpoint")
    );
    assert_eq!(results[5], Ok(Value::Null));
    exchange(
        &[
            json!({"mode":"prepared-collection","config":"c","base":candidate,"candidate":candidate,"context":"c","scope":{"kind":"unit","unit":"test"},"judge":"ci"}),
        ],
        &[false],
    );
}
