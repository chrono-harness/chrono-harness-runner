#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
// One version, two commit/tree identities, one policy, two batch receipts,
// and one directory inventory. A platform selector adds its own policy read.
fn verified_registry_processes(selector: bool) -> (count: usize)
    ensures count == 1 + 2 + 1 + 2 + 1 + (if selector { 1int } else { 0int }),
{
    if selector { 8 } else { 7 }
}

// Unverified endpoints reacquire the policy, its four registries and the tree.
fn uncached_registry_reads() -> (count: usize)
    ensures count == 1 + 4 + 1,
{
    6
}
}

#[cfg(test)]
#[path = "support/git_fixture.rs"]
mod git_fixture;
#[cfg(test)]
#[path = "support/native_executable.rs"]
mod native_executable;

#[cfg(test)]
use chrono_harness::{facts::Reader, sha256};
#[cfg(test)]
use serde_json::{Value, json};
#[cfg(test)]
use std::{fs, path::PathBuf, process::Command};

#[cfg(test)]
struct Host {
    _temporary: tempfile::TempDir,
    root: PathBuf,
    tool: PathBuf,
    config: Value,
}
#[cfg(test)]
impl Host {
    fn new(mut case: Value) -> Self {
        let temporary = tempfile::Builder::new()
            .prefix("Git inputs λ ")
            .tempdir_in(
                std::path::Path::new(env!("CARGO_BIN_EXE_chrono-test-git-input"))
                    .parent()
                    .unwrap(),
            )
            .unwrap();
        fs::create_dir(temporary.path().join("host")).unwrap();
        fs::create_dir(temporary.path().join("tools")).unwrap();
        let root = fs::canonicalize(temporary.path().join("host")).unwrap();
        let tools = fs::canonicalize(temporary.path().join("tools")).unwrap();
        let tool = tools.join("git-wrapper");
        fs::create_dir(root.join(".chrono-harness")).unwrap();
        let git = chrono_harness::resolve_program(&root, "git", None).unwrap();
        let result = Command::new(&git)
            .args(["init", "--quiet"])
            .current_dir(&root)
            .output()
            .unwrap();
        assert!(result.status.success());
        native_executable::install(env!("CARGO_BIN_EXE_chrono-test-git-input"), &tool).unwrap();
        case["root"] = json!(root);
        fs::write(
            tools.join("git-case.json"),
            serde_json::to_vec(&case).unwrap(),
        )
        .unwrap();
        let config = json!({
            "schema_version":5,
            "facts_git":{"tool":"git","input":"git-binary","guard":{
                "schema":"chrono-git-inputs/v1","inputs":["git-config","no-extra-config"]}},
            "tools":[{"id":"git","program":"git-wrapper","resolution":"PATH-once",
                "version_argv":["--version"]}],
            "environment":{"inherit":[],"values":{"PATH":tools,"GIT_CONFIG_NOSYSTEM":"1","GIT_CONFIG_GLOBAL":"/dev/null"},
                "inputs":[{"id":"git-binary","location":tool,"presence":"present"},
                    {"id":"git-config","location":".git/config","presence":"present"},
                    {"id":"no-extra-config","location":".git/config.worktree","presence":"absent"}]},
            "protocol":{"timeout_seconds":30,"stdout_limit_bytes":1048576}
        });
        Self {
            _temporary: temporary,
            root,
            tool,
            config,
        }
    }
    fn save(&self) {
        fs::write(
            self.root.join(".chrono-harness/config.json"),
            serde_json::to_vec(&self.config).unwrap(),
        )
        .unwrap();
    }
    fn open(&self) -> Result<Reader, chrono_harness::facts::OpenFailure> {
        self.save();
        Reader::for_config_observed(&self.root, ".chrono-harness/config.json")
    }
}

// Byte assertions consume the codec through the actual public decoder.
#[cfg(test)]
fn expanded_observation(reader: &Reader) -> Value {
    let mut observed = reader.observation();
    for process in observed["processes"].as_array_mut().unwrap() {
        *process = chrono_harness::full::expand_process(process).unwrap();
    }
    observed
}

#[test]
fn command_boundary_fixture_preserves_git_wire_bytes_and_rejects_unknown_commands() {
    if !git_fixture::isolated(
        "command_boundary_fixture_preserves_git_wire_bytes_and_rejects_unknown_commands",
    ) {
        return;
    }
    let case: Value = serde_json::from_slice(include_bytes!("fixtures/git-command.json")).unwrap();
    let bytes: Vec<u8> = serde_json::from_value(case["bytes"].clone()).unwrap();
    let h = Host::new(json!({"mode":"repository"}));
    fs::write(h.root.join("payload"), &bytes).unwrap();
    let oid = commit(&h);
    let mut spec = chrono_harness::CommandSpec {
        program: git_fixture::program().to_str().unwrap().into(),
        args: vec!["cat-file".into(), "--batch-check".into(), "-z".into()],
        env: Default::default(),
        timeout_seconds: 30,
        output_limit_bytes: 4096,
    };
    let digest = sha256(&fs::read(&spec.program).unwrap());
    let input = format!("{oid}:payload\0");
    let metadata =
        chrono_harness::run_process_observed(&h.root, &spec, input.as_bytes(), &digest).unwrap();
    assert_eq!(metadata.exit_code, 0);
    assert!(metadata.failure.is_none());
    assert_eq!(
        metadata.stdout_bytes,
        case["metadata"].as_str().unwrap().as_bytes()
    );
    assert!(metadata.stderr_bytes.is_empty());
    assert_eq!(metadata.stdin_sha256, sha256(input.as_bytes()));
    assert_eq!(&metadata.argv[1..], spec.args);
    spec.args = vec![
        "cat-file".into(),
        "blob".into(),
        case["blob_oid"].as_str().unwrap().into(),
    ];
    let blob = chrono_harness::run_process_observed(&h.root, &spec, &[], &digest).unwrap();
    assert_eq!(blob.exit_code, 0);
    assert_eq!(blob.stdout_bytes, bytes);
    spec.args = serde_json::from_value(case["unknown_argv"].clone()).unwrap();
    let unknown = chrono_harness::run_process_observed(&h.root, &spec, &[], &digest).unwrap();
    assert_eq!(
        unknown.exit_code,
        case["unknown_exit"].as_i64().unwrap() as i32
    );
    assert!(unknown.stdout_bytes.is_empty());
    assert!(unknown.stderr.contains("unhandled Git fixture command"));
    assert_eq!(&unknown.argv[1..], spec.args);
}

// 新 scoped 绑定只在命令边界模拟 Git，不初始化仓库或委托真实 Git。
#[cfg(test)]
fn observed_host() -> Host {
    let temporary = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(temporary.path()).unwrap();
    fs::create_dir(root.join(".chrono-harness")).unwrap();
    let tools = root.join("tools");
    fs::create_dir(&tools).unwrap();
    let tool = tools.join("git-wrapper");
    native_executable::install(env!("CARGO_BIN_EXE_chrono-test-git-input"), &tool).unwrap();
    fs::write(
        tools.join("git-case.json"),
        serde_json::to_vec(&json!({"root":root,"mode":"fixed-response",
            "stdout":"git mock observed\n","stderr":"","exit_code":0}))
        .unwrap(),
    )
    .unwrap();
    let config = json!({
        "schema_version":5,"facts_git":{"tool":"git"},
        "tools":[{"id":"git","program":"git-wrapper","resolution":"PATH-once",
            "version_argv":["--version"]}],
        "environment":{"inherit":[],"values":{"PATH":tools},"inputs":[]},
        "protocol":{"timeout_seconds":30,"stdout_limit_bytes":1048576}
    });
    Host {
        _temporary: temporary,
        root,
        tool,
        config,
    }
}

#[test]
fn shallow_boundary_observations_keep_each_reply_from_its_original_read() {
    use std::io::{BufRead, BufReader, Write};
    use std::os::unix::net::UnixStream;

    let host = observed_host();
    host.save();
    let path = host.root.join("git mock observed");
    let (client, server) = UnixStream::pair().unwrap();
    let root = host.root.clone();
    let worker = std::thread::spawn(move || {
        let input = BufReader::new(server.try_clone().unwrap());
        chrono_harness::git_facts_session::serve(&root, input, server).unwrap();
    });
    let mut replies = BufReader::new(client.try_clone().unwrap());
    let mut requests = client;
    let mut exchange = |op: Value| {
        writeln!(requests, "{op}").unwrap();
        let mut line = String::new();
        replies.read_line(&mut line).unwrap();
        serde_json::from_str::<Value>(&line).unwrap()
    };
    let oid = "a".repeat(40);
    let header =
        json!({"mode":"config","config":".chrono-harness/config.json","base":oid,"candidate":oid});
    assert_eq!(exchange(header), json!({"Ok":{"bound":true}}));
    assert!(
        exchange(json!({"op":"observation"}))["Ok"]
            .get("shallow_reads")
            .is_none()
    );

    let op = json!({"op":"shallow-boundaries"});
    let mut expected = Vec::new();
    for (state, contents, boundaries) in [
        ("absent", None, json!([])),
        ("present", Some(String::new()), json!([])),
        (
            "present",
            Some(format!("{oid}\n{oid}\n")),
            json!([oid, oid]),
        ),
    ] {
        if let Some(text) = contents {
            fs::write(&path, text).unwrap();
        }
        let reply = exchange(op.clone());
        assert_eq!(reply, json!({"Ok":boundaries}));
        expected.push(json!({"path":path,"state":state,"response":reply}));
    }
    fs::write(&path, [0xff]).unwrap();
    let failed = exchange(op);
    assert!(
        failed["Err"]
            .as_str()
            .unwrap()
            .starts_with("E_HISTORY_MISSING:")
    );
    expected.push(json!({"path":path,"state":"error","response":failed}));
    fs::remove_file(&path).unwrap();
    let observed = exchange(json!({"op":"observation"}));
    assert_eq!(observed["Ok"]["shallow_reads"], json!(expected));
    requests.shutdown(std::net::Shutdown::Write).unwrap();
    worker.join().unwrap();
}

#[test]
fn event_session_runs_the_selected_git_with_exact_revision_and_fetch_arguments() {
    let host = observed_host();
    host.save();
    let commit = "a".repeat(40);
    let mut frames = Vec::new();
    for request in [
        json!({"mode":"config","config":".chrono-harness/config.json","base":commit,"candidate":commit,"observe_failure":true}),
        json!({"op":"head"}),
        json!({"op":"check-reference","reference":"refs/heads/dev"}),
        json!({"op":"remote-reference","reference":"refs/heads/dev"}),
        json!({"op":"fetch-commit","commit":commit,"shallow":true}),
        json!({"op":"fetch-commit","commit":commit,"shallow":false}),
        json!({"op":"show-text","commit":commit,"path":"config.json"}),
        json!({"op":"resolve-commit","commit":commit}),
        json!({"op":"fetch-commit","commit":"HEAD","shallow":false}),
        json!({"op":"show-text","commit":commit,"path":"../outside"}),
        json!({"op":"observation"}),
    ] {
        serde_json::to_writer(&mut frames, &request).unwrap();
        frames.push(b'\n');
    }
    let mut output = Vec::new();
    chrono_harness::git_facts_session::serve(&host.root, frames.as_slice(), &mut output).unwrap();
    let answers = std::str::from_utf8(&output)
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str::<Result<Value, String>>(line).unwrap())
        .collect::<Vec<_>>();
    assert_eq!(answers[0], Ok(json!({"bound":true})));
    assert_eq!(answers[1], Ok(json!("git mock observed\n")));
    assert_eq!(answers[2], Ok(Value::Null));
    for read in &answers[3..8] {
        assert_eq!(*read, Ok(json!("git mock observed\n")));
    }
    assert!(answers[8].is_err() && answers[9].is_err());
    let trace = fs::read_to_string(host.root.join("trace")).unwrap();
    let calls: Vec<_> = trace.lines().collect();
    let expected = vec![
        "--version".to_owned(),
        "rev-parse HEAD".into(),
        "check-ref-format refs/heads/dev".into(),
        "ls-remote --refs origin refs/heads/dev".into(),
        format!("fetch --no-tags --depth=2 --filter=blob:none origin {commit}"),
        format!("fetch --no-tags origin {commit}"),
        format!("show {commit}:config.json"),
        format!("rev-parse {commit}^{{commit}}"),
    ];
    assert_eq!(calls.len(), expected.len());
    for (call, args) in calls.iter().zip(&expected) {
        assert!(call.ends_with(args), "{call} vs {args}");
    }
    assert_eq!(
        answers[10].as_ref().unwrap()["processes"]
            .as_array()
            .unwrap()
            .len(),
        expected.len()
    );
}

#[test]
fn scoped_facts_observe_git_without_a_host_allowlist_and_recheck_its_bytes() {
    let h = observed_host();
    let reader = h.open().unwrap();
    let observed = expanded_observation(&reader);
    assert_eq!(
        observed["binding"]["sha256"],
        sha256(&fs::read(&h.tool).unwrap())
    );
    assert_eq!(observed["binding"]["path"], json!(h.tool));
    assert!(observed["binding"]["input"].is_null());
    assert_eq!(observed["processes"][0]["stdout"], "git mock observed\n");
    assert_eq!(
        reader.git(&h.root, &["status"]).unwrap(),
        b"git mock observed\n"
    );
    let trace = fs::read_to_string(h.root.join("trace")).unwrap();
    assert_eq!(trace.lines().count(), 2);
    assert_eq!(trace.lines().next(), Some("--version"));
    assert!(trace.lines().last().unwrap().ends_with(" status"));
    // 修改执行物后必须在启动任何新命令之前拒绝。
    let permissions = fs::metadata(&h.tool).unwrap().permissions();
    fs::remove_file(&h.tool).unwrap();
    fs::write(&h.tool, "changed executable").unwrap();
    fs::set_permissions(&h.tool, permissions).unwrap();
    assert!(
        reader
            .git(&h.root, &["status"])
            .unwrap_err()
            .contains("prelaunch executable digest mismatch")
    );
    assert_eq!(fs::read_to_string(h.root.join("trace")).unwrap(), trace);
}

#[test]
fn facts_use_the_bound_version_for_selected_features_and_preserve_command_failure() {
    let mut h = observed_host();
    h.config["tools"][0]
        .as_object_mut()
        .unwrap()
        .remove("expected_version");
    let respond = |exit: i32, output: &str| {
        fs::write(
            h.root.join("tools/git-case.json"),
            serde_json::to_vec(&json!({"root":h.root,"mode":"fixed-response",
                "stdout":output,"stderr":"mock Git error","exit_code":exit}))
            .unwrap(),
        )
        .unwrap();
    };
    for actual in [
        "git version 2.39.5 (Apple Git-154)\n",
        "git version 2.56.1\n",
    ] {
        respond(0, actual);
        let reader = h.open().unwrap();
        let observation = expanded_observation(&reader);
        assert_eq!(observation["processes"][0]["stdout"], actual);
        assert_eq!(observation["binding"]["path"], json!(h.tool));
        assert_eq!(
            observation["binding"]["sha256"],
            sha256(&fs::read(&h.tool).unwrap())
        );
    }
    respond(0, "git version 2.39.5 (Apple Git-154)\n");
    h.config["tools"][0]["version_requirements"] = json!([
        {"consumer":"facts_git","feature":"batch","minimum":"2.39.5"},
        {"consumer":"other","feature":"different","minimum":"5.0.0"}
    ]);
    let reader = h.open().unwrap();
    respond(17, "");
    assert!(reader.git(&h.root, &["status"]).is_err());
    let observed = expanded_observation(&reader);
    assert_eq!(observed["processes"][1]["exit_code"], 17);
    assert_eq!(observed["processes"][1]["stderr"], "mock Git error");
    let failed = h.open().err().unwrap();
    assert!(!failed.message.contains("minimum"));
    let opening = &failed.observation;
    assert_eq!(
        opening["binding"]["sha256"],
        sha256(&fs::read(&h.tool).unwrap())
    );
    let records = opening["processes"].as_array().unwrap();
    assert_eq!(records.len(), 1);
    let process = chrono_harness::full::expand_process(&records[0]).unwrap();
    assert_eq!(process["exit_code"], 17);
    assert_eq!(process["stderr"], "mock Git error");
    assert_eq!(process["stdout_bytes"], json!([]));
    respond(0, "git version 2.39.5 (Apple Git-154)\n");
    h.config["tools"][0]["version_requirements"][0]["minimum"] = json!("2.40.0");
    let failed = h.open().err().unwrap();
    for field in ["facts_git", "batch", "2.40.0", "2.39.5"] {
        assert!(failed.message.contains(field), "{}", failed.message);
    }
    assert_eq!(failed.observation["processes"][0]["exit_code"], 0);
    h.config["tools"][0]["expected_version"] = json!("git version 2.39.5 (Apple Git-154)");
    assert!(h.open().is_err());
}

#[test]
fn scoped_observation_keeps_explicit_expectations_and_full_input_requirements() {
    let mut h = observed_host();
    h.config["schema_version"] = json!(3);
    assert!(h.open().is_err());
    assert!(!h.root.join("trace").exists());
    h.config["schema_version"] = json!(5);
    for value in [json!("different version"), Value::Null] {
        h.config["tools"][0]["expected_version"] = value;
        assert!(
            h.open()
                .err()
                .unwrap()
                .message
                .contains("tools[0].expected_version")
        );
    }
    h.config["tools"][0]
        .as_object_mut()
        .unwrap()
        .remove("expected_version");
    h.config["facts_git"]["input"] = json!("git-binary");
    h.config["environment"]["inputs"] = json!([{"id":"git-binary","location":h.tool,
        "presence":"present","sha256":"f".repeat(64)}]);
    assert!(
        h.open()
            .err()
            .unwrap()
            .message
            .contains("environment.inputs[0].sha256")
    );
    assert!(!h.root.join("trace").exists());
}

#[test]
fn facts_observation_v2_is_lossless_and_request_consumers_gate_v1_before_git() {
    if !git_fixture::isolated(
        "facts_observation_v2_is_lossless_and_request_consumers_gate_v1_before_git",
    ) {
        return;
    }
    let h = Host::new(json!({"mode":"repository"}));
    h.save();
    let oid = commit(&h);
    let reader = h.open().unwrap();
    let current = reader.observation();
    assert_eq!(current["schema"], "chrono-git-facts/v2");
    let expanded = expanded_observation(&reader);
    for process in expanded["processes"].as_array().unwrap() {
        let raw: chrono_harness::ProcessResult = serde_json::from_value(process.clone()).unwrap();
        chrono_harness::observation::process_success(&raw).unwrap();
    }
    let environment = current["environment"].clone();
    let consumer = Reader::from_observations(
        &h.root,
        CONFIG,
        &oid,
        &json!({"environment":environment,"git_facts":current}),
    )
    .unwrap();
    assert_eq!(consumer.observation()["schema"], "chrono-git-facts/v2");
    let before = fs::read(h.root.join("trace")).unwrap();
    for schema in [
        Some(json!("chrono-git-facts/v1")),
        Some(json!("unknown")),
        Some(Value::Null),
        None,
    ] {
        let mut prior = expanded.clone();
        match &schema {
            Some(schema) => prior["schema"] = schema.clone(),
            None => {
                prior.as_object_mut().unwrap().remove("schema");
            }
        }
        let error = match Reader::from_observations(
            &h.root,
            CONFIG,
            &oid,
            &json!({"environment":environment,"git_facts":prior}),
        ) {
            Ok(_) => panic!("unsupported request schema accepted: {schema:?}"),
            Err(error) => error,
        };
        assert!(
            error.contains("unsupported request Git facts schema"),
            "{error}"
        );
        assert_eq!(fs::read(h.root.join("trace")).unwrap(), before);
    }
    let mut stale = expanded.clone();
    stale["config_sha256"] = Value::Null;
    stale["environment"] = Value::Null;
    for key in ["config_sha256", "environment"] {
        let error = Reader::from_observations(
            &h.root,
            CONFIG,
            &oid,
            &json!({"environment":environment,"git_facts":stale}),
        )
        .err()
        .expect("stale prior observation was accepted");
        let diagnostic: Value =
            serde_json::from_str(error.strip_prefix("E_GIT_FACTS: ").unwrap()).unwrap();
        assert_eq!(
            diagnostic["message"],
            format!("missing/mismatched request Git facts {key}")
        );
        assert_eq!(diagnostic["observation"]["processes"], json!([]));
        assert_eq!(fs::read(h.root.join("trace")).unwrap(), before);
        stale[key] = expanded[key].clone();
    }
    let mut invalid = expanded.clone();
    invalid["schema"] = Value::Null;
    invalid["binding"]["sha256"] = Value::Null;
    let error = Reader::from_observations(
        &h.root,
        CONFIG,
        &oid,
        &json!({"environment":environment,"git_facts":invalid}),
    )
    .err()
    .expect("missing prior digest was accepted");
    assert_eq!(
        error,
        "E_GIT_FACTS: missing/mismatched request Git facts binding"
    );
    assert_eq!(fs::read(h.root.join("trace")).unwrap(), before);
    let restored = Reader::from_observations(
        &h.root,
        CONFIG,
        &oid,
        &json!({"environment":environment,"git_facts":stale}),
    )
    .unwrap();
    assert_eq!(restored.observation()["schema"], "chrono-git-facts/v2");
    assert!(Reader::legacy().observation().is_null());
}

#[test]
fn standalone_registry_snapshot_preserves_declared_unit_profile() {
    let entry = "config.json";
    let profile = "ci/units.json";
    let mut config = json!({
        "registries": {
            "judges": "judges.json", "projects": "projects.json",
            "filemap": "files.json", "workflow": "workflow.json"
        },
        "canonical_check": {"profile": profile}
    });
    let raw_profile = br#"{ "schema": "chrono-ci-check/v3", "policy": {"units": {}} }"#;
    let capture = |cfg: &Value, available: bool| {
        chrono_harness::facts::registry_snapshot_with_batches(entry, |paths| {
            paths
                .iter()
                .map(|path| {
                    let bytes = match path.as_str() {
                        p if p == entry => serde_json::to_vec(cfg).unwrap(),
                        p if p == profile && available => raw_profile.to_vec(),
                        p if p == profile => return Err(format!("missing {profile}")),
                        _ => b"{}".to_vec(),
                    };
                    Ok((path.clone(), bytes))
                })
                .collect()
        })
    };
    let snapshot = capture(&config, true).unwrap();
    assert_eq!(snapshot.bytes[profile], raw_profile);
    assert_eq!(snapshot.values[profile]["schema"], "chrono-ci-check/v3");
    assert_eq!(
        capture(&config, false).err().unwrap(),
        format!("missing {profile}")
    );
    config["canonical_check"]["profile"] = json!("../outside");
    let mut reads = 0;
    let rejected = chrono_harness::facts::registry_snapshot_with_batches(entry, |paths| {
        reads += 1;
        assert_eq!(paths, &[entry.to_owned()]);
        Ok(vec![(
            entry.to_owned(),
            serde_json::to_vec(&config).unwrap(),
        )])
    });
    assert!(rejected.err().unwrap().contains("invalid relative path"));
    assert_eq!(reads, 1);
    config["execution_units"] = json!({"units": {}});
    assert!(capture(&config, false).is_ok());
    config["canonical_check"]["profile"] = json!(profile);
    assert!(
        !capture(&config, false)
            .unwrap()
            .values
            .contains_key(profile)
    );
}

#[test]
fn registry_bytes_have_lossless_bounded_process_transport() {
    if !git_fixture::isolated("registry_bytes_have_lossless_bounded_process_transport") {
        return;
    }
    let mut h = Host::new(json!({"mode":"repository"}));
    let path = ".chrono-harness/registry-source.json";
    let config = json!({"registries": {
        "judges": "judges.json", "projects": "projects.json",
        "filemap": "files.json", "workflow": "workflow.json"
    }, "description": "check input ".repeat(8192)});
    let original = serde_json::to_vec(&config).unwrap();
    let mut originals = std::collections::BTreeMap::new();
    for registry in chrono_harness::facts::registry_paths(&config, path).unwrap() {
        let bytes = if registry == path {
            original.clone()
        } else {
            serde_json::to_vec(&json!({"registry": registry, "records": "input ".repeat(32768)}))
                .unwrap()
        };
        fs::create_dir_all(h.root.join(&registry).parent().unwrap()).unwrap();
        fs::write(h.root.join(&registry), &bytes).unwrap();
        originals.insert(registry, bytes);
    }
    h.config["protocol"]["stdout_limit_bytes"] = json!(8 * 1024 * 1024);
    h.save();
    let oid = commit(&h);
    let reader = h.open().unwrap();
    reader.verify_oid(&h.root, &oid).unwrap();
    let base = reader.registry_snapshot(&h.root, &oid, path).unwrap();
    assert_eq!(base.bytes, originals);
    fs::write(h.root.join("candidate-source"), "a real second endpoint").unwrap();
    let candidate = commit(&h);
    reader.verify_oid(&h.root, &candidate).unwrap();
    let current = reader.registry_snapshot(&h.root, &candidate, path).unwrap();
    assert_eq!(current.bytes, originals);
    let observed = reader.observation();
    let wire_bytes = serde_json::to_vec(&observed).unwrap();
    let retained = chrono_harness::prepared::retain_original(
        &h.root,
        ".chrono-harness/state/preparation/",
        "registry-transport",
        &wire_bytes,
    )
    .unwrap();
    assert_eq!(fs::read(h.root.join(&retained.path)).unwrap(), wire_bytes);
    println!(
        "ACTUAL_REGISTRY_TRANSPORT config_bytes={} registry_bytes_per_endpoint={} registries={} processes={} observation_bytes={} original={} sha256={}",
        original.len(),
        originals.values().map(Vec::len).sum::<usize>(),
        originals.len(),
        observed["processes"].as_array().unwrap().len(),
        wire_bytes.len(),
        retained.path,
        retained.sha256
    );
    assert!(
        wire_bytes.len() < 8 * 1024 * 1024,
        "actual host evidence must fit the existing check bound"
    );
    for row in observed["processes"].as_array().unwrap() {
        let expanded = chrono_harness::full::expand_process(row).unwrap();
        let process: chrono_harness::ProcessResult = serde_json::from_value(expanded).unwrap();
        chrono_harness::observation::process_success(&process).unwrap();
    }
    let last = observed["processes"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["stdout_sha256"] == sha256(&original))
        .unwrap();
    assert_eq!(last["encoding"], "chrono-retained-process/v2");
    assert!(last.get("stdout").is_none() && last.get("stdout_bytes").is_none());
    let expanded = chrono_harness::full::expand_process(last).unwrap();
    let process: chrono_harness::ProcessResult = serde_json::from_value(expanded).unwrap();
    chrono_harness::observation::process_success(&process).unwrap();
    assert_eq!(process.stdout_bytes, original);
    let mut corrupt = last.clone();
    corrupt["stdout_sha256"] = json!("0".repeat(64));
    assert!(chrono_harness::full::expand_process(&corrupt).is_err());
}

#[test]
fn explicit_git_configuration_is_checked_before_each_real_read() {
    if !git_fixture::isolated("explicit_git_configuration_is_checked_before_each_real_read") {
        return;
    }
    let h = Host::new(json!({"mode":"repository"}));
    let reader = h.open().unwrap_or_else(|e| panic!("{}", e.message));
    let bytes = reader
        .git(
            &h.root,
            &["config", "--local", "--get", "core.repositoryformatversion"],
        )
        .unwrap();
    assert_eq!(bytes, b"0\n");
    let observed = expanded_observation(&reader);
    assert_eq!(observed["inputs"]["schema"], "chrono-git-inputs-result/v1");
    assert_eq!(
        observed["inputs"]["files"]["no-extra-config"]["presence"],
        "absent"
    );
    assert_eq!(observed["input_closure_complete"], false);
    let count = observed["processes"].as_array().unwrap().len();
    fs::write(
        h.root.join(".git/config"),
        "[core]\nrepositoryformatversion = 0\n# changed\n",
    )
    .unwrap();
    let error = reader
        .git(&h.root, &["rev-parse", "--show-toplevel"])
        .unwrap_err();
    assert!(error.contains("git-config"), "{error}");
    assert_eq!(
        expanded_observation(&reader)["processes"]
            .as_array()
            .unwrap()
            .len(),
        count
    );
}

#[test]
fn artifact_inventory_preserves_noncanonical_paths_and_checks_bound_inputs() {
    if !git_fixture::isolated(
        "artifact_inventory_preserves_noncanonical_paths_and_checks_bound_inputs",
    ) {
        return;
    }
    let h = Host::new(json!({"mode":"repository"}));
    fs::create_dir_all(h.root.join("cache[1]/allowed")).unwrap();
    fs::write(h.root.join("cache[1]/allowed/output"), "generated").unwrap();
    let reader = h.open().unwrap_or_else(|e| panic!("{}", e.message));
    let raw = reader
        .git(&h.root, &["ls-files", "--others", "-z"])
        .unwrap();
    assert!(
        raw.split(|b| *b == 0)
            .any(|p| p == b"cache[1]/allowed/output")
    );
    let paths = reader
        .untracked_excluding(&h.root, &["cache[1]/allowed/"])
        .unwrap();
    assert!(!paths.iter().any(|p| p == "cache[1]/allowed/output"));
    for declaration in [
        "cache[1]//allowed/",
        "cache[1]/./allowed/",
        "./cache[1]/allowed/",
        "cache[1]/allowed",
        "/",
        "",
    ] {
        let paths = reader.untracked_excluding(&h.root, &[declaration]).unwrap();
        assert!(
            paths.iter().any(|p| p == "cache[1]/allowed/output"),
            "normalized {declaration:?}"
        );
    }
    let count = expanded_observation(&reader)["processes"]
        .as_array()
        .unwrap()
        .len();
    fs::write(h.root.join(".git/config.worktree"), "changed").unwrap();
    let error = reader
        .untracked_excluding(&h.root, &["cache[1]/allowed/"])
        .unwrap_err();
    assert!(error.contains("no-extra-config"), "{error}");
    assert_eq!(
        expanded_observation(&reader)["processes"]
            .as_array()
            .unwrap()
            .len(),
        count
    );
}

#[test]
fn guard_declaration_reports_the_first_invalid_field_before_any_observation() {
    if !git_fixture::isolated(
        "guard_declaration_reports_the_first_invalid_field_before_any_observation",
    ) {
        return;
    }
    for (requests, location, expected) in [
        (
            json!(["git-config", "other"]),
            json!(null),
            "Git input location required",
        ),
        (
            json!(["git-config", "other"]),
            json!("../bad\nλ"),
            "invalid relative path: \"../bad\\nλ\"",
        ),
        (
            json!(["git-config", "other"]),
            json!("ok"),
            "Git input git-config requires explicit presence without a digest",
        ),
        (
            json!(["λ\0", "git-config"]),
            json!(null),
            "missing/ambiguous Git input λ\0",
        ),
        (
            json!(["", "git-config"]),
            json!(null),
            "invalid Git input ID",
        ),
        (
            json!(["no-extra-config", "no-extra-config", "git-config"]),
            json!(null),
            "duplicate Git input no-extra-config",
        ),
    ] {
        let mut h = Host::new(json!({"mode":"repository"}));
        // An earlier valid reference would fail observation if opened too soon.
        fs::write(h.root.join(".git/config.worktree"), "unexpected").unwrap();
        h.config["facts_git"]["guard"]["inputs"] = requests;
        h.config["environment"]["inputs"][1]["location"] = location;
        h.config["environment"]["inputs"][1]["presence"] = json!("invalid");
        let Err(failure) = h.open() else {
            panic!("accepted an invalid declaration")
        };
        assert_eq!(failure.message, format!("E_GIT_FACTS: {expected}"));
        assert!(!h.root.join("trace").exists());
    }
}

#[test]
fn mismatches_and_undeclared_guard_references_do_not_launch_git() {
    if !git_fixture::isolated("mismatches_and_undeclared_guard_references_do_not_launch_git") {
        return;
    }
    for case in [
        "digest",
        "presence",
        "missing",
        "duplicate",
        "empty",
        "unknown-field",
        "schema",
        "directory",
        "symlink",
    ] {
        let mut h = Host::new(json!({"mode":"repository"}));
        match case {
            "digest" => h.config["environment"]["inputs"][1]["sha256"] = json!("0".repeat(64)),
            "presence" => fs::write(h.root.join(".git/config.worktree"), "").unwrap(),
            "missing" => h.config["facts_git"]["guard"]["inputs"] = json!(["unknown"]),
            "duplicate" => {
                h.config["facts_git"]["guard"]["inputs"] = json!(["git-config", "git-config"])
            }
            "empty" => h.config["facts_git"]["guard"]["inputs"] = json!([]),
            "unknown-field" => h.config["facts_git"]["guard"]["discover"] = json!(true),
            "schema" => h.config["facts_git"]["guard"]["schema"] = json!("chrono-git-inputs/v999"),
            "directory" => fs::create_dir(h.root.join(".git/config.worktree")).unwrap(),
            "symlink" => {
                std::os::unix::fs::symlink("config", h.root.join(".git/config.worktree")).unwrap()
            }
            _ => unreachable!(),
        }
        let failure = match h.open() {
            Ok(_) => panic!("{case} accepted"),
            Err(e) => e,
        };
        assert!(
            failure.message.contains("E_GIT_FACTS"),
            "{case}: {}",
            failure.message
        );
        assert!(!h.root.join("trace").exists(), "{case} launched Git");
    }
}

#[test]
fn a_git_process_mutating_an_input_preserves_its_original_failed_receipt() {
    if !git_fixture::isolated(
        "a_git_process_mutating_an_input_preserves_its_original_failed_receipt",
    ) {
        return;
    }
    let h = Host::new(json!({"mode":"input-drift"}));
    let reader = h.open().unwrap_or_else(|e| panic!("{}", e.message));
    let error = reader
        .git(&h.root, &["rev-parse", "--show-toplevel"])
        .unwrap_err();
    assert!(error.contains("no-extra-config"), "{error}");
    let observed = expanded_observation(&reader);
    let process = observed["processes"].as_array().unwrap().last().unwrap();
    assert_eq!(process["exit_code"], 17);
    assert_eq!(process["stdout"], "original output");
    assert_eq!(process["stderr"], "original error");
    assert_eq!(process["stdout_sha256"], sha256(b"original output"));
}

#[test]
fn legacy_binding_has_no_guard_and_current_observations_cannot_omit_it() {
    if !git_fixture::isolated("legacy_binding_has_no_guard_and_current_observations_cannot_omit_it")
    {
        return;
    }
    let mut h = Host::new(json!({"mode":"repository"}));
    h.config["facts_git"]
        .as_object_mut()
        .unwrap()
        .remove("guard");
    let reader = h.open().unwrap_or_else(|e| panic!("{}", e.message));
    assert!(expanded_observation(&reader).get("inputs").is_none());
    fs::write(h.root.join(".git/config.worktree"), "legacy semantics").unwrap();
    assert!(
        reader
            .git(&h.root, &["rev-parse", "--show-toplevel"])
            .is_ok()
    );

    let h = Host::new(json!({"mode":"repository"}));
    let reader = h.open().unwrap_or_else(|e| panic!("{}", e.message));
    let mut observation = expanded_observation(&reader);
    let environment = observation["environment"].clone();
    observation.as_object_mut().unwrap().remove("inputs");
    let result = Reader::from_observations(
        &h.root,
        ".chrono-harness/config.json",
        &"a".repeat(40),
        &json!({"git_facts":observation,"environment":environment}),
    );
    let error = match result {
        Ok(_) => panic!("missing inputs accepted"),
        Err(e) => e,
    };
    assert!(error.contains("request Git facts inputs"), "{error}");
}

#[cfg(test)]
const SELECTOR: &str = ".chrono-harness/git-platforms.json";
#[cfg(test)]
const CONFIG: &str = ".chrono-harness/config.json";

#[cfg(test)]
fn platform() -> String {
    format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH)
}
#[cfg(test)]
fn select(h: &Host, selector: &Value) {
    h.save();
    fs::write(h.root.join(SELECTOR), serde_json::to_vec(selector).unwrap()).unwrap();
}
#[cfg(test)]
fn selection() -> Value {
    json!({"schema":"chrono-git-configs/v1","platforms":{platform():CONFIG}})
}

#[cfg(test)]
fn identity_selection(h: &Host) -> Value {
    json!({"schema":"chrono-git-configs/v2","platforms":{platform():{
    "program":h.tool,"configurations":[
        {"sha256":"0".repeat(64),"path":".chrono-harness/other-host.json"},
        {"sha256":sha256(&fs::read(&h.tool).unwrap()),"path":CONFIG}
    ]}}})
}

#[test]
fn platform_selection_rejects_identity_and_preserves_guards() {
    if !git_fixture::isolated("platform_selection_rejects_identity_and_preserves_guards") {
        return;
    }
    let mut h = Host::new(json!({"mode":"repository"}));
    h.config["tools"][0]["program"] = json!(h.tool);
    select(&h, &identity_selection(&h));
    assert!(Reader::for_config(&h.root, SELECTOR).is_err());
    assert!(!h.root.join("trace").exists());
    select(&h, &selection());
    let candidate = commit(&h);
    let reader = Reader::for_config(&h.root, SELECTOR).unwrap();
    reader.verify_config(&h.root, &candidate).unwrap();
    let observed = reader.observation();
    assert_eq!(observed["selection"]["config_path"], CONFIG);
    assert_eq!(
        observed["binding"]["sha256"],
        sha256(&fs::read(&h.tool).unwrap())
    );
    Reader::from_observations(
        &h.root,
        SELECTOR,
        &candidate,
        &json!({"environment":observed["environment"],"git_facts":observed}),
    )
    .unwrap();
    let before = fs::read(h.root.join("trace")).unwrap();
    fs::write(h.root.join(SELECTOR), b"{}").unwrap();
    assert!(reader.git(&h.root, &["rev-parse", "HEAD"]).is_err());
    assert_eq!(fs::read(h.root.join("trace")).unwrap(), before);
}

#[test]
fn fixed_selector_data_does_not_require_the_retired_executable() {
    if !git_fixture::isolated("fixed_selector_data_does_not_require_the_retired_executable") {
        return;
    }
    let mut h = Host::new(json!({"mode":"repository"}));
    empty_registries(&mut h);
    h.config["tools"][0]["program"] = json!(h.tool);
    let current = h.config.clone();
    let retired_program = h.root.join("absent retired git");
    assert!(!retired_program.exists());
    h.config["tools"][0]["program"] = json!(retired_program);
    h.config["environment"]["inputs"][0]["location"] = json!(retired_program);
    h.config["environment"]["inputs"][0]["sha256"] = json!("0".repeat(64));
    let retired = h.config.clone();
    let mut selector = identity_selection(&h);
    selector["platforms"][platform()]["program"] = json!(retired_program);
    selector["platforms"][platform()]["configurations"] =
        json!([{"sha256":"0".repeat(64),"path":CONFIG}]);
    select(&h, &selector);
    let base = commit(&h);

    // Neither a removed path nor a changed policy binding can be guessed from
    // another registered row when interpreting an immutable endpoint.
    selector["platforms"][platform()]["configurations"][0]["path"] =
        json!(".chrono-harness/removed-policy.json");
    select(&h, &selector);
    let removed = commit(&h);
    selector["platforms"][platform()]["configurations"][0]["path"] = json!(CONFIG);
    h.config["environment"]["inputs"][0]["sha256"] = json!("1".repeat(64));
    select(&h, &selector);
    let mismatched = commit(&h);

    h.config = current;
    select(&h, &selection());
    let candidate = commit(&h);
    let reader = Reader::for_config(&h.root, SELECTOR).unwrap();
    reader.verify_config(&h.root, &candidate).unwrap();
    let old = reader.registry_snapshot(&h.root, &base, SELECTOR).unwrap();
    assert_eq!(old.effective_path, CONFIG);
    assert_eq!(old.values[CONFIG], retired);
    assert_eq!(
        chrono_harness::facts::registry_identity(&old.values, SELECTOR)
            .unwrap()
            .effective_path,
        CONFIG
    );
    reader.verify_oid(&h.root, &base).unwrap();
    let batched = reader.registry_snapshot(&h.root, &base, SELECTOR).unwrap();
    assert_eq!(batched.bytes, old.bytes);
    assert_eq!(batched.selection, old.selection);
    assert!(
        reader
            .registry_snapshot(&h.root, &removed, SELECTOR)
            .err()
            .unwrap()
            .contains("bound registry policy path")
    );
    assert!(
        reader
            .registry_snapshot(&h.root, &mismatched, SELECTOR)
            .is_err()
    );
    assert!(!retired_program.exists());
    assert_eq!(
        reader
            .registry_snapshot(&h.root, &candidate, SELECTOR)
            .unwrap()
            .values[CONFIG],
        h.config
    );
    let mut missing = old.values.clone();
    missing.remove(CONFIG);
    assert!(chrono_harness::facts::registry_identity(&missing, SELECTOR).is_err());
    let mut inconsistent = old.values;
    inconsistent.get_mut(CONFIG).unwrap()["environment"]["inputs"][0]["sha256"] =
        json!("f".repeat(64));
    assert!(chrono_harness::facts::registry_identity(&inconsistent, SELECTOR).is_err());
}

#[test]
fn captured_registry_binds_the_source_and_returns_the_effective_policy() {
    let identify = |documents: &Value, source: &Value| -> Result<Value, String> {
        let mut frame = serde_json::to_vec(&json!({
            "operation":"registry-identity", "entry":SELECTOR,
            "documents":documents, "source_selection":source
        }))
        .unwrap();
        frame.push(b'\n');
        let mut reply = Vec::new();
        chrono_harness::judge_evidence::serve(frame.as_slice(), &mut reply).unwrap();
        serde_json::from_slice(&reply).unwrap()
    };
    let source = json!({"schema":"chrono-registry-selection/v1","path":SELECTOR,
        "platform":"foreign","config_path":CONFIG});
    let direct = json!({(SELECTOR):{"schema_version":5}});
    assert_eq!(
        identify(&direct, &Value::Null),
        Ok(json!({"entry_path":SELECTOR,"effective_path":SELECTOR,"selection":null}))
    );
    assert_eq!(
        identify(&direct, &source),
        Err("direct registry has no platform selection".into())
    );
    assert_eq!(
        identify(&json!({}), &json!({})),
        Err("missing configuration entry".into())
    );
    let unsupported = json!({(SELECTOR):{"schema":"chrono-git-configs/v40"}});
    assert_eq!(
        identify(&unsupported, &json!({})),
        Err("unsupported Git config selector schema".into())
    );
    let mut docs = json!({(SELECTOR):{"schema":"chrono-git-configs/v1",
        "platforms":{"foreign":CONFIG,platform():".chrono-harness/local.json"}},
        (CONFIG):{"schema_version":5}});
    let expected = json!({"entry_path":SELECTOR,"effective_path":CONFIG,"selection":source});
    assert_eq!(identify(&docs, &source), Ok(expected.clone()));
    // All platforms are checked, even when the selected one is valid.
    for (unused, error) in [
        (SELECTOR, "Git config selector cannot select itself"),
        ("../bad", "invalid relative path: \"../bad\""),
        (
            "outside",
            "Git config selector paths must reside in .chrono-harness/",
        ),
    ] {
        let mut invalid = docs.clone();
        invalid[SELECTOR]["platforms"]["unused"] = json!(unused);
        assert_eq!(identify(&invalid, &source), Err(error.into()));
    }
    assert_eq!(
        identify(&docs, &json!({"platform":null})),
        Err("source registry platform missing".into())
    );
    let mut wrong = source.clone();
    wrong["config_path"] = json!(".chrono-harness/local.json");
    let mismatch = "captured registry differs from supplied source selection";
    assert_eq!(identify(&docs, &wrong), Err(mismatch.into()));
    wrong = source.clone();
    wrong["sha256"] = json!("f".repeat(64));
    assert_eq!(identify(&docs, &wrong), Err(mismatch.into()));
    docs.as_object_mut().unwrap().remove(CONFIG);
    assert_eq!(
        identify(&docs, &wrong),
        Err(format!("missing selected configuration target {CONFIG}"))
    );

    let other = ".chrono-harness/other.json";
    let digest = "a".repeat(64);
    let program = "/retired/bin/git";
    let rows = json!([{"sha256":digest,"path":CONFIG},{"sha256":"b".repeat(64),"path":other}]);
    docs[SELECTOR] = json!({"schema":"chrono-git-configs/v2","platforms":{
        "foreign":{"program":program,"configurations":rows}}});
    let missing = "registry values require exactly one registered effective policy";
    assert_eq!(identify(&docs, &source), Err(missing.into()));
    docs[CONFIG] = json!({"schema_version":4,"facts_git":{"tool":"git","input":"bin"},
        "tools":[{"id":"git","program":program}],
        "environment":{"inputs":[{"id":"bin","location":program,"sha256":digest}]}});
    assert_eq!(identify(&docs, &source), Ok(expected.clone()));
    docs[other] = json!({});
    assert_eq!(identify(&docs, &source), Err(missing.into()));
    docs.as_object_mut().unwrap().remove(other);
    docs[SELECTOR]["schema"] = json!("chrono-git-configs/v3");
    for i in 0..2 {
        docs[SELECTOR]["platforms"]["foreign"]["configurations"][i]["registry_path"] =
            json!(CONFIG);
    }
    assert_eq!(identify(&docs, &source), Err(mismatch.into()));
    let mut v3 = source;
    v3["registry_path"] = json!(CONFIG);
    assert_eq!(
        identify(&docs, &v3),
        Ok(json!({"entry_path":SELECTOR,"effective_path":CONFIG,"selection":v3}))
    );
    let mut swapped = docs.clone();
    swapped[SELECTOR]["platforms"]["foreign"]["configurations"]
        .as_array_mut()
        .unwrap()
        .swap(0, 1);
    assert_eq!(identify(&swapped, &v3), identify(&docs, &v3));

    // Historical bindings must select by id and reject an ambiguous tool
    // before the malformed input table can affect the diagnostic.
    let mut historical = docs.clone();
    let tools = json!([{"id":"other","program":"/wrong"},
                       {"id":"git","program":program}, {}]);
    let files = json!([null, {"id":"bin","location":program,"sha256":digest}]);
    historical[CONFIG]["tools"] = tools.clone();
    historical[CONFIG]["environment"]["inputs"] = files.clone();
    assert_eq!(
        identify(&historical, &v3),
        Ok(json!({"entry_path":SELECTOR,"effective_path":CONFIG,"selection":v3}))
    );
    for (key, rows, inputs, expected) in [
        (
            json!("git"),
            json!([tools[1], tools[0], tools[1]]),
            Value::Null,
            "ambiguous historical reference",
        ),
        (
            json!("git"),
            json!([tools[0]]),
            Value::Null,
            "missing historical reference",
        ),
        (
            Value::Null,
            Value::Null,
            files.clone(),
            "missing historical reference",
        ),
        (
            json!("git"),
            Value::Null,
            files.clone(),
            "historical reference array",
        ),
        (
            json!("git"),
            tools.clone(),
            json!([files[1], null, files[1]]),
            "ambiguous historical reference",
        ),
        (
            json!("git"),
            tools.clone(),
            json!([{"id":false}]),
            "missing historical reference",
        ),
        (
            json!("git"),
            tools.clone(),
            json!({}),
            "historical reference array",
        ),
    ] {
        historical[CONFIG]["facts_git"]["tool"] = key;
        historical[CONFIG]["tools"] = rows;
        historical[CONFIG]["environment"]["inputs"] = inputs;
        assert_eq!(identify(&historical, &v3), Err(expected.into()));
    }
    // A different failure in the same JSON document must not replace
    // the first bad field. Reject bad registry links even on unused rows.
    let mut broken = docs.clone();
    let host = &mut broken[SELECTOR]["platforms"]["foreign"];
    host["program"] = json!("relative");
    host["configurations"] = json!([]);
    assert_eq!(
        identify(&broken, &v3),
        Err("Git selector program must be an absolute literal path".into())
    );
    broken[SELECTOR]["platforms"]["foreign"]["fallback"] = json!(CONFIG);
    assert_eq!(
        identify(&broken, &v3),
        Err("Git selector identity requires only program and configurations".into())
    );
    for (path, message) in [
        (
            json!(".chrono-harness/unknown.json"),
            "Git selector registry_path must name a registered policy target",
        ),
        (json!(null), "Git selector registry_path required"),
        (json!("../outside"), "invalid relative path: \"../outside\""),
    ] {
        let mut invalid = docs.clone();
        invalid[SELECTOR]["platforms"]["foreign"]["configurations"][1]["registry_path"] = path;
        assert_eq!(identify(&invalid, &v3), Err(message.into()));
    }
    let mut invalid = docs.clone();
    let configs = &mut invalid[SELECTOR]["platforms"]["foreign"]["configurations"];
    configs[0]["registry_path"] = json!("../bad-link");
    configs[1]["sha256"] = json!("broken");
    assert_eq!(
        identify(&invalid, &v3),
        Err("Git selector configuration digest required".into())
    );
}

#[test]
fn unit_registry_uses_the_producing_platform_at_both_endpoints() {
    if !git_fixture::isolated("unit_registry_uses_the_producing_platform_at_both_endpoints") {
        return;
    }
    let mut h = Host::new(json!({"mode":"repository"}));
    empty_registries(&mut h);
    h.config["tools"][0]["program"] = json!(h.tool);
    h.save();
    fs::write(
        h.root.join(SELECTOR),
        serde_json::to_vec(&h.config).unwrap(),
    )
    .unwrap();
    let base = commit(&h);
    let source_path = ".chrono-harness/foreign.json";
    let program = "/foreign/registered/git";
    let digest = "a".repeat(64);
    let mut selector = selection();
    selector["platforms"]["foreign-native"] = json!(source_path);
    select(&h, &selector);
    let mut foreign = h.config.clone();
    foreign["tools"][0]["program"] = json!(program);
    foreign["environment"]["inputs"][0]["location"] = json!(program);
    fs::write(
        h.root.join(source_path),
        serde_json::to_vec(&foreign).unwrap(),
    )
    .unwrap();
    let candidate = commit(&h);
    let selection = json!({"schema":"chrono-git-config-selection/v1",
        "path":SELECTOR,"platform":"foreign-native","config_path":source_path,
        "sha256":sha256(&fs::read(h.root.join(SELECTOR)).unwrap())});
    let operation = json!({"op":"unit-registry-snapshot","endpoint":"candidate",
        "source_selection":selection,"source_binding":{"program":program,"sha256":digest}});
    let mut base_read = operation.clone();
    base_read["endpoint"] = json!("base");
    let mut bad_binding = operation.clone();
    bad_binding["source_binding"]["sha256"] = json!(null);
    let mut bad_selector = operation.clone();
    bad_selector["source_selection"]["sha256"] = json!("b".repeat(64));
    let mut bad_entry = operation.clone();
    bad_entry["source_selection"]["path"] = json!(CONFIG);
    let mut first = bad_binding.clone();
    first["source_selection"] = Value::Null;
    let mut no_selected = operation.clone();
    no_selected["source_selection"]["config_path"] = Value::Null;
    no_selected["source_binding"]["program"] = Value::Null;
    let mut no_program = bad_selector.clone();
    no_program["source_binding"]["program"] = Value::Null;
    let snapshots = |requests: &[Value]| {
        let mut frames = Vec::new();
        for request in requests {
            serde_json::to_writer(&mut frames, request).unwrap();
            frames.push(b'\n');
        }
        let mut output = Vec::new();
        chrono_harness::git_facts_session::serve(&h.root, frames.as_slice(), &mut output).unwrap();
        let replies: Vec<Result<Value, String>> = std::str::from_utf8(&output)
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        assert_eq!(replies.len(), requests.len());
        assert_eq!(replies[0], Ok(json!({"bound":true})));
        replies
    };
    let replies = snapshots(&[
        json!({"mode":"config","config":SELECTOR,"base":base,"candidate":candidate}),
        operation,
        base_read,
        bad_binding,
        bad_selector,
        bad_entry,
        first,
        no_selected,
        no_program,
    ]);
    let native = replies[1].as_ref().unwrap();
    assert_eq!(native["effective_path"], source_path);
    assert_eq!(native["values"][source_path], foreign);
    assert_eq!(native["selection"]["platform"], "foreign-native");
    let direct = replies[2].as_ref().unwrap();
    assert_eq!(direct["effective_path"], SELECTOR);
    assert_eq!(direct["selection"], Value::Null);
    assert!(replies[3].is_err() && replies[4].is_err());
    let changed = "unit Git binding differs from the fixed candidate selector";
    assert_eq!(
        replies[3..]
            .iter()
            .map(|r| r.as_ref().unwrap_err().as_str())
            .collect::<Vec<_>>(),
        [
            "unit Git digest missing",
            changed,
            changed,
            "unit selector platform missing",
            "unit configuration path missing",
            "unit Git program missing",
        ]
    );
    for (snap, valid) in [(native, true), (direct, true), (native, false)] {
        let mut source = snap["selection"].clone();
        if !valid {
            source["platform"] = json!(platform());
        }
        let frame = json!({"operation":"registry-identity","entry":SELECTOR,
            "documents":snap["values"],"source_selection":source})
        .to_string()
            + "\n";
        let mut output = Vec::new();
        chrono_harness::judge_evidence::serve(frame.as_bytes(), &mut output).unwrap();
        let answer: Result<Value, String> = serde_json::from_slice(&output).unwrap();
        if valid {
            assert_eq!(answer.unwrap()["selection"], snap["selection"]);
        } else {
            assert!(answer.is_err());
        }
    }

    // A v1 source selects by platform, even when the baseline still uses v2.
    let mut historical_selector = identity_selection(&h);
    historical_selector["platforms"]["foreign-native"] =
        json!({"program":program,"configurations":[{"sha256":digest,"path":source_path}]});
    foreign["schema_version"] = json!(4);
    foreign["environment"]["inputs"][0]["sha256"] = json!(digest);
    fs::write(
        h.root.join(source_path),
        serde_json::to_vec(&foreign).unwrap(),
    )
    .unwrap();
    select(&h, &historical_selector);
    let fixed_selector = sha256(&fs::read(h.root.join(SELECTOR)).unwrap());
    let candidate = commit(&h);
    let extra = ".chrono-harness/foreign-tool.json";
    let tool_digest = "e".repeat(64);
    let separate = json!({"schema":"chrono-git-configs/v3","platforms":{
        "foreign-native":{"program":program,"configurations":[
            {"sha256":digest,"path":source_path,"registry_path":source_path},
            {"sha256":tool_digest,"path":extra,"registry_path":source_path}
        ]}
    }});
    select(&h, &separate);
    let separate_digest = sha256(&fs::read(h.root.join(SELECTOR)).unwrap());
    let separated = commit(&h);
    foreign["schema_version"] = json!(5);
    foreign["environment"]["inputs"][0]
        .as_object_mut()
        .unwrap()
        .remove("sha256");
    fs::write(
        h.root.join(source_path),
        serde_json::to_vec(&foreign).unwrap(),
    )
    .unwrap();
    let mut by_platform = json!({"schema":"chrono-git-configs/v1",
        "platforms":{"foreign-native":source_path}});
    by_platform["platforms"][platform()] = json!(CONFIG);
    select(&h, &by_platform);
    let migrated = commit(&h);
    let mut request = json!({"op":"unit-registry-snapshot","endpoint":"candidate",
        "source_selection":selection,"source_binding":{"program":"git","sha256":"c".repeat(64)}});
    request["source_selection"]["sha256"] =
        json!(sha256(&fs::read(h.root.join(SELECTOR)).unwrap()));
    let mut historical = request.clone();
    historical["endpoint"] = json!("base");
    let mut wrong_path = request.clone();
    wrong_path["source_selection"]["config_path"] = json!(CONFIG);
    let mut extra_path = historical.clone();
    extra_path["source_selection"]["registry_path"] = json!(CONFIG);
    let mut forged = request.clone();
    forged["source_selection"]["sha256"] = json!("b".repeat(64));
    let replies = snapshots(&[
        json!({"mode":"config","config":SELECTOR,"base":candidate,"candidate":migrated}),
        request,
        historical,
        wrong_path,
        extra_path,
        forged,
    ]);
    assert_eq!(replies.len(), 6);
    for reply in &replies[1..3] {
        let snapshot = reply.as_ref().unwrap();
        assert_eq!(snapshot["effective_path"], source_path);
        assert_eq!(snapshot["selection"]["platform"], "foreign-native");
    }
    assert!(replies[3..].iter().all(Result::is_err));
    let wrong = "unit configuration path differs from its candidate platform";
    assert_eq!(replies[3].as_ref().unwrap_err(), wrong);
    assert_eq!(replies[4].as_ref().unwrap_err(), wrong);
    assert_eq!(replies[5].as_ref().unwrap_err(), changed);

    // Use the current reader against the original v2 candidate, not today's
    // v1 selection. No process may execute the foreign platform's program.
    let original = json!({"op":"unit-registry-snapshot","endpoint":"candidate",
        "source_selection":{"schema":"chrono-git-config-selection/v1","path":SELECTOR,
            "platform":"foreign-native","config_path":source_path,"sha256":fixed_selector},
        "source_binding":{"program":program,"sha256":digest}});
    let mut unknown = original.clone();
    unknown["source_binding"]["sha256"] = json!("d".repeat(64));
    let mut null = original.clone();
    null["source_selection"]["registry_path"] = Value::Null;
    let mut wrong_program = unknown.clone();
    wrong_program["source_binding"]["program"] = json!("other");
    let replies = snapshots(&[
        json!({"mode":"config","config":SELECTOR,"base":base,"candidate":candidate}),
        original,
        unknown,
        null,
        wrong_program,
    ]);
    assert_eq!(replies.len(), 5);
    let original = replies[1].as_ref().unwrap();
    assert_eq!(original["effective_path"], source_path);
    assert_eq!(original["values"][source_path]["schema_version"], 4);
    assert_eq!(
        replies[2].as_ref().unwrap_err(),
        "unit Git digest is not registered"
    );
    assert_eq!(
        replies[3].as_ref().unwrap_err(),
        "unit Git digest or configuration path differs from its candidate row"
    );
    assert_eq!(replies[4].as_ref().unwrap_err(), changed);

    // The second executable selects the first row's registry at both endpoints.
    let separate = json!({"op":"unit-registry-snapshot","endpoint":"candidate",
        "source_selection":{"schema":"chrono-git-config-selection/v1","path":SELECTOR,
            "platform":"foreign-native","config_path":extra,"registry_path":source_path,
            "sha256":separate_digest},
        "source_binding":{"program":program,"sha256":tool_digest}});
    let mut previous = separate.clone();
    previous["endpoint"] = json!("base");
    let mut mismatch = separate.clone();
    mismatch["source_selection"]["registry_path"] = json!(extra);
    let replies = snapshots(&[
        json!({"mode":"config","config":SELECTOR,"base":candidate,"candidate":separated}),
        separate,
        previous,
        mismatch,
    ]);
    for reply in &replies[1..3] {
        let snapshot = reply.as_ref().unwrap();
        assert_eq!(snapshot["effective_path"], source_path);
        assert_eq!(snapshot["selection"]["platform"], "foreign-native");
        assert_eq!(snapshot["values"][source_path]["schema_version"], 4);
    }
    assert_eq!(
        replies[3].as_ref().unwrap_err(),
        "unit Git digest or configuration path differs from its candidate row"
    );
}

#[cfg(test)]
fn empty_registries(h: &mut Host) {
    let mut registries = serde_json::Map::new();
    for role in ["judges", "projects", "filemap", "workflow"] {
        let path = format!(".chrono-harness/{role}.json");
        fs::write(h.root.join(&path), b"{}\n").unwrap();
        registries.insert(role.into(), json!(path));
    }
    h.config["registries"] = registries.into();
}

#[test]
fn registered_data_paths_cover_each_current_executable_without_runtime_fallback() {
    if !git_fixture::isolated(
        "registered_data_paths_cover_each_current_executable_without_runtime_fallback",
    ) {
        return;
    }
    const ADDITIONAL: &str = ".chrono-harness/additional.json";
    for additional in [false, true] {
        let mut h = Host::new(json!({"mode":"repository"}));
        empty_registries(&mut h);
        h.config["tools"][0]["program"] = json!(h.tool);
        let current = h.config.clone();
        let retired_program = h.root.join("absent retired git");
        assert!(!retired_program.exists());
        h.config["tools"][0]["program"] = json!(retired_program);
        h.config["environment"]["inputs"][0]["location"] = json!(retired_program);
        h.config["environment"]["inputs"][0]["sha256"] = json!("0".repeat(64));
        let retired = h.config.clone();
        let mut selector = identity_selection(&h);
        selector["platforms"][platform()]["program"] = json!(retired_program);
        selector["platforms"][platform()]["configurations"] =
            json!([{"sha256":"0".repeat(64),"path":CONFIG}]);
        select(&h, &selector);
        let base = commit(&h);

        h.config = current;
        let hash = sha256(&fs::read(&h.tool).unwrap());
        selector = json!({"schema":"chrono-git-configs/v3","platforms":{platform():{
        "program":h.tool,"configurations":[
            {"sha256":if additional { "0".repeat(64) } else { hash.clone() },"path":CONFIG,"registry_path":CONFIG},
            {"sha256":if additional { hash.clone() } else { "0".repeat(64) },"path":ADDITIONAL,"registry_path":CONFIG}
        ]}}});
        select(&h, &selector);
        let mut unused = h.config.clone();
        unused["environment"]["inputs"][0]["sha256"] = json!("0".repeat(64));
        fs::write(
            h.root.join(if additional { CONFIG } else { ADDITIONAL }),
            serde_json::to_vec(&unused).unwrap(),
        )
        .unwrap();
        let effective = if additional { ADDITIONAL } else { CONFIG };
        fs::write(
            h.root.join(effective),
            serde_json::to_vec(&h.config).unwrap(),
        )
        .unwrap();
        assert!(Reader::for_config(&h.root, SELECTOR).is_err());
        select(&h, &selection());
        let candidate = commit(&h);
        let reader = Reader::for_config(&h.root, SELECTOR).unwrap();
        reader.verify_config(&h.root, &candidate).unwrap();
        let old = reader.registry_snapshot(&h.root, &base, SELECTOR).unwrap();
        assert_eq!(old.values[CONFIG], retired);
        let observed = reader.observation();
        let mut supplied = json!({"environment":observed["environment"],"git_facts":observed});
        supplied["git_facts"]["selection"]["registry_path"] = json!(ADDITIONAL);
        let trace = fs::read(h.root.join("trace")).unwrap();
        assert!(Reader::from_observations(&h.root, SELECTOR, &candidate, &supplied).is_err());
        assert_eq!(fs::read(h.root.join("trace")).unwrap(), trace);
        for case in ["missing", "unregistered", "traversal", "unknown-bytes"] {
            let mut invalid = selector.clone();
            let row = &mut invalid["platforms"][platform()]["configurations"][0];
            match case {
                "missing" => {
                    row.as_object_mut().unwrap().remove("registry_path");
                }
                "unregistered" => row["registry_path"] = json!(".chrono-harness/unregistered.json"),
                "traversal" => row["registry_path"] = json!(".chrono-harness/../outside.json"),
                "unknown-bytes" => {
                    for row in invalid["platforms"][platform()]["configurations"]
                        .as_array_mut()
                        .unwrap()
                    {
                        if row["sha256"] == hash {
                            row["sha256"] = json!("f".repeat(64));
                        }
                    }
                }
                _ => unreachable!(),
            }
            fs::write(h.root.join(SELECTOR), serde_json::to_vec(&invalid).unwrap()).unwrap();
            assert!(Reader::for_config(&h.root, SELECTOR).is_err(), "{case}");
            assert_eq!(
                fs::read(h.root.join("trace")).unwrap(),
                trace,
                "{case} executed Git"
            );
        }
    }
}

#[test]
fn invalid_host_identity_selection_never_executes_git() {
    if !git_fixture::isolated("invalid_host_identity_selection_never_executes_git") {
        return;
    }
    for case in [
        "unknown-bytes",
        "duplicate",
        "duplicate-path",
        "empty",
        "relative",
        "bad-hash",
        "unknown-field",
        "wrong-target-hash",
        "wrong-target-program",
    ] {
        let mut h = Host::new(json!({"mode":"repository"}));
        h.config["tools"][0]["program"] = json!(h.tool);
        let mut selector = identity_selection(&h);
        let host = &mut selector["platforms"][platform()];
        match case {
            "unknown-bytes" => host["configurations"].as_array_mut().unwrap().remove(1),
            "duplicate" => {
                let row = host["configurations"][1].clone();
                host["configurations"].as_array_mut().unwrap().push(row);
                Value::Null
            }
            "duplicate-path" => {
                let path = host["configurations"][1]["path"].clone();
                host["configurations"][0]["path"] = path;
                Value::Null
            }
            "empty" => {
                host["configurations"] = json!([]);
                Value::Null
            }
            "relative" => {
                host["program"] = json!("git-wrapper");
                Value::Null
            }
            "bad-hash" => {
                host["configurations"][0]["sha256"] = json!("bad");
                Value::Null
            }
            "unknown-field" => {
                host["fallback"] = json!(CONFIG);
                Value::Null
            }
            "wrong-target-hash" => {
                h.config["environment"]["inputs"][0]["sha256"] = json!("1".repeat(64));
                Value::Null
            }
            "wrong-target-program" => {
                h.config["tools"][0]["program"] = json!("git-wrapper");
                Value::Null
            }
            _ => unreachable!(),
        };
        select(&h, &selector);
        assert!(Reader::for_config(&h.root, SELECTOR).is_err(), "{case}");
        assert!(!h.root.join("trace").exists(), "{case} launched Git");
    }
}
#[cfg(test)]
fn commit(h: &Host) -> String {
    let git = chrono_harness::resolve_program(&h.root, "git", None).unwrap();
    for args in [
        vec!["add", "."],
        vec![
            "-c",
            "user.name=Fixture",
            "-c",
            "user.email=fixture@example.invalid",
            "commit",
            "--no-gpg-sign",
            "-qm",
            "registered platform facts",
        ],
    ] {
        assert!(
            Command::new(&git)
                .current_dir(&h.root)
                .args(args)
                .status()
                .unwrap()
                .success()
        );
    }
    let output = Command::new(git)
        .current_dir(&h.root)
        .args(["rev-parse", "HEAD"])
        .output()
        .unwrap();
    assert!(output.status.success());
    String::from_utf8(output.stdout).unwrap().trim().into()
}

// Run the same Rust test process as a pipe reader and a producer. Only the
// producer receives SIGKILL. The parent has to protect the live baseline.
#[test]
fn interrupted_collection_process() {
    use std::io::{BufRead, BufReader, Write};
    use std::process::Stdio;
    let Some(root) = std::env::var_os("CHRONO_COLLECTION_FIXTURE_ROOT") else {
        return;
    };
    let root = PathBuf::from(root);
    if std::env::var_os("CHRONO_COLLECTION_PRODUCER").is_some() {
        chrono_harness::git_facts_session::serve(
            &root,
            std::io::stdin().lock(),
            std::io::stdout().lock(),
        )
        .unwrap();
        panic!("producer returned before interruption");
    }
    let mut producer = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "interrupted_collection_process", "--nocapture"])
        .env("CHRONO_COLLECTION_PRODUCER", "1")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    writeln!(
        producer.stdin.as_mut().unwrap(),
        "{}",
        std::env::var("CHRONO_COLLECTION_HEADER").unwrap()
    )
    .unwrap();
    let reply = BufReader::new(producer.stdout.take().unwrap())
        .lines()
        .find_map(|line| {
            let line = line.unwrap();
            serde_json::from_str::<Result<Value, String>>(&line[line.find('{')?..]).ok()
        })
        .unwrap()
        .unwrap();
    let tree = PathBuf::from(reply["request"]["base"]["root"].as_str().unwrap());
    assert!(tree.join(CONFIG).is_file());
    producer.kill().unwrap();
    assert!(!producer.wait().unwrap().success());
    chrono_harness::full::maintain_collection_at(
        &root,
        std::time::SystemTime::now() + std::time::Duration::from_secs(86401),
    )
    .unwrap();
    assert!(
        tree.join(CONFIG).is_file(),
        "live pipe reader lost its baseline"
    );
}

#[cfg(test)]
fn interrupted_collection(root: &std::path::Path, header: &Value) {
    use chrono_harness::full::maintain_collection_at;
    use std::time::{Duration, SystemTime};
    let result = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "interrupted_collection_process"])
        .env("CHRONO_COLLECTION_FIXTURE_ROOT", root)
        .env("CHRONO_COLLECTION_HEADER", header.to_string())
        .output()
        .unwrap();
    assert!(result.status.success(), "{result:?}");
    let parent = root.join(".chrono-harness/state/collection-baselines");
    let path = fs::read_dir(&parent)
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path();
    let tree = path.join("tree");
    let now = SystemTime::now();
    let expired = now + Duration::from_secs(86401);
    let marker = fs::read(path.join(".owner-v1")).unwrap();
    for i in 0..1000 {
        fs::write(tree.join(format!("member-{i}")), b"data").unwrap();
    }
    assert_eq!(fs::read_dir(&path).unwrap().count(), 2);
    assert_eq!(marker, fs::read(path.join(".owner-v1")).unwrap());
    maintain_collection_at(root, now).unwrap();
    let held = fs::File::open(&path).unwrap();
    held.try_lock_shared().unwrap();
    maintain_collection_at(root, expired).unwrap();
    assert!(tree.is_dir());
    drop(held);
    let protected = parent.join("session-unregistered");
    fs::create_dir(&protected).unwrap();
    fs::write(protected.join("diagnostic"), b"original").unwrap();
    std::os::unix::fs::symlink(&protected, parent.join("session-link")).unwrap();
    std::os::unix::fs::symlink(&protected, tree.join("out")).unwrap();
    let moved = parent.join("session-moved");
    fs::rename(&tree, &moved).unwrap();
    fs::create_dir(&tree).unwrap();
    maintain_collection_at(root, expired).unwrap();
    assert!(tree.is_dir());
    fs::remove_dir(&tree).unwrap();
    fs::rename(&moved, &tree).unwrap();
    maintain_collection_at(root, expired).unwrap();
    assert!(!path.exists());
    assert_eq!(fs::read(protected.join("diagnostic")).unwrap(), b"original");
    assert!(parent.join("session-link").is_symlink());
}

#[test]
fn collection_baselines_belong_to_one_live_session() {
    use chrono_harness::git_facts_session::serve;
    use std::io::{BufRead, BufReader, Write};
    use std::os::unix::net::UnixStream;

    if !git_fixture::isolated("collection_baselines_belong_to_one_live_session") {
        return;
    }
    for mode in ["none", "reports", "full", "bounded"] {
        let mut host = Host::new(json!({"mode":"repository"}));
        let root = &host.root;
        let state = root.join(".chrono-harness/state");
        fs::create_dir(&state).unwrap();
        fs::write(root.join(".gitignore"), ".chrono-harness/state/\n").unwrap();
        host.config["protocol"]["id"] = json!("chrono-judge/v1");
        host.config["protocol"]["encoding"] = json!("UTF-8");
        host.config["artifacts"] = json!([{"path":".chrono-harness/state/"}]);
        host.config["execution_units"] = json!({
            "units":{"one":{"tests":["one"],"report_path":".chrono-harness/state/one.json"}},
            "shared_operations":{},"report_path":".chrono-harness/state/collected.json",
            "collection_limits":{"manifest_bytes":1024,"report_bytes":1024}
        });
        for role in ["judges", "projects", "filemap", "workflow"] {
            let path = format!(".chrono-harness/{role}.json");
            let registry = if role == "judges" {
                br#"{"schema_version":2,"judges":[]}"#.as_slice()
            } else {
                br#"{"judges":[]}"#.as_slice()
            };
            fs::write(root.join(&path), registry).unwrap();
            host.config["registries"][role] = json!(path);
        }
        if mode != "none" {
            let mut policy: Value =
                serde_json::from_str(include_str!("fixtures/retention.json")).unwrap();
            if mode == "reports" {
                policy["producers"]
                    .as_object_mut()
                    .unwrap()
                    .remove("full-original");
            } else if mode == "bounded" {
                policy["max_output_bytes"] = json!(1);
            }
            fs::write(
                root.join(".chrono-harness/retention.json"),
                policy.to_string(),
            )
            .unwrap();
        }
        host.save();
        let oid = commit(&host);
        fs::write(state.join("context.json"), b"{}").unwrap();
        fs::create_dir(state.join("base-collection-old")).unwrap();
        fs::write(state.join("base-collection-old/error"), b"diagnostic").unwrap();
        let header = json!({"mode":"prepared-collection","config":CONFIG,"base":oid,
            "candidate":oid,"context":".chrono-harness/state/context.json",
            "scope":{"kind":"collect","manifest":".chrono-harness/state/list.json"},"judge":"routes"});
        let open = || {
            let (mut client, server) = UnixStream::pair().unwrap();
            let cwd = root.clone();
            let worker = std::thread::spawn(move || {
                serve(&cwd, BufReader::new(server.try_clone().unwrap()), server)
            });
            writeln!(client, "{header}").unwrap();
            let mut reply = String::new();
            BufReader::new(&client).read_line(&mut reply).unwrap();
            let output: Result<Value, String> = serde_json::from_str(&reply).unwrap();
            let tree =
                output.map(|data| PathBuf::from(data["request"]["base"]["root"].as_str().unwrap()));
            (client, worker, tree)
        };
        let (first, first_worker, first_tree) = open();
        if mode == "bounded" {
            drop(first);
            first_worker.join().unwrap().unwrap();
            let error = first_tree.unwrap_err();
            assert!(error.contains("capacity"), "{error}");
        } else {
            let first_tree = first_tree.unwrap();
            let (mut second, second_worker, second_tree) = open();
            let second_tree = second_tree.unwrap();
            assert_ne!(first_tree, second_tree);
            assert!(first_tree.join(CONFIG).is_file());
            if mode != "none" {
                assert!(
                    fs::read_dir(state.join("output-retention-v1/objects"))
                        .unwrap()
                        .next()
                        .is_none()
                );
            }
            drop(first);
            first_worker.join().unwrap().unwrap();
            assert!(second_tree.join(CONFIG).is_file());
            second.write_all(b"{").unwrap();
            drop(second);
            assert!(second_worker.join().unwrap().is_err());
            assert!(!first_tree.exists() && !second_tree.exists(), "{mode}");
        }
        assert_eq!(
            fs::read(state.join("base-collection-old/error")).unwrap(),
            b"diagnostic"
        );
        assert!(
            fs::read_dir(&state).unwrap().all(|entry| {
                let name = entry.unwrap().file_name();
                !name.to_string_lossy().starts_with("base-") || name == "base-collection-old"
            }),
            "{mode}"
        );
        let parent = state.join("collection-baselines");
        assert_eq!(fs::read_dir(&parent).unwrap().count(), 0);
        if mode == "full" {
            interrupted_collection(root, &header);
            let (client, worker, tree) = open();
            let tree = tree.unwrap();
            let session = tree.parent().unwrap();
            assert_eq!(session.parent(), Some(parent.as_path()));
            fs::rename(session, state.join("moved")).unwrap();
            fs::create_dir(session).unwrap();
            fs::write(session.join("new"), b"unrelated").unwrap();
            drop(client);
            assert!(
                worker
                    .join()
                    .unwrap()
                    .unwrap_err()
                    .contains("directory changed")
            );
            assert_eq!(fs::read(session.join("new")).unwrap(), b"unrelated");
            assert!(state.join("moved/tree").join(CONFIG).is_file());
        }
    }
}

#[test]
fn selected_platform_binds_both_candidate_files_and_request_observation() {
    if !git_fixture::isolated(
        "selected_platform_binds_both_candidate_files_and_request_observation",
    ) {
        return;
    }
    let h = Host::new(json!({"mode":"repository"}));
    let mut selector = selection();
    // Another registered platform need not exist on this machine.
    selector["platforms"]["other-system"] = json!(".chrono-harness/elsewhere.json");
    select(&h, &selector);
    let candidate = commit(&h);
    let reader = Reader::for_config(&h.root, SELECTOR).unwrap();
    assert!(reader.is_bound());
    reader.verify_config(&h.root, &candidate).unwrap();
    let observed = expanded_observation(&reader);
    assert_eq!(observed["config_path"], CONFIG);
    assert_eq!(observed["selection"]["path"], SELECTOR);
    assert_eq!(observed["selection"]["platform"], platform());
    assert_eq!(
        observed["selection"]["sha256"],
        sha256(&fs::read(h.root.join(SELECTOR)).unwrap())
    );
    assert_eq!(observed["input_closure_complete"], false);
    let environment = observed["environment"].clone();
    Reader::from_observations(
        &h.root,
        SELECTOR,
        &candidate,
        &json!({"git_facts":observed,"environment":environment}),
    )
    .unwrap();
    for key in ["platform", "sha256", "path"] {
        let mut substituted = observed.clone();
        substituted["selection"][key] = json!("unbound");
        let result = Reader::from_observations(
            &h.root,
            SELECTOR,
            &candidate,
            &json!({"git_facts":substituted,"environment":environment}),
        );
        assert!(
            result
                .err()
                .unwrap()
                .contains("request Git facts selection")
        );
    }
    let mut missing = observed;
    missing.as_object_mut().unwrap().remove("selection");
    assert!(
        Reader::from_observations(
            &h.root,
            SELECTOR,
            &candidate,
            &json!({"git_facts":missing,"environment":environment})
        )
        .is_err()
    );
}

#[test]
fn invalid_platform_maps_and_unbound_targets_never_launch_git() {
    if !git_fixture::isolated("invalid_platform_maps_and_unbound_targets_never_launch_git") {
        return;
    }
    for case in [
        "empty",
        "unregistered",
        "outside",
        "self",
        "nested",
        "legacy",
        "missing",
        "unknown",
        "empty-key",
        "duplicate",
        "symlink",
    ] {
        let mut h = Host::new(json!({"mode":"repository"}));
        let mut selector = selection();
        match case {
            "empty" => selector["platforms"] = json!({}),
            "unregistered" => selector["platforms"] = json!({"another-system":CONFIG}),
            "outside" => selector["platforms"][platform()] = json!("../outside.json"),
            "self" => selector["platforms"][platform()] = json!(SELECTOR),
            "nested" => h.config = selection(),
            "legacy" => h.config["schema_version"] = json!(2),
            "missing" => selector["platforms"][platform()] = json!(".chrono-harness/missing.json"),
            "unknown" => selector["fallback"] = json!(CONFIG),
            "empty-key" => selector["platforms"][""] = json!(CONFIG),
            "duplicate" | "symlink" => {}
            _ => unreachable!(),
        }
        select(&h, &selector);
        if case == "duplicate" {
            fs::write(h.root.join(SELECTOR), format!(
                "{{\"schema\":\"chrono-git-configs/v1\",\"platforms\":{{\"{0}\":\"{1}\",\"{0}\":\"{1}\"}}}}",
                platform(), CONFIG)).unwrap();
        }
        if case == "symlink" {
            fs::rename(
                h.root.join(CONFIG),
                h.root.join(".chrono-harness/real.json"),
            )
            .unwrap();
            std::os::unix::fs::symlink("real.json", h.root.join(CONFIG)).unwrap();
        }
        assert!(
            Reader::for_config(&h.root, SELECTOR).is_err(),
            "{case} accepted"
        );
        assert!(!h.root.join("trace").exists(), "{case} launched Git");
    }
}

#[test]
fn platform_selector_and_selected_policy_drift_block_the_next_process() {
    if !git_fixture::isolated("platform_selector_and_selected_policy_drift_block_the_next_process")
    {
        return;
    }
    for (change_selector, change_config) in [(true, true), (true, false), (false, true)] {
        let h = Host::new(json!({"mode":"repository"}));
        select(&h, &selection());
        let reader = Reader::for_config(&h.root, SELECTOR).unwrap();
        assert!(reader.is_bound());
        let before = reader.observation();
        let trace = fs::read(h.root.join("trace")).unwrap();
        let config = fs::read(h.root.join(CONFIG)).unwrap();
        let selector = fs::read(h.root.join(SELECTOR)).unwrap();
        if change_config {
            fs::write(h.root.join(CONFIG), b"{}").unwrap();
        }
        if change_selector {
            fs::write(h.root.join(SELECTOR), b"{}").unwrap();
        }
        let error = reader
            .git(&h.root, &["rev-parse", "--show-toplevel"])
            .unwrap_err();
        let failure: Value =
            serde_json::from_str(error.strip_prefix("E_GIT_FACTS: ").unwrap()).unwrap();
        let message = if change_selector {
            "Git config selector changed"
        } else {
            "Git facts configuration changed"
        };
        assert_eq!(failure["message"], message);
        assert_eq!(failure["observation"], before);
        assert_eq!(reader.observation(), before);
        assert_eq!(fs::read(h.root.join("trace")).unwrap(), trace);
        fs::write(h.root.join(SELECTOR), selector).unwrap();
        fs::write(h.root.join(CONFIG), config).unwrap();
        reader
            .git(&h.root, &["rev-parse", "--show-toplevel"])
            .unwrap();
    }
}

#[test]
fn selector_mutation_during_git_retains_the_original_failed_process() {
    if !git_fixture::isolated("selector_mutation_during_git_retains_the_original_failed_process") {
        return;
    }
    let h = Host::new(json!({"mode":"selector-drift"}));
    select(&h, &selection());
    let reader = Reader::for_config(&h.root, SELECTOR).unwrap();
    assert!(reader.is_bound());
    let error = reader
        .git(&h.root, &["rev-parse", "--show-toplevel"])
        .unwrap_err();
    assert!(error.contains("selector changed"), "{error}");
    let observation = expanded_observation(&reader);
    let process = observation["processes"].as_array().unwrap().last().unwrap();
    assert_eq!(process["exit_code"], 17);
    assert_eq!(process["stdout_sha256"], sha256(b"original"));
}

#[test]
fn platform_selection_must_match_both_fixed_candidate_blobs() {
    if !git_fixture::isolated("platform_selection_must_match_both_fixed_candidate_blobs") {
        return;
    }
    for (change_selector, change_config) in
        [(true, true), (true, false), (false, true), (false, false)]
    {
        let mut h = Host::new(json!({"mode":"repository"}));
        let mut selector = selection();
        select(&h, &selector);
        let candidate = commit(&h);
        if change_selector {
            selector["platforms"]["future-system"] = json!(".chrono-harness/future.json");
            select(&h, &selector);
        }
        if change_config {
            h.config["environment"]["values"]["DECLARED_VALUE"] = json!("changed");
            h.save();
        }
        let reader = Reader::for_config(&h.root, SELECTOR).unwrap();
        assert!(reader.is_bound());
        let before = reader.observation();
        Reader::legacy().verify_config(&h.root, "short").unwrap();
        assert_eq!(
            reader.verify_config(&h.root, "short").unwrap_err(),
            "expected full nonzero lowercase commit OID"
        );
        assert_eq!(reader.observation(), before);
        let result = reader.verify_config(&h.root, &candidate);
        let after = reader.observation();
        if change_selector || change_config {
            let error = result.unwrap_err();
            let failure: Value =
                serde_json::from_str(error.strip_prefix("E_GIT_FACTS: ").unwrap()).unwrap();
            let message = if change_selector {
                "Git config selector differs from fixed candidate"
            } else {
                "Git facts config differs from fixed candidate"
            };
            assert_eq!(failure["message"], message);
            assert_eq!(failure["observation"], after);
        } else {
            result.unwrap();
        }
        let calls = &after["processes"].as_array().unwrap()
            [before["processes"].as_array().unwrap().len()..];
        let files = if change_selector {
            &[SELECTOR][..]
        } else {
            &[SELECTOR, CONFIG][..]
        };
        assert_eq!(calls.len(), files.len());
        for (call, path) in calls.iter().zip(files) {
            let argv = call["argv"].as_array().unwrap();
            assert!(argv.ends_with(&[json!("show"), json!(format!("{candidate}:{path}"))]));
            assert_eq!(call["exit_code"], 0);
        }
    }
}

#[cfg(test)]
fn processes(reader: &Reader) -> usize {
    expanded_observation(&reader)["processes"]
        .as_array()
        .unwrap()
        .len()
}

#[test]
fn snapshot_export_batches_literal_blobs_and_preserves_original_bytes() {
    if !git_fixture::isolated("snapshot_export_batches_literal_blobs_and_preserves_original_bytes")
    {
        return;
    }
    let h = Host::new(json!({"mode":"repository"}));
    h.save();
    fs::create_dir(h.root.join("objects")).unwrap();
    let mut originals = std::collections::BTreeMap::new();
    for n in 0..32u8 {
        let path = format!("objects/{n:02} café\t:key");
        let bytes = vec![n, 0xff, 0, b'\n'];
        fs::write(h.root.join(&path), &bytes).unwrap();
        originals.insert(path, bytes);
    }
    fs::write(h.root.join("empty"), b"").unwrap();
    std::os::unix::fs::symlink("objects/00 café\t:key", h.root.join("alias")).unwrap();
    let oid = commit(&h);
    let reader = h.open().unwrap();
    reader.verify_oid(&h.root, &oid).unwrap();
    let tree = reader.tree(&h.root, &oid).unwrap();
    // Already observed paths share their original receipt with the export.
    let first = originals.keys().next().unwrap();
    reader.blob(&h.root, &oid, first).unwrap();
    // The checkout is merely a candidate source. Missing and changed bytes
    // must still be fetched from the fixed Git revision.
    fs::write(h.root.join("objects/01 café\t:key"), b"changed").unwrap();
    fs::remove_file(h.root.join("objects/02 café\t:key")).unwrap();
    // Same length as the committed bytes. Only the object identity distinguishes it.
    fs::write(h.root.join("objects/03 café\t:key"), b"fake").unwrap();
    let before = processes(&reader);
    let dest = tempfile::tempdir().unwrap();
    reader
        .export_limited(&h.root, &oid, &tree, dest.path(), u64::MAX)
        .unwrap();
    for (path, bytes) in &originals {
        assert_eq!(fs::read(dest.path().join(path)).unwrap(), *bytes);
        assert!(
            fs::metadata(dest.path().join(path))
                .unwrap()
                .permissions()
                .readonly()
        );
    }
    assert_eq!(fs::read(dest.path().join("empty")).unwrap(), b"");
    assert_eq!(
        fs::read_link(dest.path().join("alias")).unwrap(),
        PathBuf::from(first)
    );
    let acquired = processes(&reader) - before;
    println!(
        "SNAPSHOT_EXPORT blobs={} git_processes={acquired}",
        tree.len()
    );
    assert!(
        acquired <= 3,
        "small immutable blobs must not launch one Git process per file: {acquired}"
    );
    let observed = expanded_observation(&reader);
    let fetched: Vec<_> = observed["processes"].as_array().unwrap()[before..]
        .iter()
        .filter(|process| process["argv"].as_array().unwrap().last() == Some(&json!("--batch")))
        .map(|process| process["stdout_bytes"].as_array().unwrap().len())
        .collect();
    assert!(
        !fetched.is_empty() && fetched.iter().sum::<usize>() < 500,
        "the snapshot fetched unchanged checkout bodies: {fetched:?}"
    );
    for process in observed["processes"].as_array().unwrap() {
        let process: chrono_harness::ProcessResult =
            serde_json::from_value(process.clone()).unwrap();
        chrono_harness::observation::process_success(&process).unwrap();
    }
    let next = tempfile::tempdir().unwrap();
    reader
        .export_limited(&h.root, &oid, &tree, next.path(), u64::MAX)
        .unwrap();
    assert_eq!(
        expanded_observation(&reader),
        observed,
        "reuse retains original processes"
    );
    fs::write(h.root.join(".git/config.worktree"), "drift").unwrap();
    let rejected = tempfile::tempdir().unwrap();
    assert!(
        reader
            .export_limited(&h.root, &oid, &tree, rejected.path(), u64::MAX)
            .is_err()
    );
    assert_eq!(
        expanded_observation(&reader),
        observed,
        "cached bytes retain input guards"
    );
}

#[test]
fn removed_large_object_keeps_fixed_bytes_out_of_request_and_checks_the_materialization() {
    if !git_fixture::isolated(
        "removed_large_object_keeps_fixed_bytes_out_of_request_and_checks_the_materialization",
    ) {
        return;
    }
    let h = Host::new(json!({"mode":"snapshot-materialization"}));
    h.save();
    let raw: Vec<_> = (0..150_000).map(|index| (index % 251) as u8).collect();
    fs::write(h.root.join("witness"), &raw).unwrap();
    let oid = commit(&h);
    fs::remove_file(h.root.join("witness")).unwrap();
    let reader = h.open().unwrap();
    reader.verify_oid(&h.root, &oid).unwrap();
    let tree = reader.tree(&h.root, &oid).unwrap();
    let witness = &tree[&chrono_harness::facts::TreePath::from_text("witness")];
    fs::write(h.root.join("expected-object"), &witness.oid).unwrap();
    fs::write(h.root.join("unpack-result"), &raw).unwrap();
    let export = |limit| {
        let destination = tempfile::tempdir().unwrap();
        reader.export_limited(&h.root, &oid, &tree, destination.path(), limit)?;
        Ok::<_, String>(fs::read(destination.path().join("witness")).unwrap())
    };
    assert_eq!(export(u64::MAX).unwrap(), raw);
    let observation = reader.observation();
    let original = observation["processes"]
        .as_array()
        .unwrap()
        .iter()
        .find(|p| {
            p["argv"]
                .as_array()
                .unwrap()
                .contains(&json!("unpack-file"))
        })
        .unwrap();
    assert_eq!(original["exit_code"], 0);
    assert_eq!(original["stdout_length"], ".merge_file_mock\n".len());
    assert!(
        observation["processes"]
            .as_array()
            .unwrap()
            .iter()
            .all(|p| p["stdout_length"].as_u64().unwrap() < raw.len() as u64)
    );
    assert!(export(1024).unwrap_err().contains("capacity exceeded"));
    fs::write(h.root.join("unpack-result"), vec![0; raw.len()]).unwrap();
    assert!(
        export(u64::MAX)
            .unwrap_err()
            .contains("differs from fixed tree")
    );
    fs::write(h.root.join("unpack-error"), b"").unwrap();
    let error = export(u64::MAX).unwrap_err();
    assert!(error.contains("Git facts process exit 17"));
    let observation = expanded_observation(&reader);
    let failed = observation["processes"].as_array().unwrap().last().unwrap();
    assert_eq!(failed["stderr_sha256"], sha256(b"original unpack error"));
    assert_eq!(failed["stdout_sha256"], sha256(b"original partial"));
}

#[test]
fn snapshot_metadata_parses_before_count_and_retains_its_failed_read() {
    if !git_fixture::isolated("snapshot_metadata_parses_before_count_and_retains_its_failed_read") {
        return;
    }
    let h = Host::new(json!({"mode":"batch-response","phase":"--batch-check"}));
    h.save();
    fs::write(h.root.join("payload"), b"original").unwrap();
    let commit = commit(&h);
    let reader = h.open().unwrap();
    reader.verify_oid(&h.root, &commit).unwrap();
    let tree = reader.tree(&h.root, &commit).unwrap();
    let entry = &tree[&chrono_harness::facts::TreePath::from_text("payload")];
    let row = format!("{} blob 8\n", entry.oid);
    fs::remove_file(h.root.join("payload")).unwrap();
    let cases = [
        (format!("bad\n{row}{row}"), "expected exact blob metadata"),
        (
            format!("{row}{row}"),
            "invalid snapshot object metadata count",
        ),
        (format!("{row}{row}bad\n"), "expected exact blob metadata"),
    ];
    for (input, expected) in cases {
        fs::write(h.root.join("response"), &input).unwrap();
        let before = processes(&reader);
        let dest = tempfile::tempdir().unwrap();
        let error = reader
            .export_limited(&h.root, &commit, &tree, dest.path(), u64::MAX)
            .unwrap_err();
        let report: Value =
            serde_json::from_str(error.strip_prefix("E_GIT_FACTS: ").unwrap()).unwrap();
        assert_eq!(report["message"], expected);
        let originals = expanded_observation(&reader);
        let calls = &originals["processes"].as_array().unwrap()[before..];
        assert_eq!(calls.len(), 1);
        assert_eq!(
            calls[0]["argv"].as_array().unwrap().last(),
            Some(&json!("--batch-check"))
        );
        assert_eq!(calls[0]["stdout_bytes"], json!(input.as_bytes()));
        assert_eq!(
            calls[0]["stdin_sha256"],
            sha256(format!("{}\n", entry.oid).as_bytes())
        );
        assert!(!dest.path().join("payload").exists());
    }
    fs::remove_file(h.root.join("response")).unwrap();
    let dest = tempfile::tempdir().unwrap();
    reader
        .export_limited(&h.root, &commit, &tree, dest.path(), u64::MAX)
        .unwrap();
    assert_eq!(fs::read(dest.path().join("payload")).unwrap(), b"original");
}

#[test]
fn snapshot_export_retains_failed_batch_and_reacquires_on_retry() {
    if !git_fixture::isolated("snapshot_export_retains_failed_batch_and_reacquires_on_retry") {
        return;
    }
    let (h, originals, oid) = registry_host(json!({"mode":"batch-fail"}), 20);
    let reader = h.open().unwrap();
    reader.verify_oid(&h.root, &oid).unwrap();
    let tree = reader.tree(&h.root, &oid).unwrap();
    for path in originals.keys() {
        fs::remove_file(h.root.join(path)).unwrap();
    }
    let dest = tempfile::tempdir().unwrap();
    let error = reader
        .export_limited(&h.root, &oid, &tree, dest.path(), u64::MAX)
        .unwrap_err();
    assert!(error.contains("Git facts process exit 17"), "{error}");
    let observed = expanded_observation(&reader);
    let failure = observed["processes"].as_array().unwrap().last().unwrap();
    assert_eq!(failure["exit_code"], 17);
    assert_eq!(failure["stdout_sha256"], sha256(b"original partial"));
    assert_eq!(failure["stderr_sha256"], sha256(b"original error"));
    fs::write(h.root.join("retry-ready"), b"").unwrap();
    reader
        .export_limited(&h.root, &oid, &tree, dest.path(), u64::MAX)
        .unwrap();
    assert!(processes(&reader) > observed["processes"].as_array().unwrap().len());
    for (path, bytes) in originals {
        assert_eq!(fs::read(dest.path().join(path)).unwrap(), bytes);
    }
    let after = expanded_observation(&reader);
    assert_eq!(
        &after["processes"].as_array().unwrap()[..observed["processes"].as_array().unwrap().len()],
        observed["processes"].as_array().unwrap()
    );
}

#[test]
fn fixed_registry_reads_reuse_real_acquisitions_without_replaying_observations() {
    if !git_fixture::isolated(
        "fixed_registry_reads_reuse_real_acquisitions_without_replaying_observations",
    ) {
        return;
    }
    let mut h = Host::new(json!({"mode":"repository"}));
    let mut registries = serde_json::Map::new();
    for role in ["judges", "projects", "filemap", "workflow"] {
        let path = format!(".chrono-harness/{role} café.json");
        fs::write(h.root.join(&path), format!("{{ \"role\":\"{role}\" }}\n\n")).unwrap();
        registries.insert(role.into(), json!(path));
    }
    h.config["registries"] = registries.into();
    select(&h, &selection());
    let candidate = commit(&h);
    let reader = Reader::for_config(&h.root, SELECTOR).unwrap();
    let start = std::time::Instant::now();
    reader.verify_oid(&h.root, &candidate).unwrap();
    reader.verify_config(&h.root, &candidate).unwrap();
    let first = reader
        .registry_snapshot(&h.root, &candidate, SELECTOR)
        .unwrap();
    let original = expanded_observation(&reader);
    let trace = fs::read(h.root.join("trace")).unwrap();
    for _ in 0..32 {
        reader.verify_config(&h.root, &candidate).unwrap();
        let next = reader
            .registry_snapshot(&h.root, &candidate, SELECTOR)
            .unwrap();
        assert_eq!(next.bytes, first.bytes);
        assert_eq!(next.values, first.values);
        assert_eq!(next.selection, first.selection);
        assert_eq!(next.effective_path, CONFIG);
    }
    println!(
        "FACTS_REUSE wall_seconds={} observation={}",
        start.elapsed().as_secs_f64(),
        expanded_observation(&reader)
    );
    assert_eq!(
        processes(&reader),
        verified_registry_processes(true),
        "version, commit/tree identities, selector/config, registry metadata and contents, and one sibling inventory"
    );
    assert_eq!(
        expanded_observation(&reader),
        original,
        "reuse is not a fresh process receipt"
    );
    assert_eq!(fs::read(h.root.join("trace")).unwrap(), trace);
    for process in original["processes"].as_array().unwrap() {
        let process = serde_json::from_value(process.clone()).unwrap();
        chrono_harness::observation::process_success(&process).unwrap();
    }
    let second = Reader::for_config(&h.root, SELECTOR).unwrap();
    second.verify_oid(&h.root, &candidate).unwrap();
    second.verify_config(&h.root, &candidate).unwrap();
    second
        .registry_snapshot(&h.root, &candidate, SELECTOR)
        .unwrap();
    assert_eq!(
        processes(&second),
        verified_registry_processes(true),
        "a new Reader acquires its own evidence"
    );
    assert_ne!(fs::read(h.root.join("trace")).unwrap(), trace);
}

#[test]
fn immutable_reuse_separates_root_oid_and_exact_path_and_preserves_binary_bytes() {
    if !git_fixture::isolated(
        "immutable_reuse_separates_root_oid_and_exact_path_and_preserves_binary_bytes",
    ) {
        return;
    }
    let h = Host::new(json!({"mode":"repository"}));
    h.save();
    let path = "payload café\t.bin";
    let bytes = b"\0\xff\nbody\0";
    fs::write(h.root.join(path), bytes).unwrap();
    fs::write(h.root.join("other.bin"), b"other").unwrap();
    let old = commit(&h);
    let reader = h.open().unwrap();
    reader.verify_oid(&h.root, &old).unwrap();
    assert_eq!(reader.blob(&h.root, &old, path).unwrap(), bytes);
    let original = expanded_observation(&reader);
    assert_eq!(reader.blob(&h.root, &old, path).unwrap(), bytes);
    assert_eq!(expanded_observation(&reader), original);
    assert_eq!(reader.blob(&h.root, &old, "other.bin").unwrap(), b"other");
    fs::write(h.root.join(path), b"new").unwrap();
    let new = commit(&h);
    reader.verify_oid(&h.root, &new).unwrap();
    assert_eq!(reader.blob(&h.root, &new, path).unwrap(), b"new");
    assert_eq!(reader.blob(&h.root, &old, path).unwrap(), bytes);
    let other = Host::new(json!({"mode":"repository"}));
    let count = processes(&reader);
    assert!(
        reader
            .blob(&other.root, &old, path)
            .unwrap_err()
            .contains("root mismatch")
    );
    assert!(
        reader
            .tree(&other.root, &old)
            .unwrap_err()
            .contains("root mismatch")
    );
    assert!(reader.blob(&h.root, &old, "../payload").is_err());
    assert_eq!(processes(&reader), count);
    // Each eligible key is acquired only once, without rewriting the receipt bytes.
    assert_eq!(count, 8);
    let legacy = Reader::legacy();
    assert_eq!(legacy.blob(&h.root, &old, path).unwrap(), bytes);
    assert!(legacy.blob(&other.root, &old, path).is_err());
}

#[test]
fn immutable_tree_reuse_preserves_live_checkout_and_original_evidence() {
    if !git_fixture::isolated("immutable_tree_reuse_preserves_live_checkout_and_original_evidence")
    {
        return;
    }
    let h = Host::new(json!({"mode":"repository"}));
    h.save();
    fs::write(h.root.join("payload"), b"original").unwrap();
    let old = commit(&h);
    let reader = h.open().unwrap();
    reader.verify_oid(&h.root, &old).unwrap();
    let tree = reader.tree(&h.root, &old).unwrap();
    let original = expanded_observation(&reader);
    assert_eq!(reader.tree(&h.root, &old).unwrap(), tree);
    assert_eq!(
        expanded_observation(&reader),
        original,
        "reuse must retain one original tree acquisition"
    );

    fs::write(h.root.join("payload"), b"changed").unwrap();
    assert!(
        reader
            .tracked_changes(&h.root, &old)
            .unwrap()
            .contains(&"payload".into())
    );
    let git = chrono_harness::resolve_program(&h.root, "git", None).unwrap();
    assert!(
        Command::new(git)
            .current_dir(&h.root)
            .args(["add", "payload"])
            .status()
            .unwrap()
            .success()
    );
    fs::write(h.root.join("payload"), b"original").unwrap();
    assert!(
        reader
            .tracked_changes(&h.root, &old)
            .unwrap()
            .contains(&"payload".into()),
        "a staged change is not cancelled by opposite worktree bytes"
    );
    let observed = expanded_observation(&reader);
    let reads = observed["processes"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|p| p["argv"].as_array().unwrap().iter().any(|v| v == "ls-tree"))
        .count();
    assert_eq!(reads, 1);
    let other = Host::new(json!({"mode":"repository"}));
    let count = processes(&reader);
    assert!(
        reader
            .tree(&other.root, &old)
            .unwrap_err()
            .contains("root mismatch")
    );
    assert_eq!(processes(&reader), count);

    let fresh = h.open().unwrap();
    fresh.verify_oid(&h.root, &old).unwrap();
    let count = processes(&fresh);
    assert_eq!(fresh.tree(&h.root, &old).unwrap(), tree);
    assert_eq!(processes(&fresh), count + 1);
    let before = reader.tree(&h.root, "HEAD").unwrap();
    fs::write(h.root.join("payload"), b"next commit").unwrap();
    let new = commit(&h);
    assert_ne!(
        reader.tree(&h.root, "HEAD").unwrap()["payload"],
        before["payload"]
    );
    reader.verify_oid(&h.root, &new).unwrap();
    assert_ne!(
        reader.tree(&h.root, &new).unwrap()["payload"],
        tree["payload"]
    );
    assert_eq!(reader.tree(&h.root, &old).unwrap(), tree);
}

#[test]
fn invalid_or_drifted_tree_acquisition_is_retried_without_reusing_failure() {
    if !git_fixture::isolated(
        "invalid_or_drifted_tree_acquisition_is_retried_without_reusing_failure",
    ) {
        return;
    }
    for drift in [false, true] {
        let h = Host::new(if drift {
            json!({"mode":"tree-drift"})
        } else {
            json!({"mode":"tree-malformed"})
        });
        h.save();
        fs::write(h.root.join("payload"), b"original").unwrap();
        let oid = commit(&h);
        let reader = h.open().unwrap();
        reader.verify_oid(&h.root, &oid).unwrap();
        fs::write(h.root.join("fail-tree"), b"").unwrap();
        let count = processes(&reader);
        assert!(reader.tree(&h.root, &oid).is_err());
        let original = expanded_observation(&reader)["processes"][count].clone();
        fs::remove_file(h.root.join("fail-tree")).unwrap();
        if drift {
            fs::remove_file(h.root.join(".git/config.worktree")).unwrap();
        }
        assert!(reader.tree(&h.root, &oid).unwrap().contains_key("payload"));
        assert_eq!(processes(&reader), count + 2);
        assert_eq!(expanded_observation(&reader)["processes"][count], original);
    }
}

#[test]
fn cached_immutable_bytes_still_reject_every_bound_guard_drift_before_effects() {
    if !git_fixture::isolated(
        "cached_immutable_bytes_still_reject_every_bound_guard_drift_before_effects",
    ) {
        return;
    }
    for case in [
        "selector",
        "config",
        "both",
        "tool",
        "guard-present",
        "guard-absent",
        "symlink",
    ] {
        let h = Host::new(json!({"mode":"repository"}));
        select(&h, &selection());
        fs::write(h.root.join("payload"), b"original").unwrap();
        let oid = commit(&h);
        let reader = Reader::for_config(&h.root, SELECTOR).unwrap();
        reader.verify_oid(&h.root, &oid).unwrap();
        assert_eq!(reader.blob(&h.root, &oid, "payload").unwrap(), b"original");
        assert!(reader.tree(&h.root, &oid).unwrap().contains_key("payload"));
        let trace = fs::read(h.root.join("trace")).unwrap();
        let count = processes(&reader);
        let original_receipts = expanded_observation(&reader);
        match case {
            "both" => {
                fs::write(h.root.join(SELECTOR), b"{}").unwrap();
                fs::write(h.root.join(CONFIG), b"{}").unwrap();
            }
            "selector" => fs::write(h.root.join(SELECTOR), b"{}").unwrap(),
            "config" => fs::write(h.root.join(CONFIG), b"{}").unwrap(),
            "tool" => {
                fs::remove_file(&h.tool).unwrap();
                fs::write(&h.tool, b"changed").unwrap();
            }
            "guard-present" => fs::write(h.root.join(".git/config"), b"changed").unwrap(),
            "guard-absent" => fs::write(h.root.join(".git/config.worktree"), b"changed").unwrap(),
            "symlink" => {
                fs::rename(
                    h.root.join(CONFIG),
                    h.root.join(".chrono-harness/original.json"),
                )
                .unwrap();
                std::os::unix::fs::symlink("original.json", h.root.join(CONFIG)).unwrap();
            }
            _ => unreachable!(),
        }
        for error in [
            reader.blob(&h.root, &oid, "payload").unwrap_err(),
            reader.tree(&h.root, &oid).unwrap_err(),
        ] {
            let failure: Value =
                serde_json::from_str(error.strip_prefix("E_GIT_FACTS: ").unwrap()).unwrap();
            assert_eq!(failure["observation"], reader.observation(), "{case}");
            match case {
                "selector" | "both" => {
                    assert_eq!(failure["message"], "Git config selector changed")
                }
                "config" => assert_eq!(failure["message"], "Git facts configuration changed"),
                _ => {}
            }
        }
        assert_eq!(processes(&reader), count, "{case}");
        assert_eq!(expanded_observation(&reader), original_receipts, "{case}");
        assert_eq!(fs::read(h.root.join("trace")).unwrap(), trace, "{case}");
    }
}

#[test]
fn failed_or_postprocess_drifted_blob_reads_are_never_reused() {
    if !git_fixture::isolated("failed_or_postprocess_drifted_blob_reads_are_never_reused") {
        return;
    }
    for drift in [false, true] {
        let body = if drift {
            json!({"mode":"blob-drift"})
        } else {
            json!({"mode":"blob-fail"})
        };
        let h = Host::new(body);
        h.save();
        fs::write(h.root.join("payload"), b"original\0\xff").unwrap();
        let oid = commit(&h);
        let reader = h.open().unwrap();
        reader.verify_oid(&h.root, &oid).unwrap();
        assert!(reader.blob(&h.root, &oid, "payload").is_err());
        let observed = expanded_observation(&reader);
        let failed_index = processes(&reader) - 1;
        let failed = &observed["processes"][failed_index];
        assert_eq!(failed["exit_code"], if drift { 0 } else { 17 });
        assert_eq!(
            failed["stdout_sha256"],
            sha256(if drift {
                b"original\0\xff"
            } else {
                b"original output"
            })
        );
        if drift {
            fs::remove_file(h.root.join(".git/config.worktree")).unwrap();
        } else {
            assert!(reader.blob(&h.root, &oid, "payload").is_err());
            assert_eq!(processes(&reader), failed_index + 2);
            assert_eq!(failed["stderr_sha256"], sha256(b"original error"));
        }
        fs::write(h.root.join("retry-ready"), b"").unwrap();
        assert_eq!(
            reader.blob(&h.root, &oid, "payload").unwrap(),
            b"original\0\xff"
        );
        let success = expanded_observation(&reader);
        assert_eq!(
            reader.blob(&h.root, &oid, "payload").unwrap(),
            b"original\0\xff"
        );
        assert_eq!(expanded_observation(&reader), success);
        assert_eq!(success["processes"][failed_index], *failed);
        println!("FACTS_RETRY drift={drift} observation={success}");
    }
}

#[test]
fn mutable_refs_index_checkout_and_untracked_facts_remain_fresh() {
    if !git_fixture::isolated("mutable_refs_index_checkout_and_untracked_facts_remain_fresh") {
        return;
    }
    let h = Host::new(json!({"mode":"repository"}));
    h.save();
    fs::write(h.root.join("payload"), b"old").unwrap();
    let old = commit(&h);
    let reader = h.open().unwrap();
    assert_eq!(reader.blob(&h.root, &old, "payload").unwrap(), b"old");
    assert_eq!(reader.blob(&h.root, "HEAD", "payload").unwrap(), b"old");
    let before = reader.checkout(&h.root, &old).unwrap();
    fs::write(h.root.join("payload"), b"new").unwrap();
    fs::write(h.root.join("new-untracked"), b"new").unwrap();
    let after = reader.checkout(&h.root, &old).unwrap();
    assert_ne!(before.tracked, after.tracked);
    assert!(after.untracked.iter().any(|path| path == "new-untracked"));
    let new = commit(&h);
    let count = processes(&reader);
    assert_eq!(reader.blob(&h.root, "HEAD", "payload").unwrap(), b"new");
    assert_eq!(reader.blob(&h.root, "HEAD", "payload").unwrap(), b"new");
    assert_eq!(processes(&reader), count + 2);
    assert_eq!(reader.checkout(&h.root, &new).unwrap().head, new);
    assert_eq!(reader.blob(&h.root, &old, "payload").unwrap(), b"old");
    let flags = reader.index_flags(&h.root).unwrap();
    let git = chrono_harness::resolve_program(&h.root, "git", None).unwrap();
    assert!(
        Command::new(git)
            .current_dir(&h.root)
            .args(["update-index", "--assume-unchanged", "payload"])
            .status()
            .unwrap()
            .success()
    );
    let changed_flags = reader.index_flags(&h.root).unwrap();
    assert_ne!(flags, changed_flags);
    assert!(
        changed_flags
            .iter()
            .any(|flag| flag.path == "payload" && flag.tag == "h")
    );
    for oid in ["f".repeat(40), "not-an-object".into()] {
        let count = processes(&reader);
        assert!(reader.blob(&h.root, &oid, "payload").is_err());
        assert!(reader.blob(&h.root, &oid, "payload").is_err());
        assert_eq!(
            processes(&reader),
            count + 2,
            "absence/failure is not cached"
        );
    }
}

#[test]
fn immutable_reuse_does_not_cross_reader_environment_or_binding_changes() {
    if !git_fixture::isolated(
        "immutable_reuse_does_not_cross_reader_environment_or_binding_changes",
    ) {
        return;
    }
    let mut h = Host::new(json!({"mode":"bound-value"}));
    h.config["environment"]["values"]["BOUND_VALUE"] = json!("first");
    h.save();
    fs::write(h.root.join("payload"), b"committed").unwrap();
    let oid = commit(&h);
    let first = h.open().unwrap();
    first.verify_oid(&h.root, &oid).unwrap();
    assert_eq!(first.blob(&h.root, &oid, "payload").unwrap(), b"first");
    let original = expanded_observation(&first);
    assert_eq!(first.blob(&h.root, &oid, "payload").unwrap(), b"first");
    assert_eq!(expanded_observation(&first), original);
    h.config["environment"]["values"]["BOUND_VALUE"] = json!("second");
    let second = h.open().unwrap();
    assert!(
        first
            .blob(&h.root, &oid, "payload")
            .unwrap_err()
            .contains("configuration changed")
    );
    assert_eq!(expanded_observation(&first), original);
    second.verify_oid(&h.root, &oid).unwrap();
    assert_eq!(second.blob(&h.root, &oid, "payload").unwrap(), b"second");
    let observed = expanded_observation(&second);
    assert_eq!(processes(&first), 4);
    assert_eq!(processes(&second), 4);
    assert_eq!(
        observed["processes"][3]["environment"]["BOUND_VALUE"],
        "second"
    );
    assert_eq!(observed["processes"][3]["stdout_sha256"], sha256(b"second"));
    println!("FACTS_BINDING first={original} second={observed}");
}

#[test]
fn oid_shaped_ref_for_another_object_format_is_still_mutable() {
    if !git_fixture::isolated("oid_shaped_ref_for_another_object_format_is_still_mutable") {
        return;
    }
    let h = Host::new(json!({"mode":"repository"}));
    h.save();
    fs::write(h.root.join("payload"), b"old").unwrap();
    let old = commit(&h);
    let git = chrono_harness::resolve_program(&h.root, "git", None).unwrap();
    let format = Command::new(&git)
        .current_dir(&h.root)
        .args(["rev-parse", "--show-object-format"])
        .output()
        .unwrap();
    assert!(format.status.success());
    let refname = "a".repeat(if format.stdout == b"sha1\n" { 64 } else { 40 });
    let update = |oid: &str| {
        assert!(
            Command::new(&git)
                .current_dir(&h.root)
                .args(["update-ref", &format!("refs/heads/{refname}"), oid])
                .status()
                .unwrap()
                .success()
        );
    };
    update(&old);
    let reader = h.open().unwrap();
    assert!(reader.verify_oid(&h.root, &refname).is_err());
    assert_eq!(reader.blob(&h.root, &refname, "payload").unwrap(), b"old");
    fs::write(h.root.join("payload"), b"new").unwrap();
    let new = commit(&h);
    update(&new);
    assert_eq!(reader.blob(&h.root, &refname, "payload").unwrap(), b"new");
    println!(
        "FACTS_HEX_REF observation={}",
        expanded_observation(&reader)
    );
}

#[test]
fn reads_before_a_successful_identity_observation_stay_fresh_without_extra_probes() {
    if !git_fixture::isolated(
        "reads_before_a_successful_identity_observation_stay_fresh_without_extra_probes",
    ) {
        return;
    }
    let h = Host::new(json!({"mode":"repository"}));
    h.save();
    fs::write(h.root.join("payload"), b"original").unwrap();
    let oid = commit(&h);
    let reader = h.open().unwrap();
    for count in [2, 3] {
        assert_eq!(reader.blob(&h.root, &oid, "payload").unwrap(), b"original");
        assert_eq!(processes(&reader), count);
    }
    assert!(
        !fs::read_to_string(h.root.join("trace"))
            .unwrap()
            .contains("rev-parse")
    );
    reader.verify_oid(&h.root, &oid).unwrap();
    assert_eq!(reader.blob(&h.root, &oid, "payload").unwrap(), b"original");
    let original = expanded_observation(&reader);
    assert_eq!(reader.blob(&h.root, &oid, "payload").unwrap(), b"original");
    assert_eq!(expanded_observation(&reader), original);
    assert_eq!(processes(&reader), 6);
}

#[test]
fn malformed_or_failed_identity_observations_never_enable_reuse() {
    if !git_fixture::isolated("malformed_or_failed_identity_observations_never_enable_reuse") {
        return;
    }
    for case in [
        "type",
        "framing",
        "oid",
        "binary",
        "empty",
        "mismatch",
        "failed",
        "tree-failed",
        "tree-malformed",
        "invalid",
        "missing",
    ] {
        let h = Host::new(json!({"mode":"identity"}));
        h.save();
        fs::write(h.root.join("payload"), b"original").unwrap();
        let oid = commit(&h);
        let response = match case {
            "type" => Some(format!("{oid} unknown\n").into_bytes()),
            "framing" => Some(format!("{oid}\nextra\n").into_bytes()),
            "oid" => Some(b"not-an-object commit\n".to_vec()),
            "binary" => Some(vec![0xff, 0]),
            "empty" => Some(vec![]),
            "mismatch" => Some(format!("{}\n", "f".repeat(40)).into_bytes()),
            _ => None,
        };
        if let Some(bytes) = &response {
            fs::write(h.root.join("object-response"), bytes).unwrap();
        }
        if case == "failed" {
            fs::write(h.root.join("identity-fail"), b"").unwrap();
        }
        if case == "tree-failed" {
            fs::write(h.root.join("tree-fail"), b"").unwrap();
        }
        if case == "tree-malformed" {
            fs::write(h.root.join("tree-response"), b"not-a-tree\n").unwrap();
        }
        let reader = h.open().unwrap();
        let requested = match case {
            "invalid" => "invalid".into(),
            "missing" => "f".repeat(40),
            _ => oid.clone(),
        };
        let result = reader.verify_oid(&h.root, &requested);
        if case == "tree-malformed" {
            // Preserve the original verify_oid return contract, while refusing reuse.
            assert_eq!(result.unwrap(), "not-a-tree");
        } else {
            assert!(result.is_err(), "{case}");
        }
        let observed = expanded_observation(&reader);
        if let Some(bytes) = &response {
            let process = observed["processes"].as_array().unwrap().last().unwrap();
            assert_eq!(process["stdout_bytes"], json!(bytes));
            assert_eq!(process["stdin_sha256"], sha256(b""));
        }
        if case == "failed" {
            let failed = observed["processes"].as_array().unwrap().last().unwrap();
            assert_eq!(failed["exit_code"], 17);
            assert_eq!(failed["stderr_sha256"], sha256(b"original error"));
        }
        assert!(
            !fs::read_to_string(h.root.join("trace"))
                .unwrap()
                .contains(" show ")
        );
        let count = processes(&reader);
        for added in [1, 2] {
            assert_eq!(reader.blob(&h.root, &oid, "payload").unwrap(), b"original");
            assert_eq!(processes(&reader), count + added, "{case}");
        }
        println!(
            "FACTS_MALFORMED case={case} observation={}",
            expanded_observation(&reader)
        );
    }
}

#[cfg(test)]
fn registry_host(
    body: Value,
    payload_length: usize,
) -> (Host, std::collections::BTreeMap<String, Vec<u8>>, String) {
    let mut h = Host::new(body);
    let mut paths = serde_json::Map::new();
    let mut originals = std::collections::BTreeMap::new();
    for role in ["judges", "projects", "filemap", "workflow"] {
        let path = format!(".chrono-harness/{role} café\t:key.json");
        let bytes = format!(
            "{{ \"role\":\"{role}\",\"payload\":\"{}\" }}\n\n",
            "x".repeat(payload_length)
        )
        .into_bytes();
        fs::write(h.root.join(&path), &bytes).unwrap();
        paths.insert(role.into(), json!(path));
        originals.insert(path, bytes);
    }
    h.config["registries"] = paths.into();
    h.save();
    let oid = commit(&h);
    (h, originals, oid)
}

#[test]
fn unverified_blob_batch_preserves_order_repetitions_and_first_error() {
    if !git_fixture::isolated("unverified_blob_batch_preserves_order_repetitions_and_first_error") {
        return;
    }
    let (h, originals, oid) = registry_host(json!({"mode":"repository"}), 11);
    // A complete OID alone cannot enable reuse. Every successful prefix read
    // must have its own process, even if it requests the same path twice.
    let reader = h.open().unwrap();
    let a = h.config["registries"]["workflow"].as_str().unwrap();
    let b = h.config["registries"]["projects"].as_str().unwrap();
    let paths = [a, a, b].map(str::to_owned);
    let before = processes(&reader);
    assert!(reader.blobs(&h.root, &oid, &[]).unwrap().is_empty());
    assert_eq!(processes(&reader), before);
    let rows = reader.blobs(&h.root, &oid, &paths).unwrap();
    assert_eq!(rows, [a, a, b].map(|p| originals[p].clone()));

    let bad = [b, "../invalid", a, "/last"].map(str::to_owned);
    assert_eq!(
        reader.blobs(&h.root, &oid, &bad).unwrap_err(),
        "invalid relative path: \"../invalid\""
    );
    let observation = expanded_observation(&reader);
    let reads = &observation["processes"].as_array().unwrap()[before..];
    assert_eq!(reads.len(), 4);
    for (process, path) in reads.iter().zip([a, a, b, b]) {
        let recorded: chrono_harness::ProcessResult =
            serde_json::from_value(process.clone()).unwrap();
        assert!(
            recorded
                .argv
                .ends_with(&["show".into(), format!("{oid}:{path}")])
        );
        assert_eq!(recorded.stdout_bytes, originals[path]);
        chrono_harness::observation::process_success(&recorded).unwrap();
    }
}

#[test]
fn registry_batch_retains_original_framed_processes_and_reuses_only_blob_ranges() {
    if !git_fixture::isolated(
        "registry_batch_retains_original_framed_processes_and_reuses_only_blob_ranges",
    ) {
        return;
    }
    let (h, originals, oid) = registry_host(json!({"mode":"repository"}), 40);
    let reader = h.open().unwrap();
    reader.verify_oid(&h.root, &oid).unwrap();
    let start = std::time::Instant::now();
    let snapshot = reader.registry_snapshot(&h.root, &oid, CONFIG).unwrap();
    let elapsed = start.elapsed().as_secs_f64();
    for (path, bytes) in &originals {
        assert_eq!(&snapshot.bytes[path], bytes);
    }
    let observed = expanded_observation(&reader);
    println!("REGISTRY_ACQUISITION wall_seconds={elapsed} observation={observed}");
    assert_eq!(
        processes(&reader),
        verified_registry_processes(false),
        "version, commit/tree identities, config, metadata and contents, and one sibling inventory"
    );
    let process_list = observed["processes"].as_array().unwrap();
    let metadata: chrono_harness::ProcessResult =
        serde_json::from_value(process_list[4].clone()).unwrap();
    let contents: chrono_harness::ProcessResult =
        serde_json::from_value(process_list[5].clone()).unwrap();
    assert_eq!(metadata.argv.last().unwrap(), "--batch-check");
    assert_eq!(contents.argv.last().unwrap(), "--batch");
    let paths = chrono_harness::facts::registry_paths(&h.config, CONFIG).unwrap();
    let input = paths[1..]
        .iter()
        .map(|p| format!("{oid}:{p}\n"))
        .collect::<String>();
    assert_eq!(metadata.stdin_sha256, sha256(input.as_bytes()));
    let lines = metadata.stdout.lines().collect::<Vec<_>>();
    assert_eq!(lines.len(), 4);
    let content_input = lines
        .iter()
        .map(|line| format!("{}\n", line.split(' ').next().unwrap()))
        .collect::<String>();
    assert_eq!(contents.stdin_sha256, sha256(content_input.as_bytes()));
    let mut framed = vec![];
    for (line, path) in lines.iter().zip(&paths[1..]) {
        assert!(line.contains(" blob "));
        assert_eq!(
            line.split(' ').nth(2).unwrap().parse::<usize>().unwrap(),
            originals[path].len()
        );
        framed.extend_from_slice(format!("{line}\n").as_bytes());
        framed.extend_from_slice(&originals[path]);
        framed.push(b'\n');
    }
    assert_eq!(contents.stdout_bytes, framed);
    chrono_harness::observation::process_success(&metadata).unwrap();
    chrono_harness::observation::process_success(&contents).unwrap();
    for (path, bytes) in originals {
        assert_eq!(reader.blob(&h.root, &oid, &path).unwrap(), bytes);
    }
    assert_eq!(
        reader
            .registry_snapshot(&h.root, &oid, CONFIG)
            .unwrap()
            .bytes,
        snapshot.bytes
    );
    assert_eq!(
        expanded_observation(&reader),
        observed,
        "reuse retains the original receipt"
    );

    // Mixed requests retain the caller's order, but Git sees just the first
    // occurrence of each missing path. An invalid suffix prevents all reads.
    let reader = h.open().unwrap();
    reader.verify_oid(&h.root, &oid).unwrap();
    let [cached, later, first, last] = [1, 2, 3, 4].map(|i| paths[i].clone());
    assert_eq!(
        reader.blob(&h.root, &oid, &cached).unwrap(),
        snapshot.bytes[&cached]
    );
    let before = processes(&reader);
    let bad = [
        first.clone(),
        first.clone(),
        "../bad".into(),
        "/last".into(),
    ];
    assert_eq!(
        reader.blobs(&h.root, &oid, &bad).unwrap_err(),
        "invalid relative path: \"../bad\""
    );
    assert_eq!(processes(&reader), before);
    let order = [
        first.clone(),
        cached.clone(),
        first.clone(),
        later.clone(),
        cached,
        last.clone(),
    ];
    let expected = order.each_ref().map(|p| snapshot.bytes[p].clone());
    assert_eq!(reader.blobs(&h.root, &oid, &order).unwrap(), expected);
    let mixed = expanded_observation(&reader);
    let calls = mixed["processes"].as_array().unwrap();
    assert_eq!(calls.len(), before + 2);
    let meta: chrono_harness::ProcessResult =
        serde_json::from_value(calls[before].clone()).unwrap();
    assert_eq!(meta.argv.last().unwrap(), "--batch-check");
    assert_eq!(
        meta.stdin_sha256,
        sha256(format!("{oid}:{first}\n{oid}:{later}\n{oid}:{last}\n").as_bytes())
    );
    assert_eq!(meta.stdout.lines().count(), 3);
    assert_eq!(
        calls[before + 1]["argv"]
            .as_array()
            .unwrap()
            .last()
            .unwrap(),
        "--batch"
    );
    assert_eq!(reader.blobs(&h.root, &oid, &order).unwrap(), expected);
    assert_eq!(expanded_observation(&reader), mixed);

    // The second frame has no content. Neither surrounding LF belongs to
    // the empty blob, even when the next object is itself a single LF.
    let h = Host::new(json!({"mode":"repository"}));
    let paths = ["before", "empty", "after"].map(str::to_owned);
    let expected = [vec![0xff, 0], vec![], vec![b'\n']];
    for (path, bytes) in paths.iter().zip(&expected) {
        fs::write(h.root.join(path), bytes).unwrap();
    }
    h.save();
    let oid = commit(&h);
    let reader = h.open().unwrap();
    reader.verify_oid(&h.root, &oid).unwrap();
    let before = processes(&reader);
    assert_eq!(reader.blobs(&h.root, &oid, &paths).unwrap(), expected);
    assert_eq!(processes(&reader), before + 2);
    let original = expanded_observation(&reader);
    for i in [1, 2, 0, 1] {
        assert_eq!(reader.blob(&h.root, &oid, &paths[i]).unwrap(), expected[i]);
    }
    assert_eq!(expanded_observation(&reader), original);
}

#[test]
fn registry_batch_partitions_within_original_limit_and_preserves_exact_limit_blobs() {
    if !git_fixture::isolated(
        "registry_batch_partitions_within_original_limit_and_preserves_exact_limit_blobs",
    ) {
        return;
    }
    for exact_limit in [false, true] {
        let (mut h, mut originals, _) = registry_host(json!({"mode":"repository"}), 700);
        h.config["protocol"]["stdout_limit_bytes"] = json!(2048);
        if exact_limit {
            for (path, bytes) in &mut originals {
                *bytes = format!("{{\"p\":\"{}\"}}", "x".repeat(2040)).into_bytes();
                assert_eq!(bytes.len(), 2048);
                fs::write(h.root.join(path), &bytes).unwrap();
            }
        }
        h.save();
        let oid = commit(&h);
        let reader = h.open().unwrap();
        reader.verify_oid(&h.root, &oid).unwrap();
        let snapshot = reader.registry_snapshot(&h.root, &oid, CONFIG).unwrap();
        for (path, bytes) in originals {
            assert_eq!(snapshot.bytes[&path], bytes);
            assert_eq!(reader.blob(&h.root, &oid, &path).unwrap(), bytes);
        }
        for process in expanded_observation(&reader)["processes"]
            .as_array()
            .unwrap()
        {
            let p: chrono_harness::ProcessResult = serde_json::from_value(process.clone()).unwrap();
            assert!(p.stdout_bytes.len() <= 2048);
            chrono_harness::observation::process_success(&p).unwrap();
        }
    }
}

#[test]
fn registry_batch_failures_and_malformed_originals_are_retained_and_never_reused() {
    if !git_fixture::isolated(
        "registry_batch_failures_and_malformed_originals_are_retained_and_never_reused",
    ) {
        return;
    }
    for phase in ["--batch-check", "--batch"] {
        for response in [
            b"".as_slice(),
            b"not-an-object blob 1\n",
            b"0000000000000000000000000000000000000000 blob 0\n",
            b"tree tree 1\n",
            b"missing missing\n",
            b"malformed\0\xff",
            b"extra\n",
        ] {
            let body = json!({"mode":"batch-response","phase":phase});
            let (h, _, oid) = registry_host(body, 20);
            let reader = h.open().unwrap();
            reader.verify_oid(&h.root, &oid).unwrap();
            fs::write(h.root.join("response"), response).unwrap();
            for _ in 0..2 {
                let before = processes(&reader);
                let result = reader.registry_snapshot(&h.root, &oid, CONFIG);
                assert!(result.is_err(), "{phase}: {response:?}");
                let error = result.err().unwrap();
                assert!(processes(&reader) > before, "{phase}: {error}");
                let observed = expanded_observation(&reader);
                let last = observed["processes"].as_array().unwrap().last().unwrap();
                assert_eq!(last["stdout_bytes"], json!(response), "{phase}: {error}");
                assert_eq!(last["stdout_sha256"], sha256(response));
                assert_eq!(last["exit_code"], 0);
            }
            fs::remove_file(h.root.join("response")).unwrap();
            assert!(reader.registry_snapshot(&h.root, &oid, CONFIG).is_ok());
        }
    }
    for drift in [false, true] {
        let body = if drift {
            json!({"mode":"batch-drift"})
        } else {
            json!({"mode":"batch-fail"})
        };
        let (h, _, oid) = registry_host(body, 20);
        let reader = h.open().unwrap();
        reader.verify_oid(&h.root, &oid).unwrap();
        assert!(reader.registry_snapshot(&h.root, &oid, CONFIG).is_err());
        let observed = expanded_observation(&reader);
        let failed_index = processes(&reader) - 1;
        let failed = observed["processes"][failed_index].clone();
        assert_eq!(failed["exit_code"], if drift { 0 } else { 17 });
        if drift {
            fs::remove_file(h.root.join(".git/config.worktree")).unwrap();
        } else {
            assert_eq!(failed["stdout_sha256"], sha256(b"original partial"));
            assert_eq!(failed["stderr_sha256"], sha256(b"original error"));
        }
        fs::write(h.root.join("retry-ready"), b"").unwrap();
        assert!(reader.registry_snapshot(&h.root, &oid, CONFIG).is_ok());
        assert_eq!(
            expanded_observation(&reader)["processes"][failed_index],
            failed
        );
    }
}

#[test]
fn registry_batch_rejects_corrupted_lengths_identities_payloads_and_framing() {
    if !git_fixture::isolated(
        "registry_batch_rejects_corrupted_lengths_identities_payloads_and_framing",
    ) {
        return;
    }
    let body = json!({"mode":"batch-response","phase":"--batch"});
    let (h, _, oid) = registry_host(body, 30);
    let first = h.open().unwrap();
    first.verify_oid(&h.root, &oid).unwrap();
    first.registry_snapshot(&h.root, &oid, CONFIG).unwrap();
    let observed = expanded_observation(&first);
    let valid: chrono_harness::ProcessResult = serde_json::from_value(
        observed["processes"]
            .as_array()
            .unwrap()
            .iter()
            .find(|p| {
                p["argv"]
                    .as_array()
                    .is_some_and(|a| a.last().is_some_and(|v| v == "--batch"))
            })
            .unwrap()
            .clone(),
    )
    .unwrap();
    let header_end = valid.stdout_bytes.iter().position(|b| *b == b'\n').unwrap();
    for case in [
        "oid",
        "type",
        "length",
        "payload",
        "terminator",
        "truncated",
        "trailing",
    ] {
        let mut raw = valid.stdout_bytes.clone();
        match case {
            "oid" => raw[0] = if raw[0] == b'a' { b'b' } else { b'a' },
            "type" => raw[41] = b't',
            "length" => raw[header_end - 1] = b'9',
            "payload" => raw[header_end + 1] = b'\0',
            "terminator" => *raw.last_mut().unwrap() = b'\0',
            "truncated" => {
                raw.truncate(header_end + 2);
            }
            "trailing" => raw.extend_from_slice(b"extra\n"),
            _ => unreachable!(),
        }
        fs::write(h.root.join("response"), &raw).unwrap();
        let reader = h.open().unwrap();
        reader.verify_oid(&h.root, &oid).unwrap();
        for _ in 0..2 {
            let before = processes(&reader);
            assert!(
                reader.registry_snapshot(&h.root, &oid, CONFIG).is_err(),
                "{case}"
            );
            assert!(processes(&reader) > before);
            let observed = expanded_observation(&reader);
            let last = observed["processes"].as_array().unwrap().last().unwrap();
            assert_eq!(last["stdout_bytes"], json!(raw));
            assert_eq!(last["stdout_sha256"], sha256(&raw));
        }
    }
}

#[test]
fn registry_batch_keeps_configured_process_output_and_time_failures() {
    if !git_fixture::isolated("registry_batch_keeps_configured_process_output_and_time_failures") {
        return;
    }
    for case in ["output", "time"] {
        let body = if case == "output" {
            json!({"mode":"batch-output"})
        } else {
            json!({"mode":"batch-time"})
        };
        let (mut h, _, _) = registry_host(body, 20);
        h.config["protocol"]["stdout_limit_bytes"] = json!(2048);
        h.save();
        let oid = commit(&h);
        fs::write(h.root.join("oversized"), vec![b'x'; 4096]).unwrap();
        let reader = h.open().unwrap();
        reader.verify_oid(&h.root, &oid).unwrap();
        assert!(
            reader.registry_snapshot(&h.root, &oid, CONFIG).is_err(),
            "{case}"
        );
        let observed = expanded_observation(&reader);
        let last = observed["processes"].as_array().unwrap().last().unwrap();
        assert_eq!(
            last["failure"],
            if case == "output" {
                "process output limit exceeded"
            } else {
                "process timed out"
            }
        );
        assert_eq!(
            last["stdout_bytes"].as_array().unwrap().len(),
            if case == "output" { 2048 } else { 0 }
        );
    }
}

#[test]
fn registry_batch_ranges_preserve_selector_root_and_all_bound_guards() {
    if !git_fixture::isolated("registry_batch_ranges_preserve_selector_root_and_all_bound_guards") {
        return;
    }
    for case in [
        "selector",
        "config",
        "tool",
        "guard-present",
        "guard-absent",
        "root",
    ] {
        let (h, originals, _) = registry_host(json!({"mode":"repository"}), 20);
        select(&h, &selection());
        let oid = commit(&h);
        let reader = Reader::for_config(&h.root, SELECTOR).unwrap();
        reader.verify_oid(&h.root, &oid).unwrap();
        reader.registry_snapshot(&h.root, &oid, SELECTOR).unwrap();
        let original = expanded_observation(&reader);
        let path = originals.keys().next().unwrap();
        let other = tempfile::tempdir().unwrap();
        let root = if case == "root" {
            other.path()
        } else {
            &h.root
        };
        match case {
            "selector" => fs::write(h.root.join(SELECTOR), b"{}").unwrap(),
            "config" => fs::write(h.root.join(CONFIG), b"{}").unwrap(),
            "tool" => {
                fs::remove_file(&h.tool).unwrap();
                fs::write(&h.tool, b"changed").unwrap();
            }
            "guard-present" => fs::write(h.root.join(".git/config"), b"changed").unwrap(),
            "guard-absent" => fs::write(h.root.join(".git/config.worktree"), b"changed").unwrap(),
            "root" => {}
            _ => unreachable!(),
        }
        let single_error = reader.blob(root, &oid, path).unwrap_err();
        let paths = originals.keys().cloned().collect::<Vec<_>>();
        let batch_error = reader.blobs(root, &oid, &paths).unwrap_err();
        assert_eq!(batch_error, single_error, "{case}");
        assert_eq!(
            expanded_observation(&reader),
            original,
            "{case}: reject before process effects"
        );
    }
}

#[test]
fn unverified_registry_endpoints_and_mutable_refs_keep_original_reads() {
    if !git_fixture::isolated("unverified_registry_endpoints_and_mutable_refs_keep_original_reads")
    {
        return;
    }
    let (h, originals, old) = registry_host(json!({"mode":"repository"}), 20);
    let reader = h.open().unwrap();
    for _ in 0..2 {
        let before = processes(&reader);
        let snapshot = reader.registry_snapshot(&h.root, &old, CONFIG).unwrap();
        assert_eq!(processes(&reader), before + uncached_registry_reads());
        assert_eq!(
            snapshot.bytes[originals.keys().next().unwrap()],
            originals.values().next().unwrap().clone()
        );
    }
    reader.verify_oid(&h.root, &old).unwrap();
    let before = processes(&reader);
    reader.registry_snapshot(&h.root, "HEAD", CONFIG).unwrap();
    assert_eq!(processes(&reader), before + uncached_registry_reads());
    let path = originals.keys().next().unwrap();
    fs::write(h.root.join(path), b"{\"changed\":true}").unwrap();
    let new = commit(&h);
    assert_ne!(new, old);
    assert_eq!(
        reader
            .registry_snapshot(&h.root, "HEAD", CONFIG)
            .unwrap()
            .values[path]["changed"],
        true
    );
    assert!(
        reader
            .registry_snapshot(&h.root, &old, CONFIG)
            .unwrap()
            .values[path]["changed"]
            .is_null()
    );
    assert!(
        Reader::legacy()
            .registry_snapshot(&h.root, &old, CONFIG)
            .is_ok()
    );
}

#[test]
fn immutable_input_contract_reads_complete_large_bytes_with_original_processes() {
    if !git_fixture::isolated(
        "immutable_input_contract_reads_complete_large_bytes_with_original_processes",
    ) {
        return;
    }
    let h = Host::new(json!({"mode":"repository"}));
    let original = vec![b'x'; 2_022_211];
    let path = ".chrono-harness/immutable-input.json";
    fs::write(h.root.join(path), &original).unwrap();
    let oid = commit(&h);
    let git = chrono_harness::resolve_program(&h.root, "git", None).unwrap();
    let digest = sha256(&fs::read(&git).unwrap());
    let mut spec = chrono_harness::CommandSpec {
        program: git.to_str().unwrap().into(),
        args: vec![
            "--no-replace-objects".into(),
            "show".into(),
            format!("{oid}:{path}"),
        ],
        env: [
            ("GIT_CONFIG_NOSYSTEM".into(), "1".into()),
            ("GIT_CONFIG_GLOBAL".into(), "/dev/null".into()),
        ]
        .into(),
        timeout_seconds: 30,
        output_limit_bytes: 1_048_576,
    };
    let ordinary = chrono_harness::run_process_observed(&h.root, &spec, &[], &digest).unwrap();
    assert_eq!(
        ordinary.failure.as_deref(),
        Some("process output limit exceeded")
    );
    assert_eq!(ordinary.stdout_bytes.len(), 1_048_576);
    let mut receipts = vec![];
    let acquired = chrono_harness::facts::acquire_immutable_input(
        &oid,
        path,
        2_097_152,
        |args, input, limit| {
            spec.args = std::iter::once("--no-replace-objects".into())
                .chain(args.iter().map(|s| s.to_string()))
                .collect();
            let process = match limit {
                Some(limit) => {
                    chrono_harness::run_process_observed_data(&h.root, &spec, input, &digest, limit)
                }
                None => chrono_harness::run_process_observed(&h.root, &spec, input, &digest),
            }?;
            let result = chrono_harness::observation::process_success(&process)
                .map(|_| process.stdout_bytes.clone());
            receipts.push(process);
            result
        },
    )
    .unwrap();
    assert_eq!(acquired, original);
    assert_eq!(receipts.len(), 2);
    let content = &receipts[1];
    assert_eq!(content.stdout_bytes, original);
    assert_eq!(content.stdout_sha256, sha256(&original));
    assert_eq!(content.exit_code, 0);
    assert!(content.failure.is_none());
    assert!(content.stderr_bytes.is_empty());
    assert_eq!(content.stdin_sha256, sha256(b""));
    println!(
        "IMMUTABLE_INPUT bytes={} sha256={} diagnostic_limit={} data_declaration={} processes={}",
        acquired.len(),
        sha256(&acquired),
        spec.output_limit_bytes,
        2_097_152,
        receipts.len()
    );

    let mut metadata_calls = 0;
    let error = chrono_harness::facts::acquire_immutable_input(
        &oid,
        path,
        original.len() - 1,
        |args, input, limit| {
            assert_eq!(
                limit, None,
                "oversized data must be refused before acquisition"
            );
            metadata_calls += 1;
            spec.args = std::iter::once("--no-replace-objects".into())
                .chain(args.iter().map(|s| s.to_string()))
                .collect();
            let process = chrono_harness::run_process_observed(&h.root, &spec, input, &digest)?;
            chrono_harness::observation::process_success(&process)?;
            Ok(process.stdout_bytes)
        },
    )
    .unwrap_err();
    assert!(error.contains("declared limit"), "{error}");
    assert_eq!(metadata_calls, 1);

    let mut calls = 0;
    let mismatch = chrono_harness::facts::acquire_immutable_input(
        &oid,
        path,
        original.len(),
        |_, _, limit| {
            calls += 1;
            Ok(if limit.is_none() {
                receipts[0].stdout_bytes.clone()
            } else {
                vec![b'y'; original.len()]
            })
        },
    )
    .unwrap_err();
    assert_eq!(calls, 2);
    assert!(mismatch.contains("differ from object metadata"));
}

#[test]
fn immutable_input_data_transport_keeps_stderr_and_failure_bounds() {
    if !git_fixture::isolated("immutable_input_data_transport_keeps_stderr_and_failure_bounds") {
        return;
    }
    let h = Host::new(json!({"mode":"data-response"}));
    fs::write(h.root.join("data-stdout"), b"original partial\xff").unwrap();
    fs::write(h.root.join("data-stderr"), b"original error\xfe").unwrap();
    let spec = chrono_harness::CommandSpec {
        program: h.tool.to_str().unwrap().into(),
        args: vec![],
        env: Default::default(),
        timeout_seconds: 30,
        output_limit_bytes: 1024,
    };
    let digest = sha256(&fs::read(&h.tool).unwrap());
    for limit in [0, 64 * 1024 * 1024 + 1] {
        assert!(
            chrono_harness::run_process_observed_data(&h.root, &spec, &[], &digest, limit)
                .unwrap_err()
                .contains("transport bound")
        );
    }
    let failed =
        chrono_harness::run_process_observed_data(&h.root, &spec, &[], &digest, 2_097_152).unwrap();
    assert_eq!(failed.exit_code, 17);
    assert!(failed.failure.is_none());
    assert_eq!(failed.stdout_bytes, b"original partial\xff");
    assert_eq!(failed.stderr_bytes, b"original error\xfe");
    fs::write(h.root.join("data-stderr"), vec![b'e'; 2048]).unwrap();
    let bounded =
        chrono_harness::run_process_observed_data(&h.root, &spec, &[], &digest, 2_097_152).unwrap();
    assert_eq!(
        bounded.failure.as_deref(),
        Some("process output limit exceeded")
    );
    assert_eq!(bounded.stderr_bytes, vec![b'e'; 1024]);
    assert_eq!(bounded.stderr_sha256, sha256(&vec![b'e'; 1024]));
    fs::write(h.root.join("data-stderr"), b"").unwrap();
    fs::write(h.root.join("data-stdout"), vec![b'x'; 1025]).unwrap();
    let bounded =
        chrono_harness::run_process_observed_data(&h.root, &spec, &[], &digest, 1024).unwrap();
    assert_eq!(
        bounded.failure.as_deref(),
        Some("process output limit exceeded")
    );
    assert_eq!(bounded.stdout_bytes, vec![b'x'; 1024]);
    assert!(
        chrono_harness::run_process_observed_data(&h.root, &spec, &[], &"0".repeat(64), 2048)
            .unwrap_err()
            .contains("digest mismatch")
    );
}

#[test]
fn immutable_input_verifies_complete_sha1_and_sha256_blobs_including_empty_data() {
    for (original, sha1) in [
        (&b"hello\n"[..], "ce013625030ba8dba906f756967f9e9ca394464a"),
        (&b""[..], "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391"),
    ] {
        let framed = [format!("blob {}\0", original.len()).as_bytes(), original].concat();
        for object in [sha1.to_string(), sha256(&framed)] {
            let commit = "a".repeat(object.len());
            let metadata = format!("{object} blob {}\n", original.len()).into_bytes();
            // A successful result requires both exact length and the Git object
            // hash, rather than just the process stream's SHA-256 receipt.
            let variants = [
                original.to_vec(),
                original.iter().copied().chain([b'x']).collect(),
                original
                    .get(..original.len().saturating_sub(1))
                    .unwrap()
                    .to_vec(),
                vec![b'y'; original.len()],
            ];
            for bytes in variants {
                let mut calls = 0;
                let result = chrono_harness::facts::acquire_immutable_input(
                    &commit,
                    "inputs/literal λ.json",
                    1024,
                    |args, input, bound| {
                        calls += 1;
                        if bound.is_none() {
                            assert_eq!(args, ["cat-file", "--batch-check", "-z"]);
                            assert_eq!(
                                input,
                                format!("{commit}:inputs/literal λ.json\0").as_bytes()
                            );
                            Ok(metadata.clone())
                        } else {
                            assert_eq!(bound, Some(original.len().max(1)));
                            assert_eq!(args, ["cat-file", "blob", object.as_str()]);
                            assert!(input.is_empty());
                            Ok(bytes.clone())
                        }
                    },
                );
                assert_eq!(calls, 2);
                if bytes == original {
                    assert_eq!(result.unwrap(), original);
                } else {
                    assert!(result.unwrap_err().contains("differ from object metadata"));
                }
            }
        }
    }
}

#[test]
fn immutable_input_rejects_invalid_metadata_and_preserves_acquisition_errors() {
    let commit = "a".repeat(40);
    let object = "ce013625030ba8dba906f756967f9e9ca394464a";
    for metadata in [
        vec![0xff],
        format!("{object} blob 6").into_bytes(),
        format!("{object} tree 6\n").into_bytes(),
        format!("{object} blob 06\n").into_bytes(),
        format!("{object} blob -1\n").into_bytes(),
        format!("{object} blob 999999999999999999999999\n").into_bytes(),
        format!("{object} blob 6\n{object} blob 6\n").into_bytes(),
        format!("{} blob 6\n", "f".repeat(64)).into_bytes(),
        format!("{} blob 6\n", "z".repeat(40)).into_bytes(),
        format!("{commit}:absent missing\n").into_bytes(),
    ] {
        let mut calls = 0;
        assert!(
            chrono_harness::facts::acquire_immutable_input(
                &commit,
                "input",
                1024,
                |_, _, bound| {
                    calls += 1;
                    assert_eq!(
                        bound, None,
                        "invalid metadata must not launch a content read"
                    );
                    Ok(metadata.clone())
                },
            )
            .is_err()
        );
        assert_eq!(calls, 1);
    }
    for fail_data in [false, true] {
        let mut calls = 0;
        let original_error = "original process failure: exit 17, binary stderr retained";
        let error = chrono_harness::facts::acquire_immutable_input(
            &commit,
            "input",
            1024,
            |_, _, bound| {
                calls += 1;
                if fail_data && bound.is_none() {
                    Ok(format!("{object} blob 6\n").into_bytes())
                } else {
                    Err(original_error.into())
                }
            },
        )
        .unwrap_err();
        assert_eq!(error, original_error);
        assert_eq!(calls, if fail_data { 2 } else { 1 });
    }
}

#[test]
fn git_mock_fetch_imports_missing_history_without_rewriting_existing_objects() {
    if !git_fixture::isolated(
        "git_mock_fetch_imports_missing_history_without_rewriting_existing_objects",
    ) {
        return;
    }
    let directory = tempfile::tempdir().unwrap();
    let remote = directory.path().join("remote");
    let local = directory.path().join("local");
    for root in [&remote, &local] {
        fs::create_dir(root).unwrap();
    }
    let call = |root: &std::path::Path, args: &[&str]| {
        Command::new(git_fixture::program())
            .current_dir(root)
            .args(args)
            .output()
            .unwrap()
    };
    let ok = |root: &std::path::Path, args: &[&str]| {
        let output = call(root, args);
        assert!(output.status.success(), "{args:?}: {output:?}");
        assert!(output.stderr.is_empty(), "{args:?}: {output:?}");
        String::from_utf8(output.stdout).unwrap().trim().to_owned()
    };
    for root in [&remote, &local] {
        ok(root, &["init", "-q", "-b", "dev"]);
    }
    for name in ["payload", "same-payload"] {
        fs::write(remote.join(name), b"shared immutable bytes\n").unwrap();
    }
    ok(&remote, &["add", "."]);
    ok(&remote, &["commit", "-qm", "base"]);
    let base = ok(&remote, &["rev-parse", "HEAD"]);
    fs::write(remote.join("new-payload"), b"new bytes\n").unwrap();
    ok(&remote, &["add", "."]);
    ok(&remote, &["commit", "-qm", "head"]);
    let head = ok(&remote, &["rev-parse", "HEAD"]);
    ok(
        &local,
        &["remote", "add", "origin", remote.to_str().unwrap()],
    );
    ok(&local, &["fetch", "--depth=1", "origin", "dev"]);
    assert_eq!(ok(&local, &["rev-parse", "FETCH_HEAD"]), head);
    assert!(!call(&local, &["cat-file", "-e", &base]).status.success());
    let original_time = std::time::UNIX_EPOCH + std::time::Duration::from_secs(100);
    let originals: Vec<_> = fs::read_dir(local.join(".git/objects"))
        .unwrap()
        .map(|entry| {
            let path = entry.unwrap().path();
            fs::File::options()
                .write(true)
                .open(&path)
                .unwrap()
                .set_times(fs::FileTimes::new().set_modified(original_time))
                .unwrap();
            let bytes = fs::read(&path).unwrap();
            (path, bytes)
        })
        .collect();
    ok(&local, &["fetch", "--unshallow", "origin", "dev"]);
    for (path, bytes) in originals {
        assert_eq!(fs::read(&path).unwrap(), bytes, "{}", path.display());
        assert_eq!(
            fs::metadata(&path).unwrap().modified().unwrap(),
            original_time,
            "fetch rewrote existing immutable object {}",
            path.display()
        );
    }
    ok(&local, &["cat-file", "-e", &base]);
    assert!(!local.join(".git/shallow").exists());
    assert_eq!(
        ok(&local, &["show", "FETCH_HEAD:same-payload"]),
        "shared immutable bytes"
    );
    assert_eq!(ok(&local, &["show", "FETCH_HEAD:new-payload"]), "new bytes");
    let failed = call(&local, &["fetch", "origin", "missing-branch"]);
    assert!(!failed.status.success(), "{failed:?}");
    assert!(!failed.stderr.is_empty(), "{failed:?}");
    assert_eq!(ok(&local, &["rev-parse", "FETCH_HEAD"]), head);
}

#[test]
fn selected_git_mock_models_revision_cas_and_linked_metadata_without_external_git() {
    if !git_fixture::isolated(
        "selected_git_mock_models_revision_cas_and_linked_metadata_without_external_git",
    ) {
        return;
    }
    let directory = tempfile::tempdir().unwrap();
    let root = directory.path().join("main");
    fs::create_dir(&root).unwrap();
    let call = |at: &std::path::Path, args: &[&str]| {
        Command::new(git_fixture::program())
            .current_dir(at)
            .args(args)
            .output()
            .unwrap()
    };
    let ok = |at: &std::path::Path, args: &[&str]| {
        let output = call(at, args);
        assert!(output.status.success(), "{args:?}: {output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        String::from_utf8(output.stdout).unwrap().trim().to_owned()
    };
    ok(&root, &["init", "-q", "-b", "dev"]);
    fs::write(root.join("payload"), "before\n").unwrap();
    ok(&root, &["add", "."]);
    ok(&root, &["commit", "-qm", "base"]);
    let base = ok(&root, &["rev-parse", "HEAD"]);
    fs::write(root.join("payload"), "after\n").unwrap();
    ok(&root, &["commit", "-qam", "candidate"]);
    let head = ok(&root, &["rev-parse", "HEAD"]);
    assert_ne!(base, head);
    assert_eq!(ok(&root, &["show", "HEAD:payload"]), "after");
    assert_eq!(ok(&root, &["rev-parse", "HEAD^"]), base);
    let identity = ok(
        &root,
        &["rev-parse", "HEAD", "--symbolic-full-name", "HEAD"],
    );
    assert_eq!(identity, format!("{head}\nrefs/heads/dev"));
    let rejected = call(&root, &["update-ref", "refs/heads/dev", &base, &base]);
    assert_eq!(rejected.status.code(), Some(93));
    assert!(rejected.stdout.is_empty());
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("compare failed"));
    assert_eq!(ok(&root, &["rev-parse", "dev"]), head);
    let target = directory.path().join("linked λ");
    let target_text = target.to_str().unwrap();
    ok(
        &root,
        &[
            "worktree",
            "add",
            "--detach",
            "--lock",
            "--reason",
            "fixture-owner",
            target_text,
            &base,
        ],
    );
    assert!(
        fs::read_to_string(target.join(".git"))
            .unwrap()
            .starts_with("gitdir: ")
    );
    assert_eq!(ok(&target, &["rev-parse", "HEAD"]), base);
    assert_eq!(fs::read(target.join("payload")).unwrap(), b"before\n");
    let metadata = std::path::PathBuf::from(
        fs::read_to_string(target.join(".git"))
            .unwrap()
            .trim()
            .strip_prefix("gitdir: ")
            .unwrap(),
    );
    assert_eq!(
        fs::read(metadata.join("locked")).unwrap(),
        b"fixture-owner\n"
    );
    assert_eq!(ok(&root, &["rev-parse", "HEAD"]), head);
    assert!(
        !call(&root, &["worktree", "remove", "--force", target_text])
            .status
            .success()
    );
    assert!(target.is_dir());
    ok(&root, &["worktree", "unlock", target_text]);
    ok(
        &root,
        &["worktree", "lock", "--reason", "second-owner", target_text],
    );
    assert_eq!(
        fs::read(metadata.join("locked")).unwrap(),
        b"second-owner\n"
    );
    ok(&root, &["worktree", "unlock", target_text]);
    ok(&root, &["worktree", "remove", "--force", target_text]);
    assert!(!target.exists());
    let donor = directory.path().join("metadata-only donor");
    ok(
        &root,
        &[
            "worktree",
            "add",
            "--detach",
            "--no-checkout",
            donor.to_str().unwrap(),
            &head,
        ],
    );
    let donor_metadata = std::path::PathBuf::from(ok(&donor, &["rev-parse", "--absolute-git-dir"]));
    assert!(!donor_metadata.join("index").exists());
    assert!(!donor.join("payload").exists());
    ok(&donor, &["symbolic-ref", "HEAD", "refs/heads/dev"]);
    assert!(!donor_metadata.join("index").exists());
    let explicit_tree = ok(&root, &["rev-parse", &format!("{base}^{{tree}}")]);
    ok(&donor, &["read-tree", &explicit_tree]);
    assert!(donor_metadata.join("index").is_file());
    assert_eq!(ok(&donor, &["write-tree"]), explicit_tree);
    assert!(!donor.join("payload").exists());
    let remote = directory.path().join("remote.git");
    fs::create_dir(&remote).unwrap();
    ok(&remote, &["init", "--bare"]);
    ok(
        &root,
        &["remote", "add", "origin", remote.to_str().unwrap()],
    );
    ok(&root, &["push", "origin", "dev"]);
    ok(&root, &["reset", "--hard", &base]);
    let stale = call(&root, &["push", "origin", "dev"]);
    assert_eq!(stale.status.code(), Some(93));
    assert!(stale.stdout.is_empty());
    assert!(String::from_utf8_lossy(&stale.stderr).contains("non-fast-forward rejected"));
    assert_eq!(ok(&remote, &["rev-parse", "dev"]), head);
    ok(&root, &["push", "--force", "origin", "dev"]);
    assert_eq!(ok(&remote, &["rev-parse", "dev"]), base);
    assert_eq!(ok(&root, &["rev-list", "--count", "HEAD"]), "1");
    ok(
        &root,
        &[
            "symbolic-ref",
            "refs/remotes/origin/HEAD",
            "refs/remotes/origin/dev",
        ],
    );
    ok(&root, &["config", "fixture.key", "roundtrip"]);
    assert_eq!(
        ok(&root, &["symbolic-ref", "refs/remotes/origin/HEAD"]),
        "refs/remotes/origin/dev"
    );
    assert_eq!(
        ok(&root, &["reflog", "show", "--format=%H", "HEAD"])
            .lines()
            .next(),
        Some(base.as_str())
    );
    let unsupported = call(&root, &["add", "--unknown", "."]);
    assert_eq!(unsupported.status.code(), Some(93));
    assert!(unsupported.stdout.is_empty());
    assert!(String::from_utf8_lossy(&unsupported.stderr).contains("unhandled Git fixture argv"));
    let unknown = call(&root, &["unregistered-command"]);
    assert_eq!(unknown.status.code(), Some(93));
    assert!(unknown.stdout.is_empty());
    assert!(String::from_utf8_lossy(&unknown.stderr).contains("unhandled Git fixture command"));
}

#[test]
fn selected_git_mock_preserves_directory_restore_and_shallow_fetch_boundaries() {
    if !git_fixture::isolated(
        "selected_git_mock_preserves_directory_restore_and_shallow_fetch_boundaries",
    ) {
        return;
    }
    let directory = tempfile::tempdir().unwrap();
    let root = directory.path().join("source");
    fs::create_dir(&root).unwrap();
    let call = |at: &std::path::Path, args: &[&str]| {
        Command::new(git_fixture::program())
            .current_dir(at)
            .args(args)
            .output()
            .unwrap()
    };
    let ok = |at: &std::path::Path, args: &[&str]| {
        let out = call(at, args);
        assert!(out.status.success(), "{args:?}: {out:?}");
        assert!(out.stderr.is_empty(), "{out:?}");
        out.stdout
    };
    ok(&root, &["init", "-q", "-b", "dev"]);
    fs::create_dir(root.join("tracked")).unwrap();
    fs::write(root.join("tracked/a"), b"base").unwrap();
    ok(&root, &["add", "."]);
    ok(&root, &["commit", "-qm", "base"]);
    let base = String::from_utf8(ok(&root, &["rev-parse", "HEAD"])).unwrap();
    fs::write(root.join("tracked/a"), b"staged").unwrap();
    ok(&root, &["add", "tracked/a"]);
    fs::write(root.join("tracked/a"), b"unstaged").unwrap();
    ok(&root, &["restore", "tracked/a"]);
    assert_eq!(fs::read(root.join("tracked/a")).unwrap(), b"staged");
    ok(&root, &["commit", "-qm", "middle"]);
    let middle = String::from_utf8(ok(&root, &["rev-parse", "HEAD"])).unwrap();
    fs::write(root.join("tracked/a"), b"head").unwrap();
    ok(&root, &["commit", "-qam", "head"]);
    let head = String::from_utf8(ok(&root, &["rev-parse", "HEAD"])).unwrap();
    fs::create_dir_all(root.join("untracked/nested")).unwrap();
    fs::create_dir(root.join("empty")).unwrap();
    fs::write(root.join("untracked/nested/file"), b"new").unwrap();
    fs::write(root.join("tracked/new"), b"new").unwrap();
    assert_eq!(
        ok(
            &root,
            &[
                "ls-files",
                "--others",
                "--directory",
                "--no-empty-directory",
                "-z",
                "--",
                "."
            ]
        ),
        b"tracked/new\0untracked/\0"
    );
    assert_eq!(
        ok(
            &root,
            &[
                "ls-files",
                "--others",
                "--directory",
                "--no-empty-directory",
                "-z",
                "--",
                ".",
                ":(top,exclude,literal)untracked/"
            ]
        ),
        b"tracked/new\0"
    );
    let clone = directory.path().join("clone");
    let remote = format!("file://{}", root.display());
    ok(
        directory.path(),
        &[
            "clone",
            "-q",
            "--no-checkout",
            "--depth=2",
            &remote,
            clone.to_str().unwrap(),
        ],
    );
    assert!(!clone.join("tracked/a").exists());
    assert!(
        !call(
            &clone,
            &["cat-file", "-e", &format!("{}^{{commit}}", base.trim())]
        )
        .status
        .success()
    );
    let middle_header = ok(&clone, &["cat-file", "-p", middle.trim()]);
    assert!(
        String::from_utf8(middle_header)
            .unwrap()
            .contains(&format!("parent {}\n", base.trim()))
    );
    assert_eq!(ok(&clone, &["rev-list", "--count", "HEAD"]), b"2\n");
    ok(&clone, &["fetch", "origin", base.trim()]);
    ok(
        &clone,
        &["cat-file", "-e", &format!("{}^{{commit}}", base.trim())],
    );
    assert_eq!(ok(&clone, &["rev-list", "--count", "HEAD"]), b"2\n");
    let fetched = directory.path().join("fetched");
    fs::create_dir(&fetched).unwrap();
    ok(&fetched, &["init", "-q"]);
    ok(
        &fetched,
        &["fetch", "--depth=2", root.to_str().unwrap(), head.trim()],
    );
    assert!(
        !call(
            &fetched,
            &["cat-file", "-e", &format!("{}^{{commit}}", base.trim())]
        )
        .status
        .success()
    );
    assert_eq!(ok(&fetched, &["rev-list", "--count", "FETCH_HEAD"]), b"2\n");
    let header = ok(&fetched, &["cat-file", "-p", middle.trim()]);
    assert!(
        String::from_utf8(header)
            .unwrap()
            .contains(&format!("parent {}\n", base.trim()))
    );
    // Fetching an older object must preserve the previously acquired tip.
    ok(&fetched, &["fetch", root.to_str().unwrap(), base.trim()]);
    ok(
        &fetched,
        &["cat-file", "-e", &format!("{}^{{commit}}", head.trim())],
    );
}

#[test]
fn input_failures_follow_guard_order_before_launch_and_during_recheck() {
    if !git_fixture::isolated("input_failures_follow_guard_order_before_launch_and_during_recheck")
    {
        return;
    }
    for (first, second) in [
        ("no-extra-config", "git-config"),
        ("git-config", "no-extra-config"),
    ] {
        let mut h = Host::new(json!({"mode":"repository"}));
        h.config["environment"]["inputs"][1]["location"] = json!(h.root.join(".git/config"));
        h.config["facts_git"]["guard"]["inputs"] = json!([first, second]);
        let reader = h.open().unwrap_or_else(|e| panic!("{}", e.message));
        let initial = reader.observation();
        assert_eq!(
            initial["inputs"]["files"]["git-config"]["presence"],
            "present"
        );
        assert_eq!(
            initial["inputs"]["files"]["no-extra-config"]["presence"],
            "absent"
        );
        fs::remove_file(h.root.join(".git/config")).unwrap();
        fs::write(h.root.join(".git/config.worktree"), "appeared").unwrap();
        let trace = h.root.join("trace");
        fs::remove_file(&trace).unwrap();
        let reason = format!("Git input {first} digest/presence mismatch");
        let err = reader.git(&h.root, &["status"]).unwrap_err();
        let failure: Value =
            serde_json::from_str(err.strip_prefix("E_GIT_FACTS: ").unwrap()).unwrap();
        assert_eq!(failure["message"], reason);
        assert_eq!(failure["observation"], initial);
        assert!(!trace.exists());
        let Err(open) = h.open() else {
            panic!("accepted two invalid inputs")
        };
        assert_eq!(open.message, format!("E_GIT_FACTS: {reason}"));
        assert!(!trace.exists());
    }
}
