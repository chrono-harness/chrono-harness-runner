#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, vpanic as panic};

verus! {
const DIFF: [u8; 4] = [100, 105, 102, 102];
const SPACE: u8 = 32;
const LF: u8 = 10;

spec fn separator(byte: u8) -> bool { byte == SPACE || byte == LF }

fn is_separator(byte: u8) -> (result: bool)
    ensures result == separator(byte),
{
    byte == SPACE || byte == LF
}

spec fn diff_at(trace: Seq<u8>, i: int) -> bool {
    0 <= i && i + 4 <= trace.len()
        && (i == 0 || separator(trace[i - 1]))
        && trace[i] == DIFF[0] && trace[i + 1] == DIFF[1] && trace[i + 2] == DIFF[2] && trace[i + 3] == DIFF[3]
        && (i + 4 == trace.len() || separator(trace[i + 4]))
}

/// The fixture separates arguments with spaces and invocations with LF.
fn trace_uses_diff(trace: &[u8]) -> (found: bool)
    ensures found == (exists|i: int| #[trigger] diff_at(trace@, i)),
{
    let mut i = 0;
    while i < trace.len()
        invariant i <= trace.len(), forall|j: int| 0 <= j < i ==> !#[trigger] diff_at(trace@, j),
        decreases trace.len() - i,
    {
        if trace.len() - i >= 4 && (i == 0 || is_separator(trace[i - 1]))
            && trace[i] == DIFF[0] && trace[i + 1] == DIFF[1] && trace[i + 2] == DIFF[2] && trace[i + 3] == DIFF[3]
            && (i + 4 == trace.len() || is_separator(trace[i + 4])) {
            proof { assert(diff_at(trace@, i as int)); }
            return true;
        }
        i += 1;
    }
    false
}

fn expect_trace(value: bool) requires value, { if !value { panic!(); } }

#[cfg_attr(not(verus_keep_ghost), test)]
fn trace_distinguishes_diff_from_directory_and_command_substrings() {
    let directory = [47, 100, 105, 102, 102, SPACE];
    let hyphenated = [100, 105, 102, 102, 45, 120];
    let middle = [120, SPACE, 100, 105, 102, 102, LF];
    let only = [100, 105, 102, 102];
    proof {
        assert(forall|i: int| !#[trigger] diff_at(directory@, i));
        assert(forall|i: int| !#[trigger] diff_at(hyphenated@, i));
        assert(diff_at(middle@, 2));
        assert(diff_at(only@, 0));
    }
    expect_trace(!trace_uses_diff(&directory));
    expect_trace(!trace_uses_diff(&hyphenated));
    expect_trace(trace_uses_diff(&middle));
    expect_trace(trace_uses_diff(&only));
}
}

#[cfg(verus_keep_ghost)]
#[path = "support/git_input.rs"]
mod fixed_git_command;

// The native registry tests call these proof-checked receipt expectations.
#[cfg(verus_keep_ghost)]
#[path = "git_inputs.rs"]
mod registry_receipts;

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use std::os::unix::fs::PermissionsExt;
#[cfg(verus_keep_ghost)]
#[path = "registry_snapshot.rs"]
mod snapshot_contract;

#[path = "registered_git_inputs.rs"]
mod git_inputs;

#[cfg(not(verus_keep_ghost))]
const CONFIG: &str = ".chrono-harness/config.json";

#[cfg(not(verus_keep_ghost))]
fn retained_input(root: &Path, path: &Path) -> Value {
    let bytes = match fs::read(path) {
        Ok(bytes) => bytes,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return json!({"absent":true}),
        Err(e) => panic!("snapshot input: {e}"),
    };
    // Preserve the complete original without expanding an executable into JSON
    // values. Bounded inline/blob equivalence is covered by registration_contract.
    let digest = sha256(&bytes);
    let blob = format!(".chrono-harness/state/fixture-{digest}");
    fs::write(root.join(&blob), &bytes).unwrap();
    json!({"blob":blob,"sha256":digest,"length":bytes.len()})
}

#[cfg(not(verus_keep_ghost))]
fn error_processes(error: &str) -> Vec<Value> {
    let observed: Value =
        serde_json::from_str(error.trim().strip_prefix("E_CHECK: E_GIT_FACTS: ").unwrap()).unwrap();
    observed["observation"]["processes"]
        .as_array()
        .unwrap()
        .iter()
        .map(|p| chrono_harness::full::expand_process(p).unwrap())
        .collect()
}

#[cfg(not(verus_keep_ghost))]
struct BoundHost {
    host: Host,
    program: PathBuf,
    trace: PathBuf,
    shadow: PathBuf,
}
#[cfg(not(verus_keep_ghost))]
impl BoundHost {
    fn new(initial: bool, mode: &str) -> Self {
        let mut h = if initial { initial_host() } else { Host::new() };
        let root = fs::canonicalize(h.root()).unwrap();
        let state = root.join(".chrono-harness/state");
        fs::create_dir_all(&state).unwrap();
        let program = state.join("chosen Git λ");
        let trace = state.join("chosen-git.trace");
        let helper = env!("CHRONO_TEST_GIT_PROFILE_BIN");
        fs::copy(helper, &program).unwrap();
        let shadow = state.join("ambient-bin");
        fs::create_dir(&shadow).unwrap();
        std::os::unix::fs::symlink(
            env!("CARGO_BIN_EXE_chrono-test-diagnostics"),
            shadow.join("chrono-diagnostics"),
        )
        .unwrap();
        fs::copy(helper, shadow.join("git")).unwrap();
        let mut config: Value =
            serde_json::from_slice(&fs::read(root.join(CONFIG)).unwrap()).unwrap();
        config["schema_version"] = json!(5);
        config["facts_git"] = json!({"tool":"facts-git","input":"facts-git-bytes"});
        config["tools"] = json!([{"id":"facts-git","program":program,"resolution":"PATH-once",
            "version_argv":["--version"]}]);
        config["environment"] = json!({"inherit":[],"values":{"PATH":std::env::var("PATH").unwrap(),
            "CHRONO_FACTS_TRACE":trace,"BOUND_FACTS_VALUE":"declared",
            "CHRONO_TEST_GIT_PROFILE":"registration","FACTS_GIT_MODE":mode,
            "GIT_CONFIG_NOSYSTEM":"1","GIT_CONFIG_GLOBAL":"/dev/null"},
            "inputs":[{"id":"facts-git-bytes","location":program,"presence":"present"}]});
        config["input_closure"] = json!({
            "status": "declared-complete",
            "unresolved": [],
            "bindings": [{
                "id": "registration-git-facts",
                "consumer": "judge:registration",
                "kind": "git-facts",
                "inputs": [
                    "tool:facts-git",
                    "input:facts-git-bytes",
                    "environment:PATH",
                    "environment:CHRONO_FACTS_TRACE",
                    "environment:BOUND_FACTS_VALUE",
                    "environment:CHRONO_TEST_GIT_PROFILE",
                    "environment:FACTS_GIT_MODE",
                    "environment:GIT_CONFIG_NOSYSTEM",
                    "environment:GIT_CONFIG_GLOBAL"
                ]
            }]
        });
        write(&root, CONFIG, &config);
        let path = ".chrono-harness/FILEMAP.json";
        let mut map: Value = serde_json::from_slice(&fs::read(root.join(path)).unwrap()).unwrap();
        map["project_edges"] = json!([
            {"from":"tool:facts-git","kind":"runtime-input","to":"judge:registration"},
            {"from":"input:facts-git-bytes","kind":"judge-trigger","to":"judge:registration"},
            {"from":"environment:PATH","kind":"runtime-input","to":"judge:registration"},
            {"from":"environment:CHRONO_FACTS_TRACE","kind":"runtime-input","to":"judge:registration"},
            {"from":"environment:BOUND_FACTS_VALUE","kind":"runtime-input","to":"judge:registration"},
            {"from":"environment:CHRONO_TEST_GIT_PROFILE","kind":"runtime-input","to":"judge:registration"},
            {"from":"environment:FACTS_GIT_MODE","kind":"runtime-input","to":"judge:registration"},
            {"from":"environment:GIT_CONFIG_NOSYSTEM","kind":"runtime-input","to":"judge:registration"},
            {"from":"environment:GIT_CONFIG_GLOBAL","kind":"runtime-input","to":"judge:registration"}
        ]);
        write(&root, path, &map);
        if initial {
            amend_initial(&mut h);
        } else {
            h.base = commit(&root);
            fs::write(root.join("document.txt"), "new candidate using bound facts").unwrap();
            h.candidate = commit(&root);
        }
        Self {
            host: h,
            program,
            trace,
            shadow,
        }
    }
    fn run(&self, initial: bool) -> (i32, Value, String) {
        let h = &self.host;
        let mut context = h.context();
        let config: Value =
            serde_json::from_slice(&fs::read(h.root().join(CONFIG)).unwrap()).unwrap();
        let program = retained_input(h.root(), &self.program);
        let snapshot = |oid: &str| {
            json!({"schema":"chrono-input-snapshot/v2","commit":oid,
            "config_path":CONFIG,"config_digest":chrono_harness::wire::digest(&config).unwrap(),
            "environment":{},"files":{"facts-git-bytes":program}})
        };
        write(
            h.root(),
            ".chrono-harness/state/retained.json",
            &json!({"base":snapshot(&h.base),"candidate":snapshot(&h.candidate)}),
        );
        context["retained_inputs"] = json!(".chrono-harness/state/retained.json");
        write(h.root(), ".chrono-harness/state/context.json", &context);
        let profile = if initial {
            ".chrono-harness/initial.json"
        } else {
            CONFIG
        };
        let mut command = Command::new(h.root().join(".chrono-harness/bin/chrono-harness"));
        command
            .current_dir("/")
            .env_clear()
            .env("PATH", &self.shadow)
            .env("CHRONO_AMBIENT_PROBE", "must-not-leak")
            .args([
                "check",
                "--config",
                h.root().join(profile).to_str().unwrap(),
            ]);
        if !initial {
            command.args(["--base", &h.base]);
        }
        command.args(["--candidate", &h.candidate]);
        if initial {
            command.arg("--initial");
        } else {
            command.args(["--context", ".chrono-harness/state/context.json"]);
        }
        let output = command.output().unwrap();
        let diagnostic = String::from_utf8(output.stderr).unwrap();
        let report = serde_json::from_slice(&output.stdout).unwrap_or(Value::Null);
        (output.status.code().unwrap(), report, diagnostic)
    }
    fn trace(&self) -> String {
        fs::read_to_string(&self.trace).unwrap_or_default()
    }
}

// Retain each endpoint's own configuration. Adopting coverage must not rewrite
// the old v3 config or require executing the previous judge binary.
#[cfg(not(verus_keep_ghost))]
fn run_with_endpoint_inputs(h: &BoundHost) -> (i32, Value) {
    let snapshot = |oid: &str| {
        let config: Value =
            serde_json::from_slice(&facts::blob(h.host.root(), oid, CONFIG).unwrap()).unwrap();
        let mut files = serde_json::Map::new();
        for input in config["environment"]["inputs"].as_array().unwrap() {
            let observed = retained_input(
                h.host.root(),
                &h.host.root().join(input["location"].as_str().unwrap()),
            );
            files.insert(input["id"].as_str().unwrap().to_owned(), observed);
        }
        json!({"schema":"chrono-input-snapshot/v2","commit":oid,"config_path":CONFIG,
            "config_digest":chrono_harness::wire::digest(&config).unwrap(),"environment":{},"files":files})
    };
    write(
        h.host.root(),
        ".chrono-harness/state/coverage-inputs.json",
        &json!({"base":snapshot(&h.host.base),"candidate":snapshot(&h.host.candidate)}),
    );
    let mut context = h.host.context();
    context["retained_inputs"] = json!(".chrono-harness/state/coverage-inputs.json");
    h.host.run_context(context)
}

#[test]
fn full_check_uses_registered_git_for_acquisition_and_registration() {
    let h = BoundHost::new(false, "pass");
    let (exit, report, error) = h.run(false);
    assert_eq!(
        exit, 0,
        "registered facts must ignore ambient Git/environment: {error} {report}"
    );
    assert_eq!(report["status"], "pass");
    let observations = &report["request"]["observations"];
    assert!(report["request"]["scope"].is_null());
    assert_eq!(
        observations["git_process_encoding"],
        chrono_harness::full::REQUEST_GIT_PROCESS
    );
    assert_eq!(observations["git_environment_from_request"], true);
    assert_eq!(observations["verified_registry_batches"], true);
    let sealed = &observations["git_facts"];
    let processes = report["judges"][0]["response"]["outputs"]["git_facts"]["processes"]
        .as_array()
        .unwrap();
    assert!(processes.iter().any(|p| p["stdout_from_request"].is_u64()));
    assert!(
        processes
            .iter()
            .any(|p| p["environment_from_request"].is_u64())
    );
    for row in processes {
        let restored = chrono_harness::full::resolve_git_process(row.clone(), sealed).unwrap();
        let expanded = chrono_harness::full::expand_process(&restored).unwrap();
        assert_eq!(expanded["exit_code"], row["exit_code"]);
        assert_eq!(expanded["stdout_sha256"], row["stdout_sha256"]);
        assert_eq!(expanded["environment_digest"], row["environment_digest"]);
    }
    assert_eq!(report["git_facts"]["binding"]["path"], json!(h.program));
    assert_eq!(
        report["judges"][0]["response"]["outputs"]["git_facts"]["binding"]["path"],
        json!(h.program)
    );
    let trace = h.trace();
    let mut request: chrono_harness::wire::Request =
        serde_json::from_value(report["request"].clone()).unwrap();
    request.validate().unwrap();
    request.observations["verified_registry_batches"] = json!(false);
    let rejected = facts::Reader::for_request(&request).err().unwrap();
    assert_eq!(rejected, "E_PROTOCOL: request identity/mode");
    assert_eq!(h.trace(), trace, "invalid request reached Git");
    request.candidate.commit = "invalid".into();
    request.seal().unwrap();
    let error = facts::Reader::for_request(&request).err().unwrap();
    assert_eq!(error, facts::full_oid("invalid").unwrap_err());
    assert_ne!(h.trace(), trace, "valid request did not open the binding");
    assert!(
        trace.contains("rev-parse --show-toplevel"),
        "the mock judge must recheck through the selected Git: {trace}"
    );
    assert!(
        trace.matches("ls-tree").count() >= 4,
        "the runner and the mock judge must read both endpoints: {trace}"
    );
    for p in report["git_facts"]["processes"].as_array().unwrap() {
        let p = chrono_harness::full::expand_process(p).unwrap();
        assert_eq!(p["sha256"], json!(sha256(&fs::read(&h.program).unwrap())));
        assert_eq!(p["exit_code"], 0);
        for stream in ["stdout", "stderr"] {
            let bytes: Vec<u8> =
                serde_json::from_value(p[format!("{stream}_bytes")].clone()).unwrap();
            assert_eq!(p[format!("{stream}_sha256")], json!(sha256(&bytes)));
        }
    }
}

#[test]
fn initial_inventory_uses_registered_git_and_keeps_initial_scope() {
    let h = BoundHost::new(true, "pass");
    let (exit, report, error) = h.run(true);
    assert_eq!(
        exit, 0,
        "initial inventory must use declared Git: {error} {report}"
    );
    assert_eq!(report["governance"], "not-evaluated");
    assert_eq!(report["git_facts"]["binding"]["path"], json!(h.program));
    assert!(h.trace().contains("cat-file commit"));
    assert!(h.trace().contains("rev-parse --show-toplevel"));
}

#[test]
fn full_and_initial_artifact_inventory_respects_git_bounds_without_listing_outputs() {
    for initial in [false, true] {
        let h = BoundHost::new(initial, "pass");
        let outputs = h.host.root().join(".chrono-harness/state/generated");
        fs::create_dir_all(&outputs).unwrap();
        for i in 0..11000 {
            fs::write(
                outputs.join(format!("{i:05}-{}", "x".repeat(100))),
                "output",
            )
            .unwrap();
        }
        let config: Value =
            serde_json::from_slice(&fs::read(h.host.root().join(CONFIG)).unwrap()).unwrap();
        // Establish the actual failure pressure independently of the filtered reader.
        let raw = facts::git(h.host.root(), &["ls-files", "--others", "-z"]).unwrap();
        assert!(raw.len() as u64 > config["protocol"]["stdout_limit_bytes"].as_u64().unwrap());
        let (exit, report, error) = h.run(initial);
        assert_eq!(exit, 0, "initial={initial}: {error} {}", report["findings"]);
        if initial {
            assert_eq!(report["governance"], "not-evaluated");
            assert_eq!(report["status"], "complete");
        } else {
            assert_eq!(report["status"], "pass");
        }
        // The runner reads Git for its own inventory and again for the mock judge.
        for observed in [
            &report["git_facts"],
            &report["judges"][0]["response"]["outputs"]["git_facts"],
        ] {
            let inventories: Vec<_> = observed["processes"]
                .as_array()
                .unwrap()
                .iter()
                .filter(|p| p["argv"].as_array().unwrap().contains(&json!("--others")))
                .collect();
            assert!(!inventories.is_empty());
            for inventory in inventories {
                let original = chrono_harness::full::resolve_git_process(
                    inventory.clone(),
                    &report["request"]["observations"]["git_facts"],
                )
                .unwrap();
                let inventory = chrono_harness::full::expand_process(&original).unwrap();
                assert_eq!(inventory["stdout_bytes"], json!([]));
                assert_eq!(inventory["stdout_sha256"], sha256(b""));
                assert_eq!(inventory["exit_code"], 0);
                for key in [
                    "GIT_LITERAL_PATHSPECS",
                    "GIT_GLOB_PATHSPECS",
                    "GIT_NOGLOB_PATHSPECS",
                    "GIT_ICASE_PATHSPECS",
                ] {
                    assert_eq!(inventory["environment"][key], "0");
                }
            }
        }
        fs::write(h.host.root().join(".git/info/exclude"), "foreign-input\n").unwrap();
        fs::write(h.host.root().join("foreign-input"), "not an artifact").unwrap();
        let (exit, report, error) = h.run(initial);
        assert_ne!(exit, 0, "ignored foreign input accepted: initial={initial}");
        let expected = if initial {
            "initial candidate checkout is dirty or changed"
        } else {
            "E_SNAPSHOT_DIRTY"
        };
        assert!(format!("{report} {error}").contains(expected));
    }
}

#[test]
fn full_and_initial_bound_checks_reject_configuration_hidden_mode_changes() {
    for initial in [false, true] {
        let h = BoundHost::new(initial, "pass");
        git(h.host.root(), &["config", "core.filemode", "false"]);
        fs::set_permissions(
            h.host.root().join("document.txt"),
            fs::Permissions::from_mode(0o755),
        )
        .unwrap();
        assert!(
            git(
                h.host.root(),
                &["diff", "--name-only", &h.host.candidate, "--"]
            )
            .is_empty()
        );
        let (exit, report, error) = h.run(initial);
        assert_ne!(exit, 0, "{initial}: {report} {error}");
        if initial {
            assert!(
                format!("{report} {error}")
                    .contains("initial candidate checkout is dirty or changed")
            );
        } else {
            assert!(
                report["findings"]
                    .as_array()
                    .is_some_and(|findings| findings
                        .iter()
                        .any(|f| f["code"] == "E_SNAPSHOT_DIRTY")),
                "findings={}, error={error}",
                report["findings"]
            );
        }
        let root = fs::canonicalize(h.host.root()).unwrap();
        let trace = h.trace().replace(root.to_str().unwrap(), "<fixture>");
        assert!(trace.contains("ls-files --stage -z"));
        assert!(
            !trace_uses_diff(trace.as_bytes()),
            "raw identity must not delegate to filters"
        );
    }
}

#[test]
fn registered_git_rejects_digest_and_version_before_object_acquisition() {
    for fault in ["digest", "version"] {
        let mut h = BoundHost::new(false, "pass");
        h.host.edit(CONFIG, |c| {
            if fault == "digest" {
                c["environment"]["inputs"][0]["sha256"] = json!("0".repeat(64));
            } else {
                c["tools"][0]["expected_version"] = json!("wrong declared Git version");
            }
        });
        let (exit, report, error) = h.run(false);
        assert_ne!(exit, 0, "{fault}: {report}");
        assert!(
            error.contains("unexpected field in v5"),
            "named binding failure required: {fault}: {error} {report}"
        );
        assert!(
            !h.trace().contains("rev-parse"),
            "no objects may be read after binding failure"
        );
        assert!(h.trace().is_empty(), "unexpected Git launch for {fault}");
    }
}

#[test]
fn registered_git_rechecks_bound_bytes_after_successful_process() {
    let h = BoundHost::new(false, "read-drift");
    let before = fs::read(&h.program).unwrap();
    let (exit, report, error) = h.run(false);
    assert_ne!(exit, 0, "{report}");
    assert!(
        error.contains("E_GIT_FACTS") && error.contains("changed"),
        "{error} {report}"
    );
    assert_ne!(
        fs::read(&h.program).unwrap(),
        before,
        "consumer must have caused the tested persistent change"
    );
    assert!(
        error.contains("\"exit_code\":0"),
        "retain the successful subprocess before postcondition failure: {error}"
    );
}

#[test]
fn registered_git_failure_retains_original_output_and_exit() {
    let h = BoundHost::new(false, "read-failure");
    let (exit, report, error) = h.run(false);
    assert_ne!(exit, 0, "{report}");
    assert!(error.contains("E_GIT_FACTS"), "{error}");
    let processes = error_processes(&error);
    let process = processes.last().unwrap();
    assert_eq!(process["exit_code"], 17);
    assert_eq!(process["stderr"], "selected-facts-failure");
    assert_eq!(process["stdout_bytes"], json!([97, 0, 98]));
    for stream in ["stdout", "stderr"] {
        let bytes: Vec<u8> =
            serde_json::from_value(process[format!("{stream}_bytes")].clone()).unwrap();
        assert_eq!(process[format!("{stream}_sha256")], sha256(&bytes));
    }
}

#[test]
fn legacy_configs_reject_new_git_binding_without_changing_legacy_success() {
    for (version, binding) in [
        (1, Value::Null),
        (2, Value::Null),
        (1, json!({"tool":"invalid","input":"none"})),
        (2, json!({"tool":"invalid","input":"none"})),
    ] {
        let mut h = Host::new();
        assert_eq!(h.run().0, 0);
        h.edit(CONFIG, |c| {
            c["schema_version"] = json!(version);
            c["facts_git"] = binding;
        });
        let (exit, report) = h.run();
        assert_ne!(
            exit, 0,
            "old configuration must not adopt new semantics: {report}"
        );
    }
}

#[test]
fn scoped_snapshot_verifies_endpoints_and_reuses_sealed_batch_stdout() {
    let h = BoundHost::new(false, "pass");
    let root = h.host.root();
    let original = facts::Reader::for_config(root, CONFIG).unwrap();
    assert!(original.is_bound());
    assert!(!facts::Reader::legacy().is_bound());
    let endpoints = [&h.host.base, &h.host.candidate];
    let mut expected = Vec::new();
    for commit in endpoints {
        original.verify_oid(root, commit).unwrap();
        expected.push(original.registry_snapshot(root, commit, CONFIG).unwrap());
    }
    let sealed = original.observation();
    let current = Some(chrono_harness::full::REQUEST_GIT_PROCESS);
    for (encoding, flags, use_batches, share_environment) in [
        (
            Some("chrono-request-git-process/v2"),
            Some((true, true)),
            false,
            false,
        ),
        (None, Some((true, true)), false, false),
        (current, None, false, false),
        (current, Some((false, false)), false, false),
        (current, Some((true, false)), true, false),
        (current, Some((false, true)), false, true),
        (current, Some((true, true)), true, true),
    ] {
        let mut observations = json!({
            "git_facts":sealed, "environment":sealed["environment"],
        });
        if let Some((batches, environment)) = flags {
            observations["verified_registry_batches"] = json!(batches);
            observations["git_environment_from_request"] = json!(environment);
        }
        if let Some(version) = encoding {
            observations["git_process_encoding"] = json!(version);
        }
        let reader =
            facts::Reader::from_observations(root, CONFIG, &h.host.candidate, &observations)
                .unwrap();
        for (commit, expected) in endpoints.into_iter().zip(&expected) {
            let observed = reader.registry_snapshot(root, commit, CONFIG).unwrap();
            assert_eq!(observed.bytes, expected.bytes);
            assert_eq!(observed.values, expected.values);
        }
        let evidence = reader.observation();
        let processes = evidence["processes"].as_array().unwrap();
        let batches: Vec<_> = processes
            .iter()
            .filter(|p| {
                p["argv"]
                    .as_array()
                    .unwrap()
                    .last()
                    .is_some_and(|arg| arg == "--batch")
            })
            .collect();
        assert_eq!(!batches.is_empty(), use_batches, "{encoding:?}");
        assert_eq!(
            processes
                .iter()
                .any(|p| p["environment_from_request"].is_u64()),
            share_environment,
            "{encoding:?}"
        );
        for process in processes {
            if encoding != current {
                assert!(process.get("stdout_from_request").is_none());
            }
            if !share_environment {
                assert!(process.get("environment_from_request").is_none());
            }
            let restored =
                chrono_harness::full::resolve_git_process(process.clone(), &sealed).unwrap();
            assert!(restored["environment"].is_object());
            assert_eq!(
                restored["environment_digest"],
                process["environment_digest"]
            );
        }
        for batch in batches {
            assert!(batch["stdout_from_request"].is_u64());
            let restored =
                chrono_harness::full::resolve_git_process(batch.clone(), &sealed).unwrap();
            assert_eq!(restored["stdout_sha256"], batch["stdout_sha256"]);
        }
        assert!(
            reader
                .registry_snapshot(root, &"f".repeat(40), CONFIG)
                .is_err()
        );
    }
}

#[test]
fn request_binding_and_environment_cannot_be_missing_or_substituted() {
    let h = BoundHost::new(false, "pass");
    let reader = facts::Reader::for_config(h.host.root(), CONFIG).unwrap();
    let observation = reader.observation();
    let valid = json!({"git_facts":observation,"environment":observation["environment"]});
    facts::Reader::from_observations(h.host.root(), CONFIG, &h.host.candidate, &valid).unwrap();
    for fault in ["missing", "path", "digest", "config", "environment"] {
        let mut changed = valid.clone();
        match fault {
            "missing" => {
                changed.as_object_mut().unwrap().remove("git_facts");
            }
            "path" => changed["git_facts"]["binding"]["path"] = json!("/different/git"),
            "digest" => changed["git_facts"]["binding"]["sha256"] = json!("f".repeat(64)),
            "config" => changed["git_facts"]["config_sha256"] = json!("e".repeat(64)),
            _ => changed["environment"]["effective"]["BOUND_FACTS_VALUE"] = json!("ambient"),
        }
        let before = h.trace();
        let err =
            facts::Reader::from_observations(h.host.root(), CONFIG, &h.host.candidate, &changed)
                .err()
                .expect(fault);
        assert!(err.contains("E_GIT_FACTS"), "{fault}: {err}");
        assert_eq!(
            h.trace(),
            before,
            "invalid request must not launch Git: {fault}"
        );
    }
}

#[test]
fn invalid_git_references_fail_before_version_or_objects() {
    for fault in [
        "null",
        "missing-tool",
        "duplicate-tool",
        "unknown-link-field",
        "absent-input",
        "different-location",
        "redirect",
    ] {
        let mut h = BoundHost::new(false, "pass");
        let other = h.program.with_extension("other");
        fs::copy(&h.program, &other).unwrap();
        h.host.edit(CONFIG, |cfg| match fault {
            "null" => cfg["facts_git"] = Value::Null,
            "missing-tool" => cfg["facts_git"]["tool"] = json!("no-such-tool"),
            "duplicate-tool" => {
                let row = cfg["tools"][0].clone();
                cfg["tools"].as_array_mut().unwrap().push(row);
            }
            "unknown-link-field" => cfg["facts_git"]["extra"] = json!(true),
            "absent-input" => cfg["environment"]["inputs"][0]["presence"] = json!("absent"),
            "different-location" => cfg["environment"]["inputs"][0]["location"] = json!(other),
            _ => cfg["environment"]["values"]["GIT_INDEX_FILE"] = json!("/tmp/unrelated-index"),
        });
        let (exit, _, error) = h.run(false);
        assert_ne!(exit, 0, "{fault}");
        assert!(error.contains("E_GIT_FACTS"), "{fault}: {error}");
        assert!(h.trace().is_empty(), "invalid link ran Git: {fault}");
    }
}

#[test]
fn bounded_git_failure_and_fixed_candidate_config_are_observed() {
    for fault in ["timeout", "object-timeout", "output", "dirty-config"] {
        let mode = match fault {
            "timeout" => "version-timeout",
            "object-timeout" => "read-timeout",
            "output" => "read-limit",
            _ => "pass",
        };
        let mut h = BoundHost::new(false, mode);
        h.host.edit(CONFIG, |c| {
            // Keep the short version bound separate from object setup. Set
            // both explicitly; the historical full config defaults to 120s.
            c["protocol"]["timeout_seconds"] = json!(if fault == "timeout" { 5 } else { 30 });
            // The v3 binding is part of the retained Git input. Leave enough
            // room for its config snapshot so object-timeout cases reach the
            // intended post-version process; the output fixture remains above
            // this bound.
            c["protocol"]["stdout_limit_bytes"] = json!(8192);
        });
        if fault == "dirty-config" {
            let mut original = fs::read(h.host.root().join(CONFIG)).unwrap();
            original.push(b'\n');
            fs::write(h.host.root().join(CONFIG), original).unwrap();
        }
        let (exit, _, error) = h.run(false);
        assert_ne!(exit, 0, "{fault}");
        assert!(error.contains("E_GIT_FACTS"), "{fault}: {error}");
        let expected = match fault {
            "timeout" | "object-timeout" => "process timed out",
            "output" => "process output limit exceeded",
            _ => "config differs from fixed candidate",
        };
        assert!(error.contains(expected), "{fault}: {error}");
        if matches!(fault, "timeout" | "object-timeout") {
            let observed: Value =
                serde_json::from_str(error.trim().strip_prefix("E_CHECK: E_GIT_FACTS: ").unwrap())
                    .unwrap();
            let processes = observed["observation"]["processes"].as_array().unwrap();
            let process = chrono_harness::full::expand_process(processes.last().unwrap()).unwrap();
            if fault == "timeout" {
                assert_eq!(processes.len(), 1, "timeout must stop before object reads");
                assert_eq!(process["argv"], json!([h.program, "--version"]));
            } else {
                assert!(
                    process["argv"]
                        .as_array()
                        .unwrap()
                        .contains(&json!("ls-tree"))
                );
                assert_eq!(process["stdout"], "before-timeout");
            }
            assert_eq!(process["failure"], "process timed out");
            assert_eq!(process["exit_code"], -1);
            for stream in ["stdout", "stderr"] {
                let bytes: Vec<u8> =
                    serde_json::from_value(process[format!("{stream}_bytes")].clone()).unwrap();
                assert_eq!(process[format!("{stream}_sha256")], json!(sha256(&bytes)));
                assert_eq!(process[stream], String::from_utf8(bytes.clone()).unwrap());
                if stream == "stdout" {
                    // A wall-clock bound may fire before the helper starts or
                    // during its first write. Retain exactly the actual prefix.
                    assert!(b"before-timeout".starts_with(&bytes), "{error}");
                } else {
                    assert!(bytes.is_empty(), "{error}");
                }
            }
            if fault == "timeout" {
                assert!(matches!(h.trace().as_str(), "" | "--version\n"));
            }
        }
        if fault == "output" {
            let processes = error_processes(&error);
            let process = processes.last().unwrap();
            assert!(process["stdout"].as_str().unwrap().contains("0123456789"));
            assert_eq!(process["stdout_bytes"].as_array().unwrap().len(), 8192);
        }
    }
}

#[test]
fn first_registration_binds_identical_non_rust_files_to_the_declared_base() {
    let h = BoundHost::new(false, "pass");
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    git(root, &["init", "-q"]);
    for path in ["old.sh", "changed", "before", "unchanged.rs"] {
        fs::write(root.join(path), "same").unwrap();
    }
    let other = commit(root);
    fs::write(root.join("base-only"), "another commit").unwrap();
    let base = commit(root);
    let profile = ".chrono-harness/ci/check.json";
    let mut config: Value =
        serde_json::from_slice(&fs::read(h.host.root().join(CONFIG)).unwrap()).unwrap();
    config["canonical_check"]["initial_profile"] = profile.into();
    write(root, CONFIG, &config);
    for field in ["filemap", "projects"] {
        write(
            root,
            config["registries"][field].as_str().unwrap(),
            &json!({}),
        );
    }
    write(
        root,
        profile,
        &json!({"schema":"chrono-ci-check/v3","policy":{
            "registration_config":CONFIG,"facts_config":CONFIG,"adoption_base":base,
            "filemap":config["registries"]["filemap"],"projects":config["registries"]["projects"]
        }}),
    );
    fs::rename(root.join("before"), root.join("after")).unwrap();
    fs::write(root.join("changed"), "different").unwrap();
    fs::write(root.join("added"), "new").unwrap();
    let candidate = commit(root);
    let facts = facts::Reader::for_config(root, CONFIG)
        .unwrap()
        .observation();
    let mut query = json!({
        "adoption":{"base":base,"profile":profile},
        "candidate":{"commit":candidate,"filemap":{"require_new_file_classification":true,"files":[]},
            "projects":{"projects":[]},"artifacts":[]},
        "git":{"mode":"observed","config":CONFIG,"observations":{"environment":facts["environment"],"git_facts":facts}},
        "affected":[],"scopes":[],"invocations":[]
    });
    let check = |query: &Value, path: &str| {
        let mut input = query.clone();
        input["candidate"]["filemap"]["files"] = json!([file(path)]);
        input["affected"] = json!([format!("file:{path}")]);
        let mut output = Vec::new();
        chrono_harness::source_coverage::serve(
            root,
            serde_json::to_vec(&input).unwrap().as_slice(),
            &mut output,
        )
        .unwrap();
        let response: Value = serde_json::from_slice(&output).unwrap();
        assert_eq!(response["previous"], input["previous"]["commit"]);
        response["error"].clone()
    };
    assert_eq!(check(&query, "old.sh"), Value::Null);
    let mut previous = query.clone();
    previous["previous"] = query["candidate"].clone();
    assert!(
        check(&previous, "old.sh")
            .as_str()
            .unwrap()
            .contains("without a previous")
    );
    let mut unbound = query.clone();
    unbound["git"] = json!({"mode":"legacy"});
    assert!(
        check(&unbound, "old.sh")
            .as_str()
            .unwrap()
            .contains("observed Git")
    );
    for path in ["added", "changed", "after", "unchanged.rs"] {
        assert!(
            check(&query, path)
                .as_str()
                .unwrap()
                .contains("new file lacks"),
            "{path}"
        );
    }
    let mut ordinary = query.clone();
    ordinary.as_object_mut().unwrap().remove("adoption");
    assert!(
        check(&ordinary, "old.sh")
            .as_str()
            .unwrap()
            .contains("new file lacks")
    );
    query["adoption"]["base"] = other.into();
    assert!(
        check(&query, "old.sh")
            .as_str()
            .unwrap()
            .contains("adoption_base")
    );
    query["adoption"]["base"] = candidate.into();
    assert!(
        check(&query, "old.sh")
            .as_str()
            .unwrap()
            .contains("registration")
    );
    query["adoption"]["base"] = base.into();
    for (declaration, accepted) in [
        (json!({"profile":profile}), true),
        (json!({"profile":"other.json"}), false),
        (
            json!({"profile":profile,"initial_profile":"other.json"}),
            false,
        ),
        (json!({"profile":profile,"initial_profile":null}), false),
        (
            json!({"profile":"other.json","initial_profile":profile}),
            true,
        ),
    ] {
        config["canonical_check"] = declaration;
        write(root, CONFIG, &config);
        query["candidate"]["commit"] = commit(root).into();
        let facts = facts::Reader::for_config(root, CONFIG)
            .unwrap()
            .observation();
        query["git"]["observations"] =
            json!({"environment":facts["environment"],"git_facts":facts});
        let error = check(&query, "old.sh");
        if accepted {
            assert_eq!(error, Value::Null);
            assert!(
                check(&query, "added")
                    .as_str()
                    .unwrap()
                    .contains("new file lacks")
            );
        } else {
            assert!(error.as_str().unwrap().contains("adoption profile"));
        }
    }
}

#[test]
fn source_coverage_uses_bound_git_for_empty_fallback_and_batch_selection() {
    use chrono_harness::verified_verifier::sources::continuity;

    let h = BoundHost::new(false, "pass");
    let root = h.host.root();
    let row = |path: &str| {
        json!({
            "path": path,
            "owner": "repository",
            "surface": "documentation",
            "cost": "unmeasured",
            "edges": []
        })
    };
    let files = json!({
        "files": [
            row("document.txt"),
            row("historical-unregistered.txt"),
            row(".gitignore")
        ]
    });
    let projects = json!({"projects": []});
    let paths = vec![
        "document.txt".to_owned(),
        "historical-unregistered.txt".to_owned(),
        ".gitignore".to_owned(),
    ];
    let observe = |reader: &facts::Reader, selected: &Vec<String>| {
        continuity::observe(
            reader,
            root,
            Some((&h.host.base, &files, &projects, Vec::new())),
            (&h.host.candidate, &files, &projects, Vec::new()),
            selected,
        )
        .unwrap()
    };
    let process_count =
        |reader: &facts::Reader| reader.observation()["processes"].as_array().unwrap().len();
    let process_args = |receipt: &Value| {
        let process = chrono_harness::full::expand_process(receipt).unwrap();
        process["argv"].as_array().unwrap()[5..]
            .iter()
            .map(|arg| arg.as_str().unwrap())
            .collect::<Vec<_>>()
            .join(" ")
    };

    let empty = facts::Reader::for_config(root, CONFIG).unwrap();
    let before = process_count(&empty);
    assert!(!observe(&empty, &Vec::new()).preserved("document.txt"));
    assert_eq!(
        process_count(&empty),
        before,
        "empty selection read Git zero times"
    );

    let fallback = facts::Reader::for_config(root, CONFIG).unwrap();
    let start = process_count(&fallback);
    let evidence = observe(&fallback, &paths);
    assert!(!evidence.preserved("document.txt"));
    assert!(evidence.preserved("historical-unregistered.txt"));
    assert!(evidence.preserved(".gitignore"));
    let observation = fallback.observation();
    let processes = observation["processes"].as_array().unwrap();
    let added = &processes[start..];
    let expected = vec![
        format!("ls-tree -rz --full-tree {}", h.host.base),
        format!("ls-tree -rz --full-tree {}", h.host.candidate),
        format!("show {}:document.txt", h.host.base),
        format!("show {}:document.txt", h.host.candidate),
        format!("show {}:historical-unregistered.txt", h.host.base),
        format!("show {}:historical-unregistered.txt", h.host.candidate),
        format!("show {}:.gitignore", h.host.base),
        format!("show {}:.gitignore", h.host.candidate),
    ];
    assert_eq!(added.iter().map(process_args).collect::<Vec<_>>(), expected);
    for (receipt, bytes) in added[2..].iter().zip([
        &b"candidate document"[..],
        &b"new candidate using bound facts"[..],
        &b"unrelated historical omission"[..],
        &b"unrelated historical omission"[..],
        &b".chrono-harness/bin/\n.chrono-harness/state/\nignored.txt\n"[..],
        &b".chrono-harness/bin/\n.chrono-harness/state/\nignored.txt\n"[..],
    ]) {
        let process = chrono_harness::full::expand_process(receipt).unwrap();
        let actual: Vec<u8> = serde_json::from_value(process["stdout_bytes"].clone()).unwrap();
        assert_eq!(actual, bytes, "{:?}", process["argv"]);
        assert_eq!(process["stdout_sha256"], json!(sha256(bytes)));
    }

    let batched = facts::Reader::for_config(root, CONFIG).unwrap();
    batched.verify_oid(root, &h.host.base).unwrap();
    batched.verify_oid(root, &h.host.candidate).unwrap();
    let start = process_count(&batched);
    let evidence = observe(&batched, &paths);
    assert!(!evidence.preserved("document.txt"));
    assert!(evidence.preserved("historical-unregistered.txt"));
    assert!(evidence.preserved(".gitignore"));
    let observation = batched.observation();
    let processes = observation["processes"].as_array().unwrap();
    let added = &processes[start..];
    let batch = ["cat-file --batch-check", "cat-file --batch"];
    let expected = vec![
        format!("ls-tree -rz --full-tree {}", h.host.base),
        format!("ls-tree -rz --full-tree {}", h.host.candidate),
        batch[0].to_owned(),
        batch[1].to_owned(),
        batch[0].to_owned(),
        batch[1].to_owned(),
    ];
    assert_eq!(added.iter().map(process_args).collect::<Vec<_>>(), expected);
    for (receipt, oid) in [(&added[2], &h.host.base), (&added[4], &h.host.candidate)] {
        let process = chrono_harness::full::expand_process(receipt).unwrap();
        let input = paths
            .iter()
            .map(|path| format!("{oid}:{path}\n"))
            .collect::<String>();
        assert_eq!(process["stdin_sha256"], json!(sha256(input.as_bytes())));
    }
    for receipt in [&added[3], &added[5]] {
        let process = chrono_harness::full::expand_process(receipt).unwrap();
        let bytes: Vec<u8> = serde_json::from_value(process["stdout_bytes"].clone()).unwrap();
        assert_eq!(process["stdout_sha256"], json!(sha256(&bytes)));
    }
}
