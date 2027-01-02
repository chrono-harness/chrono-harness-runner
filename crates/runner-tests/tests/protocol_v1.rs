#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use chrono_harness::verus;
#[cfg(not(verus_keep_ghost))]
#[path = "support/cli_child.rs"]
mod cli_child;
#[cfg(not(verus_keep_ghost))]
#[path = "support/debug_events.rs"]
mod debug_events;
#[cfg(verus_keep_ghost)]
use crate::cli_child;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

#[path = "support/git_fixture.rs"]
#[cfg(not(verus_keep_ghost))]
mod git_fixture;
#[path = "support/native_executable.rs"]
#[cfg(not(verus_keep_ghost))]
mod native_executable;
#[path = "support/retention_state.rs"]
#[cfg(not(verus_keep_ghost))]
mod retention_state;

#[cfg(not(verus_keep_ghost))]
use chrono_harness::{json, sha256, wire};
#[cfg(not(verus_keep_ghost))]
use serde_json::json as value;
#[cfg(not(verus_keep_ghost))]
use std::fs;

#[cfg(all(unix, not(verus_keep_ghost)))]
#[test]
fn full_runner_image_observes_the_process_symlink_independently_of_argv() {
    use chrono_harness::full::observe_runner_image;
    use std::os::unix::fs::symlink;
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let actual = root.join("installed");
    let launcher = root.join("launcher");
    fs::write(&actual, b"installed bytes").unwrap();
    symlink(&actual, &launcher).unwrap();
    let mut entry = value!({"resolved_paths":{"paths":[{"actual":"unrelated argv target","expected":"other declaration","executable":"untrusted"}]}});
    let image = observe_runner_image(&mut entry, &launcher).unwrap();
    assert_eq!(image.path, launcher.to_str().unwrap());
    assert_eq!(image.sha256, sha256(b"installed bytes"));
    assert_eq!(
        entry.pointer("/resolved_paths/paths/0/executable"),
        Some(&value!(actual))
    );
    assert_eq!(
        entry.pointer("/resolved_paths/paths/0/actual"),
        Some(&value!("unrelated argv target"))
    );
    observe_runner_image(&mut entry, &actual).unwrap();
    assert!(
        entry
            .pointer("/resolved_paths/paths/0/executable")
            .is_none()
    );
    fs::remove_file(actual).unwrap();
    assert!(observe_runner_image(&mut entry, &launcher).is_err());
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn git_facts_original_requires_the_declared_address_and_original_bytes() {
    use chrono_harness::prepared::git_facts_original;
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let directory = ".chrono-harness/state/preparation/";
    fs::create_dir_all(root.join(directory)).unwrap();
    let bytes = br#"{"processes":[]}"#;
    let digest = sha256(bytes);
    let path = format!("{directory}git-facts-{digest}.json");
    let evidence = value!({"git_facts_original":{"path":path,"sha256":digest}});
    let check = |evidence: &serde_json::Value| git_facts_original(&root, Some(directory), evidence);
    assert_eq!(check(&value!({"git_facts":{}})).unwrap(), None);
    assert!(check(&evidence).is_err());
    fs::write(root.join(&path), bytes).unwrap();
    assert_eq!(check(&evidence).unwrap().as_deref(), Some(path.as_str()));
    assert!(git_facts_original(&root, None, &evidence).is_err());
    let mut both = evidence.clone();
    both["git_facts"] = value!({});
    assert!(check(&both).is_err());
    let malformed_inline = value!({"git_facts":null,"git_facts_original":false});
    assert_eq!(
        git_facts_original(&root, None, &malformed_inline).unwrap_err(),
        "Git facts original requires a prepared directory",
    );
    assert_eq!(
        check(&malformed_inline).unwrap_err(),
        "judge returned both inline and addressed Git facts",
    );
    let mut elsewhere = evidence.clone();
    elsewhere["git_facts_original"]["path"] = value!(format!("git-facts-{digest}.json"));
    fs::write(root.join(format!("git-facts-{digest}.json")), bytes).unwrap();
    assert!(check(&elsewhere).is_err());
    fs::write(root.join(&path), b"changed").unwrap();
    assert!(check(&evidence).is_err());
    fs::write(root.join(&path), bytes).unwrap();
    assert_eq!(check(&evidence).unwrap().as_deref(), Some(path.as_str()));
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn prepared_response_original_preserves_stdout_and_rejects_conflicting_evidence() {
    use chrono_harness::{Request, Response, prepared::response_original};
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    let directory = ".chrono-harness/state/preparation/";
    fs::create_dir_all(root.join(directory)).unwrap();
    let mut req: Request = serde_json::from_value(value!({
        "protocol":"chrono-ci-judge/v1","request_id":"request","host_root":root,
        "config_path":"profile","config_sha256":"hash","candidate":"candidate","initial":false,
        "observations":{
            "ci_response_original":"chrono-ci-response/v1","git_facts_directory":directory,
            "git_facts_output_limit_bytes":512,
            "preparation":{"request":{"schema":"check-inputs","host_root":root,"source":"local",
                "host_config":"config","host_config_sha256":"hash","effective_config":"config",
                "effective_config_sha256":"hash","profile":"profile","profile_sha256":"hash",
                "selection":{"kind":"all"}}}
        }
    }))
    .unwrap();
    let note = value!({"$serde_json::private::RawValue":"0"});
    let mut stored = serde_json::to_value(&req).unwrap();
    stored["observations"]["note"] = note.clone();
    let stored: Request = chrono_harness::decode(&serde_json::to_vec(&stored).unwrap()).unwrap();
    assert_eq!(stored.observations["note"], note);
    let mut full = value!({
        "protocol":req.protocol,"request_id":req.request_id,"status":"passed",
        "results":[{"id":"actual","cause":"success","exit_code":0,"status":"passed"}],
        "evidence":{"payload":"x".repeat(1024)}
    });
    let publish = |value: &serde_json::Value| -> (Response, std::path::PathBuf) {
        let raw = format!("{value}\n");
        let digest = sha256(raw.as_bytes());
        let path = format!("{directory}ci-response-{digest}.json");
        fs::write(root.join(&path), &raw).unwrap();
        let frame = value!({"protocol":"chrono-ci-judge/v1","request_id":"request","status":"passed",
            "results":[{"id":"ci.response-original","status":"passed","cause":"See evidence.response_original.","exit_code":null}],
            "evidence":{"response_original":{"path":path,"sha256":digest,"length":raw.len()}}});
        assert!(frame.to_string().len() < 512);
        (serde_json::from_value(frame).unwrap(), root.join(path))
    };
    let (frame, path) = publish(&full);
    let saved = serde_json::to_vec(&frame).unwrap();
    let (_, recovered) = response_original(&root, &req, &frame, 0).unwrap().unwrap();
    assert_eq!(serde_json::to_value(&recovered).unwrap(), full);
    let mut opaque = full.clone();
    opaque["evidence"]["inner"] = value!({"$serde_json::private::RawValue":"0"});
    let (reference, _) = publish(&opaque);
    let (_, restored) = response_original(&root, &req, &reference, 0)
        .unwrap()
        .unwrap();
    assert_eq!(restored.evidence["inner"], opaque["evidence"]["inner"]);
    assert_eq!(serde_json::to_vec(&frame).unwrap(), saved);
    assert!(
        response_original(&root, &req, &recovered, 0)
            .unwrap()
            .is_none()
    );
    assert!(response_original(&root, &req, &frame, 1).is_err());
    for invalid in [value!(null), value!(0), value!(67108865)] {
        req.observations["git_facts_output_limit_bytes"] = invalid;
        assert!(response_original(&root, &req, &frame, 0).is_err());
    }
    req.observations["git_facts_output_limit_bytes"] = value!(512);
    let mut incomplete = frame.clone();
    incomplete.evidence = value!({"git_facts":{}});
    assert!(response_original(&root, &req, &incomplete, 0).is_err());
    let mut nested = full.clone();
    nested["results"][0]["id"] = value!("ci.response-original");
    assert!(response_original(&root, &req, &publish(&nested).0, 0).is_err());
    for field in ["length", "sha256", "path"] {
        let mut bad = frame.clone();
        bad.evidence["response_original"][field] = if field == "length" {
            value!(1025)
        } else {
            value!("elsewhere")
        };
        assert!(response_original(&root, &req, &bad, 0).is_err());
    }
    let mut conflict = frame.clone();
    conflict.evidence["inline"] = value!({});
    assert!(response_original(&root, &req, &conflict, 0).is_err());
    full["request_id"] = value!("different");
    assert!(response_original(&root, &req, &publish(&full).0, 0).is_err());
    full["request_id"] = value!("request");
    full["evidence"]["response_original"] = frame.evidence["response_original"].clone();
    assert!(response_original(&root, &req, &publish(&full).0, 0).is_err());
    fs::write(&path, b"changed").unwrap();
    assert!(response_original(&root, &req, &frame, 0).is_err());
    fs::remove_file(&path).unwrap();
    assert!(response_original(&root, &req, &frame, 0).is_err());
    full["evidence"]
        .as_object_mut()
        .unwrap()
        .remove("response_original");
    let (frame, _) = publish(&full);
    req.observations["ci_response_original"] = value!(null);
    assert!(response_original(&root, &req, &frame, 0).is_err());
}

// Isolated launch helpers reject allocator use between fork and exec, including
// error paths. This observes real child execution, independent of its diagnostics.
#[cfg(not(verus_keep_ghost))]
struct ForkCheckedAllocator;
#[cfg(not(verus_keep_ghost))]
static LAUNCH_PARENT: std::sync::atomic::AtomicI32 = std::sync::atomic::AtomicI32::new(0);
#[cfg(not(verus_keep_ghost))]
unsafe extern "C" {
    fn getpid() -> i32;
    fn _exit(status: i32) -> !;
}
#[cfg(not(verus_keep_ghost))]
fn check_fork_allocator() {
    let parent = LAUNCH_PARENT.load(std::sync::atomic::Ordering::Relaxed);
    if parent != 0 && unsafe { getpid() } != parent {
        unsafe { _exit(97) };
    }
}
#[cfg(not(verus_keep_ghost))]
fn check_launch_allocations() {
    LAUNCH_PARENT.store(unsafe { getpid() }, std::sync::atomic::Ordering::Relaxed);
}
#[cfg(not(verus_keep_ghost))]
unsafe impl std::alloc::GlobalAlloc for ForkCheckedAllocator {
    unsafe fn alloc(&self, layout: std::alloc::Layout) -> *mut u8 {
        check_fork_allocator();
        unsafe { std::alloc::System.alloc(layout) }
    }
    unsafe fn alloc_zeroed(&self, layout: std::alloc::Layout) -> *mut u8 {
        check_fork_allocator();
        unsafe { std::alloc::System.alloc_zeroed(layout) }
    }
    unsafe fn dealloc(&self, pointer: *mut u8, layout: std::alloc::Layout) {
        check_fork_allocator();
        unsafe { std::alloc::System.dealloc(pointer, layout) }
    }
    unsafe fn realloc(&self, pointer: *mut u8, layout: std::alloc::Layout, size: usize) -> *mut u8 {
        check_fork_allocator();
        unsafe { std::alloc::System.realloc(pointer, layout, size) }
    }
}
#[global_allocator]
#[cfg(not(verus_keep_ghost))]
static ALLOCATOR: ForkCheckedAllocator = ForkCheckedAllocator;

// Ordinary protocol cases test responses, not startup latency. Real child
// startup has exceeded five seconds on the shared host. Deliberate timeout
// cases below keep their separate two-second bound and thirty-second stall.
#[cfg(not(verus_keep_ghost))]
const FIXTURE_TIMEOUT_SECONDS: u64 = 30;
#[cfg(not(verus_keep_ghost))]
const PROCESS_FIXTURE: &str = env!("CARGO_BIN_EXE_chrono-test-process-lifecycle");
#[cfg(not(verus_keep_ghost))]
const PROTOCOL_FIXTURE: &str = env!("CARGO_BIN_EXE_chrono-test-protocol-judge");

#[test]
#[cfg(not(verus_keep_ghost))]
fn live_forwarding_error_keeps_both_original_streams_and_actual_child_status() {
    struct Closed;
    impl std::io::Write for Closed {
        fn write(&mut self, _: &[u8]) -> std::io::Result<usize> {
            Err(std::io::Error::new(
                std::io::ErrorKind::BrokenPipe,
                "closed live consumer",
            ))
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }
    for exit in [0, 41] {
        let root = tempfile::tempdir().unwrap();
        let stdout = vec![7u8; 100000];
        let stderr = vec![254u8, 0, 10];
        fs::write(
            root.path().join("judge-case.json"),
            serde_json::to_vec(&value!({
                "kind":"raw", "stdout":stdout, "stderr":stderr, "exit":exit,
            }))
            .unwrap(),
        )
        .unwrap();
        let spec = chrono_harness::CommandSpec {
            program: PROTOCOL_FIXTURE.into(),
            args: vec![],
            env: Default::default(),
            timeout_seconds: FIXTURE_TIMEOUT_SECONDS,
            output_limit_bytes: 131072,
        };
        let mut live_stderr = Vec::new();
        let result = chrono_harness::run_process_observed_forwarded_for(
            root.path(),
            &spec,
            b"",
            &sha256(&fs::read(PROTOCOL_FIXTURE).unwrap()),
            std::time::Duration::from_secs(FIXTURE_TIMEOUT_SECONDS),
            chrono_harness::ProcessForward {
                stdout: &mut Closed,
                stderr: &mut live_stderr,
            },
        )
        .unwrap();
        assert_eq!(result.exit_code, exit);
        assert_eq!(result.exit_signal, None);
        assert_eq!(result.stdout_bytes, stdout);
        assert_eq!(result.stderr_bytes, stderr);
        assert_eq!(live_stderr, stderr);
        assert!(result.stdout_complete && result.stderr_complete);
        assert!(
            result
                .failure
                .as_deref()
                .unwrap()
                .contains("closed live consumer")
        );
        assert!(
            serde_json::to_value(result.failure_record.unwrap())
                .unwrap()
                .to_string()
                .contains("E_PROCESS_FORWARD")
        );
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn installed_fixture_permissions_are_independent() {
    use std::os::unix::fs::PermissionsExt;

    let directory = tempfile::tempdir().unwrap();
    let source = directory.path().join("source");
    let changed = directory.path().join("changed");
    let sibling = directory.path().join("sibling");
    fs::copy(PROTOCOL_FIXTURE, &source).unwrap();
    let original_mode = fs::metadata(&source).unwrap().permissions().mode();
    assert_ne!(original_mode & 0o111, 0);
    native_executable::install(&source, &changed).unwrap();
    native_executable::install(&source, &sibling).unwrap();
    fs::set_permissions(&changed, fs::Permissions::from_mode(0o600)).unwrap();
    #[cfg(target_os = "macos")]
    {
        assert_eq!(
            native_executable::install(PROTOCOL_FIXTURE, &changed)
                .unwrap_err()
                .kind(),
            std::io::ErrorKind::AlreadyExists
        );
        assert_eq!(
            fs::metadata(&changed).unwrap().permissions().mode() & 0o777,
            0o600
        );
    }
    for path in [&source, &sibling] {
        assert_eq!(
            fs::metadata(path).unwrap().permissions().mode(),
            original_mode
        );
        assert_eq!(fs::read(path).unwrap(), fs::read(PROTOCOL_FIXTURE).unwrap());
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn published_rfc8785_vectors() {
    // RFC 8785 §3.2.2 and §3.2.3, not produced by this implementation.
    let v =
        json(br#"{"numbers":[333333333.33333329,1E30,4.50,2e-3,0.000000000000000000000000001]}"#)
            .unwrap();
    assert_eq!(
        String::from_utf8(wire::canonical(&v).unwrap()).unwrap(),
        r#"{"numbers":[333333333.3333333,1e+30,4.5,0.002,1e-27]}"#
    );
    let v = value!({"\u{20ac}":1,"\r":2,"\u{fb33}":3,"1":4,"\u{1f600}":5,"\u{80}":6,"ö":7});
    assert_eq!(
        String::from_utf8(wire::canonical(&v).unwrap()).unwrap(),
        "{\"\\r\":2,\"1\":4,\"\u{80}\":6,\"ö\":7,\"€\":1,\"😀\":5,\"דּ\":3}"
    );
    assert_eq!(
        wire::canonical(&value!([-0.0, 1e-6, 1e21])).unwrap(),
        b"[0,0.000001,1e+21]"
    );
}
#[cfg(not(verus_keep_ghost))]
fn fixture_request(root: &std::path::Path) -> wire::Request {
    let mut r: wire::Request = serde_json::from_value(value!({
        "protocol":"chrono-judge/v1", "request_id":"", "judge_id":"fixture", "mode":"evaluate",
        "base":{"commit":"a".repeat(40),"tree":"c".repeat(40),"root":root},
        "candidate":{"commit":"b".repeat(40),"tree":"d".repeat(40),"root":root},
        "delta":[],"registries":{"base":root,"candidate":root,"digest":"e".repeat(64)},
        "context":{"path":root.join("context.json"),"sha256":"f".repeat(64)},
        "impact":{"seeds":[],"edges":[],"tests":[],"retired_tests":[]},"prior_results":[],
        "config_path":".chrono-harness/config.json",
        "checkout":{"head":"b".repeat(40),"tracked":[],"untracked":[],"index_flags":[]},
        "runner":{"path":"runner","sha256":"e".repeat(64),"version":"0.1.0"}
    }))
    .unwrap();
    r.seal().unwrap();
    r
}

#[cfg(not(verus_keep_ghost))]
fn fixture(case: serde_json::Value) -> (tempfile::TempDir, wire::Request, wire::Binding) {
    let dir = tempfile::Builder::new()
        .prefix("v1 host spaces ")
        .tempdir_in(
            fs::canonicalize(std::path::Path::new(PROTOCOL_FIXTURE).parent().unwrap()).unwrap(),
        )
        .unwrap();
    let path = dir.path().join("judge");
    // The protocol requires a regular file with the completed build bytes;
    // installation closes all writable handles before launching the fixture.
    native_executable::install(PROTOCOL_FIXTURE, &path).unwrap();
    fs::write(
        dir.path().join("judge-case.json"),
        serde_json::to_vec(&case).unwrap(),
    )
    .unwrap();
    let r = fixture_request(dir.path());
    let binding = wire::Binding {
        id: "fixture".into(),
        executable: "judge".into(),
        argv: vec![],
        selector: "every-delta".into(),
        after: vec![],
        modes: vec!["evaluate".into()],
    };
    (dir, r, binding)
}

#[cfg(not(verus_keep_ghost))]
fn replace_judge(directory: &std::path::Path, executable: &str) {
    let path = directory.join("judge");
    fs::remove_file(&path).unwrap();
    native_executable::install(executable, path).unwrap();
}
#[cfg(not(verus_keep_ghost))]
fn initial_fixture(
    case: serde_json::Value,
) -> (
    tempfile::TempDir,
    chrono_harness::initial::Request,
    wire::Binding,
) {
    let (dir, old, mut binding) = fixture(case);
    binding.selector = "every-initial".into();
    binding.modes = vec!["inventory".into()];
    let mut request = chrono_harness::initial::Request {
        protocol: chrono_harness::initial::PROTOCOL.into(),
        request_id: String::new(),
        judge_id: old.judge_id,
        mode: "inventory".into(),
        candidate: old.candidate,
        profile_path: ".chrono-harness/initial.json".into(),
        profile_sha256: "a".repeat(64),
        config_path: old.config_path,
        registry_digest: old.registries.digest,
        checkout: old.checkout,
        runner: old.runner,
        observations: value!({}),
        prior_results: vec![],
    };
    request.seal().unwrap();
    (dir, request, binding)
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn scoped_report_queries_preserve_schema_and_scope_error_order() {
    let mut config = value!({
        "schema":"chrono-ci-check/v2",
        "judge":{"program":"judge","timeout_seconds":1,"output_limit_bytes":10},
        "policy":{"units":{
            "selected":{"tests":["t"],"report_path":".chrono-harness/state/a.json"},
            "other":{"report_path":".chrono-harness/state/b.json"}
        }},
        "report_path":".chrono-harness/state/report.json"
    });
    let query = |config: &serde_json::Value, scope| -> Result<serde_json::Value, String> {
        let mut input = serde_json::to_vec(
            &value!({"operation":"scoped-report-path","config":config,"scope":scope}),
        )
        .unwrap();
        input.push(b'\n');
        let mut output = Vec::new();
        chrono_harness::judge_evidence::serve(input.as_slice(), &mut output).unwrap();
        serde_json::from_slice(&output).unwrap()
    };
    let bad_unit = value!({"kind":"unit","unit":"bad id"});
    let selected = value!({"kind":"unit","unit":"selected"});
    let invalid_manifest = value!({"kind":"collect","manifest":"../manifest.json"});
    assert_eq!(
        query(&config, bad_unit.clone()),
        Err("unit/collect selection requires chrono-ci-check/v3".into())
    );
    assert_eq!(
        query(&config, invalid_manifest.clone()),
        Err("unit/collect selection requires chrono-ci-check/v3".into())
    );
    config["schema"] = value!("chrono-ci-check/v3");
    assert_eq!(
        query(&config, bad_unit),
        Err("invalid CI unit ID: \"bad id\"".into())
    );
    assert!(
        query(&config, selected.clone())
            .unwrap_err()
            .contains("missing field `tests`")
    );
    assert_eq!(
        query(
            &config,
            value!({"kind":"collect","manifest":".chrono-harness/state/manifest.json"})
        ),
        Ok(value!(".chrono-harness/state/report.json"))
    );
    config["policy"]["units"]["other"]["tests"] = value!(["t"]);
    assert_eq!(
        query(&config, selected),
        Ok(value!(".chrono-harness/state/a.json"))
    );
    config["policy"]["units"]["other"]["report_path"] = value!(null);
    assert_eq!(
        query(&config, invalid_manifest.clone()),
        Err("unit report path".into())
    );
    config["policy"]["units"]["other"]["report_path"] = value!(".chrono-harness/state/b.json");
    assert_eq!(
        query(&config, invalid_manifest),
        Err("invalid relative path: \"../manifest.json\"".into())
    );
    assert_eq!(
        query(
            &config,
            value!({"kind":"collect","manifest":".chrono-harness/state/b.json"})
        ),
        Err("collection manifest overlaps publication path".into())
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn scoped_ci_queries_use_the_registered_report_and_publication_policy() {
    let mut config = value!({"schema":"chrono-ci-check/v3","judge":{"program":"judge","timeout_seconds":1,"output_limit_bytes":10},"policy":{"units":{"a":{"tests":["t"],"report_path":".chrono-harness/state/a.json"}},"report_publication":"retained-reference/v2"},"report_path":".chrono-harness/state/report.json"});
    let unit = value!({"kind":"unit","unit":"a"});
    let mut ops = vec![
        value!({"operation":"scoped-report-path","config":config,"scope":unit}),
        value!({"operation":"scoped-reference-publication","config":config}),
        value!({"operation":"scoped-report-path","config":config,"scope":{"kind":"collect","manifest":".chrono-harness/state/a.json"}}),
        value!({"operation":"checkout-index-issue","flags":[]}),
    ];
    config["schema"] = value!("chrono-ci-check/v2");
    ops.push(value!({"operation":"scoped-reference-publication","config":config}));
    config["schema"] = value!("chrono-ci-check/v3");
    config["policy"]["report_publication"] =
        value!({"$serde_json::private::RawValue":"\"retained-reference/v2\""});
    ops.push(value!({"operation":"scoped-reference-publication","config":config}));
    ops.push(value!({"operation":"scoped-report-path","config":config,"scope":unit}));
    let mut input = vec![];
    for op in ops {
        serde_json::to_writer(&mut input, &op).unwrap();
        input.push(b'\n');
    }
    let mut output = vec![];
    chrono_harness::judge_evidence::serve(input.as_slice(), &mut output).unwrap();
    let result: Vec<Result<serde_json::Value, String>> =
        serde_json::Deserializer::from_slice(&output)
            .into_iter()
            .collect::<Result<_, _>>()
            .unwrap();
    assert_eq!(result[0], Ok(value!(".chrono-harness/state/a.json")));
    assert_eq!(result[1], Ok(value!(true)));
    assert_eq!(
        result[2],
        Err("collection manifest overlaps publication path".into())
    );
    assert_eq!(result[3], Ok(value!(null)));
    assert_eq!(
        result[4],
        Err("report_publication requires scoped v3 retained-reference/v2".into())
    );
    assert_eq!(
        result[5],
        Err("report_publication requires scoped v3 retained-reference/v2".into())
    );
    assert_eq!(result[6], Ok(value!(".chrono-harness/state/a.json")));

    let mut profile = value!({"schema_version":4,"execution_units":{
        "report_path":".chrono-harness/state/summary.json",
        "units":{"a":{"tests":["t"],"report_path":".chrono-harness/state/a.json"}},
        "shared_operations":{},"collection_limits":{"manifest_bytes":1024,"report_bytes":1024}
    }});
    let valid = profile.clone();
    profile["execution_units"]["report_path"] =
        value!({"$serde_json::private::RawValue":"\".chrono-harness/state/summary.json\""});
    let mut frames = Vec::new();
    for operation in ["report-paths", "full-execution-units"] {
        for body in [&profile, &valid] {
            serde_json::to_writer(&mut frames, &value!({"operation":operation,"profile":body}))
                .unwrap();
            frames.push(b'\n');
        }
    }
    let mut output = Vec::new();
    chrono_harness::judge_evidence::serve(frames.as_slice(), &mut output).unwrap();
    let actual: Vec<Result<serde_json::Value, String>> =
        serde_json::Deserializer::from_slice(&output)
            .into_iter()
            .collect::<Result<_, _>>()
            .unwrap();
    assert_eq!(
        actual,
        [
            Err("collection report path".into()),
            Ok(value!(null)),
            Err("collection report path".into()),
            Ok(valid["execution_units"].clone()),
        ]
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn full_execution_units_returns_the_first_bad_registration_and_recovers() {
    use std::io::Write;

    let first_report = ".chrono-harness/state/a.json";
    let cases: [(&str, &[&str], &str, &[&str]); 5] = [
        ("a/b", &[], "outside.json", &[]),
        ("a", &[], "outside.json", &[]),
        ("a", &["test:a"], "outside.json", &[]),
        ("a", &["test:a"], first_report, &[]),
        ("a", &["test:a"], first_report, &["test:z"]),
    ];
    let mut input = Vec::new();
    for (first_id, first_tests, first_path, last_tests) in cases {
        let first = value!({"tests": first_tests, "report_path": first_path});
        let last = value!({"tests": last_tests, "report_path": ".chrono-harness/state/z.json"});
        // Keep z first on the wire so the input order differs from the decoded map order.
        writeln!(
            input,
            concat!(
                r#"{{"operation":"full-execution-units","profile":{{"schema_version":5,"execution_units":{{"#,
                r#""units":{{"z":{last},{id}:{first}}},"shared_operations":{{}},"#,
                r#""report_path":".chrono-harness/state/collection.json","#,
                r#""collection_limits":{{"manifest_bytes":1,"report_bytes":67108864}}}}}}}}"#,
            ),
            last = last,
            id = value!(first_id),
            first = first,
        )
        .unwrap();
    }

    let mut output = Vec::new();
    chrono_harness::judge_evidence::serve(input.as_slice(), &mut output).unwrap();
    let replies: Vec<Result<serde_json::Value, String>> =
        serde_json::Deserializer::from_slice(&output)
            .into_iter()
            .collect::<Result<_, _>>()
            .unwrap();
    assert_eq!(
        replies,
        [
            Err("invalid CI unit ID: \"a/b\"".into()),
            Err("execution unit has no tests: a".into()),
            Err(
                "unit reports and collection manifests must reside in .chrono-harness/state/"
                    .into()
            ),
            Err("execution unit has no tests: z".into()),
            Ok(value!({
                "units": {
                    "a": {"tests": ["test:a"], "report_path": ".chrono-harness/state/a.json"},
                    "z": {"tests": ["test:z"], "report_path": ".chrono-harness/state/z.json"},
                },
                "shared_operations": {},
                "report_path": ".chrono-harness/state/collection.json",
                "collection_limits": {"manifest_bytes": 1, "report_bytes": 67108864},
            })),
        ]
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn judge_evidence_unit_tests_select_one_registered_unit_and_recover_after_errors() {
    let units = value!({
        "example": {"tests": ["example-test"], "report_path": ".chrono-harness/state/example.json"},
        "harness": {"tests": ["harness-test"], "report_path": ".chrono-harness/state/harness.json"},
        "duplicates": {
            "tests": ["zeta", "ignored", "alpha", "zeta"],
            "report_path": ".chrono-harness/state/duplicates.json"
        },
        "empty": {"tests": [], "report_path": ".chrono-harness/state/empty.json"},
        "bad/unit": {"tests": ["harness-test"], "report_path": ".chrono-harness/state/invalid.json"}
    });
    let both = &["harness-test", "example-test"][..];
    let cases: [(&str, &[&str], serde_json::Value); 10] = [
        ("example", both, value!({"Ok":["example-test"]})),
        ("harness", both, value!({"Ok":["harness-test"]})),
        ("example", &["harness-test"], value!({"Ok":[]})),
        (
            "duplicates",
            &["zeta", "alpha", "zeta", "unregistered"],
            value!({"Ok":["alpha","zeta"]}),
        ),
        ("duplicates", &[], value!({"Ok":[]})),
        ("empty", both, value!({"Ok":[]})),
        (
            "bad/unit",
            both,
            value!({"Err":"invalid CI unit ID: \"bad/unit\""}),
        ),
        ("", both, value!({"Err":"invalid CI unit ID: \"\""})),
        ("missing", &[], value!({"Err":"unregistered CI unit"})),
        ("harness", both, value!({"Ok":["harness-test"]})),
    ];
    let mut input = Vec::new();
    for (unit, selected, _) in &cases {
        serde_json::to_writer(
            &mut input,
            &value!({"operation":"unit-tests","unit":unit,"units":units,"selected":selected}),
        )
        .unwrap();
        input.push(b'\n');
    }
    let mut output = Vec::new();
    chrono_harness::judge_evidence::serve(input.as_slice(), &mut output).unwrap();
    let replies: Vec<serde_json::Value> = serde_json::Deserializer::from_slice(&output)
        .into_iter()
        .collect::<Result<_, _>>()
        .unwrap();
    assert_eq!(replies, cases.map(|(_, _, expected)| expected));
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn independent_initial_judge_checks_the_sealed_request_and_profile() {
    let (_dir, mut request, binding) = initial_fixture(value!({}));
    let mut profile = value!({
        "schema":"chrono-initial-check/v2","host_config":request.config_path,
        "judges":[binding],"timeout_seconds":1,"stdout_limit_bytes":4096
    });
    let valid_request = value!({"operation":"validate-initial-request","request":request});
    let valid_profile = value!({"operation":"validate-initial-profile","profile":profile});
    request.profile_sha256 = "c".repeat(64);
    profile["stdout_limit_bytes"] = value!(0);
    let operations = [
        valid_request,
        valid_profile,
        value!({"operation":"validate-initial-request","request":request}),
        value!({"operation":"validate-initial-profile","profile":profile}),
    ];
    let mut input = Vec::new();
    for operation in operations {
        serde_json::to_writer(&mut input, &operation).unwrap();
        input.push(b'\n');
    }
    let mut output = Vec::new();
    chrono_harness::judge_evidence::serve(input.as_slice(), &mut output).unwrap();
    let replies: Vec<Result<(), String>> = serde_json::Deserializer::from_slice(&output)
        .into_iter()
        .collect::<Result<_, _>>()
        .unwrap();
    assert_eq!(replies.len(), 4);
    assert_eq!(replies[0], Ok(()));
    assert_eq!(replies[1], Ok(()));
    assert!(replies[2].as_ref().unwrap_err().contains("identity/mode"));
    assert!(
        replies[3]
            .as_ref()
            .unwrap_err()
            .contains("profile/config/limits")
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn initial_transport_has_one_endpoint_and_preserves_real_response_failures() {
    for (name, mut case) in [
        ("pass", value!({})),
        (
            "empty",
            value!({"kind":"raw", "consume_request":true, "stdout":b""}),
        ),
        (
            "invalid-json",
            value!({"kind":"raw", "consume_request":true, "stdout":b"invalid json\n"}),
        ),
        (
            "wrong-protocol",
            value!({"fields":{"protocol":"chrono-judge/v1"}}),
        ),
        ("nonzero", value!({"exit":3})),
    ] {
        case["initial_only"] = value!(true);
        let (dir, request, binding) = initial_fixture(case);
        let result = chrono_harness::initial::invoke(
            &request,
            &binding,
            &Default::default(),
            FIXTURE_TIMEOUT_SECONDS,
            8192,
        );
        if name == "pass" {
            let (response, process) = result.unwrap();
            assert_eq!(response.status, wire::Status::Pass);
            assert_eq!(process.exit_code, 0);
            assert_eq!(response.protocol, "chrono-initial-judge/v1");
        } else {
            let failure = result.unwrap_err();
            assert!(failure.message.starts_with("E_PROTOCOL: "), "{failure:?}");
            let process = failure.process.unwrap();
            if name == "empty" || name == "invalid-json" {
                assert_eq!(process.exit_code, 0);
                let expected = if name == "empty" {
                    &b""[..]
                } else {
                    &b"invalid json\n"[..]
                };
                assert_eq!(process.stdout_bytes, expected);
            }
        }
        let mut value = serde_json::to_value(&request).unwrap();
        value["base"] = value!({"commit":"f".repeat(40),"root":dir.path(),"tree":"e".repeat(40)});
        assert!(serde_json::from_value::<chrono_harness::initial::Request>(value).is_err());
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn initial_transport_rejects_wrong_mode_path_and_base_placeholder_before_launch() {
    let (dir, request, original) = initial_fixture(value!({"marker":"ran"}));
    for case in ["mode", "path", "base", "request"] {
        let mut binding = original.clone();
        let mut request = request.clone();
        match case {
            "mode" => binding.modes = vec!["evaluate".into()],
            "path" => binding.executable = "../outside".into(),
            "base" => binding.argv.push("{base}".into()),
            "request" => request.candidate.commit = "f".repeat(40),
            _ => unreachable!(),
        }
        assert!(
            chrono_harness::initial::invoke(
                &request,
                &binding,
                &Default::default(),
                FIXTURE_TIMEOUT_SECONDS,
                8192
            )
            .is_err(),
            "{case}"
        );
        assert!(!dir.path().join("ran").exists(), "{case}");
    }
}
#[cfg(not(verus_keep_ghost))]
fn configure_bound_fixture(
    dir: &std::path::Path,
    binding: &mut wire::Binding,
    protocol: &str,
    request_id: &str,
    timeout: bool,
) {
    let response = value!({"protocol":protocol,"request_id":request_id,"judge_id":"fixture",
        "status":"pass","findings":[],"evidence":[],"outputs":{}});
    fs::write(
        dir.join("judge-case.json"),
        serde_json::to_vec(&value!({
            "kind":"bound", "response":response, "timeout":timeout
        }))
        .unwrap(),
    )
    .unwrap();
    assert_eq!(binding.executable, "judge");
}
#[cfg(not(verus_keep_ghost))]
fn assert_bound_evidence(failure: wire::TransportFailure, timeout: bool) {
    let expected = if timeout {
        "process timed out"
    } else {
        "process output limit exceeded"
    };
    assert!(failure.message.contains(expected), "{failure:?}");
    let process = failure
        .process
        .expect("a launched bounded judge must retain its process evidence");
    assert_eq!(process.failure.as_deref(), Some(expected));
    assert_eq!(process.stdout_sha256, sha256(&process.stdout_bytes));
    assert_eq!(process.stderr_sha256, sha256(&process.stderr_bytes));
    assert!(process.stdout_bytes.len() <= 1024 && process.stderr_bytes.len() <= 1024);
    if timeout {
        // A timeout can precede child output. Preserve the actual record without
        // assuming wall-clock progress of the child.
        assert_eq!(process.exit_code, -1);
        if !process.stdout_bytes.is_empty() {
            assert_eq!(json(&process.stdout_bytes).unwrap()["status"], "pass");
        }
    } else {
        assert!(
            process
                .stderr_bytes
                .starts_with(b"diagnostic-before-bound\n")
        );
        assert_eq!(
            json(&process.stdout_bytes).unwrap()["status"],
            "pass",
            "a valid-looking response cannot hide a process bound"
        );
        assert_eq!(process.stderr_bytes.len(), 1024);
    }
}
#[test]
#[cfg(not(verus_keep_ghost))]
fn bounded_delta_transport_retains_process_evidence() {
    for timeout in [true, false] {
        let (dir, request, mut binding) = fixture(value!({}));
        configure_bound_fixture(
            dir.path(),
            &mut binding,
            &request.protocol,
            &request.request_id,
            timeout,
        );
        // Match ordinary protocol fixtures' startup guard when testing output;
        // the deliberately shorter timeout is only the timeout case's subject.
        let seconds = if timeout { 2 } else { FIXTURE_TIMEOUT_SECONDS };
        let failure = wire::invoke_detailed(&request, &binding, &Default::default(), seconds, 1024)
            .expect_err("a process bound is an error despite a valid response");
        assert_bound_evidence(failure, timeout);
    }
}
#[test]
#[cfg(not(verus_keep_ghost))]
fn bounded_initial_transport_retains_process_evidence() {
    for timeout in [true, false] {
        let (dir, request, mut binding) = initial_fixture(value!({}));
        configure_bound_fixture(
            dir.path(),
            &mut binding,
            &request.protocol,
            &request.request_id,
            timeout,
        );
        let seconds = if timeout { 2 } else { FIXTURE_TIMEOUT_SECONDS };
        let failure =
            chrono_harness::initial::invoke(&request, &binding, &Default::default(), seconds, 1024)
                .expect_err("an initial process bound cannot complete inventory");
        assert_bound_evidence(failure, timeout);
    }
}
#[cfg(not(verus_keep_ghost))]
fn invoke(case: serde_json::Value) -> Result<wire::Response, String> {
    let (_dir, r, b) = fixture(case);
    wire::invoke(&r, &b, &Default::default(), FIXTURE_TIMEOUT_SECONDS, 8192).map(|v| v.0)
}
#[test]
#[cfg(not(verus_keep_ghost))]
fn four_statuses_exact_exits_and_identity() {
    let tmp = tempfile::tempdir().unwrap();
    let request = fixture_request(tmp.path());
    let mut response = request.response(wire::Status::Pass);
    let outputs = value!({"note":{"$serde_json::private::RawValue":"0"},"count":0});
    response.outputs.insert("artifact".into(), outputs.clone());
    let bytes = serde_json::to_vec(&response).unwrap();
    let received: wire::Response = chrono_harness::decode(&bytes).unwrap();
    wire::validate_response(&request, &received, 0).unwrap();
    assert_eq!(received.outputs["artifact"], outputs);
    for (status, exit) in [("pass", 0), ("warn", 0), ("fail", 1), ("error", 2)] {
        let findings = if status == "pass" {
            value!([])
        } else {
            value!([{"code":"FIXTURE", "level":if ["fail","error"].contains(&status) {"error"} else {"warning"},
                "message":"actual fixture result", "delta_refs":["/request"], "causes":[]}])
        };
        let mut case = value!({"fields":{"status":status,"findings":findings},"exit":exit});
        assert_eq!(invoke(case.clone()).unwrap().status.exit_code(), exit);
        case["exit"] = value!(9);
        assert!(invoke(case).is_err());
    }
    for (field, value) in [
        ("request_id", value!("wrong")),
        ("judge_id", value!("wrong")),
        ("protocol", value!("wrong")),
        ("status", value!("unknown")),
        ("extra", value!(true)),
    ] {
        let mut case = value!({"fields":{}});
        case["fields"][field] = value;
        assert!(invoke(case).is_err());
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn malformed_stdout_crash_and_bounds() {
    for (name, case) in [
        (
            "empty",
            value!({"kind":"raw", "consume_request":true,"stdout":[]}),
        ),
        (
            "invalid-json",
            value!({"kind":"raw", "consume_request":true,"stdout":b"no json\n"}),
        ),
        (
            "missing-fields",
            value!({"kind":"raw", "consume_request":true,"stdout":b"{}\n"}),
        ),
        ("extra-json", value!({"suffix":b"{}\n"})),
        (
            "duplicate-keys",
            value!({"kind":"raw", "consume_request":true,"stdout":b"{\"protocol\":1,\"protocol\":2}\n"}),
        ),
        (
            "invalid-utf8",
            value!({"kind":"raw", "consume_request":true,"stdout":[255]}),
        ),
        (
            "crash",
            value!({"kind":"raw", "consume_request":true,"stdout":[],"exit":9}),
        ),
        (
            "output-limit",
            value!({"kind":"raw", "consume_request":true,"stdout":format!("{}\n", "x".repeat(10000)).as_bytes()}),
        ),
    ] {
        assert!(invoke(case).is_err(), "{name}");
    }
    let (_dir, r, b) = fixture(value!({"kind":"sleep","seconds":60}));
    assert!(
        wire::invoke(&r, &b, &Default::default(), 1, 8192)
            .unwrap_err()
            .contains("timed out")
    );
}
#[test]
#[cfg(not(verus_keep_ghost))]
fn evidence_exists_and_is_bound_to_bytes() {
    let (dir, r, b) = fixture(value!({"fields":{"evidence":[{
        "path":".chrono-harness/state/proof", "sha256":sha256(b"proof"), "kind":"fixture"
    }]}}));
    let call = || wire::invoke(&r, &b, &Default::default(), FIXTURE_TIMEOUT_SECONDS, 8192);
    assert!(call().is_err());
    fs::create_dir_all(dir.path().join(".chrono-harness/state")).unwrap();
    fs::write(dir.path().join(".chrono-harness/state/proof"), "tampered").unwrap();
    assert!(call().is_err());
    fs::write(dir.path().join(".chrono-harness/state/proof"), "proof").unwrap();
    assert!(call().is_ok());
}
#[test]
#[cfg(not(verus_keep_ghost))]
fn independent_execution_reobserves_image_clears_environment_and_preserves_literal_argv() {
    let literal = "literal $HOME `whoami` ' \"";
    let (dir, r, mut b) = fixture(value!({"kind":"environment", "argument":literal}));
    b.argv = vec![literal.into()];
    let env = std::collections::BTreeMap::from([("EXPLICIT".into(), "yes".into())]);
    let outcome = wire::invoke(&r, &b, &env, FIXTURE_TIMEOUT_SECONDS, 8192);
    assert!(outcome.is_ok(), "{outcome:?}");
    let replacement_digest = sha256(&fs::read(PROCESS_FIXTURE).unwrap());
    assert_ne!(outcome.unwrap().1.sha256, replacement_digest);
    replace_judge(dir.path(), PROCESS_FIXTURE);
    b.argv = vec!["marker".into(), "launched".into()];
    // A fresh invocation observes this new executable and still rejects its invalid response.
    assert!(wire::invoke(&r, &b, &env, FIXTURE_TIMEOUT_SECONDS, 8192).is_err());
    assert_eq!(fs::read(dir.path().join("launched")).unwrap(), b"yes");
}
#[test]
#[cfg(not(verus_keep_ghost))]
fn endpoint_argv_placeholders_replace_only_complete_arguments() {
    let literals = [
        "",
        "prefix{base}",
        "{candidate}suffix",
        "{base}{candidate}",
        " {base}",
        "{candidate} ",
        "{{base}}",
        "{BASE}",
        "{tree}",
        "literal with spaces\nand a newline",
        "é 😀",
        "$HOME ${base} `whoami` $(touch expanded) ; & | > < * ? ' \" \\",
    ];
    let (dir, r, mut b) = fixture(value!({"kind":"argv"}));
    b.argv = vec!["{candidate}".into(), "{base}".into()];
    b.argv.extend(literals.iter().map(|s| s.to_string()));
    b.argv.push("{base}".into());
    let (response, process) =
        wire::invoke(&r, &b, &Default::default(), FIXTURE_TIMEOUT_SECONDS, 8192).unwrap();
    assert_eq!(process.exit_code, 0);
    let mut expected = vec![r.candidate.commit.clone(), r.base.commit.clone()];
    expected.extend(literals.iter().map(|s| s.to_string()));
    expected.push(r.base.commit.clone());
    assert_eq!(response.outputs["argv"], value!(expected));
    assert!(!dir.path().join("expanded").exists());
}
#[test]
#[cfg(not(verus_keep_ghost))]
fn request_identity_is_deterministic_and_binds_facts() {
    let (_dir, mut r, _b) = fixture(value!({}));
    let old = r.request_id.clone();
    r.seal().unwrap();
    assert_eq!(r.request_id, old);
    r.config_path = ".chrono-harness/other.json".into();
    assert!(r.validate().is_err());
    r.seal().unwrap();
    assert_ne!(r.request_id, old);
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn request_identity_matches_original_projection_for_scopes_and_opaque_evidence() {
    let (_dir, mut request, _binding) = fixture(value!({}));
    request.observations = value!({
        "opaque":{"😀":"escaped \\\"\n", "דּ":[-0.0, 1e-27, 1e30, null, true]},
        "bytes":(0..=255).collect::<Vec<u8>>()
    });
    for scope in [
        None,
        Some(chrono_harness::units::Scope::Unit { unit: "one".into() }),
        Some(chrono_harness::units::Scope::Collect {
            manifest: ".chrono-harness/state/m.json".into(),
        }),
    ] {
        request.scope = scope;
        let mut original = serde_json::to_value(&request).unwrap();
        original.as_object_mut().unwrap().remove("request_id");
        let expected = wire::digest(&original).unwrap();
        request.seal().unwrap();
        assert_eq!(request.request_id, expected);
        assert_eq!(
            request.canonical().unwrap(),
            wire::canonical(&request).unwrap()
        );
        request.validate().unwrap();
        let mut changed = request.clone();
        changed.observations["bytes"][255] = value!(254);
        assert!(changed.validate().is_err());
    }

    let literal = value!({"note":{"$serde_json::private::RawValue":"0"}});
    let mut found = Vec::new();
    for impact in [false, true] {
        let mut original = request.clone();
        if impact {
            original.impact = literal.clone();
        } else {
            original.observations = literal.clone();
        }
        original.seal().unwrap();
        original.validate().unwrap();
        let bytes = original.canonical().unwrap();
        // Canonical JSON writes -0.0 as 0. Compare with the values on the wire.
        let expected = chrono_harness::json(&bytes).unwrap();
        assert_eq!(
            expected[if impact { "impact" } else { "observations" }],
            literal
        );
        let received: wire::Request = chrono_harness::decode(&bytes).unwrap();
        found.push((
            received.observations == expected["observations"],
            received.impact == expected["impact"],
            received.canonical().unwrap() == bytes,
            received.validate(),
        ));
    }
    assert_eq!(found, vec![(true, true, true, Ok(())); 2]);
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn canonical_request_preserves_number_boundaries_unicode_and_original_streams() {
    let (_dir, mut request, _binding) = fixture(value!({}));
    // Independent RFC vectors and the fixed generic JCS implementation remain
    // the oracle, including values outside the exact-integer fast path.
    let mut numbers = vec![
        value!(i64::MIN),
        value!(i64::MAX),
        value!(u64::MAX),
        value!(-9007199254740993_i64),
        value!(-9007199254740992_i64),
        value!(9007199254740992_u64),
        value!(9007199254740993_u64),
        value!(-0.0),
        value!(1e-6),
        value!(1e21),
        value!(1e-27),
    ];
    let mut bits = 0x123456789abcdef0_u64;
    for _ in 0..1024 {
        bits = bits.wrapping_mul(6364136223846793005).wrapping_add(1);
        let number = f64::from_bits(bits);
        if number.is_finite() {
            numbers.push(value!(number));
        }
    }
    request.observations = value!({
        "numbers": numbers,
        "object": {"\u{ffff}": [], "😀": {}, "\r": null, "€": true},
        "strings": ["\u{0000}\u{0001}\u{0008}\u{000c}\n\r\t\\\"/", "中文 λ 😀"],
        "stdout_bytes": (0..=255).cycle().take(65536).collect::<Vec<u8>>()
    });
    let mut prior = request.response(wire::Status::Pass);
    prior
        .outputs
        .insert("original".into(), request.observations.clone());
    request.prior_results.push(prior);
    for scope in [
        None,
        Some(chrono_harness::units::Scope::Unit { unit: "one".into() }),
    ] {
        request.scope = scope;
        let mut identity = serde_json::to_value(&request).unwrap();
        identity.as_object_mut().unwrap().remove("request_id");
        request.seal().unwrap();
        assert_eq!(request.request_id, wire::digest(&identity).unwrap());
        assert_eq!(
            request.canonical().unwrap(),
            wire::canonical(&request).unwrap()
        );
        request.validate().unwrap();
        let mut changed = request.clone();
        changed.prior_results[0]
            .outputs
            .get_mut("original")
            .unwrap()["stdout_bytes"][65535] = value!(0);
        assert!(changed.validate().is_err());
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn prepared_live_dag_rejects_invalid_headers_before_process_effects() {
    let (dir, request, binding) = fixture(value!({"marker":"ran"}));
    for field in ["protocol", "mode"] {
        let mut bad = request.clone();
        match field {
            "protocol" => bad.protocol = "wrong".into(),
            "mode" => bad.mode = "inventory".into(),
            _ => unreachable!(),
        }
        let (status, rows) = chrono_harness::full::execute(
            &bad,
            &[binding.clone()],
            &Default::default(),
            FIXTURE_TIMEOUT_SECONDS,
            16384,
        )
        .unwrap();
        assert_eq!(status, wire::Status::Error);
        assert_eq!(rows[0]["state"], "error");
        chrono_harness::full::validate_execution(
            &bad,
            std::slice::from_ref(&binding),
            &status,
            &rows,
        )
        .unwrap();
        assert!(
            rows[0]["transport_failure"]
                .as_str()
                .unwrap()
                .contains("E_PROTOCOL")
        );
        assert!(!dir.path().join("ran").exists());
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn dag_forwards_only_direct_predecessors_and_named_outputs() {
    let (_dir, mut r, b) = fixture(value!({"kind":"dag"}));
    r.impact = serde_json::Value::Null;
    let binding = |id: &str, after: &[&str]| {
        let mut v = b.clone();
        v.id = id.into();
        v.after = after.iter().map(|s| s.to_string()).collect();
        v
    };
    let plan = vec![
        binding("c", &["b"]),
        binding("independent", &[]),
        binding("b", &["a"]),
        binding("a", &[]),
    ];
    let (status, records) = chrono_harness::full::execute(
        &r,
        &plan,
        &Default::default(),
        FIXTURE_TIMEOUT_SECONDS,
        8192,
    )
    .unwrap();
    assert_eq!(status, wire::Status::Pass, "{records:#?}");
    assert_eq!(records.len(), 4);
    assert!(records.iter().all(|r| r["state"] == "executed"));
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn execution_self_diagnostic_rejects_mutated_records_and_status() {
    let (_dir, request, binding) = fixture(value!({"kind":"response"}));
    let (status, records) = chrono_harness::full::execute(
        &request,
        std::slice::from_ref(&binding),
        &Default::default(),
        FIXTURE_TIMEOUT_SECONDS,
        8192,
    )
    .unwrap();
    chrono_harness::full::validate_execution(&request, &[binding.clone()], &status, &records)
        .unwrap();

    for (pointer, changed) in [
        ("/response/request_id", value!("0".repeat(64))),
        ("/response/outputs", value!({"unobserved":true})),
        (
            "/process/failure",
            value!("process ownership cleanup failed"),
        ),
        ("/process/environment", value!({"FORGED":"yes"})),
        ("/process/environment_digest", value!("forged")),
        ("/process/stdout_sha256", value!("forged")),
        ("/process/stdout", value!("forged")),
    ] {
        let mut changed_records = records.clone();
        *changed_records[0].pointer_mut(pointer).unwrap() = changed;
        let result = chrono_harness::full::validate_execution(
            &request,
            std::slice::from_ref(&binding),
            &status,
            &changed_records,
        );
        assert!(result.is_err(), "undetected mutation: {pointer}");
        assert!(result.unwrap_err().starts_with("E_SELF_DIAGNOSTIC:"));
    }

    let mut response_mutation = records.clone();
    response_mutation[0]["response"]["judge_id"] = value!("forged");
    let error = chrono_harness::full::validate_execution(
        &request,
        &[binding.clone()],
        &status,
        &response_mutation,
    )
    .unwrap_err();
    assert!(error.starts_with("E_SELF_DIAGNOSTIC:"), "{error}");

    let mut process_mutation = records.clone();
    process_mutation[0]["process"]["sha256"] = value!("forged");
    let error = chrono_harness::full::validate_execution(
        &request,
        &[binding.clone()],
        &status,
        &process_mutation,
    )
    .unwrap_err();
    assert!(error.starts_with("E_SELF_DIAGNOSTIC:"), "{error}");

    let mut status_mutation = records.clone();
    status_mutation[0]["response"]["status"] = value!("fail");
    let error = chrono_harness::full::validate_execution(
        &request,
        &[binding],
        &wire::Status::Pass,
        &status_mutation,
    )
    .unwrap_err();
    assert!(error.starts_with("E_SELF_DIAGNOSTIC:"), "{error}");
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn execution_self_diagnostic_rejects_forged_transport_failure_for_valid_execution() {
    let (_dir, request, binding) = fixture(value!({"kind":"response"}));
    let (status, records) = chrono_harness::full::execute(
        &request,
        std::slice::from_ref(&binding),
        &Default::default(),
        FIXTURE_TIMEOUT_SECONDS,
        8192,
    )
    .unwrap();
    assert_eq!(status, wire::Status::Pass);

    // A caller that edits both the row and aggregate status must not be able
    // to turn a valid response into a fabricated transport failure.  The
    // process receipt is otherwise unchanged, so this mutation specifically
    // exercises the relation between retained stdout and the failure state.
    let mut forged = records;
    forged[0]["transport_failure"] = value!("forged transport failure");
    forged[0].as_object_mut().unwrap().remove("response");
    let error = chrono_harness::full::validate_execution(
        &request,
        std::slice::from_ref(&binding),
        &wire::Status::Error,
        &forged,
    )
    .unwrap_err();
    assert!(error.starts_with("E_SELF_DIAGNOSTIC:"), "{error}");
    assert_eq!(
        error,
        "E_SELF_DIAGNOSTIC: record fixture: transport failure accompanies a valid protocol response"
    );

    // A process can fail after emitting a valid response. Its own failure takes precedence.
    forged[0]["process"]["failure"] = value!("forged transport failure");
    chrono_harness::full::validate_execution(
        &request,
        std::slice::from_ref(&binding),
        &wire::Status::Error,
        &forged,
    )
    .unwrap();
    forged[0]["process"]["failure"] = value!("different failure");
    assert_eq!(
        chrono_harness::full::validate_execution(
            &request,
            std::slice::from_ref(&binding),
            &wire::Status::Error,
            &forged,
        )
        .unwrap_err(),
        "E_SELF_DIAGNOSTIC: record fixture: transport failure differs from process failure evidence"
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn execution_self_diagnostic_rejects_mutated_prelaunch_error_records() {
    let (_dir, request, mut binding) = fixture(value!({}));
    binding.executable = "missing-judge".into();
    let (status, records) = chrono_harness::full::execute(
        &request,
        std::slice::from_ref(&binding),
        &Default::default(),
        FIXTURE_TIMEOUT_SECONDS,
        8192,
    )
    .unwrap();
    assert_eq!(status, wire::Status::Error);
    assert_eq!(records[0]["state"], "error");
    chrono_harness::full::validate_execution(
        &request,
        std::slice::from_ref(&binding),
        &status,
        &records,
    )
    .unwrap();

    for (pointer, changed) in [
        ("/request_id", value!("forged")),
        ("/exit_code", value!(1)),
        ("/response", value!({"status":"pass"})),
        ("/process", value!({"exit_code":0})),
        ("/request_digest", value!("forged")),
        ("/transport_failure", value!("")),
    ] {
        let mut changed_records = records.clone();
        changed_records[0][pointer.trim_start_matches('/')] = changed;
        let error = chrono_harness::full::validate_execution(
            &request,
            std::slice::from_ref(&binding),
            &status,
            &changed_records,
        )
        .unwrap_err();
        assert!(
            error.starts_with("E_SELF_DIAGNOSTIC:"),
            "{pointer}: {error}"
        );
    }
}

// Expectations come from the native operations and sealed request, rather
// than parsing the compatibility transport_failure message.
#[cfg(unix)]
#[test]
#[cfg(not(verus_keep_ghost))]
fn prelaunch_diagnostics_retain_native_causes_and_unstarted_context() {
    use std::os::unix::fs::PermissionsExt;
    for case in ["missing", "permission"] {
        let (dir, request, binding) = fixture(value!({"marker":"must-not-run"}));
        let path = dir.path().join("judge");
        match case {
            "missing" => fs::remove_file(&path).unwrap(),
            "permission" => fs::set_permissions(&path, fs::Permissions::from_mode(0o600)).unwrap(),
            _ => unreachable!(),
        }
        let (status, rows) = chrono_harness::full::execute(
            &request,
            std::slice::from_ref(&binding),
            &Default::default(),
            FIXTURE_TIMEOUT_SECONDS,
            8192,
        )
        .unwrap();
        assert_eq!(status, wire::Status::Error);
        assert_eq!(rows[0]["state"], "error");
        assert!(rows[0]["process"].is_null());
        assert!(rows[0]["exit_code"].is_null());
        let diagnostic = &rows[0]["transport_diagnostic"];
        assert_eq!(
            diagnostic["schema"], "chrono-runner-transport-failure/v1",
            "{case}: {rows:#?}"
        );
        assert_eq!(diagnostic["error"]["schema"], "chrono-error/v1");
        let error = &diagnostic["error"]["error"];
        assert_eq!(error["context"]["request_id"], rows[0]["request_id"]);
        assert_eq!(error["context"]["judge_id"], "fixture");
        assert_eq!(error["context"]["operation"], "judge.invoke");
        assert_eq!(error["context"]["operation_started"], false);
        let cause = &error["source"];
        assert_eq!(
            cause["code"],
            match case {
                "missing" => "E_PROCESS_EXECUTABLE_READ",
                "permission" => "E_PROCESS_SPAWN",
                _ => unreachable!(),
            }
        );
        {
            assert_eq!(cause["source"]["source"]["type"], "std::io::Error");
            assert_eq!(
                cause["source"]["source"]["native_code"],
                if case == "missing" {
                    libc::ENOENT
                } else {
                    libc::EACCES
                }
            );
        }
        let failure = wire::invoke_detailed(
            &request,
            &binding,
            &Default::default(),
            FIXTURE_TIMEOUT_SECONDS,
            8192,
        )
        .unwrap_err();
        let mut source: &dyn std::error::Error = &failure;
        let mut native = None;
        while let Some(next) = source.source() {
            source = next;
            if let Some(io) = source.downcast_ref::<std::io::Error>() {
                native = io.raw_os_error();
            }
        }
        assert_eq!(
            native,
            match case {
                "missing" => Some(libc::ENOENT),
                "permission" => Some(libc::EACCES),
                _ => None,
            }
        );
        for (pointer, changed) in [
            ("/schema", value!("chrono-runner-transport-failure/v2")),
            ("/error/error/context/judge_id", value!("other")),
            ("/error/error/context/operation_started", value!(true)),
            ("/error/schema", value!("chrono-error/v2")),
        ] {
            let mut bad = rows.clone();
            *bad[0]["transport_diagnostic"].pointer_mut(pointer).unwrap() = changed;
            assert!(
                chrono_harness::full::validate_execution(
                    &request,
                    std::slice::from_ref(&binding),
                    &status,
                    &bad
                )
                .is_err(),
                "{pointer}"
            );
        }
        chrono_harness::full::validate_execution(&request, &[binding], &status, &rows).unwrap();
        assert!(!dir.path().join("must-not-run").exists());
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn prelaunch_diagnostics_reach_real_full_reports_with_healthy_control() {
    if !git_fixture::isolated("prelaunch_diagnostics_reach_real_full_reports_with_healthy_control")
    {
        return;
    }
    use std::process::Command;
    for case in [
        "missing",
        "healthy",
        "publication",
        "publication-retained",
        "publication-both",
        "publication-healthy",
        "healthy-adopted",
        "large-report-adopted",
        "publication-adopted",
        "publication-healthy-adopted",
        "publication-handoff-adopted",
        "publication-settlement-adopted",
        "acquisition-adopted",
        "missing-adopted",
    ] {
        let adopted = case.ends_with("-adopted");
        let case = case.strip_suffix("-adopted").unwrap_or(case);
        let slot = ".chrono-harness/state/report.json";
        let child_case = if matches!(
            case,
            "publication" | "publication-both" | "publication-retained"
        ) {
            value!({"kind":"raw","consume_request":true,"stdout":[255,0,10],"stderr":[254,0,10],"exit":17,
                "block_report":(case != "publication-retained").then_some(slot),
                "block_retained_report":case != "publication"})
        } else if case == "publication-healthy" {
            value!({"block_report":slot})
        } else {
            value!({})
        };
        let (dir, _, mut binding) = fixture(child_case);
        let root = dir.path();
        let check_only = matches!(case, "publication-settlement" | "acquisition");
        if adopted {
            // The composed publisher must retain exact originals even when the
            // fixed current-slot write fails after an actual judge failure.
            let policy = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("tests/fixtures/retention.json");
            fs::create_dir_all(root.join(".chrono-harness")).unwrap();
            let installed = root.join(".chrono-harness/retention.json");
            if check_only {
                // A full-original owner would transfer the acquisition to
                // the report before the local acquisition check runs.
                let mut config: serde_json::Value =
                    serde_json::from_slice(&fs::read(policy).unwrap()).unwrap();
                config["producers"]
                    .as_object_mut()
                    .unwrap()
                    .remove("full-original")
                    .unwrap();
                fs::write(installed, serde_json::to_vec(&config).unwrap()).unwrap();
            } else {
                fs::copy(policy, installed).unwrap();
            }
        }
        let git = |args: &[&str]| {
            let output = Command::new(git_fixture::program())
                .arg("-C")
                .arg(root)
                .args([
                    "-c",
                    "user.name=Fixture",
                    "-c",
                    "user.email=fixture@example.invalid",
                    "-c",
                    "commit.gpgsign=false",
                    "-c",
                    "core.hooksPath=/dev/null",
                ])
                .args(args)
                .output()
                .unwrap();
            assert!(output.status.success(), "{output:?}");
            String::from_utf8(output.stdout).unwrap().trim().to_string()
        };
        fs::create_dir_all(root.join(".chrono-harness/state")).unwrap();
        fs::write(root.join(".gitignore"), ".chrono-harness/state/\n").unwrap();
        if case == "missing" {
            binding.executable = "unstarted-judge".into();
        }
        let mut blocked = binding.clone();
        blocked.id = "dependent".into();
        blocked.after = vec![binding.id.clone()];
        for (name, bytes) in [
            (
                "config",
                value!({"schema_version":5,"facts_git":{"tool":"git"},"tools":[{"id":"git","program":chrono_harness::resolve_program(root,"git",None).unwrap(),"resolution":"PATH-once","version_argv":["--version"]}],"registries":{"judges":".chrono-harness/judges.json","projects":".chrono-harness/projects.json","filemap":".chrono-harness/filemap.json","workflow":".chrono-harness/workflow.json"},"environment":{"inherit":[],"values":{}},"protocol":{"id":"chrono-judge/v1","encoding":"UTF-8","timeout_seconds":30,"stdout_limit_bytes":16384},"artifacts":[{"path":".chrono-harness/state/"}]}),
            ),
            (
                "judges",
                value!({"schema_version":2,"judges":[binding,blocked]}),
            ),
            ("projects", value!({})),
            ("filemap", value!({})),
            ("workflow", value!({})),
        ] {
            fs::write(
                root.join(format!(".chrono-harness/{name}.json")),
                serde_json::to_vec(&bytes).unwrap(),
            )
            .unwrap();
        }
        fs::write(root.join(".chrono-harness/state/context.json"), b"{}").unwrap();
        git(&["init", "-q"]);
        git(&["add", "."]);
        git(&["commit", "-qm", "base"]);
        let base = git(&["rev-parse", "HEAD"]);
        git(&["commit", "--allow-empty", "-qm", "candidate"]);
        let candidate = git(&["rev-parse", "HEAD"]);
        // A mismatched acquisition can only fail settlement after both
        // report writes. Keep its pending reader and both write receipts.
        let acquisition = check_only.then(|| {
            chrono_harness::prepared::retain_original(
                root,
                ".chrono-harness/state/",
                "acquired",
                b"acquisition",
            )
            .unwrap()
        });
        let preparation = if case == "publication-handoff" {
            // The retained report is sealed before its dependencies are
            // admitted. An invalid original must leave the slot untouched.
            Some(value!({"request":{"source":"local"},"receipts":[],
                "result":{"originals":[{"path":"../invalid","sha256":sha256(b"input")}]}}))
        } else {
            acquisition.as_ref().map(|original| {
                let mut receipt = value!(original);
                if case == "publication-settlement" {
                    receipt["sha256"] = sha256(b"different").into();
                }
                value!({"request":{"source":"local"}, "result":{"originals":[]},
                    "receipts":[receipt]})
            })
        };
        let check = |entry| {
            chrono_harness::full::check_prepared(
                root,
                ".chrono-harness/config.json",
                &base,
                &candidate,
                std::path::Path::new(".chrono-harness/state/context.json"),
                entry,
                None,
                preparation.clone(),
            )
        };
        if case == "large-report" {
            // Each individual input is below 64 MiB. The full report includes
            // both the entry and the exact request that observed it.
            let (exit, text) = check(value!("x".repeat(32 * 1024 * 1024))).unwrap();
            assert_eq!(exit, 0);
            assert!(text.len() > 64 * 1024 * 1024);
            let digest = sha256(text.as_bytes());
            let report: serde_json::Value = serde_json::from_str(&text).unwrap();
            let path = report["report_path"].as_str().unwrap();
            let original = chrono_harness::prepared::Original {
                path: path.into(),
                sha256: digest.clone(),
            };
            assert!(chrono_harness::prepared::read_original(root, &original, None).is_err());
            fs::write(
                root.join(".chrono-harness/state/recover.json"),
                serde_json::to_vec(&value!({"operation":"recover-report","report":original}))
                    .unwrap(),
            )
            .unwrap();
            let recover = || {
                chrono_harness::dispatch(&[
                    "retention",
                    "--host-root",
                    root.to_str().unwrap(),
                    "--request",
                    ".chrono-harness/state/recover.json",
                ])
            };
            let slot = root.join(".chrono-harness/state/report.json");
            let saved = root.join(".chrono-harness/state/saved.json");
            fs::rename(&slot, &saved).unwrap();
            let restored = recover();
            assert_eq!(restored.exit_code, 0, "{}", restored.stderr);
            assert_eq!(chrono_harness::file_identity(&slot).unwrap().0, digest);
            let recovered = recover();
            assert_eq!(recovered.exit_code, 0, "{}", recovered.stderr);
            let receipt: serde_json::Value = serde_json::from_str(&recovered.stdout).unwrap();
            assert_eq!(receipt["already_published"], true);
            assert_eq!(receipt["judge_dispatch"], "not-performed");
            let (exit, next) = check(value!(null)).unwrap_or_else(|e| panic!("{:.512}", e));
            assert_eq!(exit, 0);
            let replacement: serde_json::Value = serde_json::from_str(&next).unwrap();
            assert_eq!(replacement["publication"]["previous_sha256"], digest);
            let stale = recover();
            assert_eq!(stale.exit_code, 2);
            assert!(
                stale.stderr.contains("report slot changed"),
                "{}",
                stale.stderr
            );
            assert_eq!(
                fs::read_to_string(root.join(".chrono-harness/state/report.json")).unwrap(),
                next
            );
            use std::io::Write;
            fs::OpenOptions::new()
                .write(true)
                .open(root.join(path))
                .unwrap()
                .write_all(b"!")
                .unwrap();
            let altered = recover();
            assert_eq!(altered.exit_code, 2);
            assert!(
                altered.stderr.contains("digest mismatch"),
                "{}",
                altered.stderr
            );
            assert_eq!(fs::read_to_string(slot).unwrap(), next);
            continue;
        }
        let result = check(value!(null));
        if let Some(original) = &acquisition {
            let inventory = retention_state::snapshot(root);
            let output = inventory["outputs"]
                .as_array()
                .unwrap()
                .iter()
                .find(|o| o["path"] == original.path)
                .unwrap();
            let role = format!(
                "consumer:publication-recheck:{}",
                output["id"].as_str().unwrap()
            );
            assert_eq!(fs::read(root.join(&original.path)).unwrap(), b"acquisition");
            if case == "acquisition" {
                let (exit, text) = result.unwrap();
                assert_eq!(exit, 0);
                assert_eq!(fs::read_to_string(root.join(slot)).unwrap(), text);
                assert!(inventory["roots"].get(&role).is_none());
                continue;
            }
            assert_eq!(inventory["roots"][&role], value!([output["id"]]));
        }
        if case.starts_with("publication") {
            let error = result.unwrap_err();
            let retained: serde_json::Value =
                serde_json::from_str(error.strip_prefix("E_REPORT_EVIDENCE: ").expect(
                    "the original judge failure must survive report publication IO failure",
                ))
                .unwrap();
            assert_eq!(
                retained["schema"],
                "chrono-full-report-publication-failure/v1"
            );
            let report = &retained["report"];
            let original_path = report["report_path"].as_str().unwrap();
            let original_written = !matches!(case, "publication-retained" | "publication-both");
            let slot_written = matches!(case, "publication-retained" | "publication-settlement");
            let writes = [(original_path, original_written), (slot, slot_written)];
            if check_only || case == "publication-handoff" {
                assert_eq!(report["status"], "pass");
                assert_eq!(retained["error"]["error"]["code"], "E_FULL_REPORT_HANDOFF");
                assert_eq!(retained["error"]["error"]["context"]["path"], slot);
                if check_only {
                    assert!(
                        error.contains("local acquisition differs from its sealed publication")
                    );
                } else {
                    assert!(error.contains("invalid relative path"));
                    assert!(!root.join(slot).try_exists().unwrap());
                }
            } else if case == "publication-healthy" {
                assert_eq!(report["status"], "pass");
                assert_eq!(
                    retained["error"]["error"]["context"]["path"],
                    value!(root.join(slot))
                );
                assert_eq!(
                    retained["error"]["error"]["source"]["source"]["native_code"],
                    libc::EISDIR
                );
            } else {
                assert_eq!(
                    retained["error"]["error"]["source"],
                    report["judges"][0]["transport_diagnostic"]["error"]["error"]
                );
                let related = retained["error"]["error"]["related"].as_array().unwrap();
                let failed_paths = writes.iter().filter(|(_, written)| !written);
                assert_eq!(related.len(), failed_paths.clone().count());
                for (error, (failed, _)) in related.iter().zip(failed_paths) {
                    assert_eq!(error["role"], "report_publication");
                    assert_eq!(error["error"]["context"]["path"], value!(root.join(failed)));
                    assert_eq!(error["error"]["context"]["phase"], "write");
                    assert_eq!(
                        error["error"]["source"]["source"]["native_code"],
                        libc::EISDIR
                    );
                }
            }
            let published = retained["published"].as_array().unwrap();
            let successes = writes.iter().filter(|(_, written)| *written);
            assert_eq!(published.len(), successes.clone().count());
            for (receipt, (destination, _)) in published.iter().zip(successes) {
                let path = root.join(destination);
                let raw = fs::read(&path).unwrap();
                assert_eq!(
                    &serde_json::from_slice::<serde_json::Value>(&raw).unwrap(),
                    report
                );
                let digest = sha256(&raw);
                assert_eq!(
                    *receipt,
                    value!({"path":path,"length":raw.len(),"sha256":digest})
                );
                if *destination == original_path {
                    assert_eq!(
                        retained["recovery"],
                        value!({"operation":"recover-report",
                        "report":{"path":original_path,"sha256":digest}})
                    );
                }
            }
            if !original_written {
                assert_eq!(retained.get("recovery"), Some(&serde_json::Value::Null));
            }
            if check_only || case == "publication-handoff" {
                if slot_written {
                    assert_eq!(
                        fs::read(root.join(slot)).unwrap(),
                        fs::read(root.join(original_path)).unwrap()
                    );
                }
                continue;
            }
            let process =
                chrono_harness::full::expand_process(&report["judges"][0]["process"]).unwrap();
            if case != "publication-healthy" {
                assert_eq!(process["stdout_bytes"], value!([255, 0, 10]));
                assert_eq!(process["stderr_bytes"], value!([254, 0, 10]));
                assert_eq!(process["exit_code"], 17);
            }
            if adopted {
                let inventory: serde_json::Value = retention_state::snapshot(root);
                let path = report["report_path"].as_str().unwrap();
                let output = inventory["outputs"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|output| output["path"] == path)
                    .unwrap();
                let consumer = format!("report-recheck:{}", output["id"].as_str().unwrap());
                assert_eq!(output["outcome"]["status"], report["status"]);
                assert_eq!(
                    output["outcome"]["request_id"],
                    report["operation_request_id"]
                );
                let roots = inventory["roots"].as_object().unwrap();
                assert_eq!(
                    roots[&format!("consumer:{consumer}")],
                    value!([output["id"]])
                );
                let original = chrono_harness::prepared::Original {
                    path: path.into(),
                    sha256: output["sha256"].as_str().unwrap().into(),
                };
                let raw = chrono_harness::prepared::read_original(root, &original, None).unwrap();
                assert_eq!(
                    serde_json::from_slice::<serde_json::Value>(&raw).unwrap(),
                    *report
                );
                let declaration = serde_json::to_vec(&value!({
                    "schema":"chrono-retention-consumer/v1","consumer":consumer,
                    "purpose":"Recheck the exact full original after failed current-slot publication",
                    "originals":[{"id":output["id"],"path":path,"identity":output["identity"]}]
                })).unwrap();
                fs::write(root.join("recheck-consumer.json"), &declaration).unwrap();
                let receipt = serde_json::to_vec(&value!({
                    "release":{"consumer":consumer,"declaration_sha256":sha256(&declaration),
                    "state":"released"},"observed_original_sha256":sha256(&raw)
                }))
                .unwrap();
                fs::write(root.join("recheck-result.json"), &receipt).unwrap();
                fs::write(root.join("recheck-request.json"), serde_json::to_vec(&value!({
                    "operation":"release-consumer",
                    "declaration":{"path":"recheck-consumer.json","sha256":sha256(&declaration)},
                    "receipt":{"path":"recheck-result.json","sha256":sha256(&receipt)},"pointer":"/release"
                })).unwrap()).unwrap();
                let result = chrono_harness::dispatch(&[
                    "retention",
                    "--host-root",
                    root.to_str().unwrap(),
                    "--request",
                    "recheck-request.json",
                ]);
                assert_eq!(result.exit_code, 0, "{}", result.stderr);
                let inventory: serde_json::Value = retention_state::snapshot(root);
                assert!(
                    !inventory["roots"]
                        .as_object()
                        .unwrap()
                        .contains_key(&format!("consumer:{consumer}"))
                );
                let consumed = inventory["outputs"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|record| record["id"] == output["id"])
                    .unwrap();
                for field in ["identity", "sha256", "outcome"] {
                    assert_eq!(consumed[field], output[field]);
                }
                assert_eq!(fs::read(root.join(path)).unwrap(), raw);

                // Resume the sealed result across CLI calls. The judge is now
                // unavailable: recovery must only publish these exact bytes.
                fs::remove_file(root.join("judge")).unwrap();
                fs::write(
                    root.join("recover-report.json"),
                    serde_json::to_vec(&retained["recovery"]).unwrap(),
                )
                .unwrap();
                let recover = || {
                    chrono_harness::dispatch(&[
                        "retention",
                        "--host-root",
                        root.to_str().unwrap(),
                        "--request",
                        "recover-report.json",
                    ])
                };
                let blocked = recover();
                assert_eq!(blocked.exit_code, 2, "{}", blocked.stdout);
                assert_eq!(fs::read(root.join(path)).unwrap(), raw);
                fs::remove_dir(root.join(".chrono-harness/state/report.json")).unwrap();
                let recovered = recover();
                assert_eq!(recovered.exit_code, 0, "{}", recovered.stderr);
                let receipt: serde_json::Value = serde_json::from_str(&recovered.stdout).unwrap();
                assert_eq!(receipt["status"], "recovered");
                assert_eq!(receipt["request_id"], output["outcome"]["request_id"]);
                assert_eq!(report["operation_request_id"], receipt["request_id"]);
                assert_ne!(receipt["request_id"], report["request"]["request_id"]);
                assert_eq!(
                    receipt["original_exit_code"],
                    if case == "publication-healthy" { 0 } else { 2 }
                );
                assert_eq!(
                    fs::read(root.join(".chrono-harness/state/report.json")).unwrap(),
                    raw
                );
                assert_eq!(recover().exit_code, 0, "recovery is idempotent");
                fs::write(
                    root.join(".chrono-harness/state/report.json"),
                    b"newer report",
                )
                .unwrap();
                assert_eq!(recover().exit_code, 2, "must not overwrite a newer result");
                assert_eq!(
                    fs::read(root.join(".chrono-harness/state/report.json")).unwrap(),
                    b"newer report"
                );
            }
            continue;
        }
        let (exit, text) = result.unwrap();
        assert_eq!(exit, if case == "healthy" { 0 } else { 2 }, "{text}");
        let report: serde_json::Value = serde_json::from_str(&text).unwrap();
        assert_eq!(
            fs::read_to_string(root.join(report["report_path"].as_str().unwrap())).unwrap(),
            text
        );
        assert_eq!(
            fs::read_to_string(root.join(".chrono-harness/state/report.json")).unwrap(),
            text
        );
        if adopted {
            let inventory: serde_json::Value = retention_state::snapshot(root);
            let output = inventory["outputs"]
                .as_array()
                .unwrap()
                .iter()
                .find(|output| output["path"] == report["report_path"])
                .unwrap();
            assert_eq!(output["outcome"]["status"], report["status"]);
            let id = output["id"].as_str().unwrap();
            assert_eq!(
                inventory["roots"]
                    .as_object()
                    .unwrap()
                    .contains_key(&format!("consumer:report-recheck:{id}")),
                false
            );
            if exit != 0 {
                assert!(output["expires"].as_u64().unwrap() > 0);
            }
        }
        let judge = &report["judges"][0];
        if case == "healthy" {
            assert!(judge.get("transport_diagnostic").is_none());
            let process = chrono_harness::full::expand_process(&judge["process"]).unwrap();
            assert_eq!(process["stdin_sha256"], judge["request_digest"]);
            assert_eq!(process["exit_code"], 0);
        } else {
            assert_eq!(
                judge["transport_diagnostic"]["error"]["error"]["context"]["request_id"],
                judge["request_id"]
            );
            assert_eq!(
                judge["transport_diagnostic"]["error"]["error"]["context"]["operation_started"],
                false
            );
            assert_eq!(report["judges"][1]["state"], "blocked");
            assert!(report["judges"][1].get("process").is_none());
        }
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn prelaunch_diagnostics_keep_executed_originals_and_strict_judge_v1() {
    let (_dir, request, binding) = fixture(
        value!({"kind":"raw","consume_request":true,"stdout":[255,0,10],"stderr":[254,0,10],"exit":17}),
    );
    let (status, rows) = chrono_harness::full::execute(
        &request,
        std::slice::from_ref(&binding),
        &Default::default(),
        FIXTURE_TIMEOUT_SECONDS,
        8192,
    )
    .unwrap();
    let row = &rows[0];
    assert_eq!(row["state"], "executed");
    assert_eq!(row["exit_code"], 17);
    assert_eq!(row["process"]["stdout_bytes"], value!([255, 0, 10]));
    assert_eq!(row["process"]["stderr_bytes"], value!([254, 0, 10]));
    assert_eq!(
        row["transport_diagnostic"]["error"]["error"]["context"]["operation_started"],
        true
    );
    chrono_harness::full::validate_execution(
        &request,
        std::slice::from_ref(&binding),
        &status,
        &rows,
    )
    .unwrap();
    // The two original streams differ, but both first bytes are replaced by U+FFFD.
    // Only change stderr's receipt. Keep the invalid stdout and error status intact.
    for (field, different) in [
        ("stderr_sha256", row["process"]["stdout_sha256"].clone()),
        ("stderr", value!("?\0\n")),
    ] {
        let mut changed = rows.clone();
        assert_ne!(changed[0]["process"][field], different);
        changed[0]["process"][field] = different;
        let error = chrono_harness::full::validate_execution(
            &request,
            std::slice::from_ref(&binding),
            &status,
            &changed,
        )
        .unwrap_err();
        assert_eq!(
            error, "E_SELF_DIAGNOSTIC: record fixture output receipt differs from retained bytes",
            "{field}"
        );
    }
    let mut response = value!(request.response(wire::Status::Pass));
    response["transport_diagnostic"] = row["transport_diagnostic"].clone();
    assert!(
        serde_json::from_value::<wire::Response>(response).is_err(),
        "the report extension must not widen strict judge-v1"
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn dag_blocks_dependents_and_continues_independent_branch() {
    let (_dir, r, b) = fixture(value!({"kind":"blocked-dag"}));
    let binding = |id: &str, after: &[&str]| {
        let mut v = b.clone();
        v.id = id.into();
        v.after = after.iter().map(|s| s.to_string()).collect();
        v
    };
    let lexical = [
        binding("é", &[]),
        binding("ab", &["a"]),
        binding("a", &[]),
        binding("e\u{301}", &[]),
        binding("A", &[]),
    ];
    let ordered = chrono_harness::full::schedule(&lexical).unwrap();
    assert_eq!(
        ordered.iter().map(|b| b.id.as_str()).collect::<Vec<_>>(),
        ["A", "a", "ab", "e\u{301}", "é"]
    );
    let plan = vec![
        binding("blocked", &["bad"]),
        binding("independent", &[]),
        binding("bad", &[]),
    ];
    let (status, records) = chrono_harness::full::execute(
        &r,
        &plan,
        &Default::default(),
        FIXTURE_TIMEOUT_SECONDS,
        8192,
    )
    .unwrap();
    assert_eq!(status, wire::Status::Error);
    assert_eq!(records[1]["state"], "blocked");
    assert_eq!(records[2]["id"], "independent");
    assert_eq!(records[2]["response"]["status"], "pass");
    chrono_harness::full::validate_execution(&r, &plan, &status, &records).unwrap();
    let mut changed = records;
    changed.swap(0, 2);
    assert_eq!(
        chrono_harness::full::validate_execution(&r, &plan, &status, &changed).unwrap_err(),
        "E_SELF_DIAGNOSTIC: record 0 id \"independent\" differs from scheduled \"bad\""
    );
    changed.swap(0, 2);
    // End at the blocked judge. A later request would also reject a changed history.
    let pair = [plan[0].clone(), plan[2].clone()];
    chrono_harness::full::validate_execution(&r, &pair, &status, &changed[..2]).unwrap();
    changed[1]["blocked_by"] = value!(["independent"]);
    assert_eq!(
        chrono_harness::full::validate_execution(&r, &pair, &status, &changed[..2]).unwrap_err(),
        "E_SELF_DIAGNOSTIC: record blocked has invalid blocked predecessors"
    );
    let mut broken = plan;
    broken[0].after = vec!["missing".into()];
    assert!(chrono_harness::full::schedule(&broken).is_err());
    broken[0].after.push("earlier".into());
    assert_eq!(
        chrono_harness::full::schedule(&broken).unwrap_err(),
        "missing predecessor missing"
    );
    broken[0].after = vec!["blocked".into()];
    assert!(chrono_harness::full::schedule(&broken).is_err());
    assert!(chrono_harness::full::schedule(&[]).is_err());
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn dag_blocked_by_follows_declaration_order_not_execution_order() {
    let (_dir, request, binding) = fixture(value!({
        "fields":{"status":"fail","findings":[{"code":"FAIL","level":"error",
            "message":"failed prerequisite","delta_refs":["/request"],"causes":[]}]},
        "exit":1
    }));
    let plan = ["a", "b", "c"].map(|id| wire::Binding {
        id: id.into(),
        after: if id == "c" {
            vec!["b".into(), "a".into()]
        } else {
            vec![]
        },
        ..binding.clone()
    });
    let (status, mut rows) = chrono_harness::full::execute(
        &request,
        &plan,
        &Default::default(),
        FIXTURE_TIMEOUT_SECONDS,
        8192,
    )
    .unwrap();
    assert_eq!(status, wire::Status::Error);
    for (row, id) in rows.iter().zip(["a", "b"]) {
        assert_eq!(row["id"], id);
        assert_eq!(row["response"]["status"], "fail");
    }
    assert_eq!(rows[2]["blocked_by"], value!(["b", "a"]));
    chrono_harness::full::validate_execution(&request, &plan, &status, &rows).unwrap();
    rows[2]["blocked_by"] = value!(["a", "b"]);
    assert_eq!(
        chrono_harness::full::validate_execution(&request, &plan, &status, &rows).unwrap_err(),
        "E_SELF_DIAGNOSTIC: record c has invalid blocked predecessors"
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn scoped_requests_seal_admitted_unit_assignments() {
    let mut request = fixture_request(std::path::Path::new("/host"));
    request.scope = Some(chrono_harness::units::Scope::Unit {
        unit: "book".into(),
    });
    let direct = value!({"units":{"book":{"tests":["publisher"],"report_path":"book.json"}}});
    let derived =
        value!({"units":{"book":{"tests":["publisher","rotor"],"report_path":"book.json"}}});
    request.observations = value!({"execution_units": direct});
    let mut binding = wire::Binding {
        id: "routes".into(),
        executable: "routes".into(),
        argv: vec![],
        selector: "every-delta".into(),
        after: vec![],
        modes: vec!["evaluate".into()],
    };
    let record = |id: &str, units: &serde_json::Value| {
        let mut response = request.response(wire::Status::Pass);
        response.judge_id = id.into();
        response
            .outputs
            .insert("execution_units".into(), units.clone());
        value!({"id":id,"response":response})
    };
    let original = chrono_harness::full::judge_request(&request, &binding, &[]).unwrap();
    assert_eq!(original.observations["execution_units"], direct);
    binding.after.push("registration".into());
    let admitted = record("registration", &derived);
    let resolved =
        chrono_harness::full::judge_request(&request, &binding, std::slice::from_ref(&admitted))
            .unwrap();
    assert_eq!(resolved.observations["execution_units"], derived);
    assert_eq!(
        resolved.request_id,
        chrono_harness::full::judge_request(&request, &binding, std::slice::from_ref(&admitted))
            .unwrap()
            .request_id
    );
    binding.after.push("second".into());
    let mut second = record("second", &derived);
    binding.after.reverse();
    let build = |history: &[_]| chrono_harness::full::judge_request(&request, &binding, history);
    let ordered = build(&[admitted.clone(), second.clone()]).unwrap();
    assert_eq!(
        ordered
            .prior_results
            .iter()
            .map(|r| r.judge_id.as_str())
            .collect::<Vec<_>>(),
        ["second", "registration"]
    );
    assert_eq!(ordered.observations["execution_units"], derived);
    let mut first = admitted.clone();
    for row in [&mut first, &mut second] {
        row["response"]["outputs"]["impact"] = value!(null);
    }
    assert!(
        build(&[first.clone(), second.clone()])
            .unwrap()
            .impact
            .is_null()
    );
    first["response"]["outputs"]["impact"] = value!({"tests":["book"]});
    assert_eq!(
        build(&[first.clone(), second.clone()]).unwrap_err(),
        "conflicting predecessor impact outputs"
    );
    assert_eq!(
        build(&[first, record("second", &derived)]).unwrap().impact,
        value!({"tests":["book"]})
    );
    second["response"]["status"] = value!("fail");
    assert_eq!(build(&[second]).unwrap_err(), "failed predecessor second");
    assert_eq!(build(&[]).unwrap_err(), "missing predecessor second");
    assert_eq!(
        build(&[
            record("second", &value!(null)),
            record("registration", &value!(null))
        ])
        .unwrap_err(),
        "invalid or conflicting execution_units outputs"
    );
    assert!(
        chrono_harness::full::judge_request(
            &request,
            &binding,
            &[admitted, record("second", &direct)]
        )
        .unwrap_err()
        .contains("conflicting execution_units")
    );
    let valid = record("second", &derived);
    let mut failed = valid.clone();
    failed["response"]["status"] = value!("fail");
    assert_eq!(
        build(&[failed, valid.clone(), record("registration", &derived)]).unwrap_err(),
        "failed predecessor second"
    );
    let mut ordinary = request.clone();
    ordinary.scope = None;
    let mut invalid_units = valid;
    invalid_units["response"]["outputs"]["execution_units"] = value!(null);
    let ordinary = chrono_harness::full::judge_request(
        &ordinary,
        &binding,
        &[invalid_units, record("registration", &derived)],
    )
    .unwrap();
    assert_eq!(ordinary.observations["execution_units"], direct);
    assert!(ordinary.impact.is_null());
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn execution_self_diagnostic_preserves_conflicting_predecessor_failure() {
    let (_dir, request, binding) = fixture(value!({"kind":"distinct-impacts"}));
    let plan: Vec<_> = [("a", vec![]), ("b", vec![]), ("c", vec!["a", "b"])]
        .into_iter()
        .map(|(id, after)| wire::Binding {
            id: id.into(),
            after: after.into_iter().map(String::from).collect(),
            ..binding.clone()
        })
        .collect();
    let (status, records) = chrono_harness::full::execute(
        &request,
        &plan,
        &Default::default(),
        FIXTURE_TIMEOUT_SECONDS,
        8192,
    )
    .unwrap();
    assert_eq!(status, wire::Status::Error);
    assert_eq!(records[2]["state"], "blocked");
    assert_eq!(
        records[2]["transport_failure"],
        "conflicting predecessor impact outputs"
    );
    chrono_harness::full::validate_execution(&request, &plan, &status, &records).unwrap();
    let mut changed = records.clone();
    changed[2]["transport_failure"] = value!("different failure");
    assert!(
        chrono_harness::full::validate_execution(&request, &plan, &status, &changed)
            .unwrap_err()
            .starts_with("E_SELF_DIAGNOSTIC:")
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn invalid_response_retains_actual_process_exit_in_report() {
    let (_dir, r, b) = fixture(value!({"kind":"raw", "stdout":b"invalid JSON\n", "exit":9}));
    let (status, records) = chrono_harness::full::execute(
        &r,
        std::slice::from_ref(&b),
        &Default::default(),
        FIXTURE_TIMEOUT_SECONDS,
        8192,
    )
    .unwrap();
    assert_eq!(status, wire::Status::Error);
    assert_eq!(records[0]["state"], "executed");
    assert_eq!(records[0]["exit_code"], 9);
    assert_eq!(records[0]["process"]["stdout"], "invalid JSON\n");
    // A transport/protocol failure may retain the real process receipt without
    // a request_digest field. The independent audit must accept that record
    // while still checking the process stdin identity.
    chrono_harness::full::validate_execution(&r, std::slice::from_ref(&b), &status, &records)
        .unwrap();

    // Bad JSON is independent of a contradictory process failure.
    let mut inconsistent = records.clone();
    inconsistent[0]["process"]["failure"] = value!("different failure");
    assert_eq!(
        chrono_harness::full::validate_execution(
            &r,
            std::slice::from_ref(&b),
            &status,
            &inconsistent,
        )
        .unwrap_err(),
        "E_SELF_DIAGNOSTIC: record fixture: transport failure differs from process failure evidence"
    );

    let mut forged_digest = records.clone();
    forged_digest[0]["request_digest"] = value!("forged");
    let error = chrono_harness::full::validate_execution(
        &r,
        std::slice::from_ref(&b),
        &status,
        &forged_digest,
    )
    .unwrap_err();
    assert!(error.starts_with("E_SELF_DIAGNOSTIC:"), "{error}");
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn embedded_invalid_utf8_is_protocol_error_and_valid_replacement_passes() {
    for (bytes, accepted) in [(vec![239, 191, 189], true), (vec![255], false)] {
        let (_dir, r, b) = fixture(value!({
            "fields":{"outputs":{"note":"MARKER"}}, "replace_marker":bytes
        }));
        let (status, records) = chrono_harness::full::execute(
            &r,
            &[b],
            &Default::default(),
            FIXTURE_TIMEOUT_SECONDS,
            8192,
        )
        .unwrap();
        assert_eq!(
            status,
            if accepted {
                wire::Status::Pass
            } else {
                wire::Status::Error
            },
            "original protocol bytes must determine UTF-8 validity"
        );
        let raw: Vec<u8> =
            serde_json::from_value(records[0]["process"]["stdout_bytes"].clone()).unwrap();
        assert_eq!(std::str::from_utf8(&raw).is_ok(), accepted);
        assert_eq!(records[0]["process"]["exit_code"], 0);
        if accepted {
            assert_eq!(records[0]["response"]["outputs"]["note"], "�");
        }
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn later_judge_receives_actual_prior_process_identity_not_configured_metadata() {
    let (_dir, req, mut producer) = fixture(value!({"kind":"prior-process"}));
    producer.id = "producer".into();
    let mut consumer = producer.clone();
    consumer.id = "consumer".into();
    consumer.after = vec!["producer".into()];
    let (status, rows) = chrono_harness::full::execute(
        &req,
        &[consumer, producer],
        &Default::default(),
        FIXTURE_TIMEOUT_SECONDS,
        16384,
    )
    .unwrap();
    assert_eq!(status, wire::Status::Pass, "{rows:#?}");
    assert_eq!(rows.len(), 2);
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn process_encoding_preserves_actual_binary_failure_and_rejects_conflicting_views() {
    for original in [
        value!({"id":"blocked"}),
        value!({"id":"error","process":null}),
    ] {
        assert_eq!(
            chrono_harness::full::expand_record(&original).unwrap(),
            original
        );
    }
    let stdout: Vec<u8> = (0..=255).collect();
    let stderr: Vec<u8> = (0..=255).rev().collect();
    let (_dir, request, binding) = fixture(value!({"kind":"raw", "consume_request":true,
        "stdout":stdout, "stderr":stderr, "exit":17}));
    let failure = wire::invoke_detailed(
        &request,
        &binding,
        &Default::default(),
        FIXTURE_TIMEOUT_SECONDS,
        4096,
    )
    .unwrap_err();
    let process = failure.process.unwrap();
    assert_eq!(process.exit_code, 17);
    assert_eq!(process.stdout_bytes, stdout);
    assert_eq!(process.stderr_bytes, stderr);
    let original = serde_json::to_value(&process).unwrap();
    let compact = chrono_harness::full::compact_process(&original).unwrap();
    let record = value!({"process":compact,"request":{"id":1},"executable_index":4,"exit_code":17});
    let mut expanded = record.clone();
    expanded["process"] = original.clone();
    assert_eq!(
        chrono_harness::full::expand_record(&record).unwrap(),
        expanded
    );
    assert_eq!(
        chrono_harness::full::predecessor(&record),
        value!({"process":compact,"exit_code":17})
    );
    assert_eq!(
        chrono_harness::full::expand_process(&compact).unwrap(),
        original
    );
    assert_eq!(
        chrono_harness::full::compact_process(&compact).unwrap(),
        compact
    );
    assert_eq!(
        chrono_harness::full::expand_process(&original).unwrap(),
        original
    );
    for alias in ["stdout", "stderr", "stdout_bytes", "stderr_bytes"] {
        let mut conflict = compact.clone();
        conflict[alias] = original[alias].clone();
        assert!(chrono_harness::full::expand_process(&conflict).is_err());
    }
    let mut legacy = original.clone();
    for stream in ["stdout", "stderr"] {
        let raw: Vec<u8> =
            serde_json::from_value(legacy[format!("{stream}_bytes")].clone()).unwrap();
        legacy[format!("{stream}_hex")] = chrono_harness::full::artifact(&raw)["hex"].clone();
        legacy.as_object_mut().unwrap().remove(stream);
        legacy
            .as_object_mut()
            .unwrap()
            .remove(&format!("{stream}_bytes"));
    }
    legacy["encoding"] = value!("chrono-retained-process/v1");
    assert_eq!(
        chrono_harness::full::expand_process(&legacy).unwrap(),
        original
    );
    for field in [
        "stdout_length",
        "stdout_zlib_hex",
        "stdout_sha256",
        "stdout_hex",
    ] {
        let mut corrupt = compact.clone();
        corrupt[field] = match field {
            "stdout_length" => value!(64 * 1024 * 1024 + 1u64),
            "stdout_zlib_hex" => value!(format!("{}00", compact[field].as_str().unwrap())),
            "stdout_hex" => value!("00"),
            _ => value!("0".repeat(64)),
        };
        assert!(
            chrono_harness::full::expand_process(&corrupt).is_err(),
            "{field}"
        );
    }
    let mut truncated = compact.clone();
    truncated["stdout_zlib_hex"] = value!(&compact["stdout_zlib_hex"].as_str().unwrap()[..8]);
    assert!(chrono_harness::full::expand_process(&truncated).is_err());
    let mut short_length = compact.clone();
    short_length["stdout_length"] = value!(1);
    assert!(chrono_harness::full::expand_process(&short_length).is_err());
    let report = value!({"judges":[{"process":compact}]});
    let metadata_bytes = serde_json::to_vec(&report).unwrap().len() as u64;
    assert_eq!(
        chrono_harness::full::report_transport_bytes(&report, metadata_bytes).unwrap(),
        metadata_bytes + stdout.len() as u64 + stderr.len() as u64
    );
    let historic = value!({"judges":[{"process":legacy}]});
    let historic_bytes = serde_json::to_vec(&historic).unwrap().len() as u64;
    assert_eq!(
        chrono_harness::full::report_transport_bytes(&historic, historic_bytes).unwrap(),
        historic_bytes
    );
    for stream_bytes in [vec![], vec![b'x'; 65536]] {
        let mut streams = original.clone();
        for stream in ["stdout", "stderr"] {
            streams[format!("{stream}_bytes")] = value!(stream_bytes);
            streams[stream] = value!(String::from_utf8_lossy(&stream_bytes));
            streams[format!("{stream}_sha256")] = value!(sha256(&stream_bytes));
        }
        let packed = chrono_harness::full::compact_process(&streams).unwrap();
        assert_eq!(
            chrono_harness::full::expand_process(&packed).unwrap(),
            streams
        );
        assert_eq!(packed["stdout_length"], stream_bytes.len());
        if !stream_bytes.is_empty() {
            assert!(serde_json::to_vec(&packed).unwrap().len() < stream_bytes.len());
        }
    }
    let mut inconsistent = original.clone();
    inconsistent["stdout"] = value!("a different text view");
    assert!(chrono_harness::full::compact_process(&inconsistent).is_err());
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn stream_replay_rejects_the_first_conflict_before_later_damage() {
    use chrono_harness::full::{artifact, artifact_bytes, expand_process, report_transport_bytes};
    let error = |process| expand_process(&process).unwrap_err();
    let mut process = value!({"encoding":null,"stdout":null,"stdout_hex":"0g"});
    assert_eq!(
        error(process.clone()),
        "unsupported retained process encoding"
    );
    process["encoding"] = value!("chrono-retained-process/v2");
    assert_eq!(
        chrono_harness::full::compact_process(&process).unwrap_err(),
        "retained process cannot contain inline stream aliases"
    );
    assert_eq!(
        error(process.clone()),
        "retained process cannot contain inline stream aliases"
    );
    process.as_object_mut().unwrap().remove("stdout");
    assert_eq!(
        error(process.clone()),
        "retained process has conflicting encodings"
    );
    let mut damaged = value!({"encoding":"chrono-retained-process/v2","stdout_zlib_hex":"0"});
    assert_eq!(error(damaged.clone()), "artifact bound/encoding");
    damaged["stdout_zlib_hex"] = value!("");
    assert_eq!(error(damaged), "process original stream bound/length");
    process["encoding"] = value!("chrono-retained-process/v1");
    process["stderr_length"] = value!(1);
    let first_error = u8::from_str_radix("0g", 16).unwrap_err().to_string();
    assert_eq!(error(process.clone()), first_error);
    process["stdout_hex"] = value!("+F");
    process["stdout_sha256"] = value!(sha256(&[15]));
    assert_eq!(error(process), "retained process has conflicting encodings");

    let mut original = artifact(&[0xab, 0x0f]);
    original["hex"] = value!("AB+f");
    let read = |row| artifact_bytes(&value!({"input":row}), "input");
    assert_eq!(read(original.clone()).unwrap(), vec![0xab, 0x0f]);
    original["length"] = value!(1);
    original["hex"] = value!("ab0g€x");
    assert_eq!(read(original.clone()).unwrap_err(), first_error);
    original["hex"] = value!("ab0g€");
    assert_eq!(
        read(original.clone()).unwrap_err(),
        "artifact bound/encoding"
    );
    original["hex"] = value!("ab0f");
    assert_eq!(
        read(original).unwrap_err(),
        "original artifact digest/length"
    );

    let v2 = |a, b| {
        value!({"process":{"encoding":"chrono-retained-process/v2",
        "stdout_length":a,"stderr_length":b}})
    };
    let rows = value!({"judges":[{},v2(1u64,2u64),v2(67_108_864,0),v2(0,7)]});
    let sum = 67_108_874;
    assert_eq!(
        report_transport_bytes(&rows, u64::MAX - sum).unwrap(),
        u64::MAX
    );
    assert_eq!(
        report_transport_bytes(&rows, u64::MAX - sum + 1).unwrap_err(),
        "report original stream budget overflow"
    );
    let bad = value!({"judges":[v2(1,67_108_865),v2(0,0)]});
    assert_eq!(
        report_transport_bytes(&bad, u64::MAX).unwrap_err(),
        "report original stream budget overflow"
    );
    assert_eq!(
        report_transport_bytes(&bad, 0).unwrap_err(),
        "process original stream bound/length"
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn original_hex_bytes_cover_empty_and_every_byte_and_reject_corruption() {
    let bytes: Vec<u8> = (0..=255).collect();
    let expected = concat!(
        "000102030405060708090a0b0c0d0e0f",
        "101112131415161718191a1b1c1d1e1f",
        "202122232425262728292a2b2c2d2e2f",
        "303132333435363738393a3b3c3d3e3f",
        "404142434445464748494a4b4c4d4e4f",
        "505152535455565758595a5b5c5d5e5f",
        "606162636465666768696a6b6c6d6e6f",
        "707172737475767778797a7b7c7d7e7f",
        "808182838485868788898a8b8c8d8e8f",
        "909192939495969798999a9b9c9d9e9f",
        "a0a1a2a3a4a5a6a7a8a9aaabacadaeaf",
        "b0b1b2b3b4b5b6b7b8b9babbbcbdbebf",
        "c0c1c2c3c4c5c6c7c8c9cacbcccdcecf",
        "d0d1d2d3d4d5d6d7d8d9dadbdcdddedf",
        "e0e1e2e3e4e5e6e7e8e9eaebecedeeef",
        "f0f1f2f3f4f5f6f7f8f9fafbfcfdfeff"
    );
    for (bytes, hex) in [(&bytes[..], expected), (&[][..], "")] {
        let artifact = chrono_harness::full::artifact(bytes);
        assert_eq!(artifact["hex"], hex);
        assert_eq!(artifact["length"], bytes.len());
        assert_eq!(artifact["sha256"], sha256(bytes));
        let originals = value!({"original":artifact});
        assert_eq!(
            chrono_harness::full::artifact_bytes(&originals, "original").unwrap(),
            bytes
        );
        let root = tempfile::tempdir().unwrap();
        assert_eq!(
            chrono_harness::retained_artifacts::bytes(root.path(), &originals, "original", None)
                .unwrap(),
            bytes
        );
        assert_eq!(
            chrono_harness::retained_artifacts::identity(root.path(), &originals, "original", None)
                .unwrap(),
            (sha256(bytes), bytes.len() as u64)
        );
        for field in ["hex", "length", "sha256"] {
            let mut corrupt = originals.clone();
            corrupt["original"][field] = match field {
                "hex" => "0g".into(),
                "length" => (bytes.len() + 1).into(),
                _ => "0".repeat(64).into(),
            };
            assert!(chrono_harness::full::artifact_bytes(&corrupt, "original").is_err());
            assert!(
                chrono_harness::retained_artifacts::identity(
                    root.path(),
                    &corrupt,
                    "original",
                    None
                )
                .is_err()
            );
        }
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn scoped_predecessors_keep_exact_originals_through_live_and_retained_dag() {
    let (_dir, mut req, binding) = fixture(value!({}));
    req.observations["process_encoding"] = value!(null);
    let blocked = value!({"state":"blocked"});
    assert_eq!(
        chrono_harness::full::judge_request(&req, &binding, &[blocked])
            .err()
            .unwrap(),
        "unsupported predecessor process encoding"
    );
    for scoped in [true, false] {
        for current in [false, true] {
            predecessor_originals(scoped, current);
        }
    }
}
#[test]
#[cfg(not(verus_keep_ghost))]
fn retained_judges_cli_replays_original_request_and_rejects_wrong_stdin() {
    use serde_json::Value;
    let (_root, mut request, binding) = fixture(value!({"kind":"dag","warn_judge":"a"}));
    request.candidate.root = fs::canonicalize(&request.candidate.root).unwrap();
    request.base.root = request.candidate.root.clone();
    request.scope = Some(chrono_harness::units::Scope::Unit { unit: "one".into() });
    request.observations = value!({"environment":{"effective":{}},"execution_units":{"units":{}}});
    let bindings: Vec<_> = [
        ("a", vec![]),
        ("b", vec!["a"]),
        ("c", vec!["b"]),
        ("independent", vec![]),
    ]
    .into_iter()
    .map(|(id, after)| wire::Binding {
        id: id.into(),
        after: after.into_iter().map(str::to_owned).collect(),
        argv: vec!["{base}".into(), "literal".into(), "{candidate}".into()],
        ..binding.clone()
    })
    .collect();
    let template = chrono_harness::full::judge_request(&request, &bindings[0], &[]).unwrap();
    let (status, records) = chrono_harness::full::execute(
        &template,
        &bindings,
        &Default::default(),
        FIXTURE_TIMEOUT_SECONDS,
        16384,
    )
    .unwrap();
    assert_eq!(status, wire::Status::Warn, "{records:#?}");
    assert_eq!(
        records
            .iter()
            .map(|row| row["id"].as_str().unwrap())
            .collect::<Vec<_>>(),
        ["a", "b", "c", "independent"]
    );
    assert_eq!(records[0]["response"]["status"], "warn");
    assert_eq!(records[1]["response"]["status"], "pass");
    assert_eq!(
        &records[1]["process"]["argv"].as_array().unwrap()[1..],
        value!([template.base.commit, "literal", template.candidate.commit])
            .as_array()
            .unwrap()
    );
    let query = |records: &[Value], judge: &str| {
        let frame = format!(
            "{}\n",
            value!({"operation":"retained-judges","request":template,
            "bindings":bindings,"records":records,"judge":judge})
        );
        let command = chrono_harness::CommandSpec {
            program: env!("CARGO_BIN_EXE_chrono-harness-test-cli").to_owned(),
            args: vec!["judge-evidence-v1".into()],
            env: Default::default(),
            timeout_seconds: FIXTURE_TIMEOUT_SECONDS,
            output_limit_bytes: 65536,
        };
        let result =
            chrono_harness::run_process(&template.candidate.root, &command, frame.as_bytes())
                .unwrap();
        assert_eq!(result.exit_code, 0, "{}", result.stderr);
        assert!(result.stderr_bytes.is_empty());
        assert_eq!(result.stdout_bytes.last(), Some(&b'\n'));
        chrono_harness::decode::<Result<Value, String>>(&result.stdout_bytes).unwrap()
    };
    let answer = query(&records, "b").unwrap();
    assert_eq!(answer["status"], "warn");
    let original: wire::Request = serde_json::from_value(answer["request"].clone()).unwrap();
    original.validate().unwrap();
    assert_eq!(original.judge_id, "b");
    assert_eq!(original.request_id, records[1]["request_id"]);
    assert_eq!(
        sha256(&original.canonical().unwrap()),
        records[1]["process"]["stdin_sha256"]
    );
    assert_eq!(
        value!(original.prior_results),
        value!([records[0]["response"]])
    );
    assert_eq!(original.observations["judges"].as_array().unwrap().len(), 1);
    assert_eq!(original.observations["judges"][0]["id"], "a");
    assert_eq!(
        original.observations["execution_units"],
        template.observations["execution_units"]
    );
    assert_eq!(original.impact, records[0]["response"]["outputs"]["impact"]);

    let mut bad = records.clone();
    bad[3]["process"]["stdin_sha256"] = value!("0".repeat(64));
    assert_eq!(
        query(&bad, "b").unwrap_err(),
        "E_RETAINED_JUDGES: original request/process/response differs: independent"
    );
    let mut bad = records.clone();
    bad[3]["transport_failure"] = Value::Null;
    assert_eq!(
        query(&bad, "b").unwrap_err(),
        "E_RETAINED_JUDGES: original request/process/response differs: independent"
    );
    assert_eq!(
        query(&records[..3], "b").unwrap_err(),
        "E_RETAINED_JUDGES: original scheduling/coverage"
    );
    assert_eq!(
        query(&records, "missing").unwrap_err(),
        "producer workflow input"
    );
    assert_eq!(query(&records, "b").unwrap(), answer);
}

#[cfg(not(verus_keep_ghost))]
fn predecessor_originals(scoped: bool, current: bool) {
    let (_dir, mut req, mut first) = fixture(value!({"kind":"retained-process"}));
    req.candidate.root = fs::canonicalize(&req.candidate.root).unwrap();
    req.base.root = req.candidate.root.clone();
    req.scope = scoped.then(|| chrono_harness::units::Scope::Unit { unit: "one".into() });
    req.observations = value!({"environment":{"effective":{}}});
    if current {
        req.observations["process_encoding"] = value!("chrono-retained-process/v2");
    }
    first.id = "a".into();
    let bindings: Vec<_> = [
        ("a", vec![]),
        ("b", vec!["a"]),
        ("c", vec!["b"]),
        ("d", vec!["a"]),
    ]
    .into_iter()
    .map(|(id, after)| {
        let mut binding = first.clone();
        binding.id = id.into();
        binding.after = after.into_iter().map(str::to_owned).collect();
        binding
    })
    .collect();
    let template = chrono_harness::full::judge_request(&req, &first, &[]).unwrap();
    let (status, records) = chrono_harness::full::execute(
        &template,
        &bindings,
        &Default::default(),
        FIXTURE_TIMEOUT_SECONDS,
        16384,
    )
    .unwrap();
    assert_eq!(status, wire::Status::Pass, "{records:#?}");
    let parsed = chrono_harness::full::retained_judges(&template, &bindings, &records).unwrap();
    assert_eq!(parsed.len(), 4);
    let mut changed = template.clone();
    changed.impact = value!({"unattested":true});
    changed.seal().unwrap();
    assert_eq!(
        chrono_harness::full::retained_judges(&changed, &bindings, &records).unwrap_err(),
        "E_RETAINED_JUDGES: template is not original first stdin"
    );
    for (index, binding) in bindings.iter().enumerate() {
        let rebuilt =
            chrono_harness::full::judge_request(&template, binding, &records[..index]).unwrap();
        assert_eq!(records[index]["request_id"], rebuilt.request_id);
        assert_eq!(
            records[index]["request_digest"],
            wire::digest(&rebuilt).unwrap()
        );
        assert_eq!(
            parsed[&binding.id].3.stderr_bytes,
            (0..=255).collect::<Vec<u8>>()
        );
    }
    for field in [
        "stdin_sha256",
        "stdout_bytes",
        "stderr_bytes",
        "environment",
        "exit_code",
    ] {
        let mut corrupt = records.clone();
        corrupt[0]["process"][field] = match field {
            "stdout_bytes" | "stderr_bytes" => value!([1]),
            "environment" => value!({"changed":"yes"}),
            "exit_code" => value!(7),
            _ => value!("0".repeat(64)),
        };
        assert!(
            chrono_harness::full::retained_judges(&template, &bindings, &corrupt).is_err(),
            "{field}"
        );
    }
}
// Real nested runner launch: the outer process must finish only after its owned
// operation has been terminated. The PID is produced by that actual operation.
#[test]
#[cfg(not(verus_keep_ghost))]
fn retained_nested_helper() {
    let Ok(root) = std::env::var("CHRONO_RETAINED_FIXTURE") else {
        return;
    };
    let root = std::path::Path::new(&root);
    let spec = chrono_harness::CommandSpec {
        program: PROCESS_FIXTURE.into(),
        args: vec![
            "retained".into(),
            std::env::var("CHRONO_RETAINED_CASE").unwrap(),
        ],
        env: Default::default(),
        timeout_seconds: 30,
        output_limit_bytes: 4096,
    };
    let result = chrono_harness::run_process_observed_retained(
        root,
        &spec,
        &[],
        &sha256(&fs::read(PROCESS_FIXTURE).unwrap()),
        &chrono_harness::ProcessEvidence {
            root,
            stdout: &root.join("original.stdout"),
            stderr: &root.join("original.stderr"),
            launch: &root.join("launch.json"),
            publication: None,
        },
    )
    .unwrap();
    let mut terminal = tempfile::NamedTempFile::new_in(root).unwrap();
    serde_json::to_writer(&mut terminal, &result).unwrap();
    terminal
        .persist_noclobber(root.join("terminal.json"))
        .unwrap();
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn retained_launch_publication_failure_preserves_original_process() {
    let stdout: Vec<u8> = (0..=255).collect();
    let stderr: Vec<u8> = (0..=255).rev().collect();
    let (dir, _, binding) =
        fixture(value!({"kind":"raw", "stdout":stdout, "stderr":stderr, "exit":17}));
    let spec = chrono_harness::CommandSpec {
        program: dir.path().join("judge").to_string_lossy().into_owned(),
        args: vec![],
        env: [("BOUND_VALUE".into(), "retained".into())].into(),
        timeout_seconds: FIXTURE_TIMEOUT_SECONDS,
        output_limit_bytes: 4096,
    };
    let launch = dir.path().join("launch.json");
    fs::write(&launch, b"existing launch original").unwrap();
    let result = chrono_harness::run_process_observed_retained(
        dir.path(),
        &spec,
        &[],
        &sha256(&fs::read(dir.path().join(&binding.executable)).unwrap()),
        &chrono_harness::ProcessEvidence {
            root: dir.path(),
            stdout: &dir.path().join("original.stdout"),
            stderr: &dir.path().join("original.stderr"),
            launch: &launch,
            publication: None,
        },
    )
    .unwrap();
    assert_eq!(result.exit_code, 17);
    assert_eq!(result.stdout_bytes, stdout);
    assert_eq!(result.stderr_bytes, stderr);
    assert_eq!(result.argv, [spec.program]);
    assert_eq!(result.cwd, fs::canonicalize(dir.path()).unwrap());
    assert_eq!(result.environment, spec.env);
    assert_eq!(
        result.sha256,
        sha256(&fs::read(dir.path().join(&binding.executable)).unwrap())
    );
    assert!(
        result
            .failure
            .as_deref()
            .unwrap()
            .contains("launch original:")
    );
    assert!(chrono_harness::observation::process_success(&result).is_err());
    let launch_evidence: serde_json::Value = serde_json::from_str(
        result
            .failure
            .as_deref()
            .unwrap()
            .split_once("; launch evidence: ")
            .unwrap()
            .1,
    )
    .unwrap();
    assert_eq!(
        launch_evidence["launcher_pid"],
        value!(result.launcher_pid.unwrap())
    );
    assert!(launch_evidence["child_pid"].as_u64().unwrap() > 0);
    assert_eq!(launch_evidence["argv"], value!(result.argv));
    assert_eq!(launch_evidence["sha256"], result.sha256);
    assert_eq!(
        launch_evidence["environment_digest"],
        result.environment_digest
    );
    assert_eq!(fs::read(launch).unwrap(), b"existing launch original");
    assert_eq!(
        fs::read(dir.path().join("original.stdout")).unwrap(),
        stdout
    );
    assert_eq!(
        fs::read(dir.path().join("original.stderr")).unwrap(),
        stderr
    );
    fs::write(dir.path().join(".chrono-harness"), b"blocked publication").unwrap();
    let error = chrono_harness::scoped_report::retain_process(
        dir.path(),
        ".chrono-harness/state/preparation/",
        &result,
    )
    .unwrap_err();
    let evidence: serde_json::Value =
        serde_json::from_str(error.strip_prefix("E_PROCESS_EVIDENCE: ").unwrap()).unwrap();
    assert_eq!(
        chrono_harness::full::expand_process(&evidence["process"]).unwrap(),
        value!(result),
        "a second publication error must keep the original exit, failure and binary streams"
    );
}

#[test]
#[cfg(unix)]
#[cfg(not(verus_keep_ghost))]
fn retained_stream_publication_failure_helper() {
    let Ok(root) = std::env::var("CHRONO_RETAINED_IO_FIXTURE") else {
        return;
    };
    let root = std::path::Path::new(&root);
    let spec = chrono_harness::CommandSpec {
        program: root.join("judge").to_string_lossy().into_owned(),
        args: vec![],
        env: [("BOUND_VALUE".into(), "retained".into())].into(),
        timeout_seconds: FIXTURE_TIMEOUT_SECONDS,
        output_limit_bytes: 2 * 1024 * 1024,
    };
    let digest = sha256(&fs::read(&spec.program).unwrap());
    // Keep the engine's ownership mapping and launch publication usable; fail
    // only after a MiB of each original stream has really reached its file.
    // The limit is isolated in this joined subprocess, without a mocked sink.
    let limit = libc::rlimit {
        rlim_cur: 1024 * 1024,
        rlim_max: 1024 * 1024,
    };
    assert_ne!(
        unsafe { libc::signal(libc::SIGXFSZ, libc::SIG_IGN) },
        libc::SIG_ERR
    );
    assert_eq!(unsafe { libc::setrlimit(libc::RLIMIT_FSIZE, &limit) }, 0);
    let result = chrono_harness::run_process_observed_retained(
        root,
        &spec,
        &[],
        &digest,
        &chrono_harness::ProcessEvidence {
            root,
            stdout: &root.join("original.stdout"),
            stderr: &root.join("original.stderr"),
            launch: &root.join("launch.json"),
            publication: None,
        },
    )
    .unwrap();
    println!(
        "RETAINED_IO_RECEIPT:{}",
        serde_json::to_string(&result).unwrap()
    );
}

#[test]
#[cfg(unix)]
#[cfg(not(verus_keep_ghost))]
fn retained_stream_publication_failure_preserves_bytes_after_partial_write() {
    let file_limit = 1024 * 1024;
    let stdout: Vec<u8> = (0..=255).cycle().take(file_limit + 8192).collect();
    let stderr: Vec<u8> = (0..=255).rev().cycle().take(file_limit + 8192).collect();
    let (dir, _, binding) =
        fixture(value!({"kind":"raw", "stdout":stdout, "stderr":stderr, "exit":17}));
    let output = std::process::Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "retained_stream_publication_failure_helper",
            "--nocapture",
        ])
        .env("CHRONO_RETAINED_IO_FIXTURE", dir.path())
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let text = std::str::from_utf8(&output.stdout).unwrap();
    let result: chrono_harness::ProcessResult = serde_json::from_str(
        text.lines()
            .find_map(|line| line.strip_prefix("RETAINED_IO_RECEIPT:"))
            .unwrap(),
    )
    .unwrap();
    assert_eq!(result.exit_code, 17);
    assert_eq!(result.stdout_bytes, stdout);
    assert_eq!(result.stderr_bytes, stderr);
    assert_eq!(result.stdout_sha256, sha256(&stdout));
    assert_eq!(result.stderr_sha256, sha256(&stderr));
    assert_eq!(result.argv, [dir.path().join("judge").to_string_lossy()]);
    assert_eq!(result.cwd, fs::canonicalize(dir.path()).unwrap());
    assert_eq!(result.environment["BOUND_VALUE"], "retained");
    assert_eq!(
        result.sha256,
        sha256(&fs::read(dir.path().join(&binding.executable)).unwrap())
    );
    let failure = result.failure.as_deref().unwrap();
    for source in ["stdout original:", "stderr original:"] {
        assert!(failure.contains(source), "{failure}");
    }
    let record = result.failure_record.as_ref().unwrap();
    assert_eq!(record.error.code, "E_PROCESS_EVIDENCE");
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
        Some(libc::EFBIG.into())
    );
    assert_eq!(record.error.related.len(), 1);
    assert_eq!(record.error.related[0].role, "process_evidence");
    assert_eq!(record.error.related[0].error.context["stream"], "stderr");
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
        Some(libc::EFBIG.into())
    );
    assert!(chrono_harness::observation::process_success(&result).is_err());
    assert_eq!(
        fs::read(dir.path().join("original.stdout")).unwrap(),
        stdout[..file_limit]
    );
    assert_eq!(
        fs::read(dir.path().join("original.stderr")).unwrap(),
        stderr[..file_limit]
    );
    let launch: serde_json::Value =
        serde_json::from_slice(&fs::read(dir.path().join("launch.json")).unwrap()).unwrap();
    assert_eq!(launch["argv"], value!(result.argv));
    assert_eq!(launch["sha256"], result.sha256);
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn process_trace_distinguishes_pipe_writes_from_reads_and_hides_private_data() {
    fn trace(frame: serde_json::Value) -> serde_json::Value {
        let mut output = Vec::new();
        chrono_harness::judge_evidence::serve(format!("{frame}\n").as_bytes(), &mut output)
            .unwrap();
        json(&output).unwrap()
    }
    let root = tempfile::tempdir().unwrap();
    let spec = chrono_harness::CommandSpec {
        program: PROCESS_FIXTURE.into(),
        args: vec!["retained".into(), "normal".into()],
        env: [("GH_TOKEN".into(), "private-environment".into())]
            .into_iter()
            .collect(),
        timeout_seconds: 30,
        output_limit_bytes: 4096,
    };
    let input = vec![42; 4 * 1024 * 1024];
    // The mock exits without reading. The payload exceeds pipe capacity.
    let digest = sha256(&fs::read(PROCESS_FIXTURE).unwrap());
    let first = chrono_harness::run_process_observed(root.path(), &spec, &input, &digest).unwrap();
    let mut record = value!(first);
    let written = record["stdin_write"]["bytes"].as_u64().unwrap() as usize;
    assert!(written < input.len());
    assert_eq!(record["stdin_write"]["sha256"], sha256(&input[..written]));
    assert_eq!(first.stdin_sha256, sha256(&input));
    assert_eq!(first.exit_code, 0);
    assert!(first.failure.is_none());
    assert_eq!(record["stdin_write"]["errno"], libc::EPIPE);
    assert_eq!(record["stdin_write"]["complete"], false);
    let request = |p: &serde_json::Value| value!({"operation":"process-trace","process":p});
    let result = trace(request(&record));
    let observed = &result["Ok"];
    assert!(observed["failure_code"].is_null());
    assert_eq!(observed["stdin_write"], record["stdin_write"]);
    assert_eq!(observed["stdin_read"], "unknown");
    assert_eq!(observed["declared_stdin_sha256"], sha256(&input));
    assert_eq!(observed["exit_code"], 0);
    assert_ne!(first.stdout_sha256, first.stderr_sha256);
    assert_eq!(observed["stdout_sha256"], first.stdout_sha256);
    assert_eq!(observed["stderr_sha256"], first.stderr_sha256);
    for secret in ["private-environment", "original stdout", PROCESS_FIXTURE] {
        assert!(!result.to_string().contains(secret));
    }
    let recovered = chrono_harness::run_process(root.path(), &spec, &[]).unwrap();
    let success = trace(request(&value!(recovered)));
    assert_eq!(success["Ok"]["stdin_write"]["bytes"], 0);
    assert!(success["Ok"]["failure_code"].is_null());
    let inconsistent = value!({"Err":"E_PROCESS_TRACE: inconsistent receipt"});
    let mut reference = value!(recovered);
    let environment = reference
        .as_object_mut()
        .unwrap()
        .remove("environment")
        .unwrap();
    let environment_digest = wire::digest(&environment).unwrap();
    reference["environment_from_request"] = value!(0);
    reference["environment_digest"] = value!(environment_digest);
    assert_eq!(trace(request(&reference)), inconsistent);
    let mut linked = request(&reference);
    linked["request_git_facts"] = value!({"processes":[{
        "environment":environment,"environment_digest":environment_digest
    }]});
    assert_eq!(trace(linked.clone()), success);
    linked["request_git_facts"]["processes"][0]["environment"] = value!({});
    assert_eq!(trace(linked), inconsistent);
    let mut complete = value!(recovered);
    complete["stdin_write"]["errno"] = value!(libc::EPIPE);
    assert_eq!(trace(request(&complete)), inconsistent);
    // Both digests agree, but zero bytes cannot have this digest.
    let mut wrong_empty = value!(recovered);
    wrong_empty["stdin_sha256"] = value!(sha256(b"x"));
    wrong_empty["stdin_write"]["sha256"] = value!(sha256(b"x"));
    assert_eq!(trace(request(&wrong_empty)), inconsistent);
    let mut wrong_full = value!(recovered);
    wrong_full["stdin_sha256"] = value!(sha256(b"x"));
    assert_eq!(trace(request(&wrong_full)), inconsistent);
    for key in ["stdin_sha256", "sha256", "stdout_sha256", "stderr_sha256"] {
        let mut wrong = value!(recovered);
        wrong[key] = value!("G".repeat(64));
        assert_eq!(trace(request(&wrong)), inconsistent, "{key}");
    }
    let mut malformed = record.clone();
    malformed["stdin_write"]["sha256"] = value!("A".repeat(64));
    assert_eq!(trace(request(&malformed)), inconsistent);
    let limit = format!("E_PROCESS{}", "_".repeat(55));
    for (code, visible) in [
        ("E_PROCESS", true),
        ("E_PROCESS_STDOUT", true),
        (&limit, true),
        (&format!("{limit}_"), false),
        ("E_PROCES", false),
        ("X_PROCESS", false),
        ("E_PROCESS_7", false),
        ("E_PROCESS_private", false),
        ("E_PROCESS_é", false),
    ] {
        let mut failed = value!(recovered);
        failed["failure"] = value!("private detail");
        failed["failure_record"] = value!({
            "schema":"chrono-error/v1",
            "error":{"type":"domain","code":code,"message":"private detail","context":{}}
        });
        let reply = trace(request(&failed));
        assert_eq!(reply["Ok"]["failure_code"], value!(visible.then_some(code)));
        assert_eq!(reply["Ok"]["failure_sha256"], sha256(b"private detail"));
        assert!(!reply.to_string().contains("private detail"));
    }
    assert_eq!(trace(request(&record)), result);
    record.as_object_mut().unwrap().remove("stdin_write");
    assert!(trace(request(&record))["Ok"]["stdin_write"].is_null());
    let mut malformed_declaration = record.clone();
    malformed_declaration["stdin_sha256"] = value!("G".repeat(64));
    assert_eq!(trace(request(&malformed_declaration)), inconsistent);
    record["stderr_sha256"] = value!("private-digest");
    let invalid = trace(request(&record));
    assert!(invalid["Err"].is_string());
    assert!(!invalid.to_string().contains("private-digest"));
    let unavailable = value!({"Err":"E_PROCESS_TRACE: inconsistent availability"});
    let missing = value!({"Err":"E_PROCESS_TRACE: missing receipt"});
    assert_eq!(trace(value!({"operation":"process-trace"})), missing);
    assert_eq!(
        trace(value!({"operation":"process-trace","request_git_facts":{}})),
        missing
    );
    for reason in ["", "Expired", "missing ", "restricted\u{0}"] {
        assert_eq!(
            trace(value!({"operation":"process-trace","unavailable":reason})),
            unavailable
        );
    }
    for reason in ["restricted", "expired", "missing"] {
        let gap = trace(value!({"operation":"process-trace","unavailable":reason}));
        assert_eq!(gap["Ok"], value!({"state":"unknown","gap":reason}));
        // A contradictory declaration takes precedence over a malformed receipt.
        for extra in [value!({"process":record}), value!({"request_git_facts":{}})] {
            let mut frame = extra;
            frame["operation"] = value!("process-trace");
            frame["unavailable"] = value!(reason);
            assert_eq!(trace(frame), unavailable);
        }
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn retained_originals_match_complete_streams_and_launch_identity() {
    let root = tempfile::tempdir().unwrap();
    let working = tempfile::tempdir().unwrap();
    let spec = chrono_harness::CommandSpec {
        program: PROCESS_FIXTURE.into(),
        args: vec!["retained".into(), "normal".into()],
        env: [(
            "GH_TOKEN".into(),
            "fixture-launch-secret-never-retain".into(),
        )]
        .into_iter()
        .collect(),
        timeout_seconds: 30,
        output_limit_bytes: 4096,
    };
    let digest = sha256(&fs::read(PROCESS_FIXTURE).unwrap());
    let paths = chrono_harness::ProcessEvidence {
        root: root.path(),
        stdout: &root.path().join("original.stdout"),
        stderr: &root.path().join("original.stderr"),
        launch: &root.path().join("launch.json"),
        publication: None,
    };
    let result = chrono_harness::run_process_observed_retained(
        working.path(),
        &spec,
        b"original stdin",
        &digest,
        &paths,
    )
    .unwrap();
    assert_eq!(result.exit_code, 0);
    assert!(result.failure.is_none());
    assert_eq!(fs::read(paths.stdout).unwrap(), b"original stdout\xff\n");
    assert_eq!(fs::read(paths.stderr).unwrap(), result.stderr_bytes);
    assert_eq!(
        sha256(&fs::read(paths.stdout).unwrap()),
        result.stdout_sha256
    );
    assert_eq!(
        sha256(&fs::read(paths.stderr).unwrap()),
        result.stderr_sha256
    );
    let launch: serde_json::Value =
        serde_json::from_slice(&fs::read(paths.launch).unwrap()).unwrap();
    assert_eq!(launch["launcher_pid"], value!(result.launcher_pid.unwrap()));
    assert_eq!(launch["argv"], value!(result.argv));
    assert_eq!(launch["cwd"], value!(result.cwd));
    assert_eq!(result.cwd, fs::canonicalize(working.path()).unwrap());
    assert_eq!(
        result.launch_original.as_ref().unwrap()["path"],
        "launch.json"
    );
    assert_eq!(launch["sha256"], digest);
    assert_eq!(launch["schema"], "chrono-process-launch/v2");
    assert!(launch.get("environment").is_none());
    assert_eq!(
        result.environment["GH_TOKEN"],
        "fixture-launch-secret-never-retain"
    );
    assert!(
        !fs::read(paths.launch)
            .unwrap()
            .windows(b"fixture-launch-secret-never-retain".len())
            .any(|w| w == b"fixture-launch-secret-never-retain")
    );
    assert_eq!(launch["environment_digest"], result.environment_digest);
    assert_eq!(launch["stdin_sha256"], sha256(b"original stdin"));
    assert_eq!(launch["timeout_seconds"], 30);
    assert_eq!(launch["output_limit_bytes"], 4096);
    assert_eq!(
        launch["child_pid"].as_u64().unwrap().to_string(),
        fs::read_to_string(working.path().join("retained.pid")).unwrap()
    );
    // Re-read a separate copy. Never damage the retained launch original.
    let replay = root.path().join("replay.json");
    let check = |record: &serde_json::Value, receipt: &chrono_harness::ProcessResult| {
        fs::write(&replay, serde_json::to_vec(record).unwrap()).unwrap();
        chrono_harness::validate_launch_evidence(&replay, receipt)
    };
    check(&launch, &result).unwrap();
    let mut incomplete = result.clone();
    incomplete.child_pid = None;
    incomplete.launcher_pid = None;
    incomplete.timeout_seconds = None;
    incomplete.output_limit_bytes = None;
    assert!(
        check(&value!({}), &incomplete)
            .unwrap_err()
            .starts_with("launch evidence decode:")
    );
    for (i, field) in [
        "child identity",
        "launcher identity",
        "timeout bound",
        "output bound",
    ]
    .into_iter()
    .enumerate()
    {
        assert_eq!(
            check(&launch, &incomplete).unwrap_err(),
            format!("process receipt missing {field}")
        );
        match i {
            0 => incomplete.child_pid = result.child_pid,
            1 => incomplete.launcher_pid = result.launcher_pid,
            2 => incomplete.timeout_seconds = result.timeout_seconds,
            _ => incomplete.output_limit_bytes = result.output_limit_bytes,
        }
    }
    let mut wrong = launch.clone();
    let mut zero = result.clone();
    zero.child_pid = Some(0);
    zero.launcher_pid = Some(0);
    wrong["launcher_pid"] = value!(0);
    wrong["child_pid"] = value!(0);
    assert_eq!(
        check(&wrong, &zero).unwrap_err(),
        "launch evidence does not match process receipt: launcher_pid,child_pid"
    );
    for (field, value) in [
        ("schema", value!("chrono-process-launch/v1")),
        ("cwd", value!("different-root")),
        ("executable", value!("different-tool")),
        ("sha256", value!("other-executable")),
        ("environment_digest", value!("other-environment")),
        ("ownership_fds", value!("different-carrier")),
        ("stdin_sha256", value!("other-input")),
        ("timeout_seconds", value!(31)),
        ("output_limit_bytes", value!(4097)),
    ] {
        wrong[field] = value;
    }
    wrong["argv"][2] = value!("different-last-argument");
    assert_eq!(
        check(&wrong, &result).unwrap_err(),
        "launch evidence does not match process receipt: schema,launcher_pid,child_pid,argv,cwd,executable,executable_sha256,environment_digest,ownership_fds,stdin_sha256,timeout_seconds,output_limit_bytes"
    );
    let mut missing = launch.clone();
    missing["argv"].as_array_mut().unwrap().pop();
    assert_eq!(
        check(&missing, &result).unwrap_err(),
        "launch evidence does not match process receipt: argv"
    );
    let mut extra = launch.clone();
    extra["ownership_fds"] = value!("");
    let mut absent = result.clone();
    absent.ownership_fds = None;
    assert_eq!(
        check(&extra, &absent).unwrap_err(),
        "launch evidence does not match process receipt: ownership_fds"
    );
    chrono_harness::validate_launch_evidence(paths.launch, &result).unwrap();
    assert!(
        chrono_harness::run_process_observed_retained(working.path(), &spec, &[], &digest, &paths)
            .is_err()
    );
    assert_eq!(
        fs::read(paths.stdout).unwrap(),
        result.stdout_bytes,
        "existing originals must not be overwritten"
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn tampered_launch_evidence_fails_closed_before_scoped_publication() {
    let mut root = tempfile::tempdir().unwrap();
    root.disable_cleanup(true);
    eprintln!("launch tamper originals: {}", root.path().display());
    fs::create_dir_all(root.path().join(".chrono-harness/state")).unwrap();
    let spec = chrono_harness::CommandSpec {
        program: PROCESS_FIXTURE.into(),
        args: vec![
            "retained-tamper-launch".into(),
            ".chrono-harness/state/launch.json".into(),
        ],
        env: Default::default(),
        timeout_seconds: 30,
        output_limit_bytes: 4096,
    };
    let stdout = root.path().join(".chrono-harness/state/original.stdout");
    let stderr = root.path().join(".chrono-harness/state/original.stderr");
    let launch = root.path().join(".chrono-harness/state/launch.json");
    let result = chrono_harness::run_process_observed_retained(
        root.path(),
        &spec,
        &[],
        &sha256(&fs::read(PROCESS_FIXTURE).unwrap()),
        &chrono_harness::ProcessEvidence {
            root: root.path(),
            stdout: &stdout,
            stderr: &stderr,
            launch: &launch,
            publication: None,
        },
    )
    .unwrap();
    assert!(result.owned_work_joined, "{result:?}");
    assert!(
        result
            .failure
            .as_deref()
            .is_some_and(|error| error.contains("launch evidence")),
        "{result:?}"
    );
    let error = chrono_harness::scoped_report::retain_process_evidence(
        root.path(),
        &result,
        ".chrono-harness/state/original.stdout",
        ".chrono-harness/state/original.stderr",
        ".chrono-harness/state/launch.json",
    )
    .unwrap_err();
    assert!(error.contains("launch evidence"), "{error}");
    root.disable_cleanup(false);
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn retained_originals_survive_enclosing_timeout_even_without_terminal_publication() {
    for case in ["stall", "pause-launcher"] {
        let mut root = tempfile::tempdir().unwrap();
        root.disable_cleanup(true);
        eprintln!(
            "retained timeout originals ({case}): {}",
            root.path().display()
        );
        let exe = std::env::current_exe().unwrap();
        let spec = chrono_harness::CommandSpec {
            program: exe.to_string_lossy().into(),
            args: vec![
                "--exact".into(),
                "retained_nested_helper".into(),
                "--nocapture".into(),
            ],
            env: [
                (
                    "CHRONO_RETAINED_FIXTURE".into(),
                    root.path().to_string_lossy().into(),
                ),
                ("CHRONO_RETAINED_CASE".into(), case.into()),
            ]
            .into(),
            timeout_seconds: 2,
            output_limit_bytes: 4096,
        };
        let result = chrono_harness::run_process_observed(
            root.path(),
            &spec,
            &[],
            &sha256(&fs::read(&exe).unwrap()),
        )
        .unwrap();
        eprintln!("retained timeout process ({case}): {result:?}");
        assert!(
            result
                .failure
                .as_deref()
                .unwrap()
                .starts_with("process timed out"),
            "{result:?}"
        );
        // The cooperative helper can return before enclosing cleanup kills it.
        // Preserve that observed exit independently from the enclosing failure.
        if case == "pause-launcher" {
            assert_ne!(result.exit_code, 0);
        }
        assert_eq!(
            fs::read(root.path().join("original.stdout")).unwrap(),
            b"original stdout\xff\n"
        );
        assert_eq!(fs::read(root.path().join("original.stderr")).unwrap(), b"CHRONO_CARGO_PHASE {\"phase\":\"consumer\",\"event\":\"begin\"}\noriginal stderr\xfe\n");
        let launch: serde_json::Value =
            serde_json::from_slice(&fs::read(root.path().join("launch.json")).unwrap()).unwrap();
        assert_eq!(
            launch["timeout_seconds"], 30,
            "the enclosing deadline, not the child's bound, fired"
        );
        if case == "pause-launcher" {
            assert!(
                !root.path().join("terminal.json").exists(),
                "no unobserved child terminal may be fabricated"
            );
        } else if root.path().join("terminal.json").exists() {
            let terminal: chrono_harness::ProcessResult =
                serde_json::from_slice(&fs::read(root.path().join("terminal.json")).unwrap())
                    .unwrap();
            assert_ne!(terminal.exit_code, 0);
            assert!(
                terminal
                    .failure
                    .as_deref()
                    .unwrap()
                    .contains("enclosing owner")
            );
        }
        assert!(!root.path().join("escaped").exists());
        let pid: libc::pid_t = fs::read_to_string(root.path().join("retained.pid"))
            .unwrap()
            .parse()
            .unwrap();
        let presence = unsafe { libc::kill(pid, 0) };
        let presence_error = std::io::Error::last_os_error();
        if presence != -1 {
            root.disable_cleanup(true);
            eprintln!(
                "retained failure ({case}), pid {pid}, originals: {}, result: {result:?}",
                root.path().display()
            );
            #[cfg(target_os = "macos")]
            {
                let mut info: libc::proc_bsdinfo = unsafe { std::mem::zeroed() };
                let observed = unsafe {
                    libc::proc_pidinfo(
                        pid,
                        libc::PROC_PIDTBSDINFO,
                        0,
                        (&mut info as *mut libc::proc_bsdinfo).cast(),
                        std::mem::size_of_val(&info) as i32,
                    )
                };
                eprintln!(
                    "kernel process observation: bytes={observed}, status={}, parent={}, exit_status={}, error={}",
                    info.pbi_status,
                    info.pbi_ppid,
                    info.pbi_xstatus,
                    std::io::Error::last_os_error()
                );
            }
        }
        assert_eq!(
            presence, -1,
            "owned child survived enclosing completion ({case})"
        );
        assert_eq!(presence_error.raw_os_error(), Some(libc::ESRCH));
        root.disable_cleanup(false);
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn retained_originals_keep_the_existing_stream_limit_and_failure() {
    let root = tempfile::tempdir().unwrap();
    let spec = chrono_harness::CommandSpec {
        program: PROCESS_FIXTURE.into(),
        args: vec!["retained".into(), "normal".into()],
        env: Default::default(),
        timeout_seconds: 30,
        output_limit_bytes: 8,
    };
    let paths = chrono_harness::ProcessEvidence {
        root: root.path(),
        stdout: &root.path().join("original.stdout"),
        stderr: &root.path().join("original.stderr"),
        launch: &root.path().join("launch.json"),
        publication: None,
    };
    let result = chrono_harness::run_process_observed_retained(
        root.path(),
        &spec,
        &[],
        &sha256(&fs::read(PROCESS_FIXTURE).unwrap()),
        &paths,
    )
    .unwrap();
    assert_eq!(
        result.failure.as_deref(),
        Some("process output limit exceeded")
    );
    assert_eq!(fs::read(paths.stdout).unwrap(), result.stdout_bytes);
    assert_eq!(fs::read(paths.stderr).unwrap(), result.stderr_bytes);
    assert_eq!(result.stdout_bytes, b"original");
    // The stdout overflow can terminate the child before all stderr is read.
    assert!(b"CHRONO_C".starts_with(&result.stderr_bytes));
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn owned_nested_helper() {
    let Ok(root) = std::env::var("CHRONO_NESTED_FIXTURE") else {
        return;
    };
    let root = std::path::Path::new(&root);
    let spec = chrono_harness::CommandSpec {
        program: PROCESS_FIXTURE.into(),
        args: vec!["nested".into()],
        env: Default::default(),
        timeout_seconds: 30,
        output_limit_bytes: 4096,
    };
    let _ = chrono_harness::run_process_observed(
        root,
        &spec,
        &[],
        &sha256(&fs::read(PROCESS_FIXTURE).unwrap()),
    );
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn outer_timeout_contains_nested_owned_operation() {
    for helper in ["owned_nested_helper", "owned_nested_middle_helper"] {
        let d = tempfile::tempdir().unwrap();
        let exe = std::env::current_exe().unwrap();
        let spec = chrono_harness::CommandSpec {
            program: exe.to_string_lossy().into_owned(),
            args: vec!["--exact".into(), helper.into(), "--nocapture".into()],
            env: [
                (
                    "CHRONO_NESTED_FIXTURE".into(),
                    d.path().to_string_lossy().into_owned(),
                ),
                ("PATH".into(), std::env::var("PATH").unwrap()),
            ]
            .into(),
            timeout_seconds: 2,
            output_limit_bytes: 4096,
        };
        let p = chrono_harness::run_process_observed(
            d.path(),
            &spec,
            &[],
            &chrono_harness::sha256(&std::fs::read(&exe).unwrap()),
        )
        .unwrap();
        assert_eq!(p.failure.as_deref(), Some("process timed out"), "{p:?}");
        let pid = std::fs::read_to_string(d.path().join("nested.pid")).unwrap();
        let pid: libc::pid_t = pid.parse().unwrap();
        let observation =
            &p.failure_record.as_ref().unwrap().error.context["ownership_at_monitor_end"];
        let launches = observation["launches"]
            .as_array()
            .expect("timeout retains the explicitly owned launch identities");
        let outer = launches
            .iter()
            .find(|launch| launch["child_pid"] == value!(p.child_pid))
            .expect("the timed-out launch remains identified before cleanup");
        assert_eq!(outer["slot"], observation["slot"]);
        assert_eq!(outer["generation"], observation["generation"]);
        // A canonical runner check itself has an inherited launch ancestry.
        // Standalone tests start a new tree; both must retain their real links.
        if !outer["parent_slot"].is_null() {
            assert!(
                launches
                    .iter()
                    .any(|launch| launch["slot"] == outer["parent_slot"])
            );
        }
        let nested = launches
            .iter()
            .find(|launch| launch["child_pid"] == pid)
            .expect("the actual live nested child is identified before cleanup");
        assert_eq!(nested["terminal"], false);
        assert_eq!(nested["launcher_terminal"], false);
        assert_eq!(nested["state"], 2);
        let parent = launches
            .iter()
            .find(|launch| launch["slot"] == nested["parent_slot"])
            .expect("nested launch keeps its explicit parent identity");
        assert_eq!(parent["state"], 2);
        let mut ancestor = nested;
        for _ in 0..launches.len() {
            if ancestor["slot"] == outer["slot"] {
                break;
            }
            ancestor = launches
                .iter()
                .find(|launch| launch["slot"] == ancestor["parent_slot"])
                .expect("the nested child must retain its path to the timed-out owner");
        }
        assert_eq!(ancestor["slot"], outer["slot"]);
        let state = unsafe { libc::kill(pid, 0) };
        let error = std::io::Error::last_os_error();
        if state == 0 {
            // Always terminate the exact fixture child before reporting a failure.
            assert_eq!(unsafe { libc::kill(pid, libc::SIGKILL) }, 0);
        }
        assert_eq!(state, -1, "nested process survived outer completion");
        assert_eq!(error.raw_os_error(), Some(libc::ESRCH));
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn owned_nested_middle_helper() {
    let Ok(root) = std::env::var("CHRONO_NESTED_FIXTURE") else {
        return;
    };
    let exe = std::env::current_exe().unwrap();
    let spec = chrono_harness::CommandSpec {
        program: exe.to_string_lossy().into_owned(),
        args: vec![
            "--exact".into(),
            "owned_nested_helper".into(),
            "--nocapture".into(),
        ],
        env: std::env::vars().collect(),
        timeout_seconds: 30,
        output_limit_bytes: 4096,
    };
    let _ = chrono_harness::run_process_observed(
        std::path::Path::new(&root),
        &spec,
        &[],
        &chrono_harness::sha256(&std::fs::read(exe).unwrap()),
    );
}
#[test]
#[cfg(not(verus_keep_ghost))]
fn owned_timeout_helper_keeps_unrelated_sibling() {
    let Ok(root) = std::env::var("CHRONO_SIBLING_FIXTURE") else {
        return;
    };
    let root = std::path::Path::new(&root);
    let digest = sha256(&fs::read(PROCESS_FIXTURE).unwrap());
    std::thread::scope(|scope| {
        let slow = scope.spawn(|| {
            chrono_harness::run_process_observed(
                root,
                &chrono_harness::CommandSpec {
                    program: PROCESS_FIXTURE.into(),
                    args: vec!["slow".into()],
                    env: Default::default(),
                    timeout_seconds: 1,
                    output_limit_bytes: 4096,
                },
                &[],
                &digest,
            )
            .unwrap()
        });
        let sibling = chrono_harness::run_process_observed(
            root,
            &chrono_harness::CommandSpec {
                program: PROCESS_FIXTURE.into(),
                args: vec!["sibling".into()],
                env: Default::default(),
                timeout_seconds: 5,
                output_limit_bytes: 4096,
            },
            &[],
            &digest,
        )
        .unwrap();
        assert_eq!(
            slow.join().unwrap().failure.as_deref(),
            Some("process timed out")
        );
        assert_eq!(sibling.exit_code, 0);
        assert!(sibling.failure.is_none());
        assert_eq!(sibling.stdout_bytes, b"original\n");
    });
}
#[test]
#[cfg(not(verus_keep_ghost))]
fn nested_operation_timeout_does_not_cancel_owned_sibling() {
    let d = tempfile::tempdir().unwrap();
    let exe = std::env::current_exe().unwrap();
    let spec = chrono_harness::CommandSpec {
        program: exe.to_string_lossy().into_owned(),
        args: vec![
            "--exact".into(),
            "owned_timeout_helper_keeps_unrelated_sibling".into(),
            "--nocapture".into(),
        ],
        env: [
            (
                "CHRONO_SIBLING_FIXTURE".into(),
                d.path().to_string_lossy().into_owned(),
            ),
            ("PATH".into(), std::env::var("PATH").unwrap()),
        ]
        .into(),
        timeout_seconds: 5,
        output_limit_bytes: 4096,
    };
    let p = chrono_harness::run_process_observed(
        d.path(),
        &spec,
        &[],
        &chrono_harness::sha256(&std::fs::read(exe).unwrap()),
    )
    .unwrap();
    assert_eq!(p.exit_code, 0, "{p:?}");
    assert!(p.failure.is_none());
    assert_eq!(
        std::fs::read_to_string(d.path().join("sibling")).unwrap(),
        "joined"
    );
    assert_eq!(p.environment, spec.env);
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn interrupted_launch_child_owner_helper() {
    let Ok(root) = std::env::var("CHRONO_INTERRUPTED_LAUNCH") else {
        return;
    };
    let root = std::path::Path::new(&root);
    let complete = std::env::var("CHRONO_INTERRUPTED_COMPLETE").unwrap();
    let _ = chrono_harness::run_process_observed(
        root,
        &chrono_harness::CommandSpec {
            program: PROCESS_FIXTURE.into(),
            args: vec!["interrupted-child".into(), complete],
            env: Default::default(),
            timeout_seconds: 30,
            output_limit_bytes: 4096,
        },
        &[],
        &sha256(&fs::read(PROCESS_FIXTURE).unwrap()),
    );
    panic!("the child must interrupt this launcher");
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn interrupted_launch_survivor_helper() {
    use std::os::unix::process::ExitStatusExt;
    let Ok(root) = std::env::var("CHRONO_INTERRUPTED_LAUNCH") else {
        return;
    };
    let original = std::path::Path::new(&root).join("original");
    let bytes = fs::File::create(&original).unwrap();
    let status = std::process::Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "interrupted_launch_child_owner_helper",
            "--nocapture",
        ])
        .stdout(bytes.try_clone().unwrap())
        .stderr(bytes)
        .stdin(std::process::Stdio::null())
        .spawn()
        .unwrap()
        .wait()
        .unwrap();
    assert_eq!(status.signal(), Some(9));
    fs::write(
        std::path::Path::new(&root).join("interruption"),
        "signal 9 joined by surviving parent",
    )
    .unwrap();
    if std::env::var("CHRONO_INTERRUPTED_COMPLETE").unwrap() == "yes" {
        let start = std::time::Instant::now();
        while !std::path::Path::new(&root).join("completed").exists() {
            assert!(start.elapsed() < std::time::Duration::from_secs(3));
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
    }
    print!("{}", fs::read_to_string(original).unwrap());
    if let Ok(bytes) = fs::read_to_string(std::path::Path::new(&root).join("child-original")) {
        print!("{bytes}");
    }
}

#[cfg(not(verus_keep_ghost))]
fn interrupted_launch(complete: bool) -> (tempfile::TempDir, chrono_harness::ProcessResult) {
    let d = tempfile::tempdir().unwrap();
    let exe = std::env::current_exe().unwrap();
    let spec = chrono_harness::CommandSpec {
        program: exe.to_string_lossy().into_owned(),
        args: vec![
            "--exact".into(),
            "interrupted_launch_survivor_helper".into(),
            "--nocapture".into(),
        ],
        env: [
            (
                "CHRONO_INTERRUPTED_LAUNCH".into(),
                d.path().to_string_lossy().into_owned(),
            ),
            (
                "CHRONO_INTERRUPTED_COMPLETE".into(),
                if complete { "yes" } else { "no" }.into(),
            ),
            ("PATH".into(), std::env::var("PATH").unwrap()),
        ]
        .into(),
        timeout_seconds: 5,
        output_limit_bytes: 4096,
    };
    // An independent process binds the child's live kernel identity before the
    // interruption and observes its actual exit. File readiness alone cannot
    // satisfy this oracle, including the abandoned-child cleanup case.
    let observer = std::process::Command::new(PROCESS_FIXTURE)
        .arg("interrupted-observer")
        .current_dir(d.path())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    let result = chrono_harness::run_process_observed(
        d.path(),
        &spec,
        &[],
        &sha256(&fs::read(exe).unwrap()),
    );
    let observed = observer.wait_with_output().unwrap();
    assert!(
        observed.status.success(),
        "{}",
        String::from_utf8_lossy(&observed.stderr)
    );
    assert_eq!(
        fs::read(d.path().join("ready")).unwrap(),
        fs::read(d.path().join("kernel-terminal")).unwrap()
    );
    let p = result.unwrap();
    assert_eq!(p.environment, spec.env);
    assert_eq!(p.argv[1..], spec.args);
    (d, p)
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn interrupted_nested_launcher_with_terminal_child_completes_enclosing_owner() {
    let (d, p) = interrupted_launch(true);
    assert!(d.path().join("ready").exists());
    assert_eq!(
        fs::read_to_string(d.path().join("interruption")).unwrap(),
        "signal 9 joined by surviving parent"
    );
    assert_eq!(
        fs::read_to_string(d.path().join("completed")).unwrap(),
        "child reached exit"
    );
    assert!(p.stdout.contains("original child bytes"));
    assert_eq!(p.exit_code, 0, "{p:?}");
    assert!(p.owned_work_joined, "{p:?}");
    assert!(p.failure.is_none(), "{p:?}");
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn interrupted_nested_launcher_with_live_child_retains_cleanup_failure() {
    let (d, p) = interrupted_launch(false);
    assert!(d.path().join("ready").exists());
    assert_eq!(p.exit_code, 0, "{p:?}");
    assert!(!p.owned_work_joined, "{p:?}");
    assert!(
        p.failure
            .as_deref()
            .is_some_and(|s| s.contains("joined completion")),
        "{p:?}"
    );
    assert!(!d.path().join("escaped").exists());
    let record = p.failure_record.as_ref().unwrap();
    assert_eq!(record.error.code, "E_PROCESS_OWNERSHIP_CLEANUP");
    assert_eq!(record.error.context["child_joined"], true);
    let observed = &record.error.context["ownership_after_cleanup"];
    assert_eq!(observed["child_pid"], value!(p.child_pid));
    assert_eq!(observed["consistency"], "independent atomic reads");
    assert_eq!(observed["cancelled"], true);
    assert!(observed["generation"].as_u64().unwrap() > 0);
    assert!(observed["launches"].as_array().unwrap().iter().any(|slot| {
        slot["slot"] == observed["slot"] && slot["generation"] == observed["generation"]
    }));
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn owned_launch_burst_helper() {
    let Ok(root) = std::env::var("CHRONO_LAUNCH_BURST") else {
        return;
    };
    check_launch_allocations();
    let root = std::path::Path::new(&root);
    let digest = sha256(&fs::read(PROCESS_FIXTURE).unwrap());
    std::thread::scope(|scope| {
        let mut tasks = Vec::new();
        for index in 0..64 {
            let digest = &digest;
            tasks.push(scope.spawn(move || {
                let spec = chrono_harness::CommandSpec {
                    program: PROCESS_FIXTURE.into(),
                    args: vec!["burst".into(), index.to_string()],
                    env: Default::default(),
                    timeout_seconds: 30,
                    output_limit_bytes: 4096,
                };
                let p = chrono_harness::run_process_observed(root, &spec, &[], digest).unwrap();
                assert_eq!(p.exit_code, 0);
                assert!(p.failure.is_none(), "{p:?}");
                assert_eq!(p.stdout, format!("original-{index}\n"));
            }));
        }
        for task in tasks {
            task.join().unwrap();
        }
    });
}
#[test]
#[cfg(not(verus_keep_ghost))]
fn concurrent_live_identity_handoffs_complete_each_real_child_once() {
    let d = tempfile::tempdir().unwrap();
    let exe = std::env::current_exe().unwrap();
    let spec = chrono_harness::CommandSpec {
        program: exe.to_string_lossy().into(),
        args: vec![
            "--exact".into(),
            "owned_launch_burst_helper".into(),
            "--nocapture".into(),
        ],
        env: [
            (
                "CHRONO_LAUNCH_BURST".into(),
                d.path().to_string_lossy().into(),
            ),
            ("PATH".into(), std::env::var("PATH").unwrap()),
        ]
        .into(),
        timeout_seconds: 30,
        output_limit_bytes: 65536,
    };
    let p = chrono_harness::run_process_observed(
        d.path(),
        &spec,
        &[],
        &sha256(&fs::read(exe).unwrap()),
    )
    .unwrap();
    assert_eq!(p.exit_code, 0, "{} {} {:?}", p.stdout, p.stderr, p.failure);
    assert!(p.failure.is_none());
    for index in 0..64 {
        assert_eq!(
            fs::read_to_string(d.path().join(format!("child-{index}"))).unwrap(),
            "once"
        );
    }
}

#[cfg(unix)]
#[test]
#[cfg(not(verus_keep_ghost))]
fn delayed_monitor_helper() {
    let Ok(root) = std::env::var("CHRONO_DELAYED_MONITOR") else {
        return;
    };
    let root = std::path::Path::new(&root);
    let executable = PROCESS_FIXTURE;
    let digest = sha256(&fs::read(executable).unwrap());
    let spec = chrono_harness::CommandSpec {
        program: executable.into(),
        args: vec!["child".into()],
        env: Default::default(),
        timeout_seconds: 1,
        // The child writes 512 bytes before the suspended reader can drain the pipe.
        output_limit_bytes: 511,
    };
    // Complete this launcher's first owned process handoff before the short
    // experiment. The probe uses the same executable,
    // ownership engine and bounds, and leaves no child or readiness marker.
    let mut readiness = spec.clone();
    readiness.args = vec!["exit".into(), "0".into()];
    let ready = chrono_harness::run_process_observed(root, &readiness, &[], &digest).unwrap();
    assert_eq!(ready.exit_code, 0, "{ready:?}");
    assert!(ready.failure.is_none(), "{ready:?}");
    assert!(ready.stdout_bytes.is_empty(), "{ready:?}");
    assert!(ready.stderr_bytes.is_empty(), "{ready:?}");
    // The launcher already runs in root. Its retained absolute path can exceed
    // sockaddr_un's limit, so use the same relative address as the controller.
    let stream = std::os::unix::net::UnixStream::connect("monitor.sock").unwrap();
    debug_events::capture(stream, || {
        let result = chrono_harness::run_process_observed(root, &spec, &[], &digest).unwrap();
        fs::write(
            root.join("result.json"),
            serde_json::to_vec(&result).unwrap(),
        )
        .unwrap();
    });
}

#[cfg(unix)]
#[cfg(not(verus_keep_ghost))]
fn delayed_monitor(case: &str, expected_failure: Option<&str>) {
    // CI's retained fixture roots can exceed sockaddr_un's path limit. The
    // protocol must keep working from such a directory using relative sockets.
    let prefix = "delayed-monitor-".repeat(8);
    let mut root = tempfile::Builder::new().prefix(&prefix).tempdir().unwrap();
    root.disable_cleanup(true);
    eprintln!(
        "delayed monitor originals ({case}): {}",
        root.path().display()
    );
    let exe = std::env::current_exe().unwrap();
    let digest = sha256(&fs::read(&exe).unwrap());
    // Only the nested launcher is suspended. The child and independent kernel
    // observer remain runnable; the late-exit control rejects a monitor that
    // merely tests try_wait before checking its deadline.
    let mut controller = std::process::Command::new(PROCESS_FIXTURE)
        .args(["controller", case])
        .current_dir(root.path())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    // The independent observer publishes readiness before the timed launch and
    // reads that launch's actual monitor deadline from the existing logger.
    use std::{
        io::{BufRead, BufReader},
        os::fd::AsRawFd,
    };
    let ready = controller.stdout.take().unwrap();
    let mut event = libc::pollfd {
        fd: ready.as_raw_fd(),
        events: libc::POLLIN,
        revents: 0,
    };
    if unsafe { libc::poll(&mut event, 1, 5000) } != 1 {
        let _ = controller.kill();
        let original = controller.wait_with_output().unwrap();
        panic!("controller did not become ready: {original:?}");
    }
    let mut line = String::new();
    BufReader::new(ready).read_line(&mut line).unwrap();
    assert_eq!(line, "ready\n");
    let spec = chrono_harness::CommandSpec {
        program: exe.to_string_lossy().into(),
        args: vec![
            "--exact".into(),
            "delayed_monitor_helper".into(),
            "--nocapture".into(),
        ],
        env: [
            (
                "CHRONO_DELAYED_MONITOR".into(),
                root.path().to_string_lossy().into(),
            ),
            ("PATH".into(), std::env::var("PATH").unwrap()),
        ]
        .into(),
        timeout_seconds: 8,
        output_limit_bytes: 16384,
    };
    let result = chrono_harness::run_process_observed(root.path(), &spec, &[], &digest);
    fs::write(
        root.path().join("launcher.original.json"),
        serde_json::to_vec(&result).unwrap(),
    )
    .unwrap();
    let observed = controller.wait_with_output().unwrap();
    assert!(
        observed.status.success(),
        "controller: {}; launcher original: {}",
        String::from_utf8_lossy(&observed.stderr),
        root.path().join("launcher.original.json").display()
    );
    let result = result.unwrap();
    assert_eq!(result.exit_code, 0, "{result:?}");
    assert!(result.failure.is_none(), "{result:?}");
    let observed: serde_json::Value =
        serde_json::from_slice(&fs::read(root.path().join("kernel-terminal.json")).unwrap())
            .unwrap();
    eprintln!("delayed monitor kernel evidence ({case}): {observed}");
    assert!(observed["resumed"].as_f64().unwrap() - observed["stopped"].as_f64().unwrap() > 1.0);
    let result: chrono_harness::ProcessResult =
        serde_json::from_slice(&fs::read(root.path().join("result.json")).unwrap()).unwrap();
    assert_eq!(result.exit_code, 7, "{result:?}; kernel: {observed}");
    if case == "overflow" {
        assert_eq!(result.stdout_bytes, vec![b'x'; 511]);
    } else {
        assert!(result.stdout_bytes.is_empty());
    }
    assert!(result.stderr_bytes.is_empty());
    // Keep the original trace if the final failure classification differs.
    assert_eq!(result.failure.as_deref(), expected_failure, "{result:?}");
    root.disable_cleanup(false);
}

#[cfg(unix)]
#[test]
#[cfg(not(verus_keep_ghost))]
fn delayed_monitor_preserves_on_time_child_exit() {
    delayed_monitor("on-time", None);
}

#[cfg(unix)]
#[test]
#[cfg(not(verus_keep_ghost))]
fn delayed_monitor_retains_late_child_timeout() {
    delayed_monitor("late", Some("process timed out"));
}

#[cfg(unix)]
#[test]
#[cfg(not(verus_keep_ghost))]
fn delayed_monitor_preserves_output_bound() {
    delayed_monitor("overflow", Some("process output limit exceeded"));
}

#[cfg(unix)]
#[test]
#[cfg(not(verus_keep_ghost))]
fn closed_output_streams_preserve_child_exit_and_timeout() {
    for (delay, expected_exit) in [(50, Some(7)), (20_000, None)] {
        let root = tempfile::tempdir().unwrap();
        let spec = chrono_harness::CommandSpec {
            program: PROCESS_FIXTURE.into(),
            args: vec!["closed-streams".into(), delay.to_string()],
            env: Default::default(),
            timeout_seconds: 1,
            output_limit_bytes: 4096,
        };
        let result = chrono_harness::run_process_observed(
            root.path(),
            &spec,
            &[],
            &sha256(&fs::read(&spec.program).unwrap()),
        )
        .unwrap();
        assert!(result.stdout_bytes.is_empty());
        assert!(result.stderr_bytes.is_empty());
        let markers = (
            fs::read_to_string(root.path().join("started")),
            fs::read_to_string(root.path().join("completed")),
        );
        if let Some(exit) = expected_exit {
            assert_eq!(result.exit_code, exit, "{result:?}; markers={markers:?}");
            assert!(result.failure.is_none(), "{result:?}; markers={markers:?}");
            assert!(root.path().join("completed").exists());
        } else {
            assert_eq!(
                result.failure.as_deref(),
                Some("process timed out"),
                "{result:?}; markers={markers:?}"
            );
            let record = result.failure_record.as_ref().unwrap();
            let observed = &record.error.context["ownership_at_monitor_end"];
            assert_eq!(observed["child_pid"], value!(result.child_pid));
            assert_eq!(observed["state"], 2);
            assert_eq!(observed["terminal"], false);
            assert_eq!(observed["cancelled"], false);
            assert!(observed["generation"].as_u64().unwrap() > 0);
            assert!(!root.path().join("completed").exists());
        }
    }
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
#[test]
#[cfg(not(verus_keep_ghost))]
fn kernel_exit_with_pending_child_join_needs_no_further_advisory_hint() {
    let output = std::process::Command::new(PROCESS_FIXTURE)
        .arg("ordered-completion")
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    assert!(String::from_utf8_lossy(&output.stdout).contains("actual joined exit=7"));
    assert!(String::from_utf8_lossy(&output.stdout).contains("expired=true"));
}

#[cfg(target_os = "macos")]
#[test]
#[cfg(not(verus_keep_ghost))]
fn unexpected_exec_helper() {
    if std::env::var_os("CHRONO_UNEXPECTED_EXEC").is_some() {
        fs::File::create_new("unexpected-exec").unwrap();
    }
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
#[test]
#[cfg(not(verus_keep_ghost))]
fn completion_wait_probe_helper() {
    let Ok(root) = std::env::var("CHRONO_WAIT_PROBE_FIXTURE") else {
        return;
    };
    let root = std::path::Path::new(&root);
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let spec = chrono_harness::CommandSpec {
        program: PROCESS_FIXTURE.into(),
        args: vec![
            "closed-streams".into(),
            "1500".into(),
            listener.local_addr().unwrap().to_string(),
        ],
        env: Default::default(),
        timeout_seconds: 10,
        output_limit_bytes: 4096,
    };
    let (result, status_probes) = std::thread::scope(|scope| {
        let engine = scope.spawn(|| {
            chrono_harness::run_process_observed(
                root,
                &spec,
                &[],
                &sha256(&fs::read(PROCESS_FIXTURE).unwrap()),
            )
            .unwrap()
        });
        // Start the observation only after the actual child has launched and
        // closed its output streams. Executable loading, hashing and ownership
        // setup have no relation to periodic completion probes.
        use std::os::fd::AsRawFd;
        let mut ready = libc::pollfd {
            fd: listener.as_raw_fd(),
            events: libc::POLLIN,
            revents: 0,
        };
        assert_eq!(unsafe { libc::poll(&mut ready, 1, 10_000) }, 1);
        let (mut child, _) = listener.accept().unwrap();
        let before = chrono_harness::direct_child_status_probe_count();
        std::io::Write::write_all(&mut child, b"begin quiet delay").unwrap();
        let result = engine.join().unwrap();
        (
            result,
            chrono_harness::direct_child_status_probe_count() - before,
        )
    });
    fs::write(
        root.join("wait-probes.json"),
        value!({"status_probes": status_probes, "process": result}).to_string(),
    )
    .unwrap();
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
#[test]
#[cfg(not(verus_keep_ghost))]
fn completion_wait_blocks_without_periodic_status_probes() {
    // Isolate actual DirectChild probes from other Rust test workers. Count
    // this engine invocation after the real child closes both streams, until
    // the engine joins it; scheduler context switches do not measure probes.
    // A finite allowance accommodates launch/EOF/exit/join events; 2-ms and
    // 10-ms periodic waits exceed it even when the child is entirely quiet.
    use std::os::unix::process::CommandExt;
    let root = tempfile::tempdir().unwrap();
    let mut command = std::process::Command::new(std::env::current_exe().unwrap());
    command
        .args(["--exact", "completion_wait_probe_helper", "--nocapture"])
        .env("CHRONO_WAIT_PROBE_FIXTURE", root.path());
    unsafe {
        command.pre_exec(|| {
            // Start this probe window with its own native exit observer.
            // Preserve every inherited worktree capability descriptor.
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
    let original = command.output().unwrap();
    assert!(original.status.success(), "{original:?}");
    let report: serde_json::Value =
        serde_json::from_slice(&fs::read(root.path().join("wait-probes.json")).unwrap()).unwrap();
    assert_eq!(report["process"]["exit_code"], 7, "{report}");
    assert_eq!(
        report["process"]["failure"],
        serde_json::Value::Null,
        "{report}"
    );
    assert!(root.path().join("completed").exists(), "{report}");
    let probes = report["status_probes"].as_u64().unwrap();
    println!(
        "quiet completion wait: {probes} DirectChild status probes over a 1500-ms child delay"
    );
    assert!((1..64).contains(&probes), "{report}");
}

#[cfg(target_os = "macos")]
#[test]
#[cfg(not(verus_keep_ghost))]
fn failed_live_identity_registration_helper() {
    use std::os::fd::AsRawFd;
    let Ok(root) = std::env::var("CHRONO_FAILED_HANDOFF") else {
        return;
    };
    check_launch_allocations();
    // The independent Rust parent fixes this process's descriptor budget.
    // Leave the ownership transport free, while exhausting the observer's
    // remaining kernel descriptor when it receives the live handoff.
    let mut held = Vec::new();
    loop {
        let file = fs::File::open("/dev/null").unwrap();
        let fd = file.as_raw_fd();
        held.push(file);
        if fd >= 195 {
            break;
        }
    }
    let spec = chrono_harness::CommandSpec {
        program: std::env::current_exe().unwrap().to_str().unwrap().into(),
        args: vec![
            "--exact".into(),
            "unexpected_exec_helper".into(),
            "--nocapture".into(),
        ],
        env: [("CHRONO_UNEXPECTED_EXEC".into(), "1".into())].into(),
        timeout_seconds: 30,
        output_limit_bytes: 4096,
    };
    let error = chrono_harness::run_process_observed(
        std::path::Path::new(&root),
        &spec,
        &[],
        &sha256(&fs::read(&spec.program).unwrap()),
    )
    .expect_err("kernel registration exhaustion must prevent exec");
    println!("{error}");
    assert!(
        error.contains("process ownership live exit registration"),
        "{error}"
    );
    assert!(error.contains("os error 24"), "{error}");
    assert!(
        error.split(';').next().unwrap().contains("os error 24"),
        "spawn must preserve the actual errno independently of its diagnostic: {error}"
    );
}

#[cfg(target_os = "macos")]
#[test]
#[cfg(not(verus_keep_ghost))]
fn failed_live_identity_registration_preserves_actual_kernel_error_before_exec() {
    failed_live_identity_handoff(210, "failed_live_identity_registration_helper");
}

#[cfg(target_os = "macos")]
#[test]
#[cfg(not(verus_keep_ghost))]
fn failed_handoff_receive_preserves_original_transport_failure_before_exec() {
    failed_live_identity_handoff(256, "failed_handoff_receive_helper");
}

#[cfg(target_os = "macos")]
#[cfg(not(verus_keep_ghost))]
fn failed_live_identity_handoff(descriptor_limit: libc::rlim_t, helper: &str) {
    use std::os::unix::process::CommandExt;
    let root = tempfile::tempdir().unwrap();
    let descriptors: Vec<i32> = std::env::var("CHRONO_PROCESS_FDS")
        .ok()
        .map(|value| value.split(',').map(|fd| fd.parse().unwrap()).collect())
        .unwrap_or_default();
    let mut command = std::process::Command::new(std::env::current_exe().unwrap());
    command
        .args(["--exact", helper, "--nocapture"])
        .env("CHRONO_FAILED_HANDOFF", root.path())
        .env_remove("CHRONO_PROCESS_FDS");
    unsafe {
        command.pre_exec(move || {
            // Keep inherited leases open above the fixed allocation budget.
            // F_DUPFD creates inheritable copies; this helper omits their carrier.
            for fd in &descriptors {
                if libc::fcntl(*fd, libc::F_DUPFD, descriptor_limit as i32) < 0 {
                    return Err(std::io::Error::last_os_error());
                }
            }
            for fd in &descriptors {
                if libc::close(*fd) < 0 {
                    return Err(std::io::Error::last_os_error());
                }
            }
            for fd in [198, 199, 200] {
                if libc::close(fd) < 0 {
                    let error = std::io::Error::last_os_error();
                    if error.raw_os_error() != Some(libc::EBADF) {
                        return Err(error);
                    }
                }
            }
            let limit = libc::rlimit {
                rlim_cur: descriptor_limit,
                rlim_max: descriptor_limit,
            };
            if libc::setrlimit(libc::RLIMIT_NOFILE, &limit) < 0 {
                return Err(std::io::Error::last_os_error());
            }
            Ok(())
        });
    }
    let out = command.output().unwrap();
    assert!(
        out.status.success(),
        "{} {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(!root.path().join("unexpected-exec").exists());
}

#[cfg(target_os = "macos")]
#[test]
#[cfg(not(verus_keep_ghost))]
fn fixed_descriptor_exhaustion_keeps_inherited_capabilities_outside_its_budget() {
    use std::os::fd::AsFd;
    let root = tempfile::tempdir().unwrap();
    let capability = fs::File::open(root.path()).unwrap();
    let _ownership = chrono_harness::process_fds::Scope::new(&[capability.as_fd()]).unwrap();
    let executable = std::env::current_exe().unwrap();
    let spec = chrono_harness::CommandSpec {
        program: executable.to_str().unwrap().into(),
        args: vec![
            "--exact".into(),
            "failed_live_identity_registration_preserves_actual_kernel_error_before_exec".into(),
            "--nocapture".into(),
        ],
        env: Default::default(),
        timeout_seconds: FIXTURE_TIMEOUT_SECONDS,
        output_limit_bytes: 4096,
    };
    let result = chrono_harness::run_process_observed(
        root.path(),
        &spec,
        &[],
        &sha256(&fs::read(&executable).unwrap()),
    )
    .unwrap();
    assert!(result.ownership_fds.is_some(), "{result:?}");
    assert!(result.failure.is_none(), "{result:?}");
    assert_eq!(result.exit_code, 0, "{result:?}");
    assert!(result.stdout.contains("1 passed; 0 failed"), "{result:?}");
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn signal_termination_preserves_actual_pid_and_streams_without_reclassifying_normal_exits() {
    let dir = tempfile::tempdir().unwrap();
    let spec = chrono_harness::CommandSpec {
        program: PROCESS_FIXTURE.into(),
        args: vec!["terminated".into(), "streams".into()],
        env: Default::default(),
        timeout_seconds: FIXTURE_TIMEOUT_SECONDS,
        output_limit_bytes: 4096,
    };
    let identity = sha256(&fs::read(PROCESS_FIXTURE).unwrap());
    let result = chrono_harness::run_process_observed(dir.path(), &spec, &[], &identity).unwrap();
    let pid = fs::read_to_string(dir.path().join("terminated.pid")).unwrap();
    assert!(pid.parse::<u32>().unwrap() > 0);
    assert_eq!(result.exit_code, -1);
    assert_eq!(
        result.failure,
        Some(format!("process terminated by signal 9 (pid {pid})"))
    );
    assert_eq!(result.stdout_bytes, b"original stdout\xff");
    assert_eq!(result.stderr_bytes, b"original stderr\xfe");
    assert_eq!(result.stdout_sha256, sha256(&result.stdout_bytes));
    assert_eq!(result.stderr_sha256, sha256(&result.stderr_bytes));
    for code in [0, 7] {
        let mut ordinary = spec.clone();
        ordinary.args = vec!["exit".into(), code.to_string()];
        let result =
            chrono_harness::run_process_observed(dir.path(), &ordinary, &[], &identity).unwrap();
        assert_eq!(result.exit_code, code);
        assert_eq!(result.failure, None);
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn signal_termination_precedes_json_decode_for_delta_and_initial_transport() {
    let (dir, request, mut binding) = fixture(value!({}));
    replace_judge(dir.path(), PROCESS_FIXTURE);
    binding.argv = vec!["terminated".into(), "empty".into()];
    let failure = wire::invoke_detailed(
        &request,
        &binding,
        &Default::default(),
        FIXTURE_TIMEOUT_SECONDS,
        4096,
    )
    .unwrap_err();
    let pid = fs::read_to_string(dir.path().join("terminated.pid")).unwrap();
    let expected = format!("process terminated by signal 9 (pid {pid})");
    assert!(failure.message.contains(&expected), "{failure:?}");
    let process = failure.process.unwrap();
    assert_eq!(process.failure.as_deref(), Some(expected.as_str()));
    assert_eq!(process.exit_code, -1);
    assert!(process.stdout_bytes.is_empty());

    let (dir, request, mut binding) = initial_fixture(value!({}));
    replace_judge(dir.path(), PROCESS_FIXTURE);
    binding.argv = vec!["terminated".into(), "empty".into()];
    let failure = chrono_harness::initial::invoke(
        &request,
        &binding,
        &Default::default(),
        FIXTURE_TIMEOUT_SECONDS,
        4096,
    )
    .unwrap_err();
    let pid = fs::read_to_string(dir.path().join("terminated.pid")).unwrap();
    let expected = format!("process terminated by signal 9 (pid {pid})");
    assert!(failure.message.contains(&expected), "{failure:?}");
    let process = failure.process.unwrap();
    assert_eq!(process.failure.as_deref(), Some(expected.as_str()));
    assert_eq!(process.exit_code, -1);
    assert!(process.stdout_bytes.is_empty());
}

#[cfg(target_os = "macos")]
#[test]
#[cfg(not(verus_keep_ghost))]
fn failed_handoff_receive_helper() {
    use std::io::{Read, Write};
    use std::os::fd::AsRawFd;
    use std::os::unix::fs::FileExt;
    let Ok(root) = std::env::var("CHRONO_FAILED_HANDOFF") else {
        return;
    };
    let root = std::path::Path::new(&root);
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let spec = chrono_harness::CommandSpec {
        program: std::env::current_exe().unwrap().to_str().unwrap().into(),
        args: vec![
            "--exact".into(),
            "failed_handoff_receive_child_helper".into(),
            "--nocapture".into(),
        ],
        env: [
            (
                "CHRONO_FAILED_HANDOFF".into(),
                root.to_string_lossy().into(),
            ),
            (
                "CHRONO_HANDOFF_READY".into(),
                listener.local_addr().unwrap().to_string(),
            ),
        ]
        .into(),
        timeout_seconds: 30,
        output_limit_bytes: 65536,
    };
    let digest = sha256(&fs::read(&spec.program).unwrap());
    let release = fs::File::create_new(root.join("release")).unwrap();
    let errno_original = fs::File::create_new(root.join("receive-errno")).unwrap();
    // Independently observe this kernel's SCM_RIGHTS receive failure under
    // the same exhausted descriptor table. Kernel versions need not return
    // one hard-coded errno, but the engine must retain the exact actual errno.
    let (probe_sender, probe_receiver) = std::os::unix::net::UnixDatagram::pair().unwrap();
    let mut probe_data = [0usize; 4];
    let mut probe_control = [0usize; 8];
    let mut probe_iov = libc::iovec {
        iov_base: probe_data.as_mut_ptr().cast(),
        iov_len: std::mem::size_of_val(&probe_data),
    };
    let mut probe_msg: libc::msghdr = unsafe { std::mem::zeroed() };
    probe_msg.msg_iov = &mut probe_iov;
    probe_msg.msg_iovlen = 1;
    probe_msg.msg_control = probe_control.as_mut_ptr().cast();
    probe_msg.msg_controllen = unsafe { libc::CMSG_SPACE(std::mem::size_of::<i32>() as _) } as _;
    unsafe {
        let header = libc::CMSG_FIRSTHDR(&probe_msg);
        (*header).cmsg_level = libc::SOL_SOCKET;
        (*header).cmsg_type = libc::SCM_RIGHTS;
        (*header).cmsg_len = libc::CMSG_LEN(std::mem::size_of::<i32>() as _) as _;
        *libc::CMSG_DATA(header).cast::<i32>() = release.as_raw_fd();
        assert_eq!(
            libc::sendmsg(probe_sender.as_raw_fd(), &probe_msg, 0),
            std::mem::size_of_val(&probe_data) as isize
        );
    }
    let result = std::thread::scope(|scope| {
        let task = scope.spawn(|| chrono_harness::run_process_observed(root, &spec, &[], &digest));
        let mut ready = libc::pollfd {
            fd: listener.as_raw_fd(),
            events: libc::POLLIN,
            revents: 0,
        };
        assert_eq!(unsafe { libc::poll(&mut ready, 1, 10_000) }, 1);
        let (mut child, _) = listener.accept().unwrap();
        child
            .set_read_timeout(Some(std::time::Duration::from_secs(10)))
            .unwrap();
        let mut eof = [0];
        child.read_exact(&mut eof).unwrap();
        assert_eq!(&eof, b"E");
        // Close setup-only descriptors before filling the observer's table.
        // Child readiness follows stdin EOF, so that close cannot free a slot
        // after exhaustion and let the real ownership receive succeed.
        drop(listener);
        // Only the observer process exhausts descriptors. The already-running
        // nested launcher retains its independent descriptor budget.
        let mut held = Vec::new();
        loop {
            match fs::File::open("/dev/null") {
                Ok(file) => held.push(file),
                Err(error) => {
                    assert_eq!(error.raw_os_error(), Some(libc::EMFILE));
                    break;
                }
            }
        }
        let received = unsafe { libc::recvmsg(probe_receiver.as_raw_fd(), &mut probe_msg, 0) };
        let actual_errno = std::io::Error::last_os_error();
        assert_eq!(received, -1, "descriptor exhaustion must fail raw recvmsg");
        errno_original
            .write_all_at(
                actual_errno.raw_os_error().unwrap().to_string().as_bytes(),
                0,
            )
            .unwrap();
        child.write_all(b"go").unwrap();
        let result = task.join().unwrap();
        drop(held);
        result
    })
    .unwrap();
    assert_eq!(
        result.exit_code, 0,
        "{} {} {:?}",
        result.stdout, result.stderr, result.failure
    );
    assert!(result.failure.is_none(), "{result:?}");
    assert!(!root.join("unexpected-exec").exists());
}

#[cfg(target_os = "macos")]
#[test]
#[cfg(not(verus_keep_ghost))]
fn failed_handoff_receive_child_helper() {
    use std::io::{Read, Write};
    let Ok(root) = std::env::var("CHRONO_FAILED_HANDOFF") else {
        return;
    };
    check_launch_allocations();
    let root = std::path::Path::new(&root);
    let mut input = Vec::new();
    std::io::stdin().read_to_end(&mut input).unwrap();
    assert!(input.is_empty());
    let address = std::env::var("CHRONO_HANDOFF_READY").unwrap();
    let mut observer = std::net::TcpStream::connect_timeout(
        &address.parse().unwrap(),
        std::time::Duration::from_secs(10),
    )
    .unwrap();
    observer
        .set_read_timeout(Some(std::time::Duration::from_secs(10)))
        .unwrap();
    observer.write_all(b"E").unwrap();
    let mut release = [0; 2];
    observer.read_exact(&mut release).unwrap();
    assert_eq!(&release, b"go");
    let spec = chrono_harness::CommandSpec {
        program: std::env::current_exe().unwrap().to_str().unwrap().into(),
        args: vec![
            "--exact".into(),
            "unexpected_exec_helper".into(),
            "--nocapture".into(),
        ],
        env: [("CHRONO_UNEXPECTED_EXEC".into(), "1".into())].into(),
        timeout_seconds: 30,
        output_limit_bytes: 4096,
    };
    let error = chrono_harness::run_process_observed(
        root,
        &spec,
        &[],
        &sha256(&fs::read(&spec.program).unwrap()),
    )
    .expect_err("unreceived identity must prevent exec");
    println!("{error}");
    assert!(error.contains("poll timeout"), "{error}");
    assert!(
        error.contains("observer receive"),
        "missing receiving endpoint diagnostic: {error}"
    );
    let actual_errno: i32 = fs::read_to_string(root.join("receive-errno"))
        .unwrap()
        .parse()
        .unwrap();
    assert!(
        error.contains(&format!("os error {actual_errno}")),
        "missing original recvmsg errno: {error}"
    );
    assert!(error.contains("observer incomplete handoffs"), "{error}");
    assert!(
        error.contains("not attributed to this child"),
        "shared transport observations must not become a child-specific cause: {error}"
    );
    assert!(
        error.split(';').next().unwrap().contains("os error 22"),
        "observer diagnostics must preserve the actual spawn errno: {error}"
    );
}

#[cfg(not(verus_keep_ghost))]
fn producer_host() -> (tempfile::TempDir, wire::Request) {
    let root = tempfile::tempdir().unwrap();
    let request = fixture_request(root.path());
    (root, request)
}

#[cfg(not(verus_keep_ghost))]
fn producer_command(root: &std::path::Path, args: &[&str], input: &[u8]) -> std::process::Command {
    let marker = root.join("producer-evaluated");
    if marker.exists() {
        fs::remove_file(marker).unwrap();
    }
    fs::write(root.join("producer-input"), input).unwrap();
    let mut command = std::process::Command::new(env!("CARGO_BIN_EXE_chrono-test-cli-child"));
    command
        .env("CHRONO_TEST_PRODUCER", "1")
        .current_dir(root)
        .args(args)
        .stdin(fs::File::open(root.join("producer-input")).unwrap());
    command
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn producer_arguments_and_strict_decode_prevent_evaluation() {
    let (root, request) = producer_host();
    let output = producer_command(root.path(), &["--version"], b"invalid input")
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(0));
    assert_eq!(output.stdout, b"chrono-test-producer fixture.1\n");
    assert!(output.stderr.is_empty());
    assert!(!root.path().join("producer-evaluated").exists());
    for args in [
        vec![],
        vec!["--protocol"],
        vec!["--protocol", "wrong"],
        vec!["--version", "extra"],
        vec!["--protocol", "chrono-judge/v1", "extra"],
    ] {
        let output = producer_command(root.path(), &args, &request.canonical().unwrap())
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(2));
        assert!(output.stdout.is_empty());
        assert_eq!(output.stderr, b"E_USAGE: --protocol chrono-judge/v1\n");
        assert!(!root.path().join("producer-evaluated").exists());
    }
    let valid = request.canonical().unwrap();
    let mut duplicate = b"{\"protocol\":\"chrono-judge/v1\",".to_vec();
    duplicate.extend_from_slice(&valid[1..]);
    let mut unknown = b"{\"unexpected\":true,".to_vec();
    unknown.extend_from_slice(&valid[1..]);
    let mut trailing = valid.clone();
    trailing.extend_from_slice(b"{}");
    for input in [
        vec![],
        vec![255],
        b"{invalid".to_vec(),
        duplicate,
        unknown,
        trailing,
    ] {
        let output = producer_command(root.path(), &["--protocol", "chrono-judge/v1"], &input)
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(2));
        assert!(output.stdout.is_empty());
        assert!(output.stderr.starts_with(b"E_PROTOCOL: "));
        assert!(!root.path().join("producer-evaluated").exists());
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn producer_canonical_response_preserves_all_domain_exit_codes() {
    let (root, mut request) = producer_host();
    for (mode, exit) in [("pass", 0), ("warn", 0), ("fail", 1), ("error", 2)] {
        request.mode = mode.into();
        request.seal().unwrap();
        let output = producer_command(
            root.path(),
            &["--protocol", "chrono-judge/v1"],
            &request.canonical().unwrap(),
        )
        .output()
        .unwrap();
        assert_eq!(output.status.code(), Some(exit));
        assert!(output.stderr.is_empty());
        // 直接核对独立定义的字段顺序和原字节。
        let expected = format!(
            "{{\"evidence\":[],\"findings\":[],\"judge_id\":\"fixture\",\"outputs\":{{\"a\":\"é\",\"z\":2}},\"protocol\":\"chrono-judge/v1\",\"request_id\":\"{}\",\"status\":\"{mode}\"}}",
            request.request_id
        );
        assert_eq!(output.stdout, expected.as_bytes());
        assert_eq!(
            fs::read(root.path().join("producer-evaluated")).unwrap(),
            b"call\n"
        );
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn producer_real_input_bound_accepts_exact_limit_and_rejects_one_more_byte() {
    let (root, request) = producer_host();
    let mut input = request.canonical().unwrap();
    input.resize(64 * 1024 * 1024, b' ');
    let accepted = producer_command(root.path(), &["--protocol", "chrono-judge/v1"], &input)
        .output()
        .unwrap();
    assert_eq!(accepted.status.code(), Some(0));
    assert!(accepted.stderr.is_empty());
    assert_eq!(
        fs::read(root.path().join("producer-evaluated")).unwrap(),
        b"call\n"
    );
    input.push(b' ');
    let refused = producer_command(root.path(), &["--protocol", "chrono-judge/v1"], &input)
        .output()
        .unwrap();
    assert_eq!(refused.status.code(), Some(2));
    assert!(refused.stdout.is_empty());
    assert_eq!(refused.stderr, b"E_PROTOCOL: request read/bound\n");
    assert!(!root.path().join("producer-evaluated").exists());
}

#[test]
#[cfg(unix)]
#[cfg(not(verus_keep_ghost))]
fn producer_native_read_failure_keeps_transport_exit() {
    use std::io::Read;
    let (root, _) = producer_host();
    let mut command = producer_command(root.path(), &["--protocol", "chrono-judge/v1"], b"");
    let directory = fs::File::open(root.path()).unwrap();
    assert!(directory.try_clone().unwrap().read(&mut [0]).is_err());
    command.stdin(directory);
    let output = command.output().unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert!(output.stdout.is_empty());
    assert_eq!(output.stderr, b"E_PROTOCOL: request read/bound\n");
    assert!(!root.path().join("producer-evaluated").exists());
}

#[test]
#[cfg(unix)]
#[cfg(not(verus_keep_ghost))]
fn producer_native_write_failure_keeps_transport_exit() {
    use std::os::fd::OwnedFd;
    use std::process::Stdio;
    let (root, request) = producer_host();
    let (writer, reader) = std::os::unix::net::UnixStream::pair().unwrap();
    drop(reader);
    let output = producer_command(
        root.path(),
        &["--protocol", "chrono-judge/v1"],
        &request.canonical().unwrap(),
    )
    .stdout(Stdio::from(OwnedFd::from(writer)))
    .output()
    .unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert!(output.stdout.is_empty());
    assert!(output.stderr.is_empty());
    assert_eq!(
        fs::read(root.path().join("producer-evaluated")).unwrap(),
        b"call\n"
    );
}

#[test]
#[cfg(unix)]
#[cfg(not(verus_keep_ghost))]
fn producer_logging_and_invalid_os_argument_keep_existing_text_boundary() {
    use std::os::unix::ffi::OsStringExt;
    let (root, _) = producer_host();
    fs::create_dir(root.path().join(".chrono-harness")).unwrap();
    fs::write(root.path().join(".chrono-harness/logging.json"), br#"{"schema":"chrono-runtime-logging/v1","level":"info","directory":".chrono-harness/state/logs/","max_bytes":8192,"max_files":3,"stderr":false}"#).unwrap();
    fs::write(
        root.path().join("mock-diagnostics.json"),
        br#"{"record":true}"#,
    )
    .unwrap();
    let output = producer_command(root.path(), &["--version"], b"")
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(0));
    assert_eq!(output.stdout, b"chrono-test-producer fixture.1\n");
    assert!(output.stderr.is_empty());
    let output = producer_command(root.path(), &[], b"")
        .arg(std::ffi::OsString::from_vec(vec![255]))
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert!(output.stdout.is_empty());
    let error: serde_json::Value = serde_json::from_slice(&output.stderr).unwrap();
    assert_eq!(error["event"], "cli.invalid_argument");
    assert!(!root.path().join("producer-evaluated").exists());
    let requests = fs::read_to_string(root.path().join("mock-diagnostics.jsonl")).unwrap();
    let rows = requests
        .lines()
        .map(|r| serde_json::from_str::<serde_json::Value>(r).unwrap())
        .collect::<Vec<_>>();
    assert!(rows.iter().any(|r| r["start"]["operation"] == "--version"));
    assert!(rows.iter().any(|r| r["exit_code"] == 0));
    assert!(
        rows.iter()
            .any(|r| r["invalid_argument"]["bytes"].is_array())
    );
    assert!(rows.iter().any(|r| r["exit_code"] == 2));
}

// 新模式预期与真实子进程使用同一 helper；其余协议与 IO 用例保留原生执行。
verus! {
fn expect_producer_mode(actual: bool) requires actual, { if !actual { panic!(); } }

#[cfg_attr(not(verus_keep_ghost), test)]
fn producer_fixture_requires_explicit_mode() {
    proof {
        reveal_strlit("1"); reveal_strlit("0"); reveal_strlit("01"); reveal_strlit("");
        assert("0"@[0] != "1"@[0]);
        assert("01"@.len() != "1"@.len());
        assert(""@.len() != "1"@.len());
    }
    expect_producer_mode(cli_child::producer_mode(Some("1")));
    expect_producer_mode(!cli_child::producer_mode(Some("0")));
    expect_producer_mode(!cli_child::producer_mode(Some("01")));
    expect_producer_mode(!cli_child::producer_mode(Some("")));
    expect_producer_mode(!cli_child::producer_mode(None));
}
}

#[test]
fn finding_record_references_use_json_pointer_escapes() {
    use chrono_harness::verified_status::valid_finding_reference;

    for pointer in ["/", "//", "/问~0题/~1", "/~01", "/records/~1~0"] {
        assert!(valid_finding_reference(pointer, None), "{pointer:?}");
        assert!(valid_finding_reference(pointer, Some(&[])), "{pointer:?}");
    }
    for pointer in ["/~", "/~2", "/records/last~", "/~é", "/~~0"] {
        assert!(!valid_finding_reference(pointer, None), "{pointer:?}");
        assert!(!valid_finding_reference(pointer, Some(&[])), "{pointer:?}");
    }
}

#[cfg(unix)]
#[test]
fn initial_and_full_judges_run_a_digest_pinned_installed_executable() {
    use std::os::unix::fs::symlink;
    let (root, initial, mut binding) = initial_fixture(value!({"marker":"ran"}));
    let mut ordinary = fixture_request(root.path());
    ordinary.observations = value!({"environment":{"effective":{}}});
    let install = tempfile::tempdir().unwrap();
    let target = install.path().join("judge");
    let query = |binding: &wire::Binding| {
        let frame = format!(
            "{}\n",
            value!({"operation":"bound-judge-path","binding":binding})
        );
        let command = chrono_harness::CommandSpec {
            program: env!("CARGO_BIN_EXE_chrono-harness-test-cli").to_owned(),
            args: vec!["judge-evidence-v1".to_owned()],
            env: Default::default(),
            timeout_seconds: FIXTURE_TIMEOUT_SECONDS,
            output_limit_bytes: 8192,
        };
        let response =
            chrono_harness::run_process(root.path(), &command, frame.as_bytes()).unwrap();
        assert_eq!(response.exit_code, 0, "{}", response.stderr);
        json(&response.stdout_bytes).unwrap()
    };
    assert_eq!(query(&binding)["Ok"], value!(root.path().join("judge")));
    fs::rename(root.path().join("judge"), &target).unwrap();
    let bin = root.path().join(".chrono-harness/bin");
    fs::create_dir_all(&bin).unwrap();
    let alias = bin.join("judge");
    symlink(&target, &alias).unwrap();
    binding.executable = ".chrono-harness/bin/judge".into();
    let run = |b: &wire::Binding| {
        chrono_harness::initial::invoke(
            &initial,
            b,
            &Default::default(),
            FIXTURE_TIMEOUT_SECONDS,
            8192,
        )
    };
    let (_, result) = run(&binding).unwrap();
    assert_eq!(
        query(&binding)["Ok"],
        value!(fs::canonicalize(&target).unwrap())
    );
    let version = result.judge_version_process.as_ref().unwrap();
    assert_eq!(result.executable, fs::canonicalize(&target).unwrap());
    assert_eq!(version.executable, result.executable);
    assert_eq!(version.sha256, result.sha256);
    assert_eq!(version.stdout_bytes, b"judge fixture\n");
    binding.selector = "every-delta".into();
    binding.modes = vec!["evaluate".into()];
    let bindings = [binding.clone()];
    let template = chrono_harness::full::judge_request(&ordinary, &binding, &[]).unwrap();
    let (status, records) = chrono_harness::full::execute(
        &template,
        &bindings,
        &Default::default(),
        FIXTURE_TIMEOUT_SECONDS,
        8192,
    )
    .unwrap();
    assert_eq!(status, wire::Status::Pass);
    let audit = |rows: &[serde_json::Value]| {
        chrono_harness::full::validate_execution(&template, &bindings, &status, rows)
    };
    let retained = |rows: &[serde_json::Value]| {
        chrono_harness::full::retained_judges(&template, &bindings, rows)
    };
    audit(&records).unwrap();
    retained(&records).unwrap();
    for (field, altered) in [
        ("stdout_bytes", value!([0])),
        ("sha256", value!("0".repeat(64))),
        ("stdin_sha256", value!("0".repeat(64))),
        ("owned_work_joined", value!(false)),
    ] {
        let mut rows = records.clone();
        rows[0]["process"]["judge_version_process"][field] = altered;
        assert!(audit(&rows).is_err(), "{field}");
        assert!(retained(&rows).is_err(), "{field}");
    }
    binding.selector = "every-initial".into();
    binding.modes = vec!["inventory".into()];
    fs::remove_file(root.path().join("ran")).unwrap();
    for (field, value) in [
        ("version", value!("fixture")),
        ("sha256", value!(null)),
        ("size", value!(0)),
    ] {
        let mut invalid = serde_json::to_value(&binding).unwrap();
        invalid[field] = value;
        assert!(serde_json::from_value::<wire::Binding>(invalid).is_err());
        assert!(!root.path().join("ran").exists());
    }
    assert!(chrono_harness::no_symlink_parents(root.path(), &binding.executable).is_err());
    let wrong_name = install.path().join("other");
    fs::rename(&target, &wrong_name).unwrap();
    fs::remove_file(&alias).unwrap();
    symlink(&wrong_name, &alias).unwrap();
    assert!(query(&binding)["Err"].is_string());
    assert!(run(&binding).is_err());
    fs::remove_file(&wrong_name).unwrap();
    assert!(run(&binding).is_err());
    assert!(audit(&records).is_err());
    retained(&records).unwrap();
}
#[test]
#[cfg(not(verus_keep_ghost))]
fn request_pointers_resolve_in_the_actual_protocol_request() {
    let cases = [
        ("/request", true, true),
        ("/request/candidate/tree", true, true),
        ("/request/base/commit", true, false),
        ("/request/context", true, false),
        ("/request/profile_path", false, true),
        ("/request/observations/问题~1~0/0", true, true),
        ("/request/observations/问题~1~0/1", false, false),
        ("/request/unknown", false, false),
        ("/candidate/tree", true, true),
        ("/candidate/typo", false, false),
        ("/delta", true, false),
        ("/base/commit", true, false),
        ("/checkout/index_flags/0", false, false),
        ("/observations/问题~1~0/0", true, true),
        ("/unregistered", false, false),
        ("/requestish", false, false),
        ("/records/missing", false, false),
        ("/impact/workflow/requirements/999", false, false),
    ];
    for (reference, expect_full, expect_initial) in cases {
        let findings = value!([{
            "code":"W_INPUT","level":"warning","message":"input observation",
            "delta_refs":[reference],"causes":[]
        }]);
        let case = value!({"fields":{"status":"warn","findings":findings}});
        let (root, mut initial, binding) = initial_fixture(case);
        let mut ordinary = fixture_request(root.path());
        ordinary.observations = value!({"问题/~":[null]});
        initial.observations = ordinary.observations.clone();
        initial.seal().unwrap();
        let observed = chrono_harness::initial::invoke(
            &initial,
            &binding,
            &Default::default(),
            FIXTURE_TIMEOUT_SECONDS,
            8192,
        )
        .map(|_| ())
        .map_err(|error| error.message);
        let mut response = ordinary.response(wire::Status::Warn);
        response.findings = serde_json::from_value(findings).unwrap();
        let normal = wire::validate_response(&ordinary, &response, 0);
        for (result, expected) in [(normal, expect_full), (observed, expect_initial)] {
            if expected {
                result.unwrap();
            } else {
                let failure = result.unwrap_err();
                assert!(failure.contains(reference), "{failure}");
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
fn pointer_fixture() -> (tempfile::TempDir, wire::Request, wire::Binding) {
    let case = value!({"fields":{"status":"warn","findings":[{
        "code":"W_INPUT","level":"warning","message":"input observation",
        "delta_refs":["/request/context"],"causes":[]
    }]}});
    fixture(case)
}

#[cfg(not(verus_keep_ghost))]
fn offline_checks<'a>(
    ordinary: &wire::Request,
    binding: &'a wire::Binding,
) -> impl Fn(&str) -> [Result<(), String>; 2] + 'a {
    let template = chrono_harness::full::judge_request(ordinary, binding, &[]).unwrap();
    let bindings = std::slice::from_ref(binding);
    let (status, records) = chrono_harness::full::execute(
        &template,
        bindings,
        &Default::default(),
        FIXTURE_TIMEOUT_SECONDS,
        8192,
    )
    .unwrap();
    move |reference| {
        let mut rows = records.clone();
        let row = &mut rows[0];
        row["response"]["findings"][0]["delta_refs"][0] = value!(reference);
        let raw = serde_json::to_vec(&row["response"]).unwrap();
        let mut process = chrono_harness::full::expand_process(&row["process"]).unwrap();
        process["stdout"] = value!(String::from_utf8(raw.clone()).unwrap());
        process["stdout_sha256"] = value!(sha256(&raw));
        process["stdout_bytes"] = value!(raw);
        row["process"] = process;
        let audit = chrono_harness::full::validate_execution(&template, bindings, &status, &rows);
        let collection =
            chrono_harness::full::retained_judges(&template, bindings, &rows).map(|_| ());
        [audit, collection]
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn offline_consumers_resolve_findings_against_the_recorded_request() {
    let (_root, mut ordinary, binding) = pointer_fixture();
    ordinary.observations = value!({"environment":{"effective":{}}});
    let check = offline_checks(&ordinary, &binding);
    for (reference, expected) in [
        ("/request/context", true),
        ("/request/absent", false),
        ("/records/missing", false),
        ("/impact/workflow/requirements/999", false),
        ("/~2", false),
        ("not-in-delta", false),
    ] {
        for result in check(reference) {
            assert_eq!(result.is_ok(), expected, "{reference}: {result:?}");
        }
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn offline_consumers_bind_both_git_references_and_keep_the_first_error() {
    use chrono_harness::full::{
        REQUEST_GIT_PROCESS, compact_process, retained_judges, validate_execution,
    };

    let (root, mut request, binding) = fixture(value!({}));
    request.base.root = fs::canonicalize(root.path()).unwrap();
    request.candidate.root = request.base.root.clone();
    let spec = chrono_harness::CommandSpec {
        program: PROCESS_FIXTURE.into(),
        args: vec!["retained".into(), "normal".into()],
        env: [("PATH".into(), "fixture".into())].into_iter().collect(),
        timeout_seconds: FIXTURE_TIMEOUT_SECONDS,
        output_limit_bytes: 4096,
    };
    let observed = chrono_harness::run_process(&request.candidate.root, &spec, &[]).unwrap();
    assert_eq!(observed.exit_code, 0);
    let original = compact_process(&value!(observed)).unwrap();
    let mut process = original.clone();
    let row = process.as_object_mut().unwrap();
    row.remove("environment");
    row.remove("stdout_zlib_hex");
    process["environment_from_request"] = value!(0);
    process["stdout_from_request"] = value!(0);
    process["encoding"] = value!(REQUEST_GIT_PROCESS);

    let bindings = std::slice::from_ref(&binding);
    let run = |environment_allowed: bool, process: serde_json::Value| {
        let mut request = request.clone();
        request.observations = value!({
            "environment":{"effective":{}},
            "git_process_encoding":REQUEST_GIT_PROCESS,
            "git_environment_from_request":environment_allowed,
            "git_facts":{"processes":[original]}
        });
        fs::write(
            root.path().join("judge-case.json"),
            value!({
                "fields":{"outputs":{"git_facts":{"processes":[process]}}}
            })
            .to_string(),
        )
        .unwrap();
        let template = chrono_harness::full::judge_request(&request, &binding, &[]).unwrap();
        let (status, records) = chrono_harness::full::execute(
            &template,
            bindings,
            &Default::default(),
            FIXTURE_TIMEOUT_SECONDS,
            16384,
        )
        .unwrap();
        assert_eq!(status, wire::Status::Pass);
        assert_eq!(
            records[0]["response"]["outputs"]["git_facts"]["processes"][0],
            process
        );
        [
            validate_execution(&template, bindings, &status, &records),
            retained_judges(&template, bindings, &records).map(|_| ()),
        ]
    };
    for result in run(true, process.clone()) {
        result.unwrap();
    }
    let mut bad = process.clone();
    bad["stdout_from_request"] = value!(1);
    for result in run(false, bad.clone()) {
        assert!(
            result
                .unwrap_err()
                .ends_with("Git process refers outside the admitted request")
        );
    }
    for result in run(true, bad.clone()) {
        assert!(
            result
                .unwrap_err()
                .ends_with("unknown request Git stdout source")
        );
    }
    bad["environment"] = serde_json::Value::Null;
    for result in run(true, bad) {
        assert!(
            result
                .unwrap_err()
                .ends_with("conflicting request Git environment source")
        );
    }
    for result in run(true, process) {
        result.unwrap();
    }
}

#[test]
#[cfg(not(verus_keep_ghost))]
fn registry_finding_uses_the_selected_fixed_git_blob_and_its_recorded_bytes() {
    use sha1::{Digest, Sha1};
    let (_root, mut request, binding) = pointer_fixture();
    let root = request.candidate.root.clone();
    let git = "/mock/git";
    let tool_hash = "4".repeat(64);
    let receipt = |args: Vec<String>, input: &[u8], stdout: &[u8]| {
        let mut argv = vec![
            git.into(),
            "--no-optional-locks".into(),
            "--no-replace-objects".into(),
            "-C".into(),
            root.to_str().unwrap().to_owned(),
        ];
        argv.extend(args);
        let process = value!({"argv":argv,"cwd":root,"environment":{},"environment_digest":sha256(b"{}"),"stdin_sha256":sha256(input),"stdout_bytes":stdout,"stderr_bytes":[],"stdout_complete":true,"stderr_complete":true,"stdout_sha256":sha256(stdout),"stderr_sha256":sha256(b""),"failure":null,"exit_code":0,"stdout":String::from_utf8_lossy(stdout),"stderr":"","executable":git,"sha256":tool_hash});
        chrono_harness::full::compact_process(&process).unwrap()
    };
    let blob = |data: &[u8]| {
        let mut hash = Sha1::new();
        hash.update(format!("blob {}\0", data.len()));
        hash.update(data);
        hash.finalize()
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect::<String>()
    };
    let mut originals = Vec::new();
    for (endpoint, marker) in [(&request.base, "removed"), (&request.candidate, "added")] {
        let config_path = format!("policy/{marker}.json");
        let map_path = format!("maps/{marker}.json");
        let config = value!({"registries":{"filemap":map_path}}).to_string();
        let map = value!({"files":[{(marker):true,"escaped/~":null}]}).to_string();
        let config_oid = blob(config.as_bytes());
        let map_oid = blob(map.as_bytes());
        let tree =
            format!("100644 blob {config_oid}\t{config_path}\0100644 blob {map_oid}\t{map_path}\0");
        originals.push(receipt(
            vec![
                "ls-tree".into(),
                "-rz".into(),
                "--full-tree".into(),
                endpoint.commit.clone(),
            ],
            b"",
            tree.as_bytes(),
        ));
        originals.push(receipt(
            vec!["show".into(), format!("{}:{config_path}", endpoint.commit)],
            b"",
            config.as_bytes(),
        ));
        let stream = format!(
            "{config_oid} blob {}\n{config}\n{map_oid} blob {}\n{map}\n",
            config.len(),
            map.len()
        );
        originals.push(receipt(
            vec!["cat-file".into(), "--batch".into()],
            format!("{config_oid}\n{map_oid}\n").as_bytes(),
            stream.as_bytes(),
        ));
    }
    request.observations = value!({"git_facts":{"binding":{"path":git,"sha256":tool_hash},"processes":originals},"registry_bindings":{"base":{"effective_path":"policy/removed.json"},"candidate":{"effective_path":"policy/added.json"}}});
    let validate = |request: &wire::Request, reference: &str| {
        let mut response = request.response(wire::Status::Warn);
        response.findings = serde_json::from_value(value!([{"code":"W_REGISTRY","level":"warning","message":"identified registry record","delta_refs":[reference],"causes":[]}])).unwrap();
        wire::validate_response(request, &response, 0)
    };
    for (name, expected) in [
        ("/filemap/files/0/added", true),
        ("/registries/filemap/files/0/escaped~1~0", true),
        ("/registries/base/filemap/files/0/removed", true),
        ("/registries/candidate/filemap/files/0/removed", false),
        ("/filemap/files/1", false),
        ("/registries/candidate/missing", false),
        ("/config/registries/filemap", true),
    ] {
        assert_eq!(validate(&request, name).is_ok(), expected, "{name}");
    }
    // Check the same owner, path and first failure in live and retained reports.
    let check_owner = |input: &wire::Request, reference: &str, reason: Option<&str>| {
        let mut input = input.clone();
        input.observations["environment"] = value!({"effective":{}});
        let [audit, collection] = offline_checks(&input, &binding)(reference);
        for outcome in [validate(&input, reference), audit, collection] {
            match reason {
                Some(reason) => {
                    let e = outcome.unwrap_err();
                    assert!(
                        e.ends_with(&format!("invalid finding reference {reference}: {reason}")),
                        "{e}"
                    );
                }
                None => outcome.unwrap(),
            }
        }
    };
    check_owner(
        &request,
        "/registries/candidate/missing",
        Some("finding reference has no owner"),
    );
    check_owner(
        &request,
        "/request/missing",
        Some("request field unavailable"),
    );
    check_owner(&request, "/registries/base/config/registries/filemap", None);
    check_owner(
        &request,
        "/registries/base/filemap/files/0/escaped~1~0",
        None,
    );
    check_owner(
        &request,
        "/filemap/files/0/removed",
        Some("record absent from fixed registry"),
    );
    check_owner(
        &request,
        "/projects/files/0/added",
        Some("role absent from effective registry configuration"),
    );
    let mut unbound = request.clone();
    unbound.observations["registry_bindings"]["candidate"] = value!(null);
    check_owner(
        &unbound,
        "/projects/files/0/added",
        Some("effective registry configuration unavailable"),
    );
    check_owner(&unbound, "/registries/base/filemap/files/0/removed", None);

    // A hit in the first frame is provisional. Even an unrequested tail
    // contributes to the recorded stdin, and a repeated hit must match too.
    let reference = "/filemap/files/0/added";
    // Keep the selected command as the only source. The batch also contains
    // the config, so remove it when checking the direct show alone.
    let mut accepted = Vec::new();
    for index in [3, 4, 5] {
        let reference = if index == 4 {
            "/config/registries/filemap"
        } else {
            reference
        };
        for (field, replacement) in [
            ("failure", None),
            ("failure", Some(value!("failed"))),
            ("stderr_complete", None),
            ("stderr_complete", Some(value!(false))),
            ("stdout_complete", None),
            ("exit_code", None),
        ] {
            let mut changed = request.clone();
            changed.observations["environment"] = value!({"effective":{}});
            let rows = changed.observations["git_facts"]["processes"]
                .as_array_mut()
                .unwrap();
            if index == 4 {
                rows.pop();
            }
            let row = rows[index].as_object_mut().unwrap();
            let original = row.remove(field).unwrap();
            if let Some(wrong) = &replacement {
                row.insert(field.into(), wrong.clone());
            }
            let [audit, collection] = offline_checks(&changed, &binding)(reference);
            for (name, outcome) in [
                ("online", validate(&changed, reference)),
                ("audit", audit),
                ("collection", collection),
            ] {
                match outcome {
                    Ok(()) => accepted.push((index, field, replacement.clone(), name)),
                    Err(e) => assert!(e.contains("invalid finding reference"), "{e}"),
                }
            }
            changed.observations["git_facts"]["processes"][index][field] = original;
            validate(&changed, reference).unwrap();
        }
    }
    assert!(
        accepted.is_empty(),
        "incomplete originals accepted: {accepted:?}"
    );
    // Each selected process is authoritative. A later original cannot
    // repair a bad show or batch, and cannot spoil an earlier match.
    let check_order = |at: usize, extra: serde_json::Value, reason: Option<&str>| {
        let mut changed = request.clone();
        changed.observations["environment"] = value!({"effective":{}});
        changed.observations["git_facts"]["processes"]
            .as_array_mut()
            .unwrap()
            .insert(at, extra);
        let [audit, collection] = offline_checks(&changed, &binding)(reference);
        for result in [validate(&changed, reference), audit, collection] {
            if let Some(reason) = reason {
                let message = result.unwrap_err();
                assert!(
                    message.ends_with(&format!("invalid finding reference {reference}: {reason}")),
                    "{message}"
                );
            } else {
                result.unwrap();
            }
        }
    };
    // The path and reference remain valid even when different JSON bytes
    // are substituted, so only the binding to the fixed object can reject it.
    let other_config = receipt(
        vec![
            "show".into(),
            format!("{}:policy/added.json", request.candidate.commit),
        ],
        b"",
        br#"{"registries":{"filemap":"maps/added.json"},"extra":1}"#,
    );
    check_order(
        4,
        other_config.clone(),
        Some("registry blob differs from fixed Git tree"),
    );
    check_order(5, other_config, None);
    let mut no_input = request.observations["git_facts"]["processes"][5].clone();
    no_input.as_object_mut().unwrap().remove("stdin_sha256");
    check_order(5, no_input.clone(), Some("Git batch input unavailable"));
    check_order(6, no_input, None);
    // An unusable show does not invalidate a complete, independent batch.
    let mut alternative = request.clone();
    alternative.observations["environment"] = value!({"effective":{}});
    alternative.observations["git_facts"]["processes"][4]
        .as_object_mut()
        .unwrap()
        .remove("failure");
    validate(&alternative, reference).unwrap();
    for result in offline_checks(&alternative, &binding)(reference) {
        result.unwrap();
    }
    // The first matching command is authoritative. A later copy cannot
    // repair its corrupt stream, but unrelated invocations are ignored.
    let mut pair = request.clone();
    let mut corrupt = pair.observations["git_facts"]["processes"][3].clone();
    corrupt["stdout_sha256"] = value!(sha256(b"different"));
    pair.observations["git_facts"]["processes"]
        .as_array_mut()
        .unwrap()
        .insert(3, corrupt.clone());
    assert!(validate(&pair, reference).is_err());
    let argv = corrupt["argv"].as_array().unwrap();
    for i in 0..argv.len() {
        let mut changed = pair.clone();
        changed.observations["git_facts"]["processes"][3]["argv"][i] = value!(null);
        validate(&changed, reference).unwrap();
    }
    for wrong in [value!(null), value!(&argv[..argv.len() - 1]), {
        let mut extra = argv.clone();
        extra.push(value!("unexpected"));
        value!(extra)
    }] {
        pair.observations["git_facts"]["processes"][3]["argv"] = wrong;
        validate(&pair, reference).unwrap();
    }
    let map = value!({"files":[{"added":true,"escaped/~":null}]}).to_string();
    let id = blob(map.as_bytes());
    let head = format!("{id} blob {}\n{map}\n", map.len());
    let other = blob(b"x");
    let tail = format!("{other} blob 1\nx\n");
    let ids = format!("{id}\n{other}\n");
    let repeated = format!("{id}\n{id}\n");
    let batch = |input: &str, suffix: &str| {
        let mut changed = request.clone();
        changed.observations["git_facts"]["processes"][5] = receipt(
            vec!["cat-file".into(), "--batch".into()],
            input.as_bytes(),
            format!("{head}{suffix}").as_bytes(),
        );
        changed
    };
    for (input, suffix) in [(&ids, &tail), (&repeated, &head)] {
        validate(&batch(input, suffix), reference).unwrap();
    }
    for (suffix, malformed) in [(tail.as_str(), false), ("partial", true)] {
        let mut template = batch(&ids, suffix);
        template.observations["environment"] = value!({"effective":{}});
        for result in offline_checks(&template, &binding)(reference) {
            if malformed {
                assert!(result.unwrap_err().ends_with(
                    "invalid finding reference /filemap/files/0/added: incomplete batch header"
                ));
            } else {
                result.unwrap();
            }
        }
    }
    let corrupted = format!("{id} blob 1\nx\n");
    for (input, suffix, reason) in [
        (ids.as_str(), "partial", "incomplete batch header"),
        ("wrong", "bad\n", "expected exact blob metadata"),
        (
            "wrong",
            &format!("{other} blob 2\nx"),
            "incomplete batch blob",
        ),
        (
            "wrong",
            &format!("{other} blob 1\nx!"),
            "invalid batch delimiter",
        ),
        (
            "wrong",
            &corrupted,
            "registry blob differs from fixed Git tree",
        ),
        (
            &format!("{other}\n{id}\n"),
            &tail,
            "registry batch differs from recorded Git input",
        ),
    ] {
        assert_eq!(
            validate(&batch(input, suffix), reference),
            Err(format!(
                "E_PROTOCOL: invalid finding reference {reference}: {reason}"
            )),
        );
    }

    for (index, field, wrong) in [
        (5, "stdin_sha256", value!(sha256(b"wrong Git input"))),
        (5, "stdout_sha256", value!(sha256(b"truncated Git output"))),
        (3, "stdout_complete", value!(false)),
        (3, "sha256", value!("0".repeat(64))),
        (3, "cwd", value!("/another-root")),
    ] {
        let mut changed = request.clone();
        changed.observations["git_facts"]["processes"][index][field] = wrong;
        assert!(
            validate(&changed, "/filemap/files/0/added").is_err(),
            "{index}/{field}"
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn scoped_report_requires_agreement_from_every_present_source() {
    use chrono_harness::full::{compact_scoped_report, expand_scoped_report};
    let first = value!({"response":{"outputs":{"impact":["A"],"costs":null}}});
    for (last, derived) in [
        (value!(["B"]), false),
        (value!(null), false),
        (value!(["A"]), true),
    ] {
        let original = value!({
            "judges":[{"state":"blocked"}, first, first, {"response":{"outputs":{"impact":last}}}],
            "impact":["A"], "costs":null, "tools":[], "extra":17
        });
        let mut report = original.clone();
        compact_scoped_report(&mut report).unwrap();
        assert_eq!(report.get("impact").is_none(), derived, "{last}");
        assert_eq!(report.get("costs"), Some(&value!(null)));
        assert_eq!(report["tools"], value!([]));
        assert_eq!(expand_scoped_report(report.clone()).unwrap(), original);
        for key in ["impact", "costs", "tools", "extra"] {
            if derived && key == "impact" {
                continue;
            }
            let mut forged = report.clone();
            forged.as_object_mut().unwrap().remove(key);
            forged["derived_fields"] = value!([key]);
            assert_eq!(
                expand_scoped_report(forged).unwrap_err(),
                "missing or conflicting scoped report source"
            );
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn scoped_report_roundtrips_only_the_fields_proven_by_originals() {
    use chrono_harness::full::{
        compact_process, compact_scoped_report, expand_scoped_report, report_transport_bytes,
    };
    let response = value!({"status":"warn","outputs":{"impact":{"tests":["test:a"]},"costs":null}});
    let stdout = serde_json::to_vec_pretty(&response).unwrap();
    let process = compact_process(
        &value!({"stdout_bytes":stdout,"stdout":std::str::from_utf8(&stdout).unwrap(),
        "stdout_sha256":sha256(&stdout),"stderr_bytes":[],"stderr":"","stderr_sha256":sha256(b"")}),
    )
    .unwrap();
    let original = value!({"request":{"observations":{"git_facts":{"a":1}}},"git_facts":{"a":1},
        "judges":[{"id":"a","response":response,"process":process},{"id":"b","state":"blocked"}],
        "costs":null,"impact":response["outputs"]["impact"],"tests":["independent"]});
    assert_eq!(expand_scoped_report(original.clone()).unwrap(), original);
    let mut damaged = original.clone();
    damaged["judges"][1] = original["judges"][0].clone();
    damaged["judges"][1]["process"]["stdout_sha256"] = value!("00");
    let before = damaged.clone();
    assert_eq!(
        compact_scoped_report(&mut damaged).unwrap_err(),
        "process original stream digest differs"
    );
    assert_eq!(damaged, before);
    let mut encoded = original.clone();
    compact_scoped_report(&mut encoded).unwrap();
    assert!(encoded.get("impact").is_none() && encoded.get("git_facts").is_none());
    assert!(encoded["judges"][0].get("response").is_none());
    assert_eq!(encoded["judges"][0]["response_from_stdout"], "warn");
    assert_eq!(encoded["tests"], original["tests"]);
    assert_eq!(
        report_transport_bytes(&encoded, 123).unwrap(),
        123 + stdout.len() as u64
    );
    assert_eq!(expand_scoped_report(encoded.clone()).unwrap(), original);
    let mut invalid = encoded.clone();
    invalid["judges"][0]["process"]["stdout_sha256"] = value!("00");
    invalid["derived_fields"] = value!(["unknown"]);
    assert_eq!(
        expand_scoped_report(invalid.clone()).unwrap_err(),
        "process original stream digest differs"
    );
    invalid["judges"][0]["response"] = value!(null);
    assert_eq!(
        expand_scoped_report(invalid.clone()).unwrap_err(),
        "conflicting scoped judge response source"
    );
    invalid["report_encoding"] = value!(null);
    assert_eq!(
        expand_scoped_report(invalid).unwrap_err(),
        "unsupported scoped report encoding"
    );
    for (pointer, value) in [
        ("/judges/0/process/stdout_sha256", value!("00")),
        ("/judges/0/process/stdout_zlib_hex", value!("00")),
        ("/judges/0/response_from_stdout", value!("pass")),
        ("/report_encoding", value!("unknown")),
        ("/derived_fields", value!(["impact", "impact"])),
    ] {
        let mut corrupt = encoded.clone();
        *corrupt.pointer_mut(pointer).unwrap() = value;
        assert!(expand_scoped_report(corrupt).is_err(), "{pointer}");
    }
    let mut conflict = encoded;
    conflict["judges"][0]["response"] = response;
    assert!(expand_scoped_report(conflict).is_err());
    let mut independent = original.clone();
    independent["judges"][0]["response"]["status"] = value!("error");
    independent["git_facts"] = value!({"a":2});
    let expected = independent.clone();
    compact_scoped_report(&mut independent).unwrap();
    assert_eq!(independent["git_facts"], expected["git_facts"]);
    assert_eq!(
        independent["judges"][0]["response"],
        expected["judges"][0]["response"]
    );
    assert_eq!(expand_scoped_report(independent).unwrap(), expected);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn scoped_bound_reports_sizes_and_keeps_the_exact_limit() {
    use chrono_harness::full::{check_report_bound, compact_process};
    let response = value!({"status":"pass","outputs":{"impact":{"secret":"private value"}}});
    let stdout = serde_json::to_vec(&response).unwrap();
    let stderr = b"private stderr";
    let process = compact_process(
        &value!({"stdout":String::from_utf8(stdout.clone()).unwrap(),
        "stdout_bytes":stdout, "stdout_sha256":sha256(&stdout), "stderr":"private stderr",
        "stderr_bytes":stderr, "stderr_sha256":sha256(stderr)}),
    )
    .unwrap();
    let original = value!({"id":"filemap","response":response});
    let report = value!({"judges":[{"id":"filemap","process":process}],
        "request":{"observations":{"git_facts":{"processes":[process]}}}});
    let metadata = serde_json::to_vec(&report).unwrap().len() as u64 + 1;
    let total = metadata + (stdout.len() + stderr.len()) as u64;
    assert!(check_report_bound(&report, std::slice::from_ref(&original), metadata, total).is_ok());
    let error = check_report_bound(&report, &[original], metadata, total - 1).unwrap_err();
    assert!(!error.contains("private"));
    assert!(error.contains(&format!(
        "bytes={total} bound={} metadata={metadata}",
        total - 1
    )));
    let (streams, fields) = error
        .split_once(" judge_streams=")
        .unwrap()
        .1
        .split_once(" metadata_fields=")
        .unwrap();
    let rows: serde_json::Value = serde_json::from_str(streams).unwrap();
    let fields: serde_json::Value = serde_json::from_str(fields).unwrap();
    let hex = (process["stdout_zlib_hex"].as_str().unwrap().len()
        + process["stderr_zlib_hex"].as_str().unwrap().len()) as u64;
    assert_eq!(rows[0]["stdout"], stdout.len());
    assert_eq!(rows[0]["stderr"], stderr.len());
    assert_eq!(
        rows[0]["output_fields"]["impact"],
        serde_json::to_vec(&response["outputs"]["impact"])
            .unwrap()
            .len()
    );
    assert_eq!(fields["request_git_stored_hex"], hex);
    assert_eq!(fields["judge_stored_hex"], hex);
    assert_eq!(fields["other_metadata"], metadata - hex);
    assert_eq!(rows[0]["judge"], "filemap");
    assert_eq!(rows[0]["stored_hex"], hex);
    assert_eq!(
        fields["judges"],
        serde_json::to_vec(&report["judges"]).unwrap().len()
    );
    assert_eq!(
        fields["request"],
        serde_json::to_vec(&report["request"]).unwrap().len()
    );
    // Missing diagnostic rows are irrelevant at the exact limit. The first
    // transport error must still win over both kinds of diagnostic mismatch.
    assert_eq!(check_report_bound(&report, &[], metadata, total), Ok(()));
    assert_eq!(
        check_report_bound(&report, &[], 0, 0).unwrap_err(),
        "physical and original judge counts differ"
    );
    let mut invalid = report.clone();
    invalid["judges"][0]["process"]["stdout_length"] = value!(null);
    assert_eq!(
        check_report_bound(&invalid, &[], 0, 0).unwrap_err(),
        "process original stream bound/length"
    );
    assert_eq!(
        check_report_bound(&report, &[], u64::MAX, 0).unwrap_err(),
        "report original stream budget overflow"
    );
    assert_eq!(
        check_report_bound(&report, &[value!(null)], hex - 1, 0).unwrap_err(),
        "encoded judge streams exceed physical metadata"
    );

    // The legacy row occupies a real position but contributes no v2 bytes.
    // Field sizes are compact JSON bytes including escapes and quotes.
    let mixed = value!({"judges":[
        {"id":"old","process":{"encoding":"chrono-retained-process/v1"}},
        {"id":"first","process":process},
        {"id":"second","process":process}
    ]});
    let compact = value!({"tests":"\n雪","workflow":null,"impact":[],"unrelated":"private"});
    let inputs = [
        value!({"response":{"outputs":{"tests":"not charged"}}}),
        value!({"response":{"outputs":compact}}),
        value!({"response":{"outputs":{"effective_inputs":false}}}),
    ];
    let error = check_report_bound(&mixed, &inputs, 2 * hex, 0).unwrap_err();
    let (streams, fields) = error
        .split_once(" judge_streams=")
        .unwrap()
        .1
        .split_once(" metadata_fields=")
        .unwrap();
    let rows: serde_json::Value = serde_json::from_str(streams).unwrap();
    let fields: serde_json::Value = serde_json::from_str(fields).unwrap();
    assert_eq!(rows.as_array().unwrap().len(), 2);
    assert_eq!(rows[0]["judge"], "first");
    assert_eq!(rows[1]["judge"], "second");
    assert_eq!(
        rows[0]["output_fields"],
        value!({"tests":7,"workflow":4,"impact":2})
    );
    assert_eq!(rows[1]["output_fields"], value!({"effective_inputs":5}));
    assert_eq!(fields["judge_stored_hex"], 2 * hex);
    assert_eq!(fields["other_metadata"], 0);
    assert_eq!(fields["request_git_stored_hex"], 0);
    assert!(!error.contains("private"));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn scoped_git_environment_replays_only_equal_observed_values() {
    use chrono_harness::full::{RequestGitSources, resolve_git_process};
    let env = value!({"PATH":"/usr/bin", "CI": "test"});
    let digest = chrono_harness::wire::digest(&env).unwrap();
    let original = value!({"encoding":"chrono-retained-process/v2","environment":env,
        "environment_digest":digest,"argv":["git","status"],"child_pid":23});
    let source = value!({"processes":[original]});
    let mut later = original.clone();
    later["child_pid"] = value!(37);
    later["argv"] = value!(["git", "show"]);
    let mut compact = later.clone();
    RequestGitSources::new(&source, true).share(&mut compact);
    assert_eq!(compact["environment_from_request"], 0);
    assert!(compact.get("environment").is_none());
    assert_eq!(
        resolve_git_process(compact.clone(), &source).unwrap(),
        later
    );
    let mut altered_source = source.clone();
    altered_source["processes"][0]["environment"]["CI"] = value!("changed");
    assert!(resolve_git_process(compact.clone(), &altered_source).is_err());
    assert!(resolve_git_process(compact.clone(), &value!({"processes":[]})).is_err());
    let mut conflict = compact;
    conflict["environment"] = env;
    assert!(resolve_git_process(conflict, &source).is_err());
    let mut legacy = later.clone();
    RequestGitSources::new(&source, false).share(&mut legacy);
    assert_eq!(legacy, later);
    let mut different = later.clone();
    different["environment"]["CI"] = value!("changed");
    let mut delta = different.clone();
    RequestGitSources::new(&source, true).share(&mut delta);
    assert_eq!(delta, different);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn git_reuse_chooses_the_first_eligible_row_and_preserves_mismatches() {
    use chrono_harness::full::RequestGitSources;
    let row = value!({"encoding":"chrono-retained-process/v2", "stdout_length":1,
        "stdout_sha256":"d", "stdout_zlib_hex":"ab", "environment_digest":"e",
        "environment":{"PATH":"/usr/bin"}});
    let mut empty = row.clone();
    empty["stdout_length"] = value!(0);
    let facts = value!({"processes":[empty,row,row]});
    let sources = RequestGitSources::new(&facts, true);
    let mut exact = row.clone();
    sources.share(&mut exact);
    assert_eq!(exact["stdout_from_request"], 1);
    assert_eq!(exact["environment_from_request"], 0);
    let mut mismatch = row.clone();
    mismatch["stdout_length"] = value!(2);
    mismatch.as_object_mut().unwrap().remove("environment");
    let original = mismatch.clone();
    sources.share(&mut mismatch);
    assert_eq!(mismatch, original);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn scoped_git_stdout_uses_exact_request_bytes_and_preserves_each_execution() {
    use chrono_harness::full::{
        RequestGitSources, compact_process, expand_process, resolve_git_process,
    };
    let bytes = b"fixed tree output";
    let first = compact_process(&value!({"argv":["git","ls-tree","A"],"child_pid":10,
        "stdout":"fixed tree output","stdout_bytes":bytes,"stdout_sha256":sha256(bytes),
        "stderr":"","stderr_bytes":[],"stderr_sha256":sha256(b"")}))
    .unwrap();
    let mut second = first.clone();
    second["argv"] = value!(["git", "ls-tree", "B"]);
    second["child_pid"] = value!(24);
    let facts = value!({"processes":[first]});
    let prior = RequestGitSources::new(&facts, false);
    let mut encoded = second.clone();
    prior.share(&mut encoded);
    assert!(encoded.get("stdout_zlib_hex").is_none());
    assert_eq!(encoded["stdout_from_request"], 0);
    let restored = resolve_git_process(encoded.clone(), &facts).unwrap();
    assert_eq!(restored, second);
    assert_eq!(
        expand_process(&restored).unwrap()["stdout_bytes"],
        value!(bytes)
    );
    for (field, wrong) in [
        ("stdout_sha256", value!(sha256(b"replacement"))),
        ("stdout_length", value!(0)),
        ("stdout_zlib_hex", value!("00")),
        ("stdout_bytes", value!([])),
        ("stdout_from_request", value!(1)),
    ] {
        let mut changed = encoded.clone();
        changed[field] = wrong;
        assert!(resolve_git_process(changed, &facts).is_err(), "{field}");
    }
    for field in ["stdout_sha256", "stdout_zlib_hex", "encoding"] {
        let mut changed = facts.clone();
        changed["processes"][0][field] = value!("00");
        assert!(
            resolve_git_process(encoded.clone(), &changed).is_err(),
            "{field}"
        );
    }
    let mut different = second.clone();
    different["stdout_zlib_hex"] = value!("changed packed bytes");
    let original = different.clone();
    prior.share(&mut different);
    assert_eq!(different, original);
    let mut standalone = second.clone();
    RequestGitSources::default().share(&mut standalone);
    assert_eq!(standalone, second);
}
