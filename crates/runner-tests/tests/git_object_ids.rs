//! Git object identities shared by checkout and retained registry blobs.
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
#[path = "../../runner/src/checkout.rs"]
mod checkout;
#[cfg(verus_keep_ghost)]
#[path = "support/cli_child.rs"]
mod cli_child;
#[cfg(verus_keep_ghost)]
#[path = "../../runner/src/facts_binding.rs"]
mod facts_binding;
#[cfg(verus_keep_ghost)]
#[path = "../../runner/src/git_facts_session.rs"]
mod git_facts_session;
#[cfg(not(verus_keep_ghost))]
#[path = "support/git_fixture.rs"]
mod git_fixture;
#[cfg(verus_keep_ghost)]
#[path = "../../proofs/identifiers/src/lib.rs"]
mod identifiers;
#[cfg(verus_keep_ghost)]
#[path = "../../runner/src/initial.rs"]
mod initial;
#[cfg(not(verus_keep_ghost))]
#[path = "support/native_executable.rs"]
mod native_executable;
#[cfg(verus_keep_ghost)]
#[path = "protocol_v1.rs"]
mod protocol;
#[cfg(verus_keep_ghost)]
#[path = "support/protocol_judge.rs"]
mod protocol_judge;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, vpanic as panic};

#[cfg(verus_keep_ghost)]
verus! {
fn require_observed(value: bool) requires value, { if !value { panic!(); } }

fn session_reads_exact_payload_and_checks_current_checkout() {
    use git_facts_session::{complete_frame, require_checkout_config, require_checkout_head};
    require_observed(git_facts_session::FRAME_LIMIT == 67_108_864);
    require_observed(matches!(complete_frame(Vec::new(), 0), Ok(None)));
    let newline = vec![10u8];
    match complete_frame(newline, 0) {
        Ok(Some(line)) => require_observed(line.len() == 0),
        _ => vstd::vpanic!(),
    }
    let line = vec![0u8, 13u8, 10u8];
    match complete_frame(line, 2) {
        Ok(Some(payload)) => {
            require_observed(payload.len() == 2);
            require_observed(payload[0] == 0 && payload[1] == 13);
        },
        _ => vstd::vpanic!(),
    }
    require_observed(matches!(complete_frame(vec![0u8, 13u8, 10u8], 1), Err(_)));
    require_observed(matches!(complete_frame(vec![0u8, 13u8], 2), Err(_)));
    proof { reveal_strlit("same"); reveal_strlit("sand"); assert("same"@[2] != "sand"@[2]); }
    require_observed(require_checkout_head("same", "same").is_ok());
    require_observed(require_checkout_head("same", "sand").is_err());
    let same = [0u8, 255u8];
    let changed = [0u8, 254u8];
    proof { assert(same@[1] != changed@[1]); }
    require_observed(require_checkout_config(same.as_slice(), same.as_slice()).is_ok());
    require_observed(require_checkout_config(same.as_slice(), changed.as_slice()).is_err());
}

fn initial_inventory_keeps_original_profile_and_requires_first_commit() {
    let bytes = [0u8, 128u8];
    let changed = [0u8, 129u8];
    proof { assert(bytes@[1] != changed@[1]); }
    require_observed(initial::check_initial_profile(bytes.as_slice(), bytes.as_slice()).is_ok());
    require_observed(initial::check_initial_profile(bytes.as_slice(), changed.as_slice()).is_err());
    require_observed(initial::require_parentless(0).is_ok());
    require_observed(initial::require_parentless(1).is_err());
    require_observed(initial::require_parentless(2).is_err());
    require_observed(identifiers::equal_text(initial::inventory_status(0), "complete"));
    require_observed(identifiers::equal_text(initial::inventory_status(1), "failed"));
    require_observed(identifiers::equal_text(initial::inventory_status(2), "error"));
}

fn empty_and_leading_zero_bytes_keep_the_full_lowercase_width() {
    let empty: [u8; 0] = [];
    let leading_zero = protocol_judge::digest_digits(0x0f);
    require_observed(leading_zero[0] == 48 && leading_zero[1] == 102);
    let mixed = protocol_judge::digest_digits(0xa7);
    require_observed(mixed[0] == 97 && mixed[1] == 55);
    let no_text = checkout::object_id_ascii(empty.as_slice());
    require_observed(no_text.len() == 0);
    let sample = [0u8, 15u8, 160u8, 255u8];
    let bytes = sample.as_slice();
    let text = checkout::object_id_ascii(bytes);
    proof {
        assert(bytes@[0] == 0u8);
        assert(bytes@[1] == 15u8);
        assert(bytes@[2] == 160u8);
        assert(bytes@[3] == 255u8);
    }
    require_observed(text.len() == 8);
    require_observed(text[0] == 48 && text[1] == 48);
    require_observed(text[2] == 48 && text[3] == 102);
    require_observed(text[4] == 97 && text[5] == 48);
    require_observed(text[6] == 102 && text[7] == 102);
}
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn checkout_matches_known_git_blob_ids_in_both_object_formats() {
    use chrono_harness::facts::{checkout_changes, parse_tree};

    let root = tempfile::tempdir().unwrap();
    std::fs::write(root.path().join("sample"), b"git blob\0\xff\n").unwrap();
    for oid in [
        "332dba9b9f76e45de37dda68eaa0b4edb077b1ce",
        "b772e763f617257c0bf0a8bddbcc072ac46adebfd7dc14afb242db31cd0bdc03",
    ] {
        let tree = parse_tree(format!("100644 blob {oid}\tsample\0").as_bytes()).unwrap();
        let index = format!("100644 {oid} 0\tsample\0");
        assert!(
            checkout_changes(root.path(), &tree, index.as_bytes())
                .unwrap()
                .is_empty()
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn linked_operation_requires_current_proof_and_observed_caller() {
    const TEST: &str = "linked_operation_requires_current_proof_and_observed_caller";
    if !git_fixture::isolated(TEST) {
        return;
    }
    use chrono_harness::{sha256, wire};
    use serde_json::{Value, json};
    use std::{fs, path::Path, process::Command};

    let directory = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(directory.path()).unwrap();
    let git = |args: &[&str]| {
        let output = Command::new(git_fixture::program())
            .current_dir(&root)
            .args([
                "-c",
                "user.name=Fixture",
                "-c",
                "user.email=fixture@example.invalid",
                "-c",
                "commit.gpgsign=false",
            ])
            .args(args)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        String::from_utf8(output.stdout).unwrap().trim().to_owned()
    };
    git(&["init", "-q"]);
    let proof_source = "proof.rs";
    let link_source = "link.rs";
    let caller_source = "caller.py";
    let proof_bytes = b"proof root";
    let link_bytes = b"bridge source";
    let caller_bytes = b"registered caller";
    for (path, bytes) in [
        (proof_source, proof_bytes.as_slice()),
        (link_source, link_bytes.as_slice()),
        (caller_source, caller_bytes.as_slice()),
    ] {
        fs::write(root.join(path), bytes).unwrap();
    }
    git(&["add", "--all"]);
    git(&["commit", "-qm", "linked fixture"]);
    let candidate = git(&["rev-parse", "HEAD"]);
    let state = "state/current";
    let library = format!("{state}/libdecision.rlib");
    let program = format!("{state}/linked-decision/program");
    let dependency = |output: &str, path: &str, bytes: &[u8]| {
        format!(
            "{output}.d: {path}\n\n{output}: {path}\n\n{path}:\n# checksum:sha256={} file_len:{} {path}\n",
            sha256(bytes),
            bytes.len(),
        ).into_bytes()
    };
    let observed_library = json!({
        "path":library.as_bytes(),"sha256":sha256(b"verified library").as_bytes(),"length":16,
    });
    let args = json!([
        "--crate-type=lib",
        "--no-cheating",
        "--no-external-by-default",
        "--num-threads",
        "2",
        "--output-json",
        "--compile",
        format!("--emit=link={library},dep-info={library}.d"),
        proof_source,
        "-o",
        library,
        "-Zchecksum-hash-algorithm=sha256"
    ]);
    let report = json!({
        "verus":{"version":"version","commit":"commit"},
        "verification-results":{"encountered-error":false,"encountered-vir-error":false,
            "success":true,"verified":1,"errors":0,"is-verifying-entire-crate":true}
    });
    let binary = root.join(&program);
    let linker = "/mock/rustc";
    let python = "/mock/python3";
    let support = "/mock/verus";
    let link_hash = sha256(linker.as_bytes());
    let python_hash = sha256(python.as_bytes());
    let binary_hash = sha256(b"linked program");
    let mock_process = |tool: &Path, hash: &str, args: Vec<String>, env: Value, stdout: &[u8]| {
        let argv: Vec<_> = std::iter::once(tool.to_str().unwrap().to_owned())
            .chain(args)
            .collect();
        json!({
            "argv":argv, "cwd":root, "executable":tool, "sha256":hash,
            "environment":env, "environment_digest":wire::digest(&env).unwrap(),
            "ownership_fds":env.get("CHRONO_LINKED_CALLER").map(|_| "72"),
            "stdin_sha256":sha256(&[]), "stdout_bytes":stdout, "stderr_bytes":[],
            "stdout_complete":true, "stderr_complete":true,
            "stdout_sha256":sha256(stdout), "stderr_sha256":sha256(&[]),
            "stdout":std::str::from_utf8(stdout).unwrap(), "stderr":"",
            "failure":null, "exit_code":0, "owned_work_joined":true,
            "launcher_pid":41, "child_pid":42
        })
    };
    let receipt = json!({
        "schema":"chrono-linked-artifact/v1", "candidate":candidate,
        "library":observed_library, "binary":{"sha256":binary_hash,"length":14},
        "dependency": dependency(&program, link_source, link_bytes),
        "caller_sources":[{"sha256":sha256(caller_bytes),"length":caller_bytes.len()}],
        "link":mock_process(Path::new(linker), &link_hash, vec![
            "--crate-type=bin".into(),"--extern".into(),format!("decision={library}"),"-L".into(),
            format!("dependency={support}"),format!("--emit=link={program},dep-info={program}.d"),
            "-Zchecksum-hash-algorithm=sha256".into(),link_source.into()
        ],json!({}),b""),
        "caller":mock_process(Path::new(python),&python_hash,vec!["-B".into(),caller_source.into()],
            json!({"CHRONO_LINKED_CALLER":"1"}),b"release report"),
        "invocations":[mock_process(&binary,&binary_hash,vec!["ready".into()],json!({}),b"1\n")],
        "invocation_error":null,
    });
    let mut proof_argv = vec![json!("/mock/verus/verus")];
    proof_argv.extend(args.as_array().unwrap().iter().cloned());
    let proof = json!({"op":"bind-operation-output","state":"passed","operation":"proof","original":{
        "operation":"proof","argv":proof_argv,"stdout":serde_json::to_vec(&report).unwrap(),
        "exit":0,"failed":false,"dependency":{"Ok":dependency(&library,proof_source,proof_bytes)},
        "artifact":{"Ok":observed_library}
    }});
    let request_path = format!("{state}/linked-decision.json");
    let opening = [
        json!({"mode":"scoped","config":null,"base":null,"candidate":candidate}),
        json!({"op":"tree-entries","endpoint":"candidate","retain_output_modes":true}),
        json!({
            "op":"prepare-output-binding","registry":{"files":[{
                "path":proof_source,"owner":"runner","surface":"product",
                "verification":{"role":"program","roots":[{"path":proof_source,"operation":"proof"}]}
            }]},"methods":[
                {"operation":"proof","argv":args,"output_contract":{"version":"version","commit":"commit"},
                 "output_limit_bytes":16384},
                {"operation":"caller","argv":["compiler-output-v1","run-linked",request_path],
                 "output_limit_bytes":16384,"linked":{
                    "proof":"proof","crate_name":"decision","state_directory":state,
                    "link_source":link_source,"caller_source":caller_source,"caller_inputs":[],"caller_args":[],
                    "linker":{"path":linker,"sha256":link_hash},"caller":{"path":python,"sha256":python_hash},
                    "verus_support_directory":support
                 }}
            ]
        }),
    ];
    let check = |receipt: Option<&Value>, include_proof: bool| {
        let original = receipt.map(|r| json!({
            "operation":"caller","argv":["/mock/chrono-harness","compiler-output-v1","run-linked",request_path],
            "stdout":serde_json::to_vec(r).unwrap(),"exit":0,"failed":false
        }));
        let query = json!({"op":"bind-operation-output","state":"passed","operation":"caller","original":original});
        let frames: Vec<u8> = opening
            .iter()
            .chain(include_proof.then_some(&proof))
            .chain([&query])
            .flat_map(|frame| {
                let mut bytes = serde_json::to_vec(frame).unwrap();
                bytes.push(b'\n');
                bytes
            })
            .collect();
        let mut output = Vec::new();
        chrono_harness::git_facts_session::serve(&root, frames.as_slice(), &mut output).unwrap();
        let mut rows: Vec<Result<Value, String>> = serde_json::Deserializer::from_slice(&output)
            .into_iter()
            .collect::<Result<_, _>>()
            .unwrap();
        let result = rows.pop().unwrap();
        assert!(rows.iter().all(Result::is_ok), "{rows:?}");
        result
    };

    assert_eq!(check(Some(&receipt), true), Ok(Value::Null));
    assert!(
        check(None, true)
            .unwrap_err()
            .contains("missing original caller")
    );
    assert!(
        check(Some(&receipt), false)
            .unwrap_err()
            .contains("no admitted library")
    );

    for (pointer, replacement, message) in [
        ("/invocations", json!([]), "did not invoke"),
        (
            "/invocations/0/sha256",
            json!(sha256(b"replacement")),
            "registered launch",
        ),
        (
            "/library/path",
            json!(b"state/previous/libdecision.rlib"),
            "stale or mismatched",
        ),
        ("/candidate", json!("b".repeat(40)), "stale or mismatched"),
        (
            "/dependency",
            json!(dependency(&program, link_source, b"stale")),
            "link compiler dependencies",
        ),
        (
            "/caller_sources/0/sha256",
            json!(sha256(b"other caller")),
            "caller source",
        ),
    ] {
        let mut changed = receipt.clone();
        *changed.pointer_mut(pointer).unwrap() = replacement;
        let error = check(Some(&changed), true).unwrap_err();
        assert!(
            error.starts_with("E_LINKED_ARTIFACT:") && error.contains(message),
            "{error}"
        );
    }
}
