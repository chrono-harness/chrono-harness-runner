//! Host contract for the deployed runner self-check workflow.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "../../../.chrono-harness/runner-check/src/policy.rs"]
mod checkout_policy;

verus! {
fn deployed_workflow() -> &'static str { include_str!("../../../.github/workflows/check.yml") }

// The type-level lengths let strict Verus bind binary inputs through rustc dep-info.
fn byte_count<const BYTES: usize>() -> (size: usize)
    ensures size == BYTES,
{ BYTES }

fn deployed_cargo_sizes() -> [usize; 7] {
    [
        byte_count::<{ include_bytes!("../../../check.sh").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/runner-check/sources.json").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/maintenance/chrono-native-maintain-macos-aarch64").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/maintenance/chrono-native-maintain-linux-x86_64").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/runner-check/bin/macos-aarch64").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/runner-check/bin/linux-x86_64").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/runner-check/bin/linux-aarch64").len() }>(),
    ]
}

// The OS and process adapters execute natively. Keep their exact compiler inputs
// alongside the shared decision functions and the native command-boundary tests.
fn checkout_sources() -> [usize; 6] {
    [
        byte_count::<{ include_bytes!("../../../.chrono-harness/runner-check/src/main.rs").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/runner-check/src/native.rs").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/runner-check/src/roots.rs").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/runner-check/src/policy.rs").len() }>(),
        byte_count::<{ include_bytes!("../../../crates/runner-tests/tests/runner_check.rs").len() }>(),
        byte_count::<{ include_bytes!("../../../crates/runner-tests/tests/support/native_check_command.rs").len() }>(),
    ]
}

#[cfg(verus_keep_ghost)]
fn a_single_unknown_argument_does_not_start_the_native_pipeline(first: &str)
    requires first@ != "--native"@, first@ != "--maintain"@,
{
    let kind = checkout_policy::invocation(1, first, "");
    assert(kind is Usage);
}

fn matches_cargo_adapter(index: usize, digest: &String) -> (accepted: bool)
    ensures accepted == ((index == 0 && digest@ == "ba3218d1cb5d4c6dddbd6ea25568e163b52cf95fb4bb602685b35541cdfea6c1"@)
        || (index == 1 && digest@ == "57ae0e82e1d2217ae2cbf177f61a779334c42c3d91e4efea07e4d3da4e716a9e"@)
        || (index == 2 && digest@ == "69b87b313d737103ef268ab02945da283797cf81504586990902041bdf96b106"@)
        || (index == 3 && digest@ == "1646602eecb49349d36163bf98c02f237d5972ac799d7873b83b98232b6abe60"@)
        || (index == 4 && digest@ == "76af9e9c596a3e285aabcac6afc2cae1ffe9cd2d5e270d25c60db762714de452"@)
        || (index == 5 && digest@ == "df204bf6a6fef9503f3ed67fdb60027cdd15cb6c8e0875770429bf39406a0569"@)
        || (index == 6 && digest@ == "a3df70f23c87f358959bbf21d3d2166c9e5f05cec6f1fec295a5d16cd20df0b2"@)),
{
    match index {
        0 => *digest == "ba3218d1cb5d4c6dddbd6ea25568e163b52cf95fb4bb602685b35541cdfea6c1".to_string(),
        1 => *digest == "57ae0e82e1d2217ae2cbf177f61a779334c42c3d91e4efea07e4d3da4e716a9e".to_string(),
        2 => *digest == "69b87b313d737103ef268ab02945da283797cf81504586990902041bdf96b106".to_string(),
        3 => *digest == "1646602eecb49349d36163bf98c02f237d5972ac799d7873b83b98232b6abe60".to_string(),
        4 => *digest == "76af9e9c596a3e285aabcac6afc2cae1ffe9cd2d5e270d25c60db762714de452".to_string(),
        5 => *digest == "df204bf6a6fef9503f3ed67fdb60027cdd15cb6c8e0875770429bf39406a0569".to_string(),
        6 => *digest == "a3df70f23c87f358959bbf21d3d2166c9e5f05cec6f1fec295a5d16cd20df0b2".to_string(),
        _ => false,
    }
}

fn is_hex(byte: u8) -> (valid: bool)
    ensures valid == ((48 <= byte <= 57) || (97 <= byte <= 102)),
{
    (48u8 <= byte && byte <= 57u8) || (97u8 <= byte && byte <= 102u8)
}

fn full_commit(pin: &[u8]) -> (valid: bool)
    ensures valid == (pin.len() == 40
        && (forall|i: int| 0 <= i < pin.len() ==> (48 <= #[trigger] pin@[i] <= 57 || 97 <= pin@[i] <= 102))
        && (exists|i: int| 0 <= i < pin.len() && #[trigger] pin@[i] != 48)),
{
    if pin.len() != 40 { return false; }
    let mut i = 0usize;
    let mut nonzero = false;
    while i < pin.len()
        invariant i <= pin.len(), pin.len() == 40,
            forall|j: int| 0 <= j < i ==> (48 <= #[trigger] pin@[j] <= 57 || 97 <= pin@[j] <= 102),
            nonzero == (exists|j: int| 0 <= j < i && #[trigger] pin@[j] != 48),
        decreases pin.len() - i,
    {
        if !is_hex(pin[i]) { return false; }
        nonzero = nonzero || pin[i] != 48u8;
        i += 1;
    }
    nonzero
}

// SHA-256 of the reviewed YAML and shell with each action's commit replaced by @COMMIT.
fn matches_deployed_contract(digest: &String) -> (matches: bool)
    ensures matches == (digest@ == "c0c7978ecd6148b3f87373cd23ba27e232b6ef26ef61536ef7b0b1d4cd3f0eb7"@),
{
    *digest == "c0c7978ecd6148b3f87373cd23ba27e232b6ef26ef61536ef7b0b1d4cd3f0eb7".to_string()
}
}

#[cfg(not(verus_keep_ghost))]
fn deployed_cargo_adapters() -> [&'static [u8]; 7] {
    [
        include_bytes!("../../../check.sh"),
        include_bytes!("../../../.chrono-harness/runner-check/sources.json"),
        include_bytes!("../../../.chrono-harness/maintenance/chrono-native-maintain-macos-aarch64"),
        include_bytes!("../../../.chrono-harness/maintenance/chrono-native-maintain-linux-x86_64"),
        include_bytes!("../../../.chrono-harness/runner-check/bin/macos-aarch64"),
        include_bytes!("../../../.chrono-harness/runner-check/bin/linux-x86_64"),
        include_bytes!("../../../.chrono-harness/runner-check/bin/linux-aarch64"),
    ]
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::*;
    use sha2::{Digest, Sha256};

    fn accepts(workflow: &str) -> bool {
        let mut hash = Sha256::new();
        for line in workflow.split_inclusive('\n') {
            if let Some(reference) = line.strip_prefix("      - uses: ") {
                let Some((name, pin)) = reference.trim_end_matches('\n').split_once('@') else {
                    return false;
                };
                if !line.ends_with('\n') || !full_commit(pin.as_bytes()) {
                    return false;
                }
                hash.update(b"      - uses: ");
                hash.update(name.as_bytes());
                hash.update(b"@COMMIT\n");
            } else {
                hash.update(line.as_bytes());
            }
        }
        let digest = hash
            .finalize()
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect();
        matches_deployed_contract(&digest)
    }

    #[test]
    fn cargo_operation_uses_its_reviewed_collectors_in_order() {
        assert!(checkout_sources().iter().all(|bytes| *bytes > 0));
        let adapters = deployed_cargo_adapters();
        assert_eq!(deployed_cargo_sizes(), adapters.map(|bytes| bytes.len()));
        let digests: Vec<_> = adapters
            .iter()
            .map(|bytes| chrono_harness::sha256(bytes))
            .collect();
        for (i, digest) in digests.iter().enumerate() {
            assert!(matches_cargo_adapter(i, digest));
            assert!(!matches_cargo_adapter((i + 1) % digests.len(), digest));
        }
    }

    #[test]
    fn packs_original_compiler_stream_after_all_roots_pass() {
        use chrono_harness::route_evidence::pack_cargo_roots;
        use serde_json::{Value, json};
        use std::fs;

        let directory = tempfile::tempdir().unwrap();
        let cwd = fs::canonicalize(directory.path()).unwrap();
        let stream = b"compiler original\n";
        let receipt = cwd.join("receipt.json");
        let records = cwd.join("roots.jsonl");
        fs::write(cwd.join("stdout"), stream).unwrap();
        let process = json!({"cwd":cwd,"stdout":{"path":"stdout","size":stream.len(),"sha256":chrono_harness::sha256(stream)}});
        let original = serde_json::to_vec(&json!({"process":process})).unwrap();
        fs::write(&receipt, &original).unwrap();
        let reference = json!({"path":receipt,"length":original.len(),"sha256":chrono_harness::sha256(&original)});
        let write_rows = |rows: &[(&str, &Value)]| {
            let lines: Vec<_> = rows
                .iter()
                .map(|(path, id)| {
                    json!({"receipt":id,"target":{"source":cwd.join(path)}}).to_string()
                })
                .collect();
            fs::write(&records, lines.join("\n") + "\n").unwrap();
        };
        let invoke = |names: &[&str]| {
            let selection: Vec<_> = names.iter().map(|s| (*s).to_owned()).collect();
            let mut bytes = Vec::new();
            let status = pack_cargo_roots(&records, &selection, &mut bytes);
            if status.is_err() {
                assert!(
                    bytes.is_empty(),
                    "failed collections must not publish an archive"
                );
            }
            status.map(|_| bytes)
        };
        write_rows(&[("tests.rs", &reference), ("main.rs", &reference)]);
        let bytes = invoke(&["main.rs", "tests.rs"]).unwrap();
        assert_eq!(bytes.last(), Some(&b'\n'));
        let archive: Value = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(archive["receipt"]["process"], process);
        assert_eq!(
            archive["roots"],
            json!([
                {"path":"main.rs","original":{"target":{"source":cwd.join("main.rs")}}},
                {"path":"tests.rs","original":{"target":{"source":cwd.join("tests.rs")}}}
            ])
        );
        assert_eq!(
            archive["cargo_stdout_zlib_hex"],
            json!({
                "hex":"789c4bcecf2dc8cc492d52c82fca4ccfcc4bcce10200446d06db",
                "length":26,"sha256":"bcd5fdfbcb6549362a37b5bb9fad75eeaee88688d5a75463a88ed87deedfc146"
            })
        );
        // The stream itself is addressed by bytes. Preserve collector field order
        // and the compact ASCII JSON encoding for Unicode checkout paths.
        let unicode_source = serde_json::to_string(&cwd.join("té🫒.rs")).unwrap();
        fs::write(
            &records,
            format!(r#"{{"target":{{"source":{unicode_source}}},"receipt":{reference},"dep_info":{{}}}}"#),
        ).unwrap();
        let wire = String::from_utf8(invoke(&["té🫒.rs"]).unwrap()).unwrap();
        assert!(
            wire.contains(r#""path":"t\u00e9\ud83e\uded2.rs","original":{"target":{"source":"#)
        );
        assert!(wire.contains(r#"t\u00e9\ud83e\uded2.rs"},"dep_info":{}"#));
        write_rows(&[("tests.rs", &reference), ("main.rs", &reference)]);

        let selection_error = "Cargo proof root selection differs from its registration";
        assert_eq!(invoke(&["main.rs"]).unwrap_err(), selection_error);
        assert_eq!(
            invoke(&["main.rs", "absent.rs"]).unwrap_err(),
            selection_error
        );
        assert_eq!(
            invoke(&["main.rs", "main.rs"]).unwrap_err(),
            selection_error
        );
        write_rows(&[("main.rs", &reference), ("main.rs", &reference)]);
        assert_eq!(
            invoke(&["main.rs"]).unwrap_err(),
            "duplicate collected Cargo source root"
        );
        let mut other = reference.clone();
        other["length"] = json!(0);
        write_rows(&[("main.rs", &reference), ("tests.rs", &other)]);
        assert_eq!(
            invoke(&["main.rs", "tests.rs"]).unwrap_err(),
            "Cargo proof roots were collected from different builds"
        );
        write_rows(&[("main.rs", &reference)]);
        fs::write(cwd.join("stdout"), b"changed").unwrap();
        assert_eq!(
            invoke(&["main.rs"]).unwrap_err(),
            "Cargo compiler stdout changed after collection"
        );
        fs::write(receipt, b"{}").unwrap();
        assert_eq!(
            invoke(&["main.rs"]).unwrap_err(),
            "Cargo build receipt changed after collection"
        );
    }

    #[test]
    fn deployed_workflow_allows_only_full_commits_on_its_selected_actions() {
        let workflow = deployed_workflow();
        assert!(accepts(workflow));
        for line in workflow
            .lines()
            .filter(|line| line.starts_with("      - uses: "))
        {
            let (source, _) = line.split_once('@').unwrap();
            for (pin, expected) in [
                ("0123456789abcdef0123456789abcdef01234567", true),
                ("0123456", false),
                ("v4", false),
                ("0000000000000000000000000000000000000000", false),
                ("g123456789abcdef0123456789abcdef01234567", false),
            ] {
                assert_eq!(
                    accepts(&workflow.replacen(line, &format!("{source}@{pin}"), 1)),
                    expected
                );
            }
        }
        assert!(!accepts(
            &workflow.replace("actions/checkout@", "other/checkout@")
        ));
    }

    #[test]
    fn deployed_workflow_binds_event_revisions_check_order_and_receipts() {
        let workflow = deployed_workflow();
        for (before, after) in [
            ("candidate=$(git rev-parse HEAD)", "candidate=$PR_HEAD"),
            ("base=$(git rev-parse HEAD^1)", "base=$PR_HEAD"),
            ("test \"$(git rev-parse HEAD^2)\" = \"$PR_HEAD\"", "true"),
            ("base=$BEFORE", "base=HEAD~1"),
            (
                "check_change \"$released\"",
                "check_change \"$target/debug/chrono-harness\"",
            ),
            (
                ".response.status == \"passed\" and",
                ".response.status == \"failed\" or",
            ),
            (".id == \"runner.verify\"", ".id == \"different\""),
            ("check_change \"$target/debug/chrono-harness\"", "true"),
            ("! git diff --quiet", "git diff --quiet"),
            (
                ".id == \"verify.sealed-member\"",
                ".id == \"different-proof\"",
            ),
            (
                "failure() || env.RUNNER_CHECK_RECEIPTS",
                "success() || env.RUNNER_CHECK_RECEIPTS",
            ),
            (
                "            .chrono-harness/state/*.operation-*/stderr\n",
                "",
            ),
        ] {
            let changed = workflow.replacen(before, after, 1);
            assert_ne!(changed, workflow, "{before}");
            assert!(!accepts(&changed), "{before}");
        }
    }
}
