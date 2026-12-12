//! Host contract for the deployed runner self-check workflow.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "../../../.chrono-harness/runner-check/src/policy.rs"]
mod checkout_policy;

#[cfg(not(verus_keep_ghost))]
#[path = "support/cargo_archive_case.rs"]
mod cargo_archive_case;

verus! {
fn deployed_workflow() -> &'static str { include_str!("../../../.github/workflows/check.yml") }

// The type-level lengths let strict Verus bind binary inputs through rustc dep-info.
fn byte_count<const BYTES: usize>() -> (size: usize)
    ensures size == BYTES,
{ BYTES }

fn deployed_cargo_sizes() -> [usize; 10] {
    [
        byte_count::<{ include_bytes!("../../../check.sh").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/runner-check/sources.json").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/maintenance/chrono-native-maintain-macos-aarch64").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/maintenance/chrono-native-maintain-linux-x86_64").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/runner-check/bin/macos-aarch64").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/runner-check/bin/linux-x86_64").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/runner-check/bin/linux-aarch64").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/native-commands/bin/macos-aarch64").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/native-commands/bin/linux-x86_64").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/native-commands/bin/linux-aarch64").len() }>(),
    ]
}

// The OS and process adapters execute natively. Keep their exact compiler inputs
// alongside the shared decision functions and the native command-boundary tests.
fn checkout_sources() -> [usize; 14] {
    [
        byte_count::<{ include_bytes!("../../../.chrono-harness/runner-check/src/main.rs").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/runner-check/src/github.rs").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/runner-check/src/native.rs").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/runner-check/src/roots.rs").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/runner-check/src/policy.rs").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/native-check.py").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/native-check.sh").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/test-native-check.py").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/runner-check/src/legacy.rs").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/native-commands/src/main.rs").len() }>(),
        byte_count::<{ include_bytes!("../../../.chrono-harness/native-commands/src/cases.rs").len() }>(),
        byte_count::<{ include_bytes!("../../../crates/runner-tests/tests/support/cargo_archive_case.rs").len() }>(),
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
        || (index == 1 && digest@ == "f6dd3c053f336068a22b42188d319850cd8d9c7125c313adfe87409b9d5398e2"@)
        || (index == 2 && digest@ == "69b87b313d737103ef268ab02945da283797cf81504586990902041bdf96b106"@)
        || (index == 3 && digest@ == "1646602eecb49349d36163bf98c02f237d5972ac799d7873b83b98232b6abe60"@)
        || (index == 4 && digest@ == "bdd994ae3d36cd75571cf561f214ae9b0b22d478e954730ce285fb24d97b8f84"@)
        || (index == 5 && digest@ == "21cd965ec1cea9a35c613ccf97a89416fa42f18cb4740da3b5ba8b4e3ecdef37"@)
        || (index == 6 && digest@ == "d4a410b2ec3c1a86cf15141e1d507b9675af9f47d36f7529ae847bf5265750d4"@)
        || (index == 7 && digest@ == "c6357be7816f6d5cc0d93b9c5214a2bf3daf04a11ddf6da0574b40953bfedb88"@)
        || (index == 8 && digest@ == "d5c14466b7dbba522e266eb6a98f4f4867532ecb8a945b97c96873eae6e3baf6"@)
        || (index == 9 && digest@ == "7e87a7f85c93b1e625cbb1f3747bd114336727afa7efa03e0c906656f756f2ee"@)),
{
    match index {
        0 => *digest == "ba3218d1cb5d4c6dddbd6ea25568e163b52cf95fb4bb602685b35541cdfea6c1".to_string(),
        1 => *digest == "f6dd3c053f336068a22b42188d319850cd8d9c7125c313adfe87409b9d5398e2".to_string(),
        2 => *digest == "69b87b313d737103ef268ab02945da283797cf81504586990902041bdf96b106".to_string(),
        3 => *digest == "1646602eecb49349d36163bf98c02f237d5972ac799d7873b83b98232b6abe60".to_string(),
        4 => *digest == "bdd994ae3d36cd75571cf561f214ae9b0b22d478e954730ce285fb24d97b8f84".to_string(),
        5 => *digest == "21cd965ec1cea9a35c613ccf97a89416fa42f18cb4740da3b5ba8b4e3ecdef37".to_string(),
        6 => *digest == "d4a410b2ec3c1a86cf15141e1d507b9675af9f47d36f7529ae847bf5265750d4".to_string(),
        7 => *digest == "c6357be7816f6d5cc0d93b9c5214a2bf3daf04a11ddf6da0574b40953bfedb88".to_string(),
        8 => *digest == "d5c14466b7dbba522e266eb6a98f4f4867532ecb8a945b97c96873eae6e3baf6".to_string(),
        9 => *digest == "7e87a7f85c93b1e625cbb1f3747bd114336727afa7efa03e0c906656f756f2ee".to_string(),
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
    ensures matches == (digest@ == "ee656018eb528b1246f7819954766e5693233d5d9bf79cf245ae6009df11734d"@),
{
    *digest == "ee656018eb528b1246f7819954766e5693233d5d9bf79cf245ae6009df11734d".to_string()
}
}

#[cfg(not(verus_keep_ghost))]
fn deployed_cargo_adapters() -> [&'static [u8]; 10] {
    [
        include_bytes!("../../../check.sh"),
        include_bytes!("../../../.chrono-harness/runner-check/sources.json"),
        include_bytes!("../../../.chrono-harness/maintenance/chrono-native-maintain-macos-aarch64"),
        include_bytes!("../../../.chrono-harness/maintenance/chrono-native-maintain-linux-x86_64"),
        include_bytes!("../../../.chrono-harness/runner-check/bin/macos-aarch64"),
        include_bytes!("../../../.chrono-harness/runner-check/bin/linux-x86_64"),
        include_bytes!("../../../.chrono-harness/runner-check/bin/linux-aarch64"),
        include_bytes!("../../../.chrono-harness/native-commands/bin/macos-aarch64"),
        include_bytes!("../../../.chrono-harness/native-commands/bin/linux-x86_64"),
        include_bytes!("../../../.chrono-harness/native-commands/bin/linux-aarch64"),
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
        super::cargo_archive_case::packs_original_compiler_stream_after_all_roots_pass();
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
            ("mise_env: test-git-pair", "mise_env: default"),
            ("http:verus http:chrono-test-git-pair", "http:verus"),
            ("--github-job check", "--github-job release-build"),
            ("steps.released-runner.outputs.executable", "github.sha"),
            ("github.event.pull_request.head.sha", "github.sha"),
            ("github.event.before", "github.sha"),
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
