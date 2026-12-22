//! Independent checks of this host's installed actions and task sequence.
#[cfg(not(verus_keep_ghost))]
use super::deployed::*;
use super::*;

#[cfg(not(verus_keep_ghost))]
#[test]
fn deployed_tool_installer_matches_the_selected_template() {
    use sha2::{Digest, Sha256};
    let timer = Sha256::digest(deployed_maintenance().as_bytes())
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect::<String>();
    assert!(
        maintenance_digest_matches(&timer),
        "setup-maintenance.sh differs from the selected template"
    );
    let digest = Sha256::digest(deployed_tool_installer().as_bytes())
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect::<String>();
    assert!(
        installer_digest_matches(&digest),
        "the launcher, request or mise receipt reader differs from the selected host installation"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn release_verifier_requires_one_pinned_revision() {
    let (_, workflow) = deployed_roadmap();
    let prefix = "        uses: chrono-harness/chrono-harness-host-release@";
    let original = workflow
        .lines()
        .find_map(|line| line.strip_prefix(prefix))
        .unwrap();
    let alternative = if original.starts_with('a') {
        "b".repeat(40)
    } else {
        "a".repeat(40)
    };
    let fixed = workflow.replace(original, &"c".repeat(40));
    let all = workflow.replace(original, &alternative);
    assert_eq!(
        pinned_release_verifier(&fixed),
        pinned_release_verifier(&all)
    );
    let one = fixed.replacen(&"c".repeat(40), &alternative, 1);
    assert!(pinned_release_verifier(&one).is_none());
    assert!(pinned_release_verifier(&workflow.replace(original, "stable")).is_none());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn locked_roadmap_rejects_changes_to_its_deployment_contract() {
    let (script, workflow) = deployed_roadmap();
    let script_hash = roadmap_digest(script);
    let lock = deployed_roadmap_lock();
    let accepted = |candidate: &str, lock: &str| {
        roadmap_structure(candidate, lock)
            .is_some_and(|structure| roadmap_matches(&script_hash, &roadmap_digest(&structure)))
    };
    for (expected, changed) in [
        ("actions/checkout@", "other/checkout@"),
        ("contents: read", "contents: write"),
        ("    steps:\n", "    steps:\n      - run: echo extra\n"),
        ("releaseIssue(github, context)", "other(github, context)"),
    ] {
        let edit = workflow.replacen(expected, changed, 1);
        assert_ne!(edit, workflow);
        assert!(!accepted(&edit, lock));
    }
    for expected in [
        ".github/workflows/issue-roadmap.yml",
        "197814629",
        "205262760",
        "1467658410",
    ] {
        let edit = lock.replace(expected, "absent");
        assert_ne!(edit, lock);
        assert!(!accepted(workflow, &edit));
    }
    assert!(!accepted(workflow, ""));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn deployed_roadmap_matches_the_selected_template() {
    let (script, workflow) = deployed_roadmap();
    let script_hash = roadmap_digest(script);
    let structure = roadmap_structure(workflow, deployed_roadmap_lock())
        .expect("the roadmap action references must belong to their GitHub workflow lock");
    let workflow_hash = roadmap_digest(&structure);
    assert!(
        roadmap_matches(&script_hash, &workflow_hash),
        "roadmap.cjs or issue-roadmap.yml differs from the selected template"
    );
    assert!(!roadmap_matches(&String::new(), &workflow_hash));
    assert!(!roadmap_matches(&script_hash, &String::new()));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn mise_installs_the_selected_tools_before_refreshing_instructions() {
    let original = mise_manifest();
    let selected = true;
    assert!(setup_matches(original, selected));
    assert!(!setup_matches(
        &original.replace(
            "sh .chrono-harness/install-tools.sh",
            "sh .chrono-harness/install-tools.sh --dry-run"
        ),
        selected
    ));
    assert!(!setup_matches(
        &original.replace(
            "[tasks.harness-setup]",
            "[tasks.harness-setup]\ndepends = ['other']"
        ),
        selected
    ));
    let install_only = "[tools]\n[tasks.harness-setup]\nrun = ['sh .chrono-harness/install-tools.sh', 'sh .chrono-harness/setup-maintenance.sh']";
    assert!(setup_matches(install_only, false));
    assert!(!setup_matches(install_only, true));
    assert!(!setup_matches(
        &install_only.replace(", 'sh .chrono-harness/setup-maintenance.sh'", ""),
        false
    ));
    let reverse = "[tools.'http:chrono-instructions']\n[tasks.harness-setup]\nrun=['mise exec -- chrono-instructions sync-rules --host-root .','sh .chrono-harness/install-tools.sh']";
    assert!(!setup_matches(reverse, true));
    let extra = "[tools]\n[tasks.harness-setup]\nrun = ['sh .chrono-harness/install-tools.sh', 'another-command']";
    assert!(!setup_matches(extra, false));
}

#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

verus! {
#[cfg_attr(not(verus_keep_ghost), test)]
fn a_duplicate_after_an_exact_match_is_still_rejected() {
    let target = "actions/checkout";
    let one = [(target, true), ("unrelated", false)];
    let two = [(target, true), ("unrelated", false), (target, true)];
    let selected = unique_source(&one, target);
    let duplicate = unique_source(&two, target);
    proof {
        assert(one@[0].1 && one@[0].0@ == target@);
        assert forall|i: int| 0 <= i < one@.len() && #[trigger] one@[i].1 implies i == 0 by {
            if i != 0 { assert(i == 1); }
        }
        assert(selected == Some(0usize));
        assert(two@[0].1 && two@[2].1);
        assert(duplicate is None);
    }
    if !matches!(selected, Some(0)) || duplicate.is_some() { panic!(); }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn oid_length_alone_cannot_authorize_a_commit() {
    let zero = [48u8; 40];
    let mut one = [48u8; 40];
    one[39] = 97;
    proof {
        assert(!oid(zero@));
        assert(one@[39] == 97);
        assert forall|i: int| 0 <= i < 40 implies hex_digit(#[trigger] one@[i]) by {
            if i == 39 {} else {}
        }
        assert(oid(one@));
    }
    if commit_oid(&zero) || !commit_oid(&one) { panic!(); }
    one[39] = 65;
    if commit_oid(&one) || commit_oid(&one[0..39]) { panic!(); }
}
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn action_lock_rejects_aliases_host_changes_and_stale_references() {
    use serde_yaml::Value;
    let (_, workflow) = deployed_roadmap();
    let lock: Value = serde_yaml::from_str(deployed_roadmap_lock()).unwrap();
    let key = ".github/workflows/issue-roadmap.yml";
    let checkout = lock["workflows"][key]
        .as_sequence()
        .unwrap()
        .iter()
        .filter_map(Value::as_str)
        .find(|name| name.starts_with("actions/checkout@"))
        .unwrap();
    let allowed = |value: &Value| {
        roadmap_structure(workflow, &serde_yaml::to_string(value).unwrap()).is_some()
    };
    assert!(allowed(&lock));
    for extra in [
        checkout.to_owned(),
        checkout.replace("checkout", "Checkout"),
    ] {
        let mut invalid = lock.clone();
        invalid["workflows"][key]
            .as_sequence_mut()
            .unwrap()
            .push(Value::String(extra));
        assert!(!allowed(&invalid));
    }
    for (field, value) in [
        ("hostname", Value::String("other.invalid".into())),
        ("hostname", Value::Null),
        ("ref", Value::String("different".into())),
        ("commit", Value::String(format!("sha1-{}", "0".repeat(40)))),
    ] {
        let mut invalid = lock.clone();
        invalid["dependencies"][checkout][field] = value;
        assert!(!allowed(&invalid), "{field}");
    }
    let sha = "1".repeat(40);
    let other = "2".repeat(40);
    let accepts = |commit: &str| {
        locked_action(
            RoadmapAction::Checkout,
            &sha,
            commit,
            Some(&sha),
            Some(Some("github.com")),
            44036562,
            197814629,
        )
    };
    assert!(accepts(&sha));
    assert!(!accepts(&other));
}
