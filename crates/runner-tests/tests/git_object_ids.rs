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
use checkout::{git_facts_session, identifiers, initial};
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

fn checkout_rejects_stale_or_undeclared_children_without_reading() {
    let never = || -> Result<bool,u8> requires false, { panic!() };
    let absent = checkout::declared_link(false, never);
    assert(absent == Ok::<bool,u8>(false));
    let fail = || -> (out: Result<bool,u8>) ensures out == Err::<bool,u8>(5), { Err(5) };
    let error = checkout::declared_link(true, fail);
    assert(error == Err::<bool,u8>(5));
    let skip = || -> Result<bool,u8> requires false, { panic!() };
    let dirty = checkout::child_clean(1, skip);
    assert(dirty == Ok::<bool,u8>(false));
    let missing = checkout::child_metadata(true, Err((true, 1u8)));
    assert(missing matches Ok(checkout::Child::CheckEmpty));
    let regular = checkout::child_metadata::<u8>(false, Ok((true,false)));
    assert(regular matches Ok(checkout::Child::Reject));
    let bad = checkout::child_metadata(false, Err((false, 4u8)));
    assert(bad == Err::<checkout::Child,u8>(4));
}

fn initial_limits_and_report_integrity(recorded: &String) {
    let upper = initial::profile_limits("p", "p", true, 1, 67108864);
    let over = initial::profile_limits("p", "p", true, 1, 67108865);
    let none = initial::profile_limits("p", "p", true, 0, 1);
    assert(upper && !over && !none);
    let skip = || -> Result<String,u8> requires false, { panic!() };
    let invalid = initial::initial_identity(false, recorded, skip);
    assert(invalid == Ok::<bool,u8>(false));
    let read = || -> (out: Result<Vec<u8>,String>)
        ensures out is Ok && out->Ok_0.len() == 1 && out->Ok_0@[0] == 9, { Ok(vec![9u8]) };
    let write = || -> Result<(),String> requires false, { panic!() };
    let expected = [8u8];
    let conflict = initial::publish_once(true, expected.as_slice(), read, write);
    assert(conflict.is_err());
}

fn checked_snapshot_stops_at_first_error() {
    use git_facts_session::*;
    let head = || -> (out: Result<(),u8>) ensures out == Err::<(),u8>(7), { Err(7) };
    let config = || -> Result<(),u8> requires false, { panic!() };
    let registry = || -> Result<u8,u8> requires false, { panic!() };
    let result = snapshot_read(true, head, config, registry);
    assert(result == Err::<u8,u8>(7));
    let base = endpoint_commit(None, "head", true);
    assert(base.is_err());
    let history = session_allowed(false, Access::Commit);
    let configured = session_allowed(false, Access::Configured);
    assert(history && !configured);
    let denied = retain_modes(true, false);
    assert(denied.is_err());
    let missing = output_sources::<u8,u8>(None, None);
    assert(missing == Err::<(u8,u8),&str>("E_PROTOCOL: no registered CI output binding"));
    let shallow = fetch_args("oid", true);
    let full = fetch_args("oid", false);
    assert(shallow.len() == 6 && full.len() == 4);
}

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
fn checkout_requires_declared_gitlink_and_clean_fixed_child() {
    use chrono_harness::facts::{changes_with_gitlinks, parse_tree};
    use serde_json::Value;
    use std::fs;
    let fixture: Value =
        serde_json::from_slice(include_bytes!("fixtures/git-command.json")).unwrap();
    let data = &fixture["gitlink"];
    let root = tempfile::tempdir().unwrap();
    let root = root.path().canonicalize().unwrap();
    let path = "vendor/module";
    let child = root.join(path);
    fs::create_dir_all(&child).unwrap();
    fs::write(root.join(".gitmodules"), data["modules"].as_str().unwrap()).unwrap();
    let module_oid = data["module_oid"].as_str().unwrap();
    let child_oid = data["child"].as_str().unwrap();
    let file_oid = data["file_oid"].as_str().unwrap();
    let tree = parse_tree(
        format!("100644 blob {module_oid}\t.gitmodules\x00160000 commit {child_oid}\t{path}\0")
            .as_bytes(),
    )
    .unwrap();
    let observe = |declaration: &Value, index_oid: &str, head: &str| {
        let index = format!("100644 {module_oid} 0\t.gitmodules\x00160000 {index_oid} 0\t{path}\0");
        changes_with_gitlinks(&root, &tree, index.as_bytes(), |args| {
            let output = match args {
                ["config", "--no-includes", "--null", "--blob", id, "--list"]
                    if *id == module_oid =>
                {
                    declaration.as_str().unwrap().to_string()
                }
                [
                    "-C",
                    "vendor/module",
                    "rev-parse",
                    "--show-toplevel",
                    "HEAD^{commit}",
                ] => format!("{}\n{head}\n", child.display()),
                ["-C", "vendor/module", "ls-files", "-v", "--stage", "-z"] => {
                    format!("H 100644 {file_oid} 0\tpayload\0")
                }
                ["-C", "vendor/module", "ls-tree", "-rz", "--full-tree", id]
                    if *id == child_oid =>
                {
                    format!("100644 blob {file_oid}\tpayload\0")
                }
                ["-C", "vendor/module", "ls-files", "--others", "-z"] => String::new(),
                _ => panic!("unexpected Git call {args:?}"),
            };
            Ok(output.into_bytes())
        })
        .unwrap()
    };
    let declared = &data["declared"];
    let other = data["changed_child"].as_str().unwrap();
    assert!(observe(declared, child_oid, child_oid).is_empty());
    assert_eq!(
        observe(&data["other_declaration"], child_oid, child_oid),
        [path]
    );
    assert_eq!(observe(declared, other, child_oid), [path]);
    let changed = format!("100644 {module_oid} 0\t.gitmodules\x00160000 {other} 0\t{path}\0");
    assert_eq!(
        changes_with_gitlinks(&root, &tree, changed.as_bytes(), |_| panic!(
            "index mismatch must skip Git"
        ))
        .unwrap(),
        [path]
    );
    let index = format!("100644 {module_oid} 0\t.gitmodules\x00160000 {child_oid} 0\t{path}\0");
    let duplicate = changes_with_gitlinks(&root, &tree, index.as_bytes(), |args| {
        assert_eq!(
            args,
            [
                "config",
                "--no-includes",
                "--null",
                "--blob",
                module_oid,
                "--list"
            ]
        );
        Ok(declared.as_str().unwrap().repeat(2).into_bytes())
    })
    .unwrap_err();
    assert!(duplicate.contains("duplicate .gitmodules path declaration"));
    fs::create_dir(child.join(".git")).unwrap();
    fs::write(
        child.join("payload"),
        data["file_contents"].as_str().unwrap(),
    )
    .unwrap();
    assert!(observe(declared, child_oid, child_oid).is_empty());
    assert_eq!(observe(declared, child_oid, other), [path]);
    fs::write(child.join("payload"), b"dirty child").unwrap();
    assert_eq!(observe(declared, child_oid, child_oid), [path]);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn reachable_difference_counts_one_fixed_git_range() {
    use chrono_harness::git_facts_session::reachable_difference_count;
    for width in [40, 64] {
        let include = "a".repeat(width);
        let exclude = "b".repeat(width);
        for (output, count) in [
            (b"0\n".as_slice(), 0),
            (b"1723\n", 1723),
            (b"18446744073709551615\n", u64::MAX),
        ] {
            let result = reachable_difference_count(&include, &exclude, |args| {
                assert_eq!(args, ["rev-list", "--count", &include, "--not", &exclude]);
                Ok(output.to_vec())
            });
            assert_eq!(result, Ok(count));
        }
        for output in [
            b"".as_slice(),
            b"1",
            b"+1\n",
            b"1\n2\n",
            b"-1\n",
            b"1\r\n",
            b"\n",
            b"18446744073709551616\n",
        ] {
            assert!(
                reachable_difference_count(&include, &exclude, |_| Ok(output.to_vec())).is_err()
            );
        }
        let error =
            reachable_difference_count(&include, &exclude, |_| Err("cannot read commit".into()));
        assert_eq!(error, Err("cannot read commit".into()));
        for (first, second) in [(include.as_str(), "HEAD"), ("--all", exclude.as_str())] {
            assert!(
                reachable_difference_count(first, second, |_| panic!("Git received a non-OID"))
                    .is_err()
            );
        }
    }
}
