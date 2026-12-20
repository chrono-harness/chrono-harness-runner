//! Exercise Cargo group admission with both the native and verified implementations.
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
#[path = "../../runner/src/verified_cargo_admission.rs"]
mod policy;
#[cfg(not(verus_keep_ghost))]
use chrono_harness::verified_cargo_admission as policy;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

verus! {

broadcast use {vstd::string::axiom_str_literal_len, vstd::string::axiom_str_literal_get_char};

fn expect(value: bool)
    requires value,
{
    if !value { panic!(); }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn cargo_marker_selects_only_the_second_argument() {
    let mut args: Vec<String> = Vec::new();
    expect(policy::cargo_roots(&args).is_none());
    args.push("--cargo-verus-roots".to_owned());
    expect(policy::cargo_roots(&args).is_none());
    args.push("--cargo-verus-root".to_owned());
    args.push("--cargo-verus-roots".to_owned());
    expect(policy::cargo_roots(&args).is_none());

    let mut method = Vec::new();
    method.push("runner".to_owned());
    method.push("--cargo-verus-roots".to_owned());
    match policy::cargo_roots(&method) {
        Some(tail) => expect(!policy::within_group_bounds(tail, 0, 10)),
        None => { panic!(); },
    }
    method.push("a.rs".to_owned());
    method.push("b.rs".to_owned());
    match policy::cargo_roots(&method) {
        Some(tail) => {
            expect(tail.len() == 2);
            expect(tail[0].as_str() == "a.rs" && tail[1].as_str() == "b.rs");
            expect(policy::within_group_bounds(tail, 10, 10));
            expect(!policy::within_group_bounds(tail, 11, 10));
        },
        None => { panic!(); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn archive_matches_all_registered_paths_in_order() {
    let mut roots = Vec::new();
    roots.push("a.rs".to_owned());
    roots.push("b.rs".to_owned());
    let mut rows = Vec::new();
    rows.push(policy::ArchiveRoot { path: "a.rs".to_owned(), original: 1u8 });
    expect(!policy::registered_order(&rows, &roots));
    rows.push(policy::ArchiveRoot { path: "b.rs".to_owned(), original: 2u8 });
    expect(policy::registered_order(&rows, &roots));
    let mut reversed = Vec::new();
    reversed.push("b.rs".to_owned());
    reversed.push("a.rs".to_owned());
    assert(rows@[0].path@ != reversed@[0]@) by {
        reveal_strlit("a.rs");
        reveal_strlit("b.rs");
        assert("a.rs"@[0] != "b.rs"@[0]);
    }
    expect(!policy::registered_order(&rows, &reversed));
    rows.push(policy::ArchiveRoot { path: "b.rs".to_owned(), original: 3u8 });
    expect(!policy::registered_order(&rows, &roots));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn original_size_must_be_present_and_bounded() {
    expect(policy::collector_size(None).is_none());
    expect(policy::collector_size(Some(0)) == Some(0));
    expect(policy::collector_size(Some(8_388_608)) == Some(8_388_608));
    expect(policy::collector_size(Some(8_388_609)).is_none());
    expect(policy::collector_size(Some(u64::MAX)).is_none());
}

}
