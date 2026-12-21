//! Independent admission examples for sealed member disposal.
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
#[path = "../../runner/src/retained_artifacts/manifest.rs"]
mod accounting;
#[cfg(verus_keep_ghost)]
use accounting::{SealError, seal_policy::*};
#[cfg(not(verus_keep_ghost))]
use chrono_harness::retained_artifacts::retention as accounting;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, vpanic as panic};

verus! {
#[cfg(verus_keep_ghost)]
fn fixture(directory:bool, bytes:u64) -> (out: Entry)
    ensures out.directory == directory, out.bytes == bytes, out.identity@ == "id"@,
        out.stamp@ == "time"@, out.path@ == "dir"@,
{
    Entry {path:"dir".to_string(),identity:"id".to_string(),stamp:"time".to_string(),
        bytes,directory,allocated_bytes:None}
}

#[cfg(verus_keep_ghost)]
fn sealed_manifest_does_not_access_the_filesystem() {
    let mut tree = Manifest { entries: Vec::new(), pending: Vec::new(), sealed:true, bytes:9 };
    let result = advance(&mut tree,"dir",1,
        |_:&str| -> Result<Entry,String> requires false, { panic!(); },
        |_:&String,_:usize| -> Result<Vec<String>,SealError> requires false, { panic!(); },
        |_:&String,_:&String| -> Result<Entry,String> requires false, { panic!(); });
    assert(result is Ok && tree.sealed && tree.entries.len() == 0 && tree.bytes == 9);
}

#[cfg(verus_keep_ghost)]
fn initial_regular_file_is_sealed_at_the_observed_size() {
    let mut tree = Manifest { entries: Vec::new(), pending: Vec::new(), sealed:false, bytes:0 };
    let result = advance(&mut tree,"file",1,
        |_:&str| -> (r:Result<Entry,String>) ensures r is Ok && !(r->Ok_0.directory) && r->Ok_0.bytes == 12,
            { Ok(fixture(false,12)) },
        |_:&String,_:usize| -> Result<Vec<String>,SealError> { Err(SealError::DirectoryCapacity) },
        |_:&String,_:&String| -> Result<Entry,String> { Err("unexpected".to_string()) });
    assert(result is Ok && tree.sealed && tree.bytes == 12);
    assert(tree.entries.len() == 1 && tree.entries@[0].bytes == 12 && tree.pending.len() == 0);
}

#[cfg(verus_keep_ghost)]
fn directory_capacity_precedes_an_invalid_name() {
    let next = |s:u8| -> (r:(u8,Option<u8>)) ensures r.1 == Some(1u8), { (s,Some(1)) };
    let invalid = |_:u8| -> (r:Result<String,String>) ensures r is Err && r->Err_0@ == "encoding"@,
        { Err("encoding".to_string()) };
    let full = snapshot(0u8,0,next,invalid);
    let bad = snapshot(0u8,1,next,invalid);
    assert(full is Err && full->Err_0 is DirectoryCapacity);
    assert(bad is Err && bad->Err_0 is Observation && bad->Err_0->Observation_0@ == "encoding"@);
}

#[cfg(verus_keep_ghost)]
fn cached_names_and_stale_observations_never_enumerate_again() {
    let mut cursor = Cursor {entry:fixture(true,0),offset:1,children:Some(vec!["a".to_string()])};
    let never = |_:&String,_:usize| -> Result<Vec<String>,SealError> requires false, { panic!(); };
    let stable = prepare(&mut cursor,Ok(fixture(true,0)),2,never);
    assert(stable is Ok && cursor.offset == 1 && cursor.children is Some);
    let mut replaced = fixture(true,0);
    replaced.identity = "other".to_string();
    let stale = prepare(&mut cursor,Ok(replaced),2,never);
    assert(stale is Err && stale->Err_0 is Observation && cursor.offset == 1);
    let mut bytes = 5u64;
    let end = visit(&mut cursor,&mut bytes,2,2,|_:&String,_:&String| -> Result<Entry,String> { Ok(fixture(false,1)) });
    assert(end is Ok && end->Ok_0 is End && bytes == 5 && cursor.offset == 1);
}

#[cfg(verus_keep_ghost)]
fn skip_full_and_overflow_keep_the_unconsumed_name() {
    let mut cursor = Cursor {entry:fixture(true,0),offset:0,children:Some(vec!["..".to_string(),"child".to_string()])};
    let mut bytes = u64::MAX;
    let file = |_:&String,_:&String| -> (r:Result<Entry,String>)
        ensures r is Ok && r->Ok_0.bytes == 1, { Ok(fixture(false,1)) };
    let skip = visit(&mut cursor,&mut bytes,1,1,file);
    assert(skip is Ok && skip->Ok_0 is Skip && cursor.offset == 1);
    let full = visit(&mut cursor,&mut bytes,1,1,file);
    assert(full is Err && full->Err_0 is TreeCapacity && cursor.offset == 1);
    let overflow = visit(&mut cursor,&mut bytes,1,2,file);
    assert(overflow is Err && overflow->Err_0 is Observation);
    assert(overflow->Err_0->Observation_0@ == "tree byte overflow"@);
    assert(cursor.offset == 1 && bytes == u64::MAX);
}

#[cfg(verus_keep_ghost)]
fn failed_child_retains_the_fresh_snapshot_and_offset() {
    let mut tree = Manifest {
        entries:vec![fixture(true,0)], sealed:false, bytes:0,
        pending:vec![Cursor {entry:fixture(true,0),offset:0,children:None}],
    };
    let result = advance(&mut tree,"dir",2,
        |_:&str| -> (r:Result<Entry,String>) ensures r is Ok && r->Ok_0.identity@ == "id"@ && r->Ok_0.stamp@ == "time"@,
            { Ok(fixture(true,0)) },
        |_:&String,_:usize| -> (r:Result<Vec<String>,SealError>)
            ensures r is Ok && r->Ok_0.len() == 1 && r->Ok_0@[0]@ == "child"@, { Ok(vec!["child".to_string()]) },
        |_:&String,_:&String| -> (r:Result<Entry,String>) ensures r is Err && r->Err_0@ == "read"@,
            { Err("read".to_string()) });
    assert(result is Err && result->Err_0 is Observation && result->Err_0->Observation_0@ == "read"@);
    assert(!tree.sealed && tree.entries.len() == 1 && tree.bytes == 0);
    assert(tree.pending.len() == 1 && tree.pending@[0].offset == 0);
    assert(tree.pending@[0].children is Some && tree.pending@[0].children->Some_0@[0]@ == "child"@);
}

#[cfg(verus_keep_ghost)]
fn special_files_and_allocation_overflow_do_not_supply_sizes() {
    let special = observed_bytes(false,false,false,8);
    let link = observed_bytes(false,false,true,8);
    let exact = allocation(2);
    let overflow = allocation(u64::MAX);
    assert(special is Err && link == Ok::<u64,String>(8u64));
    assert(exact == Some(1024u64) && overflow is None);
    let failed = validate_observed(&fixture(false,8),Err("disappeared".to_string()),true);
    assert(failed is Err && failed->Err_0@ == "disappeared"@);
}

#[cfg(verus_keep_ghost)]
fn overflow_preserves_both_byte_total_and_the_next_unconsumed_name() {
    use accounting::seal_policy::{account_child, directory_slot};
    let room = directory_slot(1, 2);
    let full = directory_slot(2, 2);
    assert(room && !full);
    let mut total = u64::MAX - 1;
    let mut offset = 3usize;
    let last = account_child(&mut total, &mut offset, 4, 1);
    assert(last is Ok && total == u64::MAX && offset == 4);
    let excess = account_child(&mut total, &mut offset, 5, 1);
    assert(excess is Err && total == u64::MAX && offset == 4);
}

#[cfg(verus_keep_ghost)]
fn directory_entries_and_capacity_are_distinct() {
    use accounting::seal_policy::{child, entry_bytes};
    let directory = entry_bytes(true, false, false, 64);
    let link = entry_bytes(false, false, true, 21);
    let special = entry_bytes(false, false, false, 1);
    assert(directory == Some(0u64) && link == Some(21u64) && special.is_none());
    let skip = child("..", 7, 7);
    let full = child("next", 7, 7);
    let admit = child("next", 6, 7);
    assert(skip is Skip && full is Full && admit is Observe);
}

/// Non-capacity failures keep their original text, including the capacity diagnostics.
#[cfg(verus_keep_ghost)]
fn overflow_requires_a_tree_and_a_local_capacity_error(message: String) {
    use accounting::SealError;
    let directory = SealError::DirectoryCapacity;
    let entries = SealError::TreeCapacity;
    let other = SealError::Observation(message);
    let ordinary_directory = directory.permits_overflow(false);
    let ordinary_entries = entries.permits_overflow(false);
    let ordinary_other = other.permits_overflow(false);
    let tree_directory = directory.permits_overflow(true);
    let tree_entries = entries.permits_overflow(true);
    let tree_other = other.permits_overflow(true);
    assert(!ordinary_directory && !ordinary_entries && !ordinary_other);
    assert(tree_directory && tree_entries && !tree_other);
    let reported_directory = directory.into_message();
    let reported_entries = entries.into_message();
    let reported_other = other.into_message();
    assert(reported_directory@ == "directory identity capacity; preserve original"@);
    assert(reported_entries@ == "tree identity manifest capacity; preserve original"@);
    assert(reported_other@ == message@);
}

/// Raw observed identities and timestamp bytes are the only inputs to eligibility.
fn sealed_member_boundaries() -> (accepted: bool)
    ensures accepted,
{
    let f: &[u8] = &[49, 58, 102, 105, 108, 101]; // 1:file
    let replaced: &[u8] = &[50, 58, 102, 105, 108, 101]; // 2:file
    let dir: &[u8] = &[49, 58, 100, 105, 114]; // 1:dir
    let link: &[u8] = &[49, 58, 108, 105, 110, 107]; // 1:link
    let recorded: &[u8] = &[57, 58, 50, 58, 51, 58, 52, 58, 53]; // 9:2:3:4:5
    let ctime: &[u8] = &[57, 58, 50, 58, 51, 58, 54, 58, 55]; // 9:2:3:6:7
    let data: &[u8] = &[57, 58, 50, 58, 52, 58, 52, 58, 53]; // 9:2:4:4:5
    let malformed: &[u8] = &[57, 58, 50]; // 9:2
    let other: &[u8] = &[57, 58, 56]; // 9:8
    let equal = accounting::sealed_member_matches(f, f, false, recorded, recorded, false);
    let directory = accounting::sealed_member_matches(dir, dir, true, recorded, data, false);
    let new_file = accounting::sealed_member_matches(f, replaced, false, recorded, recorded, true);
    let wrong_type = accounting::sealed_member_matches(dir, f, true, recorded, recorded, true);
    let single = accounting::sealed_member_matches(f, f, false, recorded, ctime, false);
    let batch = accounting::sealed_member_matches(f, f, false, recorded, ctime, true);
    let modified = accounting::sealed_member_matches(f, f, false, recorded, data, true);
    let symlink = accounting::sealed_member_matches(link, link, false, recorded, ctime, true);
    let incomplete = accounting::sealed_member_matches(f, f, false, malformed, other, true);
    let equal_malformed = accounting::sealed_member_matches(f, f, false, malformed, malformed, true);
    proof {
        reveal_with_fuel(accounting::previous_colon, 12);
        assert(equal);
        assert(directory);
        assert(!new_file);
        assert(!wrong_type);
        assert(!single);
        assert(batch);
        assert(recorded@.take(5)[4] != data@.take(5)[4]);
        assert(!modified);
        assert(!symlink);
        assert(!incomplete);
        assert(equal_malformed);
    }
    equal && directory && !new_file && !wrong_type && !single && batch && !modified
        && !symlink && !incomplete && equal_malformed
}

}

#[cfg(not(verus_keep_ghost))]
#[test]
fn sealed_tree_decisions_use_the_observed_bytes() {
    assert!(sealed_member_boundaries());
}
