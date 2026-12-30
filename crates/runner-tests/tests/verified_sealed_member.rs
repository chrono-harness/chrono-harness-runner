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
fn retained_address_rejects_wrong_prefix_and_non_alphanumeric_suffix() {
    let good = [b'o',b'u',b't',b'p',b'u',b't',b'-',b'Z',b'9'];
    let bad = [b'o',b'u',b't',b'p',b'u',b't',b'-',b'.'];
    let accepted = output_address(&good);
    let dot = output_address(&bad);
    let short = output_address(&[]);
    assert(good@.take(7) =~= seq![b'o',b'u',b't',b'p',b'u',b't',b'-']);
    assert forall|j:int| 0 <= j < good.len() implies address_byte(#[trigger] good@[j]) by {}
    assert(!address_byte(bad@[7]));
    assert(accepted is Ok && dot is Err && short is Err);
}

#[cfg(verus_keep_ghost)]
fn missing_declaration_is_distinct_from_read_failure() {
    let absent = opened_record::<u8>(Err((true,"absent".to_string())));
    let skipped = with_open_record(absent,|_:u8| -> Result<u8,String> requires false, { panic!() });
    let error = opened_record::<u8>(Err((false,"permission".to_string())));
    let failed = with_open_record(error,|_:u8| -> Result<u8,String> requires false, { panic!() });
    let ready = opened_record::<u8>(Ok(7));
    let result = with_open_record(ready,|n:u8| -> (v:Result<u8,String>) ensures v == Ok::<u8,String>(n), { Ok(n) });
    assert(skipped == Ok::<Option<u8>,String>(None));
    assert(failed is Err && failed->Err_0@ == "permission"@);
    assert(result == Ok::<Option<u8>,String>(Some(7)));
    let original = require_object(Some(5u8),|| -> String requires false, { panic!() });
    assert(original == Ok::<u8,String>(5));
}

#[cfg(verus_keep_ghost)]
fn physical_file_and_growth_are_both_checked() {
    let fifo = physical_record(false,|| -> Result<bool,String> requires false, { panic!() });
    let link = physical_record(true,|| -> (r:Result<bool,String>) ensures r == Ok::<bool,String>(true), { Ok(true) });
    let oversized = read_declaration(3,2,|_:u64| -> Result<Vec<u8>,String> requires false, { panic!() });
    let grew = read_declaration(1,2,|n:u64| -> (v:Result<Vec<u8>,String>)
        requires n == 3, ensures v is Ok && v->Ok_0.len() == 3, { Ok(vec![1u8,2,3]) });
    let exact = read_declaration(2,2,|n:u64| -> (v:Result<Vec<u8>,String>)
        requires n == 3, ensures v is Ok && v->Ok_0.len() == 2, { Ok(vec![1u8,2]) });
    assert(fifo is Err && link is Err && oversized is Err && grew is Err && exact is Ok);
    let stopped = charge_before(Err("budget".to_string()),
        || -> Result<(),String> requires false, { panic!() });
    assert(stopped is Err && stopped->Err_0@ == "budget"@);
}

#[cfg(verus_keep_ghost)]
fn unchanged_metadata_never_charges_and_failed_writes_never_commit() {
    let bytes = vec![1u8,2];
    let prior = vec![1u8,3];
    let same = persist_declaration(Some(bytes.as_slice()),bytes.as_slice(),1,
        |_:u64| -> Result<(),String> requires false, { panic!() },
        || -> Result<(),String> requires false, { panic!() });
    assert(same == Ok::<bool,String>(false));
    let no_save = save_written(same,|| -> () requires false, { panic!() });
    assert(no_save is Ok);
    let changed = persist_declaration(Some(prior.as_slice()),bytes.as_slice(),2,
        |size:u64| -> (r:Result<(),String>) requires size == 2, ensures r is Ok, { Ok(()) },
        || -> (r:Result<(),String>) ensures r is Err && r->Err_0@ == "write"@,
            { Err("write".to_string()) });
    let failed = save_written(changed,|| -> () requires false, { panic!() });
    assert(failed is Err && failed->Err_0@ == "write"@);
    let too_long = persist_declaration(None,bytes.as_slice(),1,
        |_:u64| -> Result<(),String> requires false, { panic!() },
        || -> Result<(),String> requires false, { panic!() });
    assert(too_long is Err);
}

#[cfg(verus_keep_ghost)]
fn object_identity_precedes_counts_and_path() {
    let wrong = object_header("wrong","bad","id");
    let missing = declaration_location("dir","dir",None,Some("volume"));
    let earlier = declaration_location("dir","moved",None,Some("volume"));
    let first = object_fields(Some(("bad","other")),"id","path",2,2,2,1,1);
    let equal = object_fields(Some(("id","path")),"id","path",1,1,1,1,1);
    let counts = object_fields(None,"id","path",1,2,2,1,1);
    assert(wrong is Err && wrong->Err_0@ == "schema"@);
    assert(missing is Err && missing->Err_0@ == "volume_attachment"@);
    assert(earlier is Err && earlier->Err_0@ == "directory_identity"@);
    assert(first is Err && first->Err_0@ == "output.id"@ && equal is Ok);
    assert(counts is Err && counts->Err_0@ == "roles exceeds max_related_outputs"@);
}

#[cfg(verus_keep_ghost)]
fn role_limits_precede_observation_and_maintenance_is_scoped() {
    let name = role_address(256);
    let empty = role_address(0);
    let long = role_address(257);
    assert(name is Ok && empty is Err && long is Err);
    let bad = role_fields(true,"chrono-retained-role/v2","role","role",2,2,1,1,
        || -> bool requires false, { panic!() });
    assert(bad is Err && bad->Err_0@ == "ids exceeds max_related_outputs"@);
    let invalid = role_fields(true,"chrono-retained-role/v2","role","role",1,1,1,1,
        || -> (v:bool) ensures !v, { false });
    assert(invalid is Err && invalid->Err_0@ == "observation"@);
    let ids = vec!["one".to_string()];
    let member = current_member(&ids,Some("one"));
    let missing = current_member(&ids,Some("two"));
    let legacy = optional_check(None::<u8>,|_:u8| -> bool requires false, { panic!() });
    assert(member && !missing && legacy);
    let ordinary = maintain_member(false,|| -> bool requires false, { panic!() });
    let protected = maintain_member(true,|| -> (v:bool) ensures !v, { false });
    assert(ordinary && !protected);
}

#[cfg(verus_keep_ghost)]
fn interrupted_report_needs_exact_evidence_and_no_live_edges() {
    let receipt = release_matches(Some("chrono-preserved-original-release/v1"),Some("one"),
        Some("path"),Some("identity"),"one","path","identity");
    let moved = release_matches(Some("chrono-preserved-original-release/v1"),Some("one"),
        Some("path"),Some("other"),"one","path","identity");
    assert(receipt && !moved);
    let retired = interrupted_report(false,true,"sealing",Some("interrupted"),Some("not-established"),
        0,0,0,|| -> (v:bool) ensures v, { true });
    let live = interrupted_report(false,true,"sealing",Some("interrupted"),Some("not-established"),
        0,1,0,|| -> (v:bool) ensures v, { true });
    assert(retired && !live);
}

#[cfg(verus_keep_ghost)]
fn failed_install_cannot_select_obsolete_edges() {
    let paths = vec!["blocked".to_string()];
    let stopped = reconcile(&paths,(),
        |_:(),_:&String| -> (r:Result<(),String>) ensures r is Err && r->Err_0@ == "install"@,
            { Err("install".to_string()) },
        |_:&()| -> Vec<String> requires false, { panic!(); },
        |_:(),_:&String| -> Result<(),String> { Ok(()) },
        || -> Result<(),String> { Ok(()) });
    assert(stopped is Err && stopped->Err_0@ == "install"@);
}

#[cfg(verus_keep_ghost)]
fn removal_error_precedes_stability() {
    let retire = |_:(),_:&String| -> (r:Result<(),String>) ensures r is Err && r->Err_0@ == "retire"@,
        { Err("retire".to_string()) };
    assert forall|rows:&[String]| rows.len() == 1 implies
        !(#[trigger] indexed(rows,(),retire,Ok::<(),String>(()))) by {
        if indexed(rows,(),retire,Ok::<(),String>(())) {
            let states = choose|v:Seq<()>| #[trigger] rows_checked(rows,(),retire,v) && v.len() == 2;
            assert(retire.ensures((states[0],&rows@[0]),Ok::<(),String>(states[1])));
        }
    }
    let stopped = reconcile(&[],(),
        |_:(),_:&String| -> Result<(),String> { Ok(()) },
        |_:&()| -> (v:Vec<String>) ensures v.len() == 1, { vec!["old".to_string()] },
        retire,
        || -> (r:Result<(),String>) ensures r is Err && r->Err_0@ == "stable"@,
            { Err("stable".to_string()) });
    assert(stopped is Err && stopped->Err_0@ == "retire"@);
}

#[cfg(verus_keep_ghost)]
fn disposing_only_blocks_matching_originals() {
    let absent = report_source(None::<(u8,&str)>);
    let disposing = report_source(Some((1u8,"disposing")));
    assert(absent == Ok::<Option<u8>,String>(None) && disposing is Err);
    let skip = |_:u8| -> u8 requires false, { panic!(); };
    let nested = [97u8,47u8,98u8];
    let base = [97u8];
    assert(nested@.take(1) =~= base@);
    let sibling = select_original(1u8,&[97u8,98u8],&base,true,"disposing",skip);
    let file = select_original(1u8,&nested,&base,false,"disposing",skip);
    let child = select_original(1u8,&nested,&base,true,"disposing",skip);
    assert(sibling == Ok::<u8,String>(1) && file == Ok::<u8,String>(1) && child is Err);
}

#[cfg(verus_keep_ghost)]
fn mismatched_publication_never_reads_destination() {
    let wrong = published_destination(
        Binding{id:"o",identity:"i",lease:"l",lease_id:"a"},
        Binding{id:"o",identity:"i",lease:"l",lease_id:"b"},
        || -> Result<String,String> requires false, { panic!(); });
    assert(wrong is Err && wrong->Err_0@ == "caller handoff publication binding changed"@);
    let blocked = protected_destination(Some(1u8),
        |_:u8| -> (r:Result<bool,String>) ensures r is Err && r->Err_0@ == "lease"@,
            { Err("lease".to_string()) },
        || -> bool requires false, { panic!(); });
    assert(blocked is Err && blocked->Err_0@ == "lease"@);
}

#[cfg(verus_keep_ghost)]
fn handoff_needs_distinct_protected_destination() {
    let ids = vec!["a".to_string()];
    let found = continue_search(&ids,"a");
    let more = continue_search(&ids,"b");
    assert(found is Err && more is Ok);
    let same = require_destination(&ids,"a",true);
    let lost = require_destination(&ids,"b",false);
    let safe = require_destination(&ids,"b",true);
    assert(same is Err && lost is Err && safe is Ok);
    let absent = exact_handoff(None,&ids);
    let exact = exact_handoff(Some(&ids),&ids);
    assert(absent is Err && exact is Ok);
}

#[cfg(verus_keep_ghost)]
fn handoff_capacity_and_save_precede_lease_errors() {
    let leases = vec![1u8];
    let reject = |_:(),_:&u8| -> (r:Result<(),String>) ensures r is Err && r->Err_0@ == "remember"@,
        { Err("remember".to_string()) };
    let full = finish_handoff(2,1,&leases,
        || -> Result<(),String> requires false, { panic!(); },reject);
    let failed = finish_handoff(1,1,&leases,
        || -> (r:Result<(),String>) ensures r is Err && r->Err_0@ == "save"@,
            { Err("save".to_string()) },reject);
    assert(full is Err && full->Err_0@ == "caller handoff dependency capacity"@);
    assert(failed is Err && failed->Err_0@ == "save"@);
}

#[cfg(verus_keep_ghost)]
fn release_requires_exact_root_or_replay() {
    let invalid = release_evidence(false,|| -> bool requires false, { panic!(); });
    let held = vec!["x".to_string()];
    let absent = release_root(None,&held);
    let current = release_root(Some(&held),&held);
    let changed = vec!["y".to_string()];
    let wrong = release_root(Some(&held),&changed);
    assert(invalid is Err);
    assert(absent == Ok::<bool,String>(false));
    assert(held@[0]@ != changed@[0]@);
    assert(wrong is Err);
    assert(current == Ok::<bool,String>(true));
    let replayed = release_or_replay(false,(),
        |_:()| -> Result<u8,String> requires false, { panic!(); },
        |_:()| -> (r:Result<u8,String>) ensures r == Ok::<u8,String>(7), { Ok(7) });
    assert(replayed == Ok::<u8,String>(7));
    let keep = summary_excess(2,2);
    let trim = summary_excess(3,2);
    assert(keep == 0 && trim == 1);
}

#[cfg(verus_keep_ghost)]
fn replay_needs_both_digests_and_consumer() {
    let fields = |_:&u8| -> (s:Receipt)
        ensures s.schema == Some("chrono-retention-consumer-release/v1"),
            s.consumer == Some("caller"), s.declaration == Some("d"), s.receipt == Some("r"),
        { Receipt{schema:Some("chrono-retention-consumer-release/v1"), consumer:Some("caller"),
            declaration:Some("d"),receipt:Some("r")} };
    let entries = [5u8,6u8];
    let exact = first_receipt(&entries,fields,"caller","d","r");
    let wrong = first_receipt(&entries,fields,"caller","d","other");
    let other = first_receipt(&entries,fields,"other","d","r");
    let changed = first_receipt(&entries,fields,"caller","other","r");
    assert(!summary_match(&entries@[0],fields,"caller","d","r",false));
    assert(exact is Ok);
    assert(*exact->Ok_0 == 5);
    assert(wrong is Err);
    assert(other is Err);
    assert(changed is Err);
}

#[cfg(verus_keep_ghost)]
fn reference_chooses_first_enclosing_tree() {
    let rows = [1u8,2u8];
    let base = [97u8];
    let child = [97u8,47u8,98u8];
    let sibling = [97u8,45u8,98u8];
    assert(child@.take(1) =~= base@);
    let fields = |_:&u8| -> (r:(&[u8],bool)) ensures r.0@ == base@, r.1, { (&base,true) };
    let found = reference_output(&rows,&child,fields);
    let miss = reference_output(&rows,&sibling,fields);
    assert(!path_hit(&rows@[0],&child,fields,false));
    assert(found is Some && *found->Some_0 == 1);
    assert(miss is None);
}

#[cfg(verus_keep_ghost)]
fn pruning_never_installs_or_admits() {
    let forbidden = |_:&u8| -> Result<(),String> requires false, { panic!(); };
    let new = requested_member(Some((1u8,"released",false)),true,forbidden);
    let attached = membership_known(&[],"id",true);
    let retained = requested_member(Some((2u8,"released",attached)),true,forbidden);
    let closing = requested_member(Some((2u8,"disposing",attached)),true,forbidden);
    assert(new == Ok::<Option<u8>,String>(None) && retained == Ok::<Option<u8>,String>(Some(2)));
    assert(closing is Err && closing->Err_0@ == "referenced original disposal has started"@);
    let unchanged = remember_request(3u8,true,|_:u8| -> u8 requires false, { panic!(); });
    assert(unchanged == 3);
}

#[cfg(verus_keep_ghost)]
fn address_changes_preserve_consumer() {
    let save = |_:&str| -> (r:Result<(),String>) ensures r is Err && r->Err_0@ == "write"@,
        { Err("write".to_string()) };
    let gone = check_address(Some("id"),None,save);
    let moved = check_address(Some("id"),Some("other"),save);
    let absent = check_address(None,None,save);
    let exact = check_address(Some("id"),Some("id"),save);
    assert(gone is Err && gone->Err_0@ == "referenced original address changed; originals preserved"@);
    assert(moved is Err && moved->Err_0@ == "referenced original address changed; originals preserved"@);
    assert(absent is Ok && exact is Err && exact->Err_0@ == "write"@);
}

#[cfg(verus_keep_ghost)]
fn observed_roles_never_enter_normal_update() {
    let skip = |_:()| -> Result<(),String> requires false, { panic!(); };
    let stable = || -> (r:Result<(),String>) ensures r is Ok, { Ok(()) };
    let over = membership_plan(3,2,Some(false),(),skip,stable);
    let changed = membership_plan(2,2,Some(false),(),skip,stable);
    let unchanged = membership_plan(2,2,Some(true),(),skip,stable);
    assert(over is Err && over->Err_0@ == "related retention graph capacity; originals preserved"@);
    assert(changed is Err && changed->Err_0@ == "observation membership requires its domain transition"@);
    assert(unchanged is Ok);
    let limit = role_request(256);
    let long = role_request(257);
    assert(limit is Ok && long is Err);
}

#[cfg(verus_keep_ghost)]
fn physical_copy_needs_stable_identity_and_bytes() {
    let invalid = release_request(false,true,
        || -> Result<bool,String> requires false, { panic!(); });
    let linked = physical_original(true,true,3,3);
    let wrong = physical_original(true,false,2,3);
    assert(invalid is Err && linked is Err && wrong is Err);
    let id = || -> (r:Result<String,String>) ensures r is Err && r->Err_0@ == "identity"@,
        { Err("identity".to_string()) };
    let stamp = || -> (r:Result<bool,String>) ensures r is Ok, { Ok(true) };
    let replaced = preserved_bytes("a","b","d",3,
        || -> Result<(String,u64),String> requires false, { panic!(); },id,stamp);
    let truncated = preserved_bytes("a","a","d",3,
        || -> (r:Result<(String,u64),String>) ensures r is Ok && r->Ok_0.1 == 2,
            { Ok(("d".to_string(),2)) },id,stamp);
    assert(replaced is Err && truncated is Err && truncated->Err_0@ == "preserved original bytes or identity changed"@);
}

#[cfg(verus_keep_ghost)]
fn archived_generation_requires_expiry_and_singleton() {
    let roles = vec!["id".to_string()];
    let time = || -> (r:Result<u64,String>) ensures r == Ok::<u64,String>(8), { Ok(8) };
    let equal = archive_migration(true,false,false,"released",8,time);
    let newer = archive_migration(true,false,false,"released",9,time);
    let bounded = archive_migration(true,false,true,"released",8,
        || -> Result<u64,String> requires false, { panic!(); });
    assert(equal == Ok::<bool,String>(true) && newer == Ok::<bool,String>(false) && bounded == Ok::<bool,String>(false));
    let ok = archived_generation("check-original",&roles,"id",Some(8),8,"p","p","i","i",true);
    let early = archived_generation("check-original",&roles,"id",Some(9),8,"p","p","i","i",true);
    let missing = archived_generation("check-original",&[],"id",Some(8),8,"p","p","i","i",true);
    assert(ok is Ok && early is Err && missing is Err);
}

#[cfg(verus_keep_ghost)]
fn handoff_retains_full_failure_and_rejects_changed_bytes_or_outcome() {
    let ids = vec!["current".to_string()];
    let one = handoff_generation(&ids);
    let missing = handoff_generation(&[]);
    assert(one is Ok && one->Ok_0@ == "current"@ && missing is Err);
    let exact = archive_slot_limit(true,131074,65537);
    let over = archive_slot_limit(true,131073,65537);
    let reference = archive_slot_limit(false,u64::MAX,65537);
    let large = archive_slot_limit(true,u64::MAX,u64::MAX);
    assert(exact == Ok::<u64,String>(65537) && over is Err && large is Err);
    assert(reference == Ok::<u64,String>(65536));
    let raw = [1u8,2];
    let changed = [1u8,3];
    let failure = inline_slot(&raw,&raw,1,Some("failed"),false,true);
    let blocked = inline_slot(&raw,&raw,1,Some("blocked"),false,true);
    let wrong = inline_slot(&raw,&raw,0,Some("failed"),false,true);
    let other = inline_slot(&raw,&changed,1,Some("failed"),false,true);
    let error = inline_slot(&raw,&raw,2,None,true,false);
    let mixed = inline_slot(&raw,&raw,2,Some("passed"),true,true);
    assert(raw@[1] != changed@[1]);
    assert(failure is Ok && blocked is Ok && wrong is Err && other is Err && error is Ok && mixed is Err);
    let fresh = inline_intent(true,false,None);
    let absent = inline_intent(true,true,None);
    let replay = inline_intent(true,true,Some(true));
    let different = inline_intent(true,false,Some(false));
    assert(fresh == Ok::<bool,String>(true) && replay == Ok::<bool,String>(false));
    assert(absent is Err && different is Err);
}

#[cfg(verus_keep_ghost)]
fn archived_slot_must_be_independent() {
    let root = vec!["slot".to_string()];
    let overlap = archive_location(&root,"slot","report","dir","report",false,true);
    let exact = archive_location(&root,"slot","report","dir","report",false,false);
    assert(overlap is Err && exact is Ok);
    let directory = current_pointer(false,"i","d",0,
        || -> Result<String,String> requires false, { panic!(); },
        || -> Result<(String,u64),String> requires false, { panic!(); });
    assert(directory is Err && directory->Err_0@ == "current check pointer changed; preserve the published generation"@);
}

#[cfg(verus_keep_ghost)]
fn exact_receipt_uses_first_match() {
    let rows = [2u8,4u8,4u8];
    let first = first_match(&rows,|v:&u8| -> (r:bool) ensures r == (*v == 4), { *v == 4 });
    let absent = first_match(&rows,|v:&u8| -> (r:bool) ensures r == (*v == 8), { *v == 8 });
    assert(first == Some(1) && absent is None);
}

#[cfg(verus_keep_ghost)]
fn publication_requires_local_complete_request() {
    let linked = pointer_copy("id","id");
    let wrong = pointer_reference("ref","ref","report","other","d","d");
    let scoped = local_publication("d","d",true,true,true,true,true);
    let foreign = local_publication("d","d",true,true,false,false,true);
    let exact = local_publication("d","d",true,true,false,true,true);
    assert(linked is Err && wrong is Err && scoped is Err && foreign is Err && exact is Ok);
    let missing = sealed_file("p","p",Some("d"),"d",None,0);
    let zero = sealed_file("p","p",Some("d"),"d",Some(0),0);
    assert(!missing && zero);
}

#[cfg(verus_keep_ghost)]
fn unsealed_or_aliased_inputs_are_not_covered() {
    let error = || -> (s:String) ensures s@ == "bad"@, { "bad".to_string() };
    let empty = sealed_input("released",true,0,error);
    let active = sealed_input("publishing",true,1,error);
    let linked = independent_archive(false);
    assert(empty is Err && active is Err && linked is Err);
    let item = fixture(false,2);
    let alias = archived_entry(&item,&item,&item,"slot",true,true,
        || -> bool requires false, { panic!(); },error);
    assert(alias is Err && alias->Err_0@ == "bad"@);
    let mut copy = fixture(false,2);
    copy.identity = "copy".to_string();
    let duplicate = archived_entry(&item,&item,&copy,"slot",true,true,
        || -> (fresh:bool) ensures !fresh, { false },error);
    let present = archived_entry(&item,&item,&copy,"slot",true,true,
        || -> (fresh:bool) ensures fresh, { true },error);
    assert(duplicate is Err && present is Ok);
}

#[cfg(verus_keep_ghost)]
fn content_mismatch_precedes_stamp_checks() {
    let error = || -> (s:String) ensures s@ == "changed"@, { "changed".to_string() };
    let later = || -> (r:Result<String,String>) ensures r is Err && r->Err_0@ == "copy"@,
        { Err("copy".to_string()) };
    let short = archived_content(("d".to_string(),1),("d".to_string(),0),"t","t",
        || -> Result<String,String> requires false, { panic!(); },later,error);
    let moved = archived_content(("d".to_string(),1),("d".to_string(),1),"t","t",
        || -> (r:Result<String,String>) ensures r is Ok && r->Ok_0@ == "old"@, { Ok("old".to_string()) },later,error);
    assert(short is Err && short->Err_0@ == "changed"@);
    assert(moved is Err && moved->Err_0@ == "changed"@);
}

#[cfg(verus_keep_ghost)]
fn protected_report_requires_slot_and_exact_roots() {
    let directory = require_archive_slot(true,false);
    let wrong = current_roots(false);
    let ordinary = ordinary_release("check-original",true);
    let allowed = ordinary_release("check-original",false);
    assert(directory is Err && wrong is Err && ordinary is Err && allowed is Ok);
    let source = preserved_path(true,"run","run/report");
    assert(source@ == "run/report"@);
    let denied = survivor_location(true,|| -> Result<(String,bool),String> requires false, { panic!(); });
    let replaced = survivor_binding(false,"new","old","copy",
        || -> Result<String,String> requires false, { panic!(); });
    assert(denied is Err && replaced is Err);
}

#[cfg(verus_keep_ghost)]
fn pointer_absence_can_resume_but_errors_stop() {
    let skip = |_:bool| -> Result<(),String> requires false, { panic!(); };
    let gone = retire_pointer(Err((true,"absent".to_string())),skip);
    let denied = retire_pointer(Err((false,"denied".to_string())),skip);
    let alias = run_pointer("i","i",|| -> Result<bool,String> requires false, { panic!(); });
    let no_guard = guard_slot(None::<u8>,|_:&u8| -> Result<u8,String> requires false, { panic!(); });
    assert(gone is Ok && denied is Err && denied->Err_0@ == "denied"@);
    assert(alias is Err && no_guard == Ok::<Option<(u8,u8)>,String>(None));
}

#[cfg(verus_keep_ghost)]
fn failed_archive_never_uses_local_fallback() {
    let rejected = archived_or_local(true,
        || -> (r:Result<u8,String>) ensures r is Err && r->Err_0@ == "archive"@,
            { Err("archive".to_string()) },
        || -> Result<u8,String> requires false, { panic!(); });
    assert(rejected is Err && rejected->Err_0@ == "archive"@);
}

#[cfg(verus_keep_ghost)]
fn replay_and_directory_skip_writes() {
    let skip = |_:()| -> Result<(),String> requires false, { panic!(); };
    let result = preserved_release(Some(0),(),skip,
        |_:()| -> (r:Result<(),String>) ensures r is Err && r->Err_0@ == "unstable"@, { Err("unstable".to_string()) });
    let directory = fixture(true,0);
    let skipped = archive_payload(&directory,|| -> Result<(),String> requires false, { panic!(); });
    assert(skipped is Ok && result is Err && result->Err_0@ == "unstable"@);
}

#[cfg(verus_keep_ghost)]
fn full_roots_allow_replace_and_clear_only() {
    let replace = root_capacity(2,true,2,2);
    let clear = root_capacity(0,false,2,2);
    let create = root_capacity(1,false,2,2);
    let over = root_capacity(3,true,2,2);
    assert(replace is Ok && clear is Ok && create is Err && over is Err);
    let equal = consumer_capacity(2,2,2);
    let duplicate = consumer_capacity(2,1,2);
    let bad = original_bounds(4097,1,256);
    let good = original_bounds(4096,256,256);
    assert(equal is Ok && duplicate is Err && bad is Err && good is Ok);
}

#[cfg(verus_keep_ghost)]
fn existing_consumer_requires_exact_members() {
    let old = vec!["a".to_string()];
    let same = existing_root(Some(&old),&old);
    let other = vec!["b".to_string()];
    let changed = existing_root(Some(&old),&other);
    let absent = existing_root(None,&other);
    assert(same is Ok && changed is Err && absent is Ok);
}

#[cfg(verus_keep_ghost)]
fn replacement_checks_concurrency_before_capacity() {
    let moved = replace_edges(false,3,2);
    let over = replace_edges(true,3,2);
    let same = replace_edges(true,2,2);
    assert(moved is Err && moved->Err_0@ == "report dependencies changed concurrently; originals preserved"@);
    assert(over is Err && over->Err_0@ == "report dependency capacity; originals preserved"@);
    assert(same is Ok);
}

#[cfg(verus_keep_ghost)]
fn no_admission_without_added_edges() {
    let skipped = admit_edges(Vec::new(),"source",|_:&[String]| -> Result<(),String>
        requires false, { panic!(); });
    assert(skipped is Ok);
    let blocked = require_targets(&vec!["absent".to_string()],
        |_:&String| -> (ok:bool) ensures !ok, { false },
        |id:&String| -> (e:String) ensures e@ == id@, { id.clone() });
    assert(blocked is Err && blocked->Err_0@ == "absent"@);
}

#[cfg(verus_keep_ghost)]
fn exclusive_release_still_checks_locked_original() {
    let skipped = || -> Result<(),String> requires false, { panic!(); };
    let lock = || -> (r:Result<Option<u8>,String>) ensures r == Ok::<Option<u8>,String>(Some(2)), { Ok(Some(2)) };
    let changed = original_lease(true,"id",skipped,lock,
        || -> (r:Result<String,String>) ensures r is Ok && r->Ok_0@ == "other"@, { Ok("other".to_string()) });
    let busy = original_lease(true,"id",skipped,
        || -> (r:Result<Option<u8>,String>) ensures r == Ok::<Option<u8>,String>(None), { Ok(None) },
        || -> Result<String,String> requires false, { panic!(); });
    assert(changed is Err && changed->Err_0@ == "required consumer original identity changed"@);
    assert(busy is Err && busy->Err_0@ == "required consumer original has live producer/readers"@);
}

#[cfg(verus_keep_ghost)]
fn failed_shared_admission_never_locks() {
    let closed = original_lease(false,"id",
        || -> (r:Result<(),String>) ensures r is Err && r->Err_0@ == "closed"@,
            { Err("closed".to_string()) },
        || -> Result<Option<u8>,String> requires false, { panic!(); },
        || -> Result<String,String> requires false, { panic!(); });
    assert(closed is Err && closed->Err_0@ == "closed"@);
    let sealing = consumer_binding("p","id","sealing","p","id");
    let disposing = consumer_binding("p","id","disposing","p","id");
    let replaced = consumer_binding("p","other","released","p","id");
    assert(sealing is Ok && disposing is Err && replaced is Err);
}

#[cfg(verus_keep_ghost)]
fn absent_or_full_root_skips_commit() {
    let absent = protect_known(None::<u8>,|_:u8| -> Result<(),String> requires false, { panic!(); });
    let full = extend_root(3u8,Some("id".to_string()),false,4,4,
        |_:&u8,_:&String| -> (r:Result<(),String>) ensures r is Ok, { Ok(()) },
        |_:u8,_:String| -> Result<(),String> requires false, { panic!(); });
    assert(absent is Ok && full is Err && full->Err_0@ == "retention consumer capacity"@);
}

#[cfg(verus_keep_ghost)]
fn failed_partition_never_starts_validation() {
    let bad = checked_partition(Err::<u8,String>("partition".to_string()),
        |_:&u8| -> Result<(),String> requires false, { panic!(); });
    let valid = checked_partition(Ok(9u8),
        |_:&u8| -> (r:Result<(),String>) ensures r is Ok, { Ok(()) });
    assert(bad is Err && bad->Err_0@ == "partition"@);
    assert(valid == Ok::<u8,String>(9));
}

#[cfg(verus_keep_ghost)]
fn row_preserves_first_failed_stage() {
    let ok = |_:&str| -> (r:Result<(),String>) ensures r is Ok, { Ok(()) };
    let header = |s:u8| -> (r:Result<u8,String>) ensures r == Ok::<u8,String>(s), { Ok(s) };
    let create = || -> (r:Result<(),String>) ensures r is Err && r->Err_0@ == "creation"@,
        { Err("creation".to_string()) };
    let members = || -> (r:Result<(),String>) ensures r is Err && r->Err_0@ == "members"@,
        { Err("members".to_string()) };
    let cursors = || -> (r:Result<(),String>) ensures r is Err && r->Err_0@ == "cursor"@,
        { Err("cursor".to_string()) };
    let a = index_output(5u8,"out","lease",ok,header,create,members,cursors);
    let b = index_output(5u8,"out","lease",ok,header,
        || -> (r:Result<(),String>) ensures r is Ok, { Ok(()) },members,cursors);
    assert(a is Err && a->Err_0@ == "creation"@);
    assert(b is Err && b->Err_0@ == "members"@);
}

#[cfg(verus_keep_ghost)]
fn consumer_error_survives_empty_inventory() {
    let rows: [u8;0] = [];
    let result = check_inventory(&rows,0u8,
        |s:u8,_:&u8| Ok(s),|_:&u8,_:&u8| Ok(()),
        |_:&u8| -> (r:Result<(),String>) ensures r is Err && r->Err_0@ == "root"@,
            { Err("root".to_string()) });
    assert(result is Err && result->Err_0@ == "root"@);
}

#[cfg(verus_keep_ghost)]
fn first_unresolved_edge_precedes_roots() {
    let data = [2u8];
    let rows = data.as_slice();
    let add = |_:u8,row:&u8| -> (r:Result<u8,String>) ensures r == Ok::<u8,String>(*row), { Ok(*row) };
    let resolve = |ids:&u8,_:&u8| -> (r:Result<(),String>)
        ensures r is Err && r->Err_0@ == if *ids == 2u8 { "edge"@ } else { "unindexed"@ },
        { if *ids == 2 { Err("edge".to_string()) } else { Err("unindexed".to_string()) } };
    assert forall|s:u8| #[trigger] dependencies_ok(rows,s,resolve,1) implies false by {
        assert(resolved(&rows@[0],s,resolve));
    }
    assert forall|states:Seq<u8>| #[trigger] rows_checked(rows,0u8,add,states)
        implies states.len() == 1 || states[1] == 2u8 by {
        if states.len() > 1 {
            assert(add.ensures((states[0],&rows@[0]),Ok::<u8,String>(states[1])));
        }
    }
    let result = check_inventory(rows,0u8,add,resolve,
        |_:&u8| -> Result<(),String> requires false, { panic!(); });
    assert(result is Err && result->Err_0@ == "edge"@);
}

#[cfg(verus_keep_ghost)]
fn duplicate_and_bad_window_stop_header_checks() {
    let forbidden = || -> bool requires false, { panic!(); };
    let duplicate = check_header(false,forbidden,forbidden,forbidden);
    let invalid = check_header(true,|| -> (ok:bool) ensures !ok, { false },forbidden,forbidden);
    let yes = || -> (ok:bool) ensures ok, { true };
    let good = check_header(true,yes,yes,yes);
    assert(duplicate is Err && invalid is Err && good is Ok);
}

#[cfg(verus_keep_ghost)]
fn migration_and_creation_use_the_bound_policy() {
    let old = require_window(true,true,|| -> (ok:bool) ensures !ok, { false });
    let current = require_window(true,true,|| -> (ok:bool) ensures ok, { true });
    let present = require_window(true,false,|| -> bool requires false, { panic!(); });
    assert(!old && current && !present);
    let skip = check_creation("released",None,|| -> String requires false, { panic!(); });
    let stale = check_creation("creating",Some("other"),
        || -> (s:String) ensures s@ == "creation-id"@, { "creation-id".to_string() });
    assert(skip is Ok && stale is Err);
}

#[cfg(verus_keep_ghost)]
fn frontier_and_retiring_outputs_keep_unloaded_edges() {
    let ids = vec!["outside".to_string()];
    let skip = |_:&String| -> bool requires false, { panic!(); };
    let retained = check_references(References::Output {retained:true,retiring:false},&ids,skip);
    let retiring = check_references(References::Output {retained:false,retiring:true},&ids,skip);
    let mutable = check_references(References::Output {retained:false,retiring:false},&ids,
        |_:&String| -> (ok:bool) ensures !ok, { false });
    assert(retained is Ok && retiring is Ok);
    assert(mutable is Err && mutable->Err_0@ == "missing retained output dependency"@);
}

#[cfg(verus_keep_ghost)]
fn root_capacity_never_waives_identity() {
    let ids = vec!["inside".to_string()];
    let full = check_references(References::Consumer {limit:1},&ids,
        |_:&String| -> (ok:bool) ensures ok, { true });
    let over = check_references(References::Consumer {limit:0},&ids,
        |_:&String| -> bool requires false, { panic!(); });
    let missing = check_references(References::Consumer {limit:1},&ids,
        |_:&String| -> (ok:bool) ensures !ok, { false });
    assert(full is Ok && over is Err);
    assert(missing is Err && missing->Err_0@ == "missing current consumer output reference"@);
}

#[cfg(verus_keep_ghost)]
fn producer_prefix_and_member_boundary_are_distinct() {
    use vstd::string::StringSliceAdditionalSpecFns;
    let scopes = vec!["other".to_string(), "a".to_string()];
    let base = [97u8];
    let sibling = [97u8,45u8,98u8];
    let nested = [97u8,47u8,98u8];
    proof {
        reveal_strlit("a");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("a"));
        assert("a".spec_bytes().len() == 1);
        assert("a".spec_bytes()[0] == 97u8);
        assert("a".spec_bytes() =~= base@);
        assert(nested@.take(1) =~= base@);
        assert(sibling@.take(1) =~= base@);
        assert(prefix(sibling@, vstd::utf8::encode_utf8(scopes@[1]@)));
        assert(prefix(nested@, vstd::utf8::encode_utf8(scopes@[1]@)));
    }
    let wide = producer_scope(&sibling, Some(&scopes));
    let limit = permitted_limit(&nested, Some(&scopes), 32);
    let unknown = permitted_limit(&nested, None, 32);
    let same = member_path(&base,&base);
    let other = member_path(&base,&sibling);
    let child = member_path(&base,&nested);
    assert(exists|j:int| 0 <= j < scopes.len() && prefix(sibling@,vstd::utf8::encode_utf8(#[trigger] scopes@[j]@)));
    assert(exists|j:int| 0 <= j < scopes.len() && prefix(nested@,vstd::utf8::encode_utf8(#[trigger] scopes@[j]@)));
    assert(in_scope(sibling@,Some(&scopes)));
    assert(in_scope(nested@,Some(&scopes)));
    assert(wide);
    assert(limit == Some(32u64));
    assert(unknown is None);
    assert(same is Err && other is Err && child is Ok);
}

#[cfg(verus_keep_ghost)]
fn inventory_limits_are_inclusive_and_creation_is_phase_bound() {
    let ok = inventory_shape("released",4096,Some(1),1,129,3,3,5,5);
    let deep = inventory_shape("released",4096,Some(1),1,130,3,3,5,5);
    let zero = inventory_shape("released",4096,Some(0),1,129,3,3,5,5);
    let phase = inventory_shape("complete",4096,Some(1),1,129,3,3,5,5);
    let live = creation_intent("creating","creation-id","creation-id");
    let stale = creation_intent("publishing","creation-id","creation-id");
    assert(ok && !deep && !zero && !phase && live is Ok && stale is Err);
}

#[cfg(verus_keep_ghost)]
fn cursor_rejects_wrong_ancestor_before_changed_identity() {
    let e = fixture(false,4);
    let base = [97u8];
    let nested = [97u8,47u8,98u8];
    assert(nested@.take(1) =~= base@);
    let outside = cursor_identity("tree",false,"tree-copy","other",Some(&e));
    let changed = cursor_identity("dir",true,"dir","other",Some(&e));
    let root = cursor_identity("dir",false,"dir","id",Some(&e));
    assert(outside is Err && outside->Err_0@ == "disposal cursor outside exact output identity"@);
    assert(changed is Err && changed->Err_0@ == "overflow cursor original identity differs"@);
    assert(root is Ok);
    let fresh = || -> (ok:bool) ensures ok, { true };
    let file = manifest_path(&base,false,&nested,fresh);
    let member = manifest_path(&base,true,&nested,fresh);
    let duplicate = manifest_path(&base,true,&nested,|| -> (ok:bool) ensures !ok, { false });
    assert(file is Err && member is Ok && duplicate is Err);
}

#[cfg(verus_keep_ghost)]
fn disposing_blocks_reuse_without_an_inode_read() {
    let r = reuse(Some((&7u8,"disposing","id")),
        |_:&u8| -> (r:Result<(),String>) ensures r is Ok, { Ok(()) },
        || -> Result<String,String> requires false, { panic!(); });
    assert(r is Err && r->Err_0@ == "retained original unavailable, disposing or replaced"@);
}

#[cfg(verus_keep_ghost)]
fn file_mismatch_skips_identity_and_matching_bytes_still_need_the_original() {
    let wrong = published_file(Some(PublishedFile {
        tree:false, phase:"released", digest:Some("abc"), length:Some(3), identity:"id",
    }),"abc",4,|| -> Result<String,String> requires false, { panic!(); });
    let changed = published_file(Some(PublishedFile {
        tree:false, phase:"released", digest:Some("abc"), length:Some(3), identity:"id",
    }),"abc",3,|| -> (r:Result<String,String>) ensures r is Ok && r->Ok_0@ == "replacement"@,
        { Ok("replacement".to_string()) });
    assert(wrong == Ok::<bool,String>(false) && changed == Ok::<bool,String>(false));
}

#[cfg(verus_keep_ghost)]
fn unsealed_tree_skips_admission_and_member_reads() {
    let row = PublishedTree {record:&9u8,tree:true,producer:"host",phase:"released",sealed:false,identity:"id"};
    let result = published_tree(Some(row),"host",
        |_:&u8| -> Result<(),String> requires false, { panic!(); },
        || -> Result<String,String> requires false, { panic!(); },
        |_:&u8| -> Result<bool,String> requires false, { panic!(); });
    assert(result == Ok::<bool,String>(false));
}

#[cfg(verus_keep_ghost)]
fn post_read_replacement_overrides_a_digest_mismatch() {
    let e = fixture(false,4);
    let stable = |_:&Entry| -> (r:Result<(),String>) ensures r is Ok, { Ok(()) };
    let data = || -> (r:Result<(String,u64),String>)
        ensures r is Ok && r->Ok_0.0@ == "abcd"@ && r->Ok_0.1 == 4,
        { Ok(("abcd".to_string(),4)) };
    let good = published_member(Some(&e),"abcd",4,stable,data,stable);
    let wrong = published_member(Some(&e),"other",4,stable,data,stable);
    let replaced = published_member(Some(&e),"other",4,stable,data,
        |_:&Entry| -> (r:Result<(),String>) ensures r is Err && r->Err_0@ == "replaced"@,
            { Err("replaced".to_string()) });
    assert(good == Ok::<bool,String>(true) && wrong == Ok::<bool,String>(false));
    assert(replaced is Err && replaced->Err_0@ == "replaced"@);
}

#[cfg(verus_keep_ghost)]
fn creation_window_distinguishes_cleanup_from_new_readers() {
    let cleanup = valid_window(Some(Lifetime { created_at: None, deadline: 19 }), "sealing", 19, true, false, false);
    let reader = admit_window(Some(Lifetime { created_at: None, deadline: 19 }), 10);
    let forged = valid_window(Some(Lifetime { created_at: None, deadline: 19 }), "released", 19, true, false, false);
    let legacy = valid_window(None, "released", 19, false, false, false);
    let required = valid_window(None, "released", 19, true, false, false);
    let batch = valid_window(None, "released", 19, false, true, true);
    assert(cleanup && reader is Err && !forged && legacy && !required && !batch);
}

#[cfg(verus_keep_ghost)]
fn creation_admission_is_half_open_and_never_extends_expiry() {
    let rollback = admit_window(Some(Lifetime { created_at: Some(10), deadline: 15 }), 9);
    let first = admit_window(Some(Lifetime { created_at: Some(10), deadline: 15 }), 10);
    let last = admit_window(Some(Lifetime { created_at: Some(10), deadline: 15 }), 14);
    let expired = admit_window(Some(Lifetime { created_at: Some(10), deadline: 15 }), 15);
    let allowed = cap_expiry(14, Some(Lifetime { created_at: Some(10), deadline: 15 }));
    let clipped = cap_expiry(20, Some(Lifetime { created_at: Some(10), deadline: 15 }));
    let early = valid_window(Some(Lifetime { created_at: Some(10), deadline: 15 }), "publishing", 16, true, false, false);
    assert(rollback is Err && first is Ok && last is Ok && expired is Err);
    assert(allowed == 14 && clipped == 15 && !early);
    let release = valid_window(Some(Lifetime { created_at: Some(15), deadline: 15 }), "released", 15, true, true, true);
    let pending = valid_window(Some(Lifetime { created_at: Some(15), deadline: 15 }), "sealing", 15, true, false, true);
    let file = valid_window(Some(Lifetime { created_at: Some(15), deadline: 15 }), "released", 15, true, true, false);
    assert(release && !pending && !file);
}

#[cfg(verus_keep_ghost)]
fn diagnostic_expiry_preserves_the_longer_window_and_caps_at_birth_deadline() {
    let finite = Some(Lifetime { created_at: Some(10), deadline: 15 });
    let limited = diagnostic_expiry(12, 10, 10, finite);
    let unchanged = diagnostic_expiry(12, 10, 1, None);
    let extended = diagnostic_expiry(12, 10, 10, None);
    let prior_over_cap = Some(Lifetime { created_at: Some(10), deadline: 15 });
    let clipped = diagnostic_expiry(16, 10, 1, prior_over_cap);
    assert(limited == 15 && unchanged == 12 && extended == 20 && clipped == 15);
}

#[cfg(verus_keep_ghost)]
fn diagnostic_expiry_saturates_before_applying_the_deadline() {
    let saturated = diagnostic_expiry(1, u64::MAX - 1, 2, None);
    let finite = Some(Lifetime { created_at: Some(10), deadline: u64::MAX - 1 });
    let limited = diagnostic_expiry(1, u64::MAX - 2, 3, finite);
    assert(saturated == u64::MAX && limited == u64::MAX - 1);
}

#[cfg(verus_keep_ghost)]
fn batch_admission_returns_the_first_denial() {
    let lookup = |id:&String| -> (row:Option<Option<Lifetime>>)
        ensures row == (if id@ == "legacy"@ { Some(None) } else if id@ == "late"@ {
            Some(Some(Lifetime {created_at:Some(3),deadline:8}))
        } else { None }),
    {
        if id.as_str() == "legacy" { Some(None) }
        else if id.as_str() == "late" { Some(Some(Lifetime {created_at:Some(3),deadline:8})) }
        else { None }
    };
    let ids = vec!["legacy".to_string(), "late".to_string(), "unknown".to_string()];
    let closed = admit_ids(&ids, 8, lookup);
    let missing = admit_ids(&ids, 7, lookup);
    assert(closed == Err::<(),Denial>(Denial::Closed(1)));
    assert(missing == Err::<(),Denial>(Denial::Missing));
}

#[cfg(verus_keep_ghost)]
fn directory_ttl_cannot_restart_after_replacement() {
    let birth = || -> (r:Result<Option<u64>,String>) ensures r == Ok::<Option<u64>,String>(Some(10u64)),
        { Ok(Some(10)) };
    let prior = directory_deadline(90, 20, Some(15), birth);
    let unsupported = directory_deadline(90, 20, Some(15),
        || -> (r:Result<Option<u64>,String>) ensures r == Ok::<Option<u64>,String>(None), { Ok(None) });
    let expired = directory_deadline(20, 20, Some(15),
        || -> Result<Option<u64>,String> requires false, { panic!(); });
    let missing = directory_deadline(90, 20, Some(15),
        || -> (r:Result<Option<u64>,String>) ensures r is Err, { Err("read".to_string()) });
    let saturated = metadata_expiry(u64::MAX - 1, 9, Some(4));
    let short = metadata_expiry(10, 7, Some(2));
    assert(prior == Ok::<u64,String>(25) && unsupported == Ok::<u64,String>(90));
    assert(expired == Ok::<u64,String>(20) && missing is Err);
    assert(saturated == u64::MAX && short == 12);
}

#[cfg(verus_keep_ghost)]
fn previous_deadline_is_authoritative_without_disk_access() {
    let w = Lifetime { created_at: Some(3), deadline: 10 };
    let kept = migrate(Some(w), Some(300), "released", 10, "id",
        || -> Result<u8,String> requires false, { panic!(); },
        |_:&u8| -> bool requires false, { panic!(); },
        |_:&u8| -> Result<String,String> requires false, { panic!(); },
        |_:&u8| -> Result<u64,String> requires false, { panic!(); },
        |_:&u8| -> Result<String,String> requires false, { panic!(); },
        || -> Result<u64,String> requires false, { panic!(); },
        |_:u64,_:u64| -> Result<Lifetime,String> requires false, { panic!(); });
    assert(kept == Ok::<Option<Lifetime>,String>(Some(w)));
}

#[cfg(verus_keep_ghost)]
fn absent_terminal_needs_a_finite_prior_expiry() {
    let resolve = || -> (p:Result<u8,String>) ensures p is Ok, { Ok(5) };
    let absent = |_:&u8| -> (b:bool) ensures b, { true };
    let identity = |_:&u8| -> Result<String,String> { Err("missing".to_string()) };
    let birth = |_:&u8| -> Result<u64,String> { Err("missing".to_string()) };
    let clock = || -> Result<u64,String> { Ok(1) };
    let build = |_:u64,_:u64| -> Result<Lifetime,String> { Err("unexpected".to_string()) };
    let ok = migrate(None,Some(60),"disposing",21,"id",resolve,absent,identity,birth,identity,clock,build);
    let bad = migrate(None,Some(60),"sealing",0,"id",resolve,absent,identity,birth,identity,clock,build);
    assert(ok == Ok::<Option<Lifetime>,String>(Some(Lifetime { created_at:None, deadline:21 })));
    assert(bad is Err && bad->Err_0@ == "terminal original has no finite expiry; preserve before migration"@);
}

#[cfg(verus_keep_ghost)]
fn migration_rechecks_identity_before_using_birth() {
    let resolve = || -> (p:Result<u8,String>) ensures p is Ok, { Ok(5) };
    let absent = |_:&u8| -> bool requires false, { panic!(); };
    let identity = |_:&u8| -> (id:Result<String,String>) ensures id is Ok && id->Ok_0@ == "id"@,
        { Ok("id".to_string()) };
    let other = |_:&u8| -> (id:Result<String,String>) ensures id is Ok && id->Ok_0@ == "other"@,
        { Ok("other".to_string()) };
    let birth = |_:&u8| -> (r:Result<u64,String>) ensures r == Ok::<u64,String>(10), { Ok(10) };
    let clock = || -> (r:Result<u64,String>) ensures r == Ok::<u64,String>(9), { Ok(9) };
    let build = |_:u64,_:u64| -> Result<Lifetime,String> { Err("unexpected".to_string()) };
    let changed = migrate(None,Some(60),"released",20,"id",resolve,absent,identity,birth,other,clock,build);
    let future = migrate(None,Some(60),"released",20,"id",resolve,absent,identity,birth,identity,clock,build);
    assert(changed is Err && changed->Err_0@ == "original identity changed while reading birth evidence"@);
    assert(future is Err && future->Err_0@ == "original birth time is in the future; preserve before migration"@);
}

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

#[cfg(verus_keep_ghost)]
fn seal_progress_requires_the_correct_save_and_returns_its_error(message: String) {
    let saved = |_: ()| -> (r: Result<(), String>) ensures r == Ok::<(), String>(()), { Ok(()) };
    let failed = |e: String| -> (r: Result<(), String>) ensures r == Err::<(), String>(e), { Err(e) };
    let normal = persist_seal(Ok(()), true, (), saved,
        |_: ()| -> (r: Result<(), String>) ensures r is Err, { Err("wrong branch".to_owned()) });
    assert(normal == Ok::<bool, String>(false));
    let overflow = persist_seal(Err(SealError::DirectoryCapacity), true, (),
        |_: ()| -> (r: Result<(), String>) ensures r is Err, { Err("wrong branch".to_owned()) }, saved);
    assert(overflow == Ok::<bool, String>(true));
    let refused = persist_seal(Err(SealError::TreeCapacity), false, (), saved, saved);
    assert(refused is Err && refused->Err_0@ == "tree identity manifest capacity; preserve original"@);
    let observation = persist_seal(Err(SealError::Observation(message.clone())), true, (), saved, saved);
    assert(observation is Err && observation->Err_0@ == message@);
    let ordinary_error = persist_seal(Ok(()), true, message.clone(), failed,
        |_: String| -> (r: Result<(), String>) ensures r is Ok, { Ok(()) });
    assert(ordinary_error is Err && ordinary_error->Err_0@ == message@);
    let overflow_error = persist_seal(Err(SealError::TreeCapacity), true, message.clone(),
        |_: String| -> (r: Result<(), String>) ensures r is Ok, { Ok(()) }, failed);
    assert(overflow_error is Err && overflow_error->Err_0@ == message@);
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

#[cfg(verus_keep_ghost)]
fn allocation_measurement_preserves_known_bytes_and_rejects_overflow() {
    proof { reveal_with_fuel(observed_allocation, 4); }
    let entry = |allocated: Option<u64>| -> (row: Entry)
        ensures row.allocated_bytes == allocated, row.bytes == 1,
    {
        Entry {
            path: "file".to_string(), identity: "id".to_string(), stamp: "stamp".to_string(),
            bytes: 1, directory: false, allocated_bytes: allocated,
        }
    };
    let partial = Manifest {
        entries: vec![entry(Some(7)), entry(None), entry(Some(5))],
        pending: Vec::new(), sealed: true, bytes: 12,
    };
    let (known, complete) = measured_allocation(&partial);
    assert(known == Some(12u64) && !complete);
    let overflow = Manifest {
        entries: vec![entry(Some(u64::MAX)), entry(Some(1))],
        pending: Vec::new(), sealed: true, bytes: u64::MAX,
    };
    let (known, complete) = measured_allocation(&overflow);
    assert(known is None && !complete);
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
