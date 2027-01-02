//! 交接边界的独立预期，直接消费真实 Verus 实现。
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
#[path = "../../runner/src/retained_artifacts/verified_release.rs"]
mod policy;
#[cfg(not(verus_keep_ghost))]
use chrono_harness::verified_release as policy;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

#[cfg(not(verus_keep_ghost))]
use chrono_harness::retained_artifacts::retention as accounting;
#[cfg(not(verus_keep_ghost))]
use chrono_harness::verified_identifiers as identifiers;
#[cfg(verus_keep_ghost)]
use policy::accounting;
#[cfg(verus_keep_ghost)]
use policy::directory;
#[cfg(verus_keep_ghost)]
use policy::identifiers;

#[cfg(verus_keep_ghost)]
#[path = "support/retention_frontier.rs"]
mod retention_frontier;

verus! {
#[cfg(verus_keep_ghost)]
fn collection_members_preserve_scope_original_address_and_failure() {
    use policy::blobs::{Blob, include_member, include_scope, restage_member, restage_conflict};
    let no_scope = || -> Result<u8, String> requires false, { panic!(); };
    let mut scope = Some(7u8);
    let rejected = include_scope(&mut scope, Err("directory refused".to_string()), no_scope);
    assert(rejected is Err && rejected->Err_0@ == "directory refused"@ && scope == Some(7u8));
    let repeated = include_scope(&mut scope, Ok(()), no_scope);
    assert(repeated is Ok && scope == Some(7u8));
    let acquire = || -> (out: Result<u8,String>) ensures out == Ok::<u8,String>(4), { Ok(4) };
    let mut missing = None;
    let opened = include_scope(&mut missing, Ok(()), acquire);
    assert(opened is Ok && missing == Some(4u8));

    let stored = Blob { schema: "schema".to_string(), storage: "source".to_string(), sha256: "old".to_string(), length: 3 };
    let complete = |_: &str| -> (out: Result<Option<(String,u64)>,String>)
        ensures out is Ok && out->Ok_0 is Some && out->Ok_0->Some_0.0@ == "new"@ && out->Ok_0->Some_0.1 == 3,
    { Ok(Some(("new".to_string(),3))) };
    proof {
        reveal_strlit("");
        reveal_strlit("member");
        reveal_strlit("old");
        reveal_strlit("new");
        reveal_strlit("collected original digest/length: ");
        reveal_strlit("collected original digest/length: member");
        let member_bytes = vstd::utf8::encode_utf8("member"@);
        let empty = "".spec_bytes();
        assert(empty =~= Seq::<u8>::empty());
        assert(member_bytes.take(0) =~= empty);
        assert(policy::units::byte_prefix(member_bytes, empty));
        assert("old"@ != "new"@);
        assert("collected original digest/length: "@ + "member"@ =~= "collected original digest/length: member"@);
    }
    let mismatch = include_member(stored, Ok("member".to_string()), "", complete);
    assert(mismatch is Err && mismatch->Err_0@ == "collected original digest/length: member"@);

    let original = Blob { schema: "schema".to_string(), storage: "source".to_string(), sha256: "old".to_string(), length: 3 };
    let stage = |_: &Blob| -> (out: Result<Blob,String>) ensures out is Ok
        && out->Ok_0.storage@ == "new-address"@ && out->Ok_0.sha256@ == "old"@ && out->Ok_0.length == 3,
    { Ok(Blob { schema: "schema".to_string(), storage: "new-address".to_string(), sha256: "old".to_string(), length: 3 }) };
    let restored = restage_member(Ok(Some(original)), stage);
    assert(restored is Ok && restored->Ok_0 is Some
        && restored->Ok_0->Some_0.0@ == "source"@ && restored->Ok_0->Some_0.1.storage@ == "new-address"@);
    let no_stage = |_: &Blob| -> Result<Blob,String> requires false, { panic!(); };
    let skipped = restage_member(Ok(None), no_stage);
    assert(skipped is Ok && skipped->Ok_0 is None);
    let repeated = restage_conflict(Some(true));
    assert(repeated is Ok);
    let conflict = restage_conflict(Some(false));
    assert(conflict is Err && conflict->Err_0@ == "nested artifact storage conflict"@);
}

#[cfg(verus_keep_ghost)]
fn staging_prefers_the_original_and_observes_collisions_before_enrollment() {
    use policy::blobs::{Blob, stage_content, stage_placement, stage_enrollment};
    let no_publish = |_: &str, _: &str, _: u64| -> Result<bool,String> requires false, { panic!(); };
    let no_copy = || -> Result<Blob,String> requires false, { panic!(); };
    let imported = Blob { schema: "schema".to_string(), storage: "import".to_string(), sha256: "old".to_string(), length: 3 };
    let reuse = stage_content("upload/", ("old".to_string(),3), Some(imported), no_publish, no_copy);
    assert(reuse is Ok && reuse->Ok_0.storage@ == "import"@);
    let publish = |_: &str, _: &str, _: u64| -> (out: Result<bool,String>) ensures out == Ok::<bool,String>(true), { Ok(true) };
    proof {
        reveal_strlit("upload/");
        reveal_strlit("blobs/");
        reveal_strlit("old");
        reveal_strlit("upload/blobs/old");
        assert("upload/"@ + "blobs/"@ + "old"@ =~= "upload/blobs/old"@);
    }
    let original = stage_content("upload/", ("old".to_string(),3), None, publish, no_copy);
    assert(original is Ok && original->Ok_0.storage@ == "upload/blobs/old"@ && original->Ok_0.sha256@ == "old"@);

    let different = || -> (out: Result<(String,u64),String>) ensures out is Ok && out->Ok_0.0@ == "new"@ && out->Ok_0.1 == 3,
    { Ok(("new".to_string(),3)) };
    let no_install = || -> Result<Option<u8>,u8> requires false, { panic!(); };
    let no_message = |_: u8| -> String requires false, { panic!(); };
    let collision = stage_placement(true,"old",3,different,no_install,no_message);
    assert(collision is Err && collision->Err_0@ == "retained artifact address collision"@);
    let raced = || -> (out: Result<Option<u8>,u8>) ensures out == Ok::<Option<u8>,u8>(Some(9)), { Ok(Some(9)) };
    let message = |_:u8| -> (out:String) ensures out@ == "original persist error"@, { "original persist error".to_string() };
    let refusal = stage_placement(false,"old",3,different,raced,message);
    assert(refusal is Err && refusal->Err_0@ == "original persist error"@);
    let no_accept = || -> bool requires false, { panic!(); };
    let no_enroll = || -> Result<bool,String> requires false, { panic!(); };
    let enrollment = stage_enrollment(false, no_accept, no_enroll);
    assert(enrollment == Ok::<bool,String>(false));
}

#[cfg(verus_keep_ghost)]
fn retention_policy_first_observation_and_original_fallback() {
    use accounting::{policy_source, open_policy, admit_policy_scope, inventory_attachment};
    let no_read = |_: u8| -> Result<Vec<u8>, String> requires false, { panic!(); };
    let failed = policy_source(Err::<Option<u8>, String>("original read refused".to_owned()), Some(&[8u8]), no_read);
    assert(failed is Err && failed->Err_0@ == "original read refused"@);
    let fallback = policy_source(Ok::<_, String>(None::<u8>), Some(&[8u8]), no_read);
    assert(fallback is Ok && fallback->Ok_0 is Some && !fallback->Ok_0->Some_0.1);
    assert(fallback->Ok_0->Some_0.0@ == seq![8u8]);
    let no_install = |_: Vec<u8>, _: bool| -> Result<u8, String> requires false, { panic!(); };
    let absent = open_policy(Ok(None), no_install);
    assert(absent == Ok::<Option<u8>, String>(None));
    let relative = admit_policy_scope(&[0u8], &[], Err("original relative error".to_owned()));
    assert(relative is Err && relative->Err_0@ == "original relative error"@);
    let legacy = || -> (out: bool) ensures out, { true };
    let no_namespace = || -> Result<(), String> requires false, { panic!(); };
    let protected = inventory_attachment(Ok::<u8, String>(17), legacy, no_namespace);
    assert(protected is Err && protected->Err_0@ == "aggregate output retention requires explicit owner cutover; originals preserved"@);
}

#[cfg(verus_keep_ghost)]
fn retention_transaction_custody_keeps_the_exact_owner_and_first_error() {
    use accounting::{prepare_transaction, activate_transaction, retire_declared};
    let no_birth = || -> Result<u8, String> requires false, { panic!(); };
    let no_save = |_: &u8| -> Result<(), String> requires false, { panic!(); };
    let original = prepare_transaction(Some(12u8), no_birth, no_save);
    assert(original == Ok::<u8, String>(12));
    let acquire = |record: &u8| -> (out: Result<u16, String>) requires *record == 12,
        ensures out == Ok::<u16, String>(27), { Ok(27) };
    // The active record and lease are different types in production too. A
    // failed durable save must prevent returning that exact lease.
    let bind = |record: u8, lease: &u16| -> (out: u8) requires record == 12 && *lease == 27,
        ensures out == 31, { 31 };
    let refused = |record: &u8| -> (out: Result<(), String>) requires *record == 31,
        ensures out is Err && out->Err_0@ == "durable attachment refused"@,
    { Err("durable attachment refused".to_owned()) };
    let activated = activate_transaction(12u8, acquire, bind, refused);
    assert(activated is Err && activated->Err_0@ == "durable attachment refused"@);
    let busy = |record: &u8| -> (out: Result<Option<u16>, String>) requires *record == 12,
        ensures out == Ok::<Option<u16>, String>(None), { Ok(None) };
    let no_dispose = |_: u8, _: u16| -> Result<(), String> requires false, { panic!(); };
    let no_finish = || -> Result<bool, String> requires false, { panic!(); };
    let retired = retire_declared(12u8, Ok(true), busy, no_dispose, no_finish);
    assert(retired == Ok::<bool, String>(false));
}

#[cfg(verus_keep_ghost)]
fn retention_metadata_visit_and_materialization_respect_selected_edges() {
    use accounting::partition::{metadata_member, role_visit, round_original};
    use accounting::{stage_creation, diagnostic_identity, reservation_birth};
    let no_regular = || -> Result<bool, String> requires false, { panic!(); };
    let no_identity = || -> Result<String, String> requires false, { panic!(); };
    let names: &[&str] = &["known"];
    proof { reveal_strlit("known"); reveal_strlit("unknown"); }
    let refused = metadata_member(names, "unknown", no_regular, no_identity);
    assert(refused is Err && refused->Err_0@ == "unknown metadata member; preserve directory"@);
    let ordinary = || -> (chosen: bool) ensures !chosen, { false };
    let no_retirement = |_: usize| -> (Result<bool, String>, usize) requires false, { panic!(); };
    let unchanged = |before: usize| -> (out: (Result<bool, String>, usize)) requires before == 3,
        ensures out.0 is Err && out.0->Err_0@ == "original role error"@ && out.1 == before,
    { (Err("original role error".to_owned()), before) };
    let visit = role_visit(true, 3, ordinary, no_retirement, unchanged);
    assert(visit.0 is Err && visit.0->Err_0@ == "original role error"@ && visit.1 == 4);
    let no_inspect = |_: &str| -> bool requires false, { panic!(); };
    let original = round_original("selected", true, true, Some("retiring"), no_inspect);
    assert(original == Some("selected"));
    let no_tree = || -> Result<(), String> requires false, { panic!(); };
    let no_copy = |_: &u8| -> Result<(), String> requires false, { panic!(); };
    let no_file = || -> Result<(), String> requires false, { panic!(); };
    let denied = stage_creation(true, false, Some(&5u8), no_tree, no_copy, no_file);
    assert(denied is Err && denied->Err_0@ == "bound creation inode missing; preserve intent"@);
    proof { reveal_strlit("disposing"); reveal_strlit("publishing"); reveal_strlit("released"); reveal_strlit("sealing"); }
    let denied = diagnostic_identity("disposing", "original", no_identity);
    assert(denied is Err && denied->Err_0@ == "diagnostic original is unfinished, disposing or replaced"@);
    let born = || -> (out: Result<u64, String>) ensures out == Ok::<u64, String>(9), { Ok(9) };
    let clock = || -> (out: Result<u64, String>) ensures out == Ok::<u64, String>(8), { Ok(8) };
    let no_window = |_: u64, _: u64| -> Result<u8, String> requires false, { panic!(); };
    let future = reservation_birth(Some(60), born, clock, no_window);
    assert(future is Err && future->Err_0@ == "original birth time is in the future"@);
}

#[cfg(verus_keep_ghost)]
fn full_unit_registration_reads_paths_before_decoding_any_section() {
    use policy::units::{admit_full_execution_units, Unit};
    use std::collections::BTreeMap;

    let unavailable_block = || -> Option<&u8> requires false, { panic!(); };
    let unavailable_paths = || -> Result<(), String> requires false, { panic!(); };
    let object = |_: &u8| -> Option<&u8> requires false, { panic!(); };
    let units = |_: &u8| -> Result<(BTreeMap<String, Unit>, usize), String> requires false, { panic!(); };
    let shared = |_: &u8| -> Result<u16, String> requires false, { panic!(); };
    let report = |_: &u8| -> Option<&str> requires false, { panic!(); };
    let path = |_: &str| -> Result<(), String> requires false, { panic!(); };
    let limits = |_: &u8| -> Result<u32, String> requires false, { panic!(); };
    let bounds = |_: &u32| -> Result<(), String> requires false, { panic!(); };
    let rows = |_: &BTreeMap<String, Unit>| -> Result<(), String> requires false, { panic!(); };
    let disabled = admit_full_execution_units(
        Some(2), unavailable_block, unavailable_paths, object, units, shared, report, path, limits, bounds, rows,
    );
    assert(disabled is Ok && disabled->Ok_0 is None);

    let overlap = || -> (out: Result<(), String>)
        ensures out is Err && out->Err_0@ == "conflicting paths"@,
    { Err("conflicting paths".to_owned()) };
    let registration = 1u8;
    let lookup = || -> (out: Option<&u8>) ensures out == Some(&registration), { Some(&registration) };
    let failed = admit_full_execution_units(
        Some(5), lookup, overlap, object, units, shared, report, path, limits, bounds, rows,
    );
    assert(failed is Err && failed->Err_0@ == "conflicting paths"@);
}

#[cfg(verus_keep_ghost)]
fn prepared_identity_and_upload_refusals_keep_later_operations_unselected() {
    use policy::prepared::{admit_prepared_identity, admit_result_originals, observe_prepared_parents, PreparedIdentity};
    use policy::prepared_artifacts::{Original, upload_contains};
    use policy::units::byte_prefix;
    use vstd::string::StringSliceAdditionalSpecFns;
    use vstd::utf8::{encode_utf8, is_ascii_chars, is_ascii_chars_encode_utf8};
    broadcast use vstd::array::group_array_axioms;

    let input = PreparedIdentity {
        schema: "wrong", request_digest: "recorded", source: "local", requested_source: "local",
        profile: "profile", candidate: "candidate", base: Some("base"), initial: false,
        standalone_profile: false, context: false, scope: false,
    };
    proof { reveal_strlit("wrong"); reveal_strlit("current"); }
    let no_digest = || -> Result<String, String> requires false, { panic!(); };
    let no_profile = |_: bool| -> Result<&str, String> requires false, { panic!(); };
    let no_predicate = || -> (out: bool) requires false, ensures !out, { panic!(); };
    let no_oid = |_: &str| -> Result<(), String> requires false, { panic!(); };
    let denied = admit_prepared_identity(&input, "current", no_digest, no_profile, no_predicate, no_predicate, no_oid);
    assert(denied is Err && denied->Err_0@ == "prepared check identity/scope mismatch"@);

    let originals = [Original { path: "x".to_owned(), sha256: "hash".to_owned() }];
    let rows: &[Original] = &originals;
    let upload = "upload/";
    let read = || -> (out: Result<(), String>) ensures out == Ok::<(), String>(()), { Ok(()) };
    let no_initial = |_: &str| -> Result<(), String> requires false, { panic!(); };
    assert(!upload_contains(rows@, Some(upload))) by {
        reveal_strlit("x");
        reveal_strlit("upload/");
        assert(rows@[0].path@ == "x"@);
        assert(is_ascii_chars("x"@));
        assert forall|i: int| 0 <= i < upload@.len() implies (upload@[i] as u32) < 128 by {
            assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6);
        }
        assert(is_ascii_chars(upload@));
        is_ascii_chars_encode_utf8("x"@);
        is_ascii_chars_encode_utf8(upload@);
        assert(encode_utf8(rows@[0].path@).len() == 1 && upload.spec_bytes().len() == 7);
        assert(!byte_prefix(encode_utf8(rows@[0].path@), upload.spec_bytes()));
        if upload_contains(rows@, Some(upload)) {
            assert(byte_prefix(encode_utf8(rows@[0].path@), upload.spec_bytes()));
        }
    }
    let outside = admit_result_originals(Ok(()), rows, Some(upload), true, "candidate", read, no_initial);
    assert(outside is Err && outside->Err_0@ == "original evidence outside selected native upload root"@);

    let verify = |reader: &u8, candidate: &str| -> (out: Result<(), String>)
        requires *reader == 7, candidate@ == "candidate"@,
        ensures out is Err && out->Err_0@ == "configuration rejected"@,
    { Err("configuration rejected".to_owned()) };
    let no_parents = |_: &u8, _: &str| -> Result<usize, String> requires false, { panic!(); };
    let denied = observe_prepared_parents(7u8, "candidate", verify, no_parents);
    assert(denied is Err && denied->Err_0@ == "configuration rejected"@);
}

#[cfg(verus_keep_ghost)]
fn native_provider_config_returns_the_only_complete_flag_value() {
    use policy::prepared::Action;
    use policy::prepared_artifacts::{provider_config, provider_config_at};

    let mut action = Action {
        operation: "provider".to_owned(),
        tool: "ci".to_owned(),
        argv: vec!["--config".to_owned(), "wanted.json".to_owned(), "--config".to_owned()],
    };
    proof {
        reveal_strlit("wanted.json");
        reveal_strlit("--config");
        assert(provider_config_at(action.argv@, 0));
        assert forall|i: int| #[trigger] provider_config_at(action.argv@, i) implies i == 0 by {
            if i == 1 { assert(action.argv@[1]@ != "--config"@); }
        }
    }
    let selected = provider_config(Some(&action));
    assert(selected is Ok && selected->Ok_0@ == "wanted.json"@);
    action.argv.push("nearby.json".to_owned());
    assert(provider_config_at(action.argv@, 0) && provider_config_at(action.argv@, 2));
    let rejected = provider_config(Some(&action));
    assert(rejected is Err && rejected->Err_0@ == "native producer requires one explicit provider --config"@);
}

#[cfg(verus_keep_ghost)]
fn addressed_original_reads_back_the_same_path_and_never_replays_publication() {
    use policy::prepared_artifacts::{keep_addressed_original, write_local_original, LocalOriginal};
    let bytes: &[u8] = &[7, 8];
    let publish = |path: &str, actual: &[u8]| -> (out: Result<bool, String>)
        requires path@ == "original"@, actual@ == seq![7u8, 8u8],
        ensures out == Ok::<bool, String>(true),
    { Ok(true) };
    let local = |_: &str, _: &[u8]| -> Result<(), String> requires false, { panic!(); };
    let observe = |path: &str| -> (out: Result<u8, String>)
        requires path@ == "original"@,
        ensures out == Ok::<u8, String>(19),
    { Ok(19) };
    let original = keep_addressed_original("original", bytes, publish, local, observe);
    assert(original == Ok::<u8,String>(19));

    let unread_write = |_: u8, _: &[u8]| -> Result<(), String> requires false, { panic!(); };
    let different = || -> (out: Result<Vec<u8>, String>)
        ensures out is Ok && out->Ok_0@ == seq![7u8, 9u8],
    { Ok(vec![7, 9]) };
    let refused = write_local_original(Ok(LocalOriginal::Present), bytes, unread_write, different);
    assert(refused is Err && refused->Err_0@ == "addressed original bytes mismatch"@);
}

#[cfg(verus_keep_ghost)]
fn prepared_input_inventory_uses_the_observed_digest_before_binding() {
    use policy::prepared::{admit_initial_inventory, admit_input_profile};

    let file = || -> (out: Result<&str, String>)
        ensures out is Err && out->Err_0@ == "profile selection failed"@,
    { Err("profile selection failed".to_owned()) };
    let bound = |_: &u8, _: &str, _: &str| -> Result<(), String> requires false, { panic!(); };
    let existing = |_: &u8, _: &str| -> Result<(String, usize), String> requires false, { panic!(); };
    let rejected = admit_initial_inventory(&1u8, "host", "regular", true, file, bound, existing);
    assert(rejected is Err && rejected->Err_0@ == "profile selection failed"@);

    let read = |path: &str| -> (out: Result<String, String>)
        requires path@ == "profile"@,
        ensures out is Ok && out->Ok_0@ == "different"@,
    { Ok("different".to_owned()) };
    let unread = |_: &str| -> Result<(), String> requires false, { panic!(); };
    proof {
        reveal_strlit("different");
        reveal_strlit("expected");
    }
    let rejected = admit_input_profile(Some(("profile", "expected")), read, unread);
    assert(rejected is Err && rejected->Err_0@ == "initial profile identity drift"@);
}

#[cfg(verus_keep_ghost)]
fn participation_keeps_marker_and_owner_stream_precedence() {
    use policy::prepared::{dispatch_participation, participation_output, ParticipationError};

    let no_marker = || -> Option<bool> requires false, { panic!(); };
    let mismatch = || -> (out: Option<bool>) ensures out == Some(false), { Some(false) };
    let no_launch = |_: u8| -> Result<u8, String> requires false, { panic!(); };
    let absent = dispatch_participation(None, no_marker, no_launch);
    assert(absent == Ok::<Option<u8>, String>(None));
    let refused = dispatch_participation(Some(8), mismatch, no_launch);
    assert(refused is Err && refused->Err_0@ == "check participation root mismatch"@);
    let no_owner = || -> Result<&str, String> requires false, { panic!(); };
    let missing = participation_output(None, None, false, false, None, None, no_owner);
    assert(missing is Err && missing->Err_0 is MissingExit);
    let bad_owner = || -> (out: Result<&str, String>)
        ensures out is Err && out->Err_0@ == "owner original"@,
    { Err("owner original".to_owned()) };
    let rejected = participation_output(None, Some(256), false, true, Some("out"), Some("err"), bad_owner);
    assert(rejected is Err && rejected->Err_0 is OwnerStderr
        && rejected->Err_0->OwnerStderr_0@ == "owner original"@);
    let owner = || -> (out: Result<&str, String>) ensures out == Ok::<&str, String>("owner"), { Ok("owner") };
    let presented = participation_output(None, Some(7), false, true, Some("out"), Some("err"), owner);
    assert(presented == Ok::<_, ParticipationError>((7u8, "out", "err", "owner")));
}

#[cfg(verus_keep_ghost)]
fn trace_gaps_precede_receipt_expansion(process: Option<u8>, facts: Option<u8>) {
    use policy::judge_evidence::trace_request;
    let result = trace_request(process, facts, Some("expired".to_string()),
        |reason: String| -> (v: u8) requires reason@ == "expired"@, ensures v == 1, { 1 },
        |_: u8, _: Option<u8>| -> (v: Result<u8, String>) requires false, { Ok(0) });
    if process.is_some() || facts.is_some() {
        assert(result is Err && result->Err_0@ == "E_PROCESS_TRACE: inconsistent availability"@);
    } else {
        assert(result == Ok::<u8, String>(1));
    }
}

#[cfg(verus_keep_ghost)]
fn trace_expansion_uses_both_inputs_and_hides_the_cause(p: u8, facts: Option<u8>, cause: String) {
    use policy::judge_evidence::trace_request;
    let result = trace_request(Some(p), facts, None,
        |_: String| -> (v: u8) requires false, { 0 },
        |actual: u8, received: Option<u8>| -> (v: Result<u8, String>)
            requires actual == p, received == facts,
            ensures v == Err::<u8, String>(cause), { Err(cause) });
    assert(result is Err && result->Err_0@ == "E_PROCESS_TRACE: inconsistent receipt"@);
}

#[cfg(verus_keep_ghost)]
fn trace_write_distinguishes_prefix_from_completion(digest: &str, stdin: &str, error: i32)
    requires identifiers::digest_format(vstd::utf8::encode_utf8(digest@)),
{
    use policy::judge_evidence::{TraceWrite, valid_trace_write};
    let prefix = valid_trace_write(stdin, Some(TraceWrite {
        bytes: 1, digest, complete: false, errno: Some(error),
    }));
    let complete = valid_trace_write(stdin, Some(TraceWrite {
        bytes: 1, digest, complete: true, errno: Some(error),
    }));
    assert(prefix && !complete);
}

#[cfg(verus_keep_ghost)]
fn trace_rejection_never_renders_private_data(code: Option<&str>) {
    let result = policy::judge_evidence::trace_projection(false, code,
        |_: Option<&str>| -> (v: u8) requires false, { 0 });
    assert(result is Err && result->Err_0@ == "invalid process digests"@);
}

#[cfg(verus_keep_ghost)]
fn collection_selects_all_and_only_owners(units: &std::collections::BTreeMap<String, policy::Unit>,
    selected: &std::collections::BTreeSet<String>, owner: String, other: String, shared: String)
    requires vstd::laws_cmp::obeys_cmp::<String>(),
        vstd::std_specs::btree::btree_map_wf(units), vstd::std_specs::btree::btree_set_inv(selected),
        units@.contains_key(owner),
        units@.contains_key(other), units@[owner].tests@.contains(shared),
        units@[other].tests@.contains(shared), selected.deep_view().contains(shared@),
{
    let result = policy::required(units, selected);
    assert(result@.contains(owner) && result@.contains(other));
}

#[cfg(verus_keep_ghost)]
fn collection_skips_empty_and_unselected_registrations(
    units: &std::collections::BTreeMap<String, policy::Unit>,
    selected: &std::collections::BTreeSet<String>, id: String,
)
    requires vstd::laws_cmp::obeys_cmp::<String>(),
        vstd::std_specs::btree::btree_map_wf(units), vstd::std_specs::btree::btree_set_inv(selected),
        !units@.contains_key(id)
        || (forall|i:int| 0 <= i < units@[id].tests.len() ==> !selected.deep_view().contains(#[trigger] units@[id].tests@[i]@)),
{
    let result = policy::required(units, selected);
    assert(!result@.contains(id));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn full_unit_limits_include_both_endpoints() {
    expect_true(!policy::nonempty_registration(0));
    expect_true(policy::nonempty_registration(1));
    expect_true(!policy::collection_limit(None));
    expect_true(!policy::collection_limit(Some(0)));
    expect_true(policy::collection_limit(Some(1)));
    expect_true(policy::collection_limit(Some(67108864)));
    expect_true(!policy::collection_limit(Some(67108865)));
}

#[cfg(verus_keep_ghost)]
fn full_unit_id_and_empty_tests_precede_the_path(
    invalid: &String, valid: &String, unit: &policy::units::Unit,
)
    requires !policy::units::full_unit_id(*invalid), policy::units::full_unit_id(*valid),
        unit.tests@.len() == 0,
{
    use policy::units::{FullUnitError, admit_full_unit_row};
    let forbidden = |_: &str| -> (result: Result<(), String>) requires false, { Ok(()) };
    let invalid_result = admit_full_unit_row(invalid, unit, &forbidden);
    assert(invalid_result matches Err(FullUnitError::InvalidId));
    let empty_result = admit_full_unit_row(valid, unit, &forbidden);
    assert(empty_result matches Err(FullUnitError::NoTests));
}

#[cfg(verus_keep_ghost)]
fn full_unit_preserves_the_error_for_its_own_report<'a>(
    id: &String, unit: &'a policy::units::Unit, expected_path: &'a str,
)
    requires policy::units::full_unit_id(*id), unit.tests@.len() > 0,
        unit.report_path@ == expected_path@,
{
    use policy::units::{FullUnitError, admit_full_unit_row, artifact_result};
    let relative = |path: &'a str| -> (result: Result<(), String>)
        requires path@ == expected_path@,
        ensures result is Err && result->Err_0@ == "path observation failed"@,
    { Err("path observation failed".to_string()) };
    let result = admit_full_unit_row(id, unit, &relative);
    assert(result matches Err(FullUnitError::ReportPath(error))
        && error@ == "path observation failed"@) by {
        let (path, checked, admitted) =
            choose|path: &'a str, checked: Result<(), String>, admitted: Result<(), String>|
                path@ == unit.report_path@ && relative.ensures((path,), checked)
                && #[trigger] artifact_result(path, checked, admitted)
                && match admitted {
                    Ok(()) => result is Ok,
                    Err(error) => result matches Err(FullUnitError::ReportPath(reported))
                        && reported == error,
                };
        assert(relative.ensures((path,), checked));
        assert(checked is Err && admitted == checked);
    }
}

#[cfg(verus_keep_ghost)]
fn report_names_preserve_all_contexts_and_first_errors<'a>(evidence: &'a str, a: &'a str, b: &'a str) {
    use policy::units::{report_outputs, reserved_inputs, reserved_through};
    let args = [Some("--context"), Some(a), None, Some("--context"), Some(b), None, Some("--context")];
    let reserved = reserved_inputs(Some(evidence), &args);
    proof { reveal_with_fuel(reserved_through, 8); }
    assert(reserved@ == seq![".chrono-harness/state/report.json", ".chrono-harness/state/integration.json",
        ".chrono-harness/state/context.json", ".chrono-harness/state/inputs.json", evidence, a, b]);
    let adjacent = reserved_inputs(None, &[Some("--context"), Some("--context"), Some(b)]);
    assert(adjacent.len() == 6 && adjacent@[4] == "--context" && adjacent@[5] == b);
    let units = vec![a, b];
    let outputs = report_outputs(Some(evidence), Some(Some(units)));
    assert(outputs is Ok && outputs.unwrap()@ =~= seq![evidence, a, b]);
    let no_collection = report_outputs(None, None);
    let no_units = report_outputs(Some(a), None);
    let no_path = report_outputs(Some(b), Some(None));
    assert(no_collection == Err::<Vec<&str>, &str>("collection report path"));
    assert(no_units == Err::<Vec<&str>, &str>("unit definitions"));
    assert(no_path == Err::<Vec<&str>, &str>("unit report path"));
}

#[cfg(verus_keep_ghost)]
fn last_publication_must_avoid_the_reserved_input<'a>(first: &'a str, last: &'a str) {
    use vstd::string::StringSliceAdditionalSpecFns;
    let names = [first, last];
    let reserved = [last];
    use policy::units::{admit_publications, component_overlap, disjoint_before, parts_of};
    let split = |name:&'a str| -> (out:Vec<&'a [u8]>)
        ensures out.len() == 1, out@[0]@ == name.spec_bytes(), { vec![name.as_bytes()] };
    let ok = admit_publications(&names, &reserved, split);
    assert(!ok) by {
        if ok {
            let (outputs, inputs) = choose|outputs:Seq<Vec<&'a [u8]>>, inputs:Seq<Vec<&'a [u8]>>|
                #[trigger] parts_of(names@, split, outputs) && #[trigger] parts_of(reserved@, split, inputs)
                && (forall|j:int| 0 <= j < outputs.len() ==>
                    disjoint_before((#[trigger] outputs[j])@, outputs, j)
                    && disjoint_before(outputs[j]@, inputs, inputs.len() as int));
            assert(split.ensures((last,), outputs[1]));
            assert(split.ensures((last,), inputs[0]));
            assert(outputs[1]@[0]@ == inputs[0]@[0]@);
            assert(component_overlap(outputs[1]@, inputs[0]@));
            assert(disjoint_before(outputs[1]@, inputs, 1));
        }
    }
}

#[cfg(verus_keep_ghost)]
fn collection_admission_keeps_errors_and_accepts_the_exact_state_prefix(path: &str, error: String) {
    use policy::units::{admit_artifact, admit_id};
    let rejected = admit_artifact(path, Err(error));
    assert(rejected == Err::<(), String>(error));
    let root = ".chrono-harness/state/";
    let bytes = root.as_bytes();
    assert(bytes@.take(bytes.len() as int) =~= bytes@);
    expect_true(admit_artifact(root, Ok(())).is_ok());
    proof {
        reveal_strlit("");
        vstd::utf8::encode_utf8_decode_utf8(""@);
    }
    expect_true(admit_id("").is_err());
}

#[cfg(verus_keep_ghost)]
fn equal_and_ancestor_destinations_conflict<'a>(root: &'a [u8], child: &'a [u8], neighbor: &'a [u8])
    requires root@ != neighbor@,
{
    let parent = vec![root];
    let descendant = vec![root, child];
    let sibling = vec![neighbor];
    let published = vec![parent, descendant];
    let reserved = vec![sibling];
    expect_true(!policy::disjoint_publications(&published, &reserved));
    let first = vec![vec![root]];
    let deeper = vec![vec![root, child]];
    expect_true(!policy::disjoint_publications(&first, &deeper));
    expect_true(!policy::disjoint_publications(&deeper, &first));
    expect_true(!policy::disjoint_publications(&first, &first));
    expect_true(policy::disjoint_publications(&first, &reserved));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn state_publication_families_use_the_registered_prefixes() {
    let run = ".chrono-harness/state/run-".as_bytes();
    let import = ".chrono-harness/state/import-".as_bytes();
    let base = ".chrono-harness/state/base-".as_bytes();
    proof {
        assert(run@.take(run.len() as int) =~= run@);
        assert(import@.take(import.len() as int) =~= import@);
        assert(base@.take(base.len() as int) =~= base@);
    }
    expect_true(policy::reserved_family(run));
    expect_true(policy::reserved_family(import));
    expect_true(policy::reserved_family(base));
    proof {
        reveal_strlit(".chrono-harness/state/run-");
        reveal_strlit(".chrono-harness/state/import-");
        reveal_strlit(".chrono-harness/state/base-");
        vstd::utf8::encode_utf8_decode_utf8(".chrono-harness/state/run-"@);
        vstd::utf8::encode_utf8_decode_utf8(".chrono-harness/state/import-"@);
        vstd::utf8::encode_utf8_decode_utf8(".chrono-harness/state/base-"@);
    }
    expect_true(!policy::reserved_family(&[]));
}


#[cfg(verus_keep_ghost)]
fn initial_candidate_stops_before_an_unavailable_observer(parents:usize, expected:&str)
    requires parents > 0,
{
    let result = policy::verify_initial_binding(parents, Some(("profile", expected)),
        || -> (r:Result<(),String>) requires false { Ok(()) },
        |_unused:&str| -> (r:Result<String,String>) requires false { Ok(String::new()) });
    assert(result is Err && result.unwrap_err()@ == "prepared initial candidate has parents"@);
}

#[cfg(verus_keep_ghost)]
fn initial_candidate_preserves_failed_contract_and_skips_profile(error:String) {
    let result = policy::verify_initial_binding(0, Some(("profile","digest")),
        || -> (r:Result<(),String>) ensures r == Err::<(),String>(error) { Err(error) },
        |_unused:&str| -> (r:Result<String,String>) requires false { Ok(String::new()) });
    assert(result == Err::<(), String>(error));
}

#[cfg(verus_keep_ghost)]
fn initial_candidate_accepts_an_unpinned_contract_without_reading() {
    let result = policy::verify_initial_binding(0, None,
        || -> (r:Result<(),String>) ensures r == Ok::<(),String>(()) { Ok(()) },
        |_unused:&str| -> (r:Result<String,String>) requires false { Ok(String::new()) });
    assert(result == Ok::<(), String>(()));
}

#[cfg(verus_keep_ghost)]
fn pinned_initial_profile_requires_the_observed_digest(path:&str, expected:&str, observed:Result<String,String>) {
    let result = policy::verify_initial_binding(0, Some((path, expected)),
        || -> (r:Result<(),String>) ensures r == Ok::<(),String>(()) { Ok(()) },
        |selected:&str| -> (r:Result<String,String>) requires selected == path, ensures r == observed { observed });
    assert(match observed {
        Err(error) => result == Err::<(),String>(error),
        Ok(digest) => if digest@ == expected@ { result == Ok::<(),String>(()) }
            else { result is Err && result.unwrap_err()@ == "initial profile differs from candidate"@ },
    });
}


#[cfg_attr(not(verus_keep_ghost), test)]
fn report_reference_requires_an_exact_version_and_an_explicit_string() {
    proof {
        reveal_strlit("chrono-ci-check/v3"); reveal_strlit("chrono-ci-check/v2");
        reveal_strlit("retained-reference/v2"); reveal_strlit("retained-reference/v1");
        reveal_strlit("retained-reference/v2 "); reveal_strlit("chrono-ci-check/v3+");
        assert("chrono-ci-check/v3"@[17] != "chrono-ci-check/v2"@[17]);
        assert("retained-reference/v1"@[20] != "retained-reference/v2"@[20]);
        assert("retained-reference/v2"@.len() != "retained-reference/v2 "@.len());
        assert("chrono-ci-check/v3"@.len() != "chrono-ci-check/v3+"@.len());
    }
    expect_true(matches!(policy::publication_mode("chrono-ci-check/v3", None), Ok(false)));
    expect_true(matches!(policy::publication_mode("chrono-ci-check/v2", None), Ok(false)));
    expect_true(matches!(policy::publication_mode("chrono-ci-check/v3", Some(Some("retained-reference/v2"))), Ok(true)));
    expect_true(policy::publication_mode("chrono-ci-check/v3", Some(None)).is_err());
    expect_true(policy::publication_mode("chrono-ci-check/v3", Some(Some("retained-reference/v1"))).is_err());
    expect_true(policy::publication_mode("chrono-ci-check/v3", Some(Some("retained-reference/v2 "))).is_err());
    expect_true(policy::publication_mode("chrono-ci-check/v2", Some(Some("retained-reference/v2"))).is_err());
    expect_true(policy::publication_mode("chrono-ci-check/v3+", Some(Some("retained-reference/v2"))).is_err());
}

#[cfg(verus_keep_ghost)]
fn unit_test_selection_keeps_only_the_chosen_registration(
    example: String, harness: String, example_test: String, harness_test: String,
)
    requires
        vstd::laws_cmp::obeys_cmp::<String>(),
        identifiers::identifier(vstd::utf8::encode_utf8(example@)),
        identifiers::identifier(vstd::utf8::encode_utf8(harness@)),
        example@ != harness@,
        example_test@ != harness_test@,
{
    use policy::{judge_evidence::unit_tests, units::Unit};
    use std::collections::{BTreeMap, BTreeSet};

    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    let mut units = BTreeMap::new();
    units.insert(example.clone(), Unit {
        tests: vec![example_test.clone(), example_test.clone()],
        report_path: String::new(),
    });
    units.insert(harness.clone(), Unit {
        tests: vec![harness_test.clone()],
        report_path: String::new(),
    });
    let mut selected = BTreeSet::new();
    selected.insert(harness_test.clone());
    selected.insert(example_test.clone());

    broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
    assert(units.deep_view()[example@].0 =~= seq![example_test@, example_test@]);
    assert(units.deep_view()[harness@].0 =~= seq![harness_test@]);
    assert(selected.deep_view() =~= set![example_test@, harness_test@]);
    assert(selected.deep_view().filter(|name: Seq<char>| units.deep_view()[example@].0.contains(name))
        =~= set![example_test@]);
    assert(selected.deep_view().filter(|name: Seq<char>| units.deep_view()[harness@].0.contains(name))
        =~= set![harness_test@]);
    let example_tests = unit_tests(&example, &units, &selected);
    assert(example_tests is Ok);
    assert(example_tests->Ok_0.deep_view() =~= set![example_test@]);
    let harness_tests = unit_tests(&harness, &units, &selected);
    assert(harness_tests is Ok);
    assert(harness_tests->Ok_0.deep_view() =~= set![harness_test@]);

    let empty = unit_tests(&example, &units, &BTreeSet::new());
    assert(empty is Ok && empty->Ok_0.deep_view() =~= Set::<Seq<char>>::empty());
}

#[cfg(verus_keep_ghost)]
fn unit_test_selection_distinguishes_invalid_and_unknown_units(
    invalid: &String, unknown: &String,
    units: &std::collections::BTreeMap<String, policy::units::Unit>,
    selected: &std::collections::BTreeSet<String>,
)
    requires
        vstd::laws_cmp::obeys_cmp::<String>(),
        !identifiers::identifier(vstd::utf8::encode_utf8(invalid@)),
        vstd::std_specs::btree::btree_map_inv(units), vstd::std_specs::btree::btree_set_inv(selected),
        units.deep_view().contains_key(invalid@),
        identifiers::identifier(vstd::utf8::encode_utf8(unknown@)),
        !units.deep_view().contains_key(unknown@),
{
    use policy::judge_evidence::unit_tests;

    let invalid_result = unit_tests(invalid, units, selected);
    assert(invalid_result is Err && invalid_result->Err_0 is InvalidId);
    let unknown_result = unit_tests(unknown, units, selected);
    assert(unknown_result is Err && unknown_result->Err_0 is Unregistered);
}

#[cfg(verus_keep_ghost)]
fn scoped_environment_receipt(process: u64) {
    let project = |value: u64| -> (result: u64)
        ensures result == !value,
    { !value };
    let prepared = policy::scoped_report::judge_environment(process, true, project);
    let inherited = policy::scoped_report::judge_environment(process, false, project);
    assert(prepared.0 == process && prepared.1.is_none());
    assert(inherited.0 == !process && inherited.1 == Some("sha256"));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn prepared_check_selects_only_the_same_checkout_and_observed_source() {
    use policy::{prepared_endpoints, prepared_scope, source_selector_matches};
    proof { reveal_strlit("a"); reveal_strlit("b"); reveal_strlit("ci"); reveal_strlit("local");
        assert("a"@[0] != "b"@[0] && "ci"@[0] != "local"@[0]); }
    expect_true(prepared_scope(true, false, true, false, false));
    expect_true(prepared_scope(false, true, true, true, true));
    expect_true(prepared_scope(true, false, false, true, true));
    expect_true(!prepared_scope(false, false, false, false, false));
    expect_true(!prepared_scope(true, true, false, false, false));
    expect_true(!prepared_scope(true, false, true, true, false));
    expect_true(!prepared_scope(true, false, true, false, true));
    expect_true(prepared_endpoints(Some("a"), Some("a"), "b", "b", false, false));
    expect_true(prepared_endpoints(None, None, "a", "a", true, true));
    expect_true(!prepared_endpoints(Some("a"), None, "b", "b", false, false));
    expect_true(!prepared_endpoints(None, Some("a"), "b", "b", false, false));
    expect_true(!prepared_endpoints(Some("a"), Some("b"), "b", "b", false, false));
    expect_true(!prepared_endpoints(None, None, "a", "b", true, true));
    expect_true(!prepared_endpoints(None, None, "a", "a", true, false));
    expect_true(source_selector_matches("local", "local", None));
    expect_true(source_selector_matches("ci", "ci", Some(true)));
    expect_true(!source_selector_matches("local", "ci", Some(true)));
    expect_true(!source_selector_matches("ci", "ci", None));
    expect_true(!source_selector_matches("local", "local", Some(false)));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn local_collection_alone_requires_two_ordered_producers() {
    let n = policy::receipt_count(true, true);
    assert(n == 2);
    let (local, ci) = (11u8, 22u8);
    let a = policy::receipt_producer(true, 0, &local, Some(&ci));
    let b = policy::receipt_producer(true, 1, &local, Some(&ci));
    let c = policy::receipt_producer(false, 0, &local, Some(&ci));
    expect_true(a == Some(&local) && b == Some(&ci) && c == Some(&ci));
    expect_true(policy::receipt_producer(true, 1, &local, None).is_none());
    expect_true(policy::receipt_producer(true, 0, &local, None).is_some());
    let ordinary = policy::receipt_count(true, false);
    let ci_all = policy::receipt_count(false, false);
    let ci_collection = policy::receipt_count(false, true);
    expect_true(ordinary == 1 && ci_all == 1 && ci_collection == 1);
}

#[cfg(verus_keep_ghost)]
fn malformed_blobs_cannot_request_a_relative_path(b: policy::blobs::Blob, error: String)
    requires b.schema@ != "chrono-retained-blob/v1"@
        || !identifiers::digest_format(vstd::utf8::encode_utf8(b.sha256@)),
{
    use policy::blobs::admit_blob;
    let skip = |_: &str| -> (r: Result<(), String>) requires false, { Ok(()) };
    let decoded = admit_blob(Err(error), skip);
    assert(decoded == Err::<policy::blobs::Blob, String>(error));
    let invalid = admit_blob(Ok(b), skip);
    assert(invalid is Err && invalid->Err_0@ == "external artifact schema/digest"@);
}

#[cfg(verus_keep_ghost)]
fn storage_requires_both_relative_admission_and_state_prefix(b: policy::blobs::Blob, fail: bool)
    requires b.schema@ == "chrono-retained-blob/v1"@,
        identifiers::digest_format(vstd::utf8::encode_utf8(b.sha256@)),
{
    let out = policy::blobs::admit_blob(Ok(b), |path: &str| -> (r: Result<(), String>)
        requires path@ == b.storage@,
        ensures if fail { r is Err && r->Err_0@ == "relative"@ } else { r is Ok },
        { if fail { Err("relative".to_string()) } else { Ok(()) } });
    proof {
        if fail {
            assert(out is Err && out->Err_0@ == "relative"@);
        } else if policy::units::byte_prefix(vstd::utf8::encode_utf8(b.storage@),
            vstd::utf8::encode_utf8(".chrono-harness/state/"@))
        {
            assert(out == Ok::<policy::blobs::Blob, String>(b));
        } else {
            assert(out is Err && out->Err_0@ ==
                "unit reports and collection manifests must reside in .chrono-harness/state/"@);
        }
    }
}

#[cfg(verus_keep_ghost)]
fn upload_roots_require_a_real_separator_before_validating_the_suffix(input: &str) {
    use policy::units::{artifact_directory, mapped_path};
    use vstd::string::StringSliceAdditionalSpecFns;
    let check = |_: &str| -> (r: Result<(), String>) ensures r is Ok, { Ok(()) };
    let reject = |_: &str| -> (r: Result<(), String>)
        ensures r is Err && r->Err_0@ == "tail"@, { Err("tail".to_string()) };
    let local = mapped_path(input, None, check, reject);
    assert(local is Ok && local->Ok_0@ == input@);
    let invalid = mapped_path(input, Some(("", "dest/")), check, reject);
    proof {
        reveal_strlit("");
        vstd::string::is_ascii_spec_bytes("");
        assert(invalid is Err && invalid->Err_0@ == "artifact directory must end /"@);
    }
    let src = "abc/";
    let same = mapped_path(src, Some((src, src)), check, reject);
    proof {
        reveal_strlit("abc/");
        vstd::string::is_ascii_spec_bytes("abc/");
        let bytes = src.spec_bytes();
        assert(bytes =~= seq![97u8, 98, 99, 47]);
        assert(bytes.take(bytes.len() as int) =~= bytes);
        assert(same is Err && same->Err_0@ == "tail"@);
    }
    let earlier = artifact_directory(input, Err("path".to_string()), "directory");
    assert(earlier is Err && earlier->Err_0@ == "path"@);
}

#[cfg(verus_keep_ghost)]
fn original_reads_distinguish_absence_inline_and_streaming(length: u64, limited: bool) {
    use policy::blobs::{Blob, select_blob};
    let skip = |_: u8| -> (r: Result<Blob, String>) requires false, { Err(String::new()) };
    let absent = select_blob(None, Some("key"), limited, skip);
    let inline = select_blob(Some((7, false)), None, limited, skip);
    proof {
        reveal_strlit("missing original artifact"); reveal_strlit(" "); reveal_strlit("key");
        reveal_strlit("missing original artifact key");
        assert("missing original artifact key"@ =~= "missing original artifact"@ + (" "@ + "key"@));
    }
    assert(absent is Err && absent->Err_0@ == "missing original artifact key"@);
    assert(inline == Ok::<Option<Blob>, String>(None));
    let external = select_blob(Some((8u8, true)), None, limited,
        |v: u8| -> (r: Result<Blob, String>) requires v == 8,
            ensures r is Ok && r->Ok_0.length == length,
        { Ok(Blob { storage: String::new(), schema: String::new(), sha256: String::new(), length }) });
    if limited && length > 67108864 {
        assert(external is Err && external->Err_0@ == "original JSON/process artifact bound"@);
    } else {
        assert(external is Ok && external->Ok_0 is Some && external->Ok_0->Some_0.length == length);
    }
}

#[cfg(verus_keep_ghost)]
fn read_exactly_one_extra_byte_before_hashing(raw: Vec<u8>, b: policy::blobs::Blob)
    requires b.length <= 67108864, raw.len() != b.length,
{
    let result = policy::blobs::blob_bytes(&b, true,
        |max: u64| -> (r: Result<Vec<u8>, String>) requires max == b.length + 1,
            ensures r == Ok::<Vec<u8>, String>(raw), { Ok(raw) },
        |_: &[u8]| -> (s: String) requires false, { String::new() });
    assert(result is Err && result->Err_0@ == "original artifact digest/length"@);
}

#[cfg(verus_keep_ghost)]
fn inline_and_invalid_originals_never_consult_the_enclosing_map() {
    use policy::blobs::{Blob, resolve_entry};
    let skip = |_: &u8, _: &str| -> (r: Option<&u8>) requires false, { None };
    let inline = resolve_entry(&1u8, false, Some(&2u8),
        |_: &u8| -> (r: Result<Blob, String>) requires false, { Err(String::new()) }, skip);
    assert(inline == Ok::<&u8, String>(&1u8));
    let first = resolve_entry(&1u8, true, Some(&2u8), |_: &u8| -> (r: Result<Blob, String>)
        ensures r is Err && r->Err_0@ == "bad source"@, { Err("bad source".to_string()) }, skip);
    assert(first is Err && first->Err_0@ == "bad source"@);
}

#[cfg(verus_keep_ghost)]
fn nested_identity_uses_the_selected_bytes(first: &str, second: &str, len: u64, size: u64,
    found: bool, invalid: bool)
{
    use policy::blobs::{Blob, resolve_entry};
    let selected = 3u8;
    let result = resolve_entry(&1u8, true, Some(&2u8),
        |v: &u8| -> (r: Result<Blob, String>)
            ensures if *v == 3 && invalid { r is Err && r->Err_0@ == "bad replacement"@ }
                else { r is Ok && r->Ok_0.storage@ == "address"@
                    && r->Ok_0.sha256@ == (if *v == 1 { first@ } else { second@ })
                    && r->Ok_0.length == (if *v == 1 { len } else { size }) },
        {
            if *v == 3 && invalid { return Err("bad replacement".to_string()); }
            Ok(Blob { schema: String::new(), storage: "address".to_string(),
                sha256: (if *v == 1 { first } else { second }).to_string(),
                length: if *v == 1 { len } else { size } })
        },
        |map: &u8, address: &str| -> (r: Option<&u8>)
            requires *map == 2, address@ == "address"@,
            ensures r == (if found { Some(&selected) } else { None }),
        { if found { Some(&selected) } else { None } });
    if !found {
        assert(result is Err && result->Err_0@ == "missing nested original artifact "@ + "address"@);
    } else if invalid {
        assert(result is Err && result->Err_0@ == "bad replacement"@);
    } else if first == second && len == size {
        assert(result == Ok::<&u8, String>(&selected));
    } else {
        assert(result is Err && result->Err_0@ == "nested original artifact identity differs"@);
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn an_original_requires_the_complete_digest_and_declared_length() {
    proof { reveal_strlit("Abc"); reveal_strlit("abc"); reveal_strlit("abc0");
        assert("Abc"@[0] != "abc"@[0]);
        assert("abc"@.len() != "abc0"@.len()); }
    expect_true(policy::blob_matches("01", 0, "01", 0));
    expect_true(policy::blob_matches("af", u64::MAX, "af", u64::MAX));
    expect_true(!policy::blob_matches("01", 3, "01", 2));
    expect_true(!policy::blob_matches("Abc", 2, "abc", 2));
    expect_true(!policy::blob_matches("abc", 2, "abc0", 2));
}

#[cfg(verus_keep_ghost)]
fn context_is_optional_but_never_follows_a_failed_report(
    reads: Result<(), String>, report: Result<policy::prepared_artifacts::Original, String>,
    context: Option<Result<(), String>>, reply: Result<(), String>,
) {
    use policy::prepared_artifacts::{verify_originals, Original};
    let out = verify_originals(reads,
        || -> (r: Result<Original, String>)
            requires reads is Ok, ensures r == report,
        { report },
        context, (),
        |_: (), c: Result<(), String>| -> (r: Result<(), String>)
            requires reads is Ok, report is Ok, context == Some(c),
            ensures r == c,
        { c },
        |_: (), o: Original| -> (r: Result<(), String>)
            requires reads is Ok, report == Ok::<Original, String>(o),
                context is None || context == Some(Ok::<(), String>(())),
            ensures r == reply,
        { reply });
    proof {
        if reads is Err { assert(out == reads); }
        else if report is Err { assert(out == Err::<(), String>(report->Err_0)); }
        else if context is Some && context->Some_0 is Err { assert(out == context->Some_0); }
        else { assert(out == reply); }
    }
}

#[cfg(verus_keep_ghost)]
fn declared_read_fails_before_the_next_duplicate(
    a: policy::prepared_artifacts::Original, b: policy::prepared_artifacts::Original, fail_read: bool,
) {
    use policy::prepared_artifacts::{read_declared, read_prefix, Original};
    let rows = [a, b];
    let register = |seen: bool, _path: &String| -> (out: (bool, bool))
        ensures out == (true, !seen),
    { (true, !seen) };
    let read = |state: bool, _row: &Original| -> (out: Result<bool, String>)
        ensures if fail_read { out matches Err(e) && e@ == "unreadable"@ } else { out == Ok::<bool, String>(state) },
    { if fail_read { Err("unreadable".to_string()) } else { Ok(state) } };
    let result = read_declared(&rows, false, register, read);
    proof {
        reveal_with_fuel(read_prefix, 3);
        if fail_read { assert(result matches Err(e) && e@ == "unreadable"@); }
        else { assert(result matches Err(e) && e@ == "duplicate original evidence path"@); }
    }
}

#[cfg(verus_keep_ghost)]
fn report_requires_both_address_fields(row: policy::prepared_artifacts::Original) {
    use policy::prepared_artifacts::required_report;
    let rows = [row];
    let path = rows[0].path.as_str();
    let digest = rows[0].sha256.as_str();
    let absent = required_report(&rows, None, None);
    assert(absent matches Err(e) && e@ == "original producer report missing"@);
    let incomplete = required_report(&rows, Some(path), None);
    assert(incomplete matches Err(e) && e@ == "original producer report digest missing"@);
    let matching = required_report(&rows, Some(path), Some(digest));
    assert(matching matches Ok(o) && o.path@ == path@ && o.sha256@ == digest@);
    let unlisted = required_report(&[], Some(path), Some(digest));
    assert(unlisted matches Err(e) && e@ == "producer report missing from original evidence closure"@);
}

#[cfg(verus_keep_ghost)]
fn a_missing_last_reference_invalidates_the_report(
    declared: policy::prepared_artifacts::Original, first: policy::prepared_artifacts::Original,
    last: policy::prepared_artifacts::Original,
)
    requires declared.path@ == first.path@, declared.sha256@ == first.sha256@,
        last.path@ == first.path@, last.sha256@ != first.sha256@,
{
    use policy::prepared_artifacts::check_references;
    let rows = [declared];
    let empty = check_references(&rows, &[]);
    assert(empty is Ok);
    let refs = [first, last];
    let result = check_references(&rows, &refs);
    assert(result matches Err(e) && e@ == "producer original evidence closure incomplete"@) by {
        assert(refs@[1] == last);
    }
}

#[cfg(verus_keep_ghost)]
fn context_checks_short_circuit_before_decoding(
    o: policy::prepared_artifacts::Original, raw: &[u8], present: bool, value: Vec<u8>, expected: &str,
) {
    use policy::prepared_artifacts::{check_context, Original};
    let result = check_context(present, &o, raw, expected,
        |original: &Original| -> (r: Result<Vec<u8>, String>)
            requires present, *original == o, ensures r == Ok::<Vec<u8>, String>(value),
        { Ok(value) },
        |b: &[u8]| -> (r: String)
            requires present, value@ == raw@, b@ == raw@, ensures r@ == "file"@,
        { "file".to_string() },
        |b: &[u8]| -> (r: Result<String, String>)
            requires present, value@ == raw@, b@ == raw@, o.sha256@ == "file"@,
            ensures r matches Ok(id) && id@ == "document"@,
        { Ok("document".to_string()) });
    proof {
        if present && value@ == raw@ && o.sha256@ == "file"@ && expected@ == "document"@ {
            assert(result is Ok);
        } else {
            assert(result matches Err(e) && e@ == "prepared context raw/semantic identity mismatch"@);
        }
    }
}

#[cfg(verus_keep_ghost)]
fn context_keeps_read_and_parse_errors(
    o: policy::prepared_artifacts::Original, raw: &[u8], value: Vec<u8>, failure: String, missing: bool,
)
    requires raw@ == value@,
{
    use policy::prepared_artifacts::{check_context, Original};
    let result = check_context(true, &o, raw, "",
        |row: &Original| -> (r: Result<Vec<u8>, String>)
            requires *row == o,
            ensures if missing { r matches Err(e) && e@ == failure@ }
                else { r == Ok::<Vec<u8>, String>(value) },
        { if missing { Err(failure.clone()) } else { Ok(value) } },
        |b: &[u8]| -> (r: String)
            requires !missing, b@ == raw@, ensures r@ == o.sha256@,
        { o.sha256.clone() },
        |b: &[u8]| -> (r: Result<String, String>)
            requires !missing, b@ == raw@, ensures r matches Err(e) && e@ == failure@,
        { Err(failure.clone()) });
    assert(result matches Err(e) && e@ == failure@);
}

#[cfg(verus_keep_ghost)]
fn original_membership_cannot_mix_path_and_hash(
    first: policy::prepared_artifacts::Original, last: policy::prepared_artifacts::Original,
    wanted: policy::prepared_artifacts::Original,
)
    requires first.path@ == wanted.path@, last.sha256@ == wanted.sha256@,
{
    use policy::prepared_artifacts::declared_original;
    let rows = [first, last];
    let listed = declared_original(&rows, &wanted);
    assert(listed == (first.sha256@ == wanted.sha256@ || last.path@ == wanted.path@));
}

#[cfg(verus_keep_ghost)]
fn changed_observation_blocks_reference_decoding(same: bool, reply: Result<(), String>) {
    let result = policy::prepared_artifacts::check_observation(same,
        || -> (r: Result<(), String>) requires same, ensures r == reply, { reply });
    if same { assert(result == reply); }
    else { assert(result matches Err(e) && e@ == "current observation differs from original producer report"@); }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn bounded_originals_require_the_digest_up_to_and_including_64_mib() {
    let same = || -> (matches: bool) ensures matches { true };
    let different = || -> (matches: bool) ensures !matches { false };
    expect_true(policy::bounded_original(0, same));
    expect_true(policy::bounded_original(67_108_864, same));
    expect_true(!policy::bounded_original(67_108_864, different));
    expect_true(!policy::bounded_original(67_108_865, same));
}

#[cfg(verus_keep_ghost)]
fn original_admission_precedes_observation(path: &str, original: &policy::prepared_artifacts::Original) {
    use policy::prepared_artifacts::{observe_original, read_binding_bytes};
    let denied = observe_original(path, Err("unsafe original path".to_owned()),
        |_: &str| -> Result<String, String> requires false, { panic!(); });
    assert(denied is Err && denied->Err_0@ == "unsafe original path"@);
    let unmapped = read_binding_bytes(original, Err("transport address mismatch".to_owned()), true, (),
        |_: (), _: &policy::prepared_artifacts::Original| -> Result<Vec<u8>, String> requires false, { panic!(); },
        |_: &Vec<u8>, _: &String| -> bool requires false, { panic!(); });
    assert(unmapped is Err && unmapped->Err_0@ == "transport address mismatch"@);
}

#[cfg(verus_keep_ghost)]
fn retained_read_never_falls_back_to_local(original: &policy::prepared_artifacts::Original) {
    use policy::prepared_artifacts::{Original, binding_original};
    let out = binding_original(original, Some(17u8),
        |_: &Original| -> Result<Vec<u8>, String> requires false, { panic!(); },
        |owner: u8, o: &Original| -> (r: Result<Vec<u8>, String>)
            requires owner == 17, o == original,
            ensures r is Err && r->Err_0@ == "original absent from selected owner"@,
        { Err("original absent from selected owner".to_owned()) });
    assert(out is Err && out->Err_0@ == "original absent from selected owner"@);
}

#[cfg(verus_keep_ghost)]
fn addressed_git_facts_respects_directory_and_inline_first_errors() {
    use policy::prepared_artifacts::{Original, addressed_git_facts};
    let value = 4u8;
    let decode = |_: &u8| -> Result<Original, String> requires false, { panic!(); };
    let read = |_: &Original| -> Result<(), String> requires false, { panic!(); };
    let no_address = addressed_git_facts(None, None, true, decode, read);
    assert(no_address == Ok::<Option<String>, String>(None));
    let no_directory = addressed_git_facts(Some(&value), None, true, decode, read);
    assert(no_directory is Err && no_directory->Err_0@ == "Git facts original requires a prepared directory"@);
    let inline = addressed_git_facts(Some(&value), Some("evidence/"), true, decode, read);
    assert(inline is Err && inline->Err_0@ == "judge returned both inline and addressed Git facts"@);
}

#[cfg(verus_keep_ghost)]
fn receipt_request_error_blocks_process_decoding_and_terminal_comparison(wire: &u8) {
    use policy::prepared_artifacts::{binding_documents, check_final_receipt};
    let refused = binding_documents(wire,
        |r: &u8| -> (out: Result<u16, String>) requires r == wire,
            ensures out is Err && out->Err_0@ == "invalid original request"@,
        { Err("invalid original request".to_owned()) },
        |_: &u8| -> Result<u32, String> requires false, { panic!(); },
        |_: &u16, _: &u32| -> Result<u8, String> requires false, { panic!(); },
        |_: u16, _: u32, _: u8| -> Result<(), String> requires false, { panic!(); });
    assert(refused is Err && refused->Err_0@ == "invalid original request"@);
    let wrong_request = check_final_receipt(Ok(()), true,
        || -> (same: bool) ensures !same, { false },
        || -> Result<bool, String> requires false, { panic!(); });
    assert(wrong_request is Err && wrong_request->Err_0@ == "short final producer result mismatch"@);
}

#[cfg(verus_keep_ghost)]
fn incorrect_receipt_count_never_reads_the_producer(original: policy::prepared_artifacts::Original) {
    use policy::prepared_artifacts::{Original, check_receipts};
    let rows = [original];
    let missing_ci = check_receipts(&rows, true, true, None, (),
        |_: (), _: usize, _: bool, _: &Original| -> (out: Result<(), String>)
            ensures out is Ok, { Ok(()) });
    assert(missing_ci is Err && missing_ci->Err_0@ == "short producer receipt count mismatch"@);
}

#[cfg(verus_keep_ghost)]
fn preparation_profile_binding_blocks_unregistered_unit_loading() {
    use policy::prepared::admit_preparation_profile;
    let out = admit_preparation_profile(true, true, None, Some("policy"), "policy",
        || -> Result<bool, String> requires false, { panic!(); });
    assert(out is Err && out->Err_0@
        == "short scoped profile requires matching registration_config and bound facts_config"@);
}

#[cfg(verus_keep_ghost)]
fn producer_first_failure_prevents_handoff_and_final_validation(inputs: &policy::prepared::Inputs) {
    use policy::prepared::{Action, acquire_prepared, first_producer};
    use policy::prepared_artifacts::Original;
    let out = acquire_prepared(19u8, inputs, true, true, Ok(()),
        |request: &u8| -> (out: Result<(), String>)
            requires *request == 19, ensures out == Ok::<(), String>(()), { Ok(()) },
        |action: &Action, request: &u8| -> (out: Result<(u16, Original), String>)
            requires action == &inputs.local, *request == 19,
            ensures out is Err && out->Err_0@ == "first producer refused"@,
        { Err("first producer refused".to_owned()) },
        |_: u8, _: u16| -> (out: u8) requires false, ensures false, { panic!(); });
    assert(first_producer(inputs, true) == Some(&inputs.local));
    assert(out is Err && out->Err_0@ == "first producer refused"@);
}

#[cfg(verus_keep_ghost)]
fn denied_preparation_length_blocks_open_and_completion(bytes: &[u8])
    requires bytes.len() == 129,
{
    use policy::prepared::write_preparation;
    let path = 17u8;
    let out = write_preparation(&path, bytes, Ok(Some(9u8)),
        |owner: &u8, length: u64| -> (out: Result<(), String>)
            requires *owner == 9, length == 129,
            ensures out is Err && out->Err_0@ == "preparation capacity denied"@,
        { Err("preparation capacity denied".to_owned()) },
        |_: &u8, _: &[u8]| -> Result<(), String> requires false, { panic!(); },
        |_: u8, _: &[u8]| -> Result<(), String> requires false, { panic!(); });
    assert(out is Err && out->Err_0@ == "preparation capacity denied"@);
}

#[cfg(verus_keep_ghost)]
fn producer_receipt_failure_precedes_transport_and_decode(stdout: &[u8]) {
    use policy::prepared::finish_producer;
    use policy::prepared_artifacts::Original;
    let out = finish_producer(&7u8, stdout,
        || -> (out: Result<Original, String>)
            ensures out is Err && out->Err_0@ == "receipt write refused"@,
        { Err("receipt write refused".to_owned()) },
        || -> bool requires false, { panic!(); },
        |_: &Original| -> String requires false, { panic!(); },
        |_: &[u8], _: &Original| -> Result<u8, String> requires false, { panic!(); },
        |_: &u8, _: &u8, _: &Original| -> Result<(), String> requires false, { panic!(); });
    assert(out is Err && out->Err_0@ == "receipt write refused"@);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn operation_directories_accept_each_eligible_execution_once() {
    use policy::DirectoryExecution::*;
    let first = || -> (marked: bool) ensures marked { true };
    let repeated = || -> (marked: bool) ensures !marked { false };

    expect_true(matches!(policy::directory_execution(true, true, first), Run));
    expect_true(matches!(policy::directory_execution(false, false, first), Run));
    expect_true(matches!(policy::directory_execution(true, true, repeated), AlreadyAttempted));
    expect_true(matches!(policy::directory_execution(false, false, repeated), AlreadyAttempted));
    expect_true(matches!(policy::directory_execution(true, false, repeated), WrongMember));
    expect_true(matches!(policy::directory_execution(false, true, first), WrongMember));
}

#[cfg(verus_keep_ghost)]
fn rooted_publication_never_falls_back(owner: Option<(u8, bool)>)
    requires owner is None || owner->Some_0.1 == false,
{
    let forbidden = |_: u8, _: bool| -> (v: Result<u8, String>) requires false, { Ok(0) };
    let out = directory::open_directory(owner, true, false, forbidden, forbidden,
        || -> (v: Result<(), String>) requires false, { Ok(()) });
    assert(out is Err);
    if owner.is_none() {
        assert(out->Err_0@ == "adopted original inventory unavailable"@);
    } else {
        assert(out->Err_0@ == "original directory is outside the registered producer scope"@);
    }
}

#[cfg(verus_keep_ghost)]
fn rooted_publication_uses_the_selected_inventory(id: u8, plan: u8) {
    let out = directory::open_directory(Some((id, true)), true, plan,
        |i: u8, intent: u8| -> (v: Result<u8, String>)
            requires i == id, intent == plan, ensures v == Ok::<u8, String>(plan), { Ok(intent) },
        |_: u8, _: u8| -> (v: Result<u8, String>) requires false, { Ok(0) },
        || -> (v: Result<(), String>) requires false, { Ok(()) });
    assert(out == Ok::<Option<u8>, String>(Some(plan)));
}

#[cfg(verus_keep_ghost)]
fn failed_dependency_precedes_sealing(error: String) {
    let skip = || -> (v: Result<(), String>) requires false, { Ok(()) };
    let result = directory::finish_directory(Err(error), true, skip, skip, skip);
    assert(result == Err::<(), String>(error));
}

#[cfg(verus_keep_ghost)]
fn unsealed_directory_keeps_the_reference(error: String) {
    let skip = || -> (v: Result<(), String>) requires false, { Ok(()) };
    let result = directory::finish_directory(Ok(()), true,
        || -> (v: Result<(), String>) ensures v == Err::<(), String>(error), { Err(error) }, skip, skip);
    assert(result == Err::<(), String>(error));
}

#[cfg(verus_keep_ghost)]
fn incomplete_handoff_keeps_the_reference(terminal: bool, kept: Result<(), String>)
    requires !terminal || kept is Err,
{
    let result = directory::finish_directory(Ok(()), terminal,
        || -> (v: Result<(), String>) ensures v == Ok::<(), String>(()), { Ok(()) },
        || -> (v: Result<(), String>) ensures v == kept, { kept },
        || -> (v: Result<(), String>) requires false, { Ok(()) });
    assert(result == kept);
}

#[cfg(verus_keep_ghost)]
fn completed_directory_preserves_release_errors(error: String) {
    let ok = || -> (v: Result<(), String>) ensures v == Ok::<(), String>(()), { Ok(()) };
    let result = directory::finish_directory(Ok(()), true, ok, ok,
        || -> (v: Result<(), String>) ensures v == Err::<(), String>(error), { Err(error) });
    assert(result == Err::<(), String>(error));
}

#[cfg(verus_keep_ghost)]
fn failed_member_lookup_precedes_path_resolution(name: &str, leaf: &str)
    requires name@ != leaf@,
{
    let r = directory::directory_member(Some(leaf), name,
        || -> (v: Result<(), String>) requires false, { Ok(()) });
    assert(r is Err && r->Err_0@ == "original must name one file within its publication"@);
    let unavailable = directory::directory_owner(None::<u8>);
    assert(unavailable is Err && unavailable->Err_0@ == "adopted original inventory unavailable"@);
}

#[cfg(verus_keep_ghost)]
fn no_record_before_execution() {
    let out = directory::directory_record(false,
        || -> (r: Result<u8, String>) requires false, { Ok(0) });
    assert(out is Err && out->Err_0@ == "original directory has no executed process"@);
}

#[cfg(verus_keep_ghost)]
fn no_library_before_complete_success(member: bool, exit: i32, failed: bool, joined: bool,
    args: &Vec<String>)
    requires member || exit != 0 || failed || !joined,
{
    let out = directory::returned_library(member, exit, failed, joined, args,
        |_: &Vec<String>| -> (v: bool) requires false, { false },
        |_: &String| -> (r: Option<&str>) requires false, { None });
    assert(out is None);
}

#[cfg(verus_keep_ghost)]
fn returned_library_is_the_original<'a>(args: &'a Vec<String>)
    requires args@.len() == 12, args@[0]@ == "--crate-type=cdylib"@,
{
    let out = directory::returned_library(false, 0, false, true, args,
        |a: &'a Vec<String>| -> (yes: bool) requires a == args, ensures yes, { true },
        |value: &'a String| -> (r: Option<&'a str>)
            requires value == &args@[10], ensures r == Some("so"), { Some("so") });
    assert(out == Some(&args@[10]));
}

#[cfg(verus_keep_ghost)]
fn rejected_arguments_skip_the_output_lookup(args: &Vec<String>) {
    let out = directory::returned_library(false, 0, false, true, args,
        |a: &Vec<String>| -> (yes: bool) requires a == args, ensures !yes, { false },
        |_: &String| -> (r: Option<&str>) requires false, { None });
    assert(out is None);
}

#[cfg(verus_keep_ghost)]
fn compiler_return_requires_its_own_operation(path: &String, index: bool, same_parent: bool) {
    let missing = directory::compiler_path(None,
        |_: &String| -> (r: Result<Option<(bool, bool)>, String>) requires false, { Ok(None) });
    assert(missing is Err && missing->Err_0@ == "no returned compiler output in this execution"@);
    let value = directory::compiler_path(Some(path),
        |p: &String| -> (r: Result<Option<(bool, bool)>, String>)
            requires p == path,
            ensures r == Ok::<Option<(bool, bool)>, String>(Some((index, same_parent))),
        { Ok(Some((index, same_parent))) });
    if index && same_parent {
        assert(value == Ok::<&String, String>(path));
    } else {
        assert(value is Err && value->Err_0@ == "compiler output is outside its execution directory"@);
    }
}

#[cfg(verus_keep_ghost)]
fn compiler_return_preserves_path_errors(path: &String, error: String) {
    let rejected = directory::compiler_path(Some(path),
        |_: &String| -> (r: Result<Option<(bool, bool)>, String>)
            ensures r == Err::<Option<(bool, bool)>, String>(error), { Err(error) });
    assert(rejected == Err::<&String, String>(error));
    let no_operation = directory::compiler_path(Some(path),
        |_: &String| -> (r: Result<Option<(bool, bool)>, String>)
            ensures r == Ok::<Option<(bool, bool)>, String>(None), { Ok(None) });
    assert(no_operation is Err && no_operation->Err_0@ == "compiler original requires an operation directory"@);
}

#[cfg(verus_keep_ghost)]
fn result_sync_requires_a_regular_file(error: String, outcome: Result<(), String>) {
    let skip = || -> (v: Result<(), String>) requires false, { Ok(()) };
    let absent = directory::durable_result(Err(error), skip);
    assert(absent == Err::<(), String>(error));
    let other = directory::durable_result(Ok(false), skip);
    assert(other is Err && other->Err_0@ == "missing durable operation result"@);
    let synced = directory::durable_result(Ok(true),
        || -> (v: Result<(), String>) ensures v == outcome, { outcome });
    assert(synced == outcome);
}

#[cfg(verus_keep_ghost)]
fn second_identity_failure_protects_both(library: String, error: String) {
    let out = directory::compiler_pair(Ok(library),
        || -> (r: Result<String, String>) ensures r == Err::<String, String>(error), { Err(error) },
        |_: String, _: String| -> (r: Result<(), String>) requires false, { Ok(()) });
    assert(out == Err::<(), String>(error));
}

#[cfg(verus_keep_ghost)]
fn failed_protection_skips_removal(error: String) {
    let out = directory::retire_files(Err(error), ("lib", "one"), ("lib.d", "two"),
        |_: &str, _: &str| -> (v: Result<(), String>) requires false, { Ok(()) },
        || -> (v: Result<(), String>) requires false, { Ok(()) });
    assert(out == Err::<(), String>(error));
}

#[cfg(verus_keep_ghost)]
fn failed_library_deletion_skips_dependency_and_sync() {
    let out = directory::retire_files(Ok(()), ("lib", "one"), ("lib.d", "two"),
        |path: &str, id: &str| -> (v: Result<(), String>)
            requires path == "lib", id == "one",
            ensures v is Err && v->Err_0@ == "first"@,
        { Err("first".to_string()) },
        || -> (v: Result<(), String>) requires false, { Ok(()) });
    assert(out is Err && out->Err_0@ == "first"@);
}

#[cfg(verus_keep_ghost)]
fn failed_dependency_deletion_preserves_the_error_and_skips_sync() {
    let out = directory::retire_files(Ok(()), ("lib", "one"), ("lib.d", "two"),
        |path: &str, id: &str| -> (v: Result<(), String>)
            requires (path == "lib" && id == "one") || (path == "lib.d" && id == "two"),
            ensures if path@ == "lib"@ { v == Ok::<(), String>(()) }
                else { v is Err && v->Err_0@ == "second"@ },
        { if path == "lib" { Ok(()) } else { Err("second".to_string()) } },
        || -> (v: Result<(), String>) requires false, { Ok(()) });
    assert(out is Err && out->Err_0@ == "second"@);
}

#[cfg(verus_keep_ghost)]
fn successful_deletions_return_the_sync_outcome(outcome: Result<(), String>) {
    let out = directory::retire_files(Ok(()), ("lib", "one"), ("lib.d", "two"),
        |_: &str, _: &str| -> (v: Result<(), String>) ensures v == Ok::<(), String>(()), { Ok(()) },
        || -> (v: Result<(), String>) ensures v == outcome, { outcome });
    assert(out == outcome);
}

#[cfg(verus_keep_ghost)]
fn length_alone_can_reject_a_matching_digest(identity: String, digest: String, bytes: u64)
    requires bytes > 0,
{
    let out = directory::compiler_identity((digest.as_str(), bytes), identity, (digest.clone(), bytes - 1));
    assert(out is Err && out->Err_0@ == "operation original differs from the actual process result"@);
}

#[cfg(verus_keep_ghost)]
fn wrong_library_precedes_any_dependency_lookup(error: String) {
    let out = directory::compiler_pair(Err(error),
        || -> (r: Result<String, String>) requires false, { Err("unavailable".to_string()) },
        |_: String, _: String| -> (r: Result<(), String>) requires false, { Ok(()) });
    assert(out == Err::<(), String>(error));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn absent_resumption_skips_sealing_and_present_resumption_keeps_its_error() {
    let seal = |value: u8| -> (r: Result<(), u8>)
        ensures r == if value == 1 { Ok::<(),u8>(()) } else { Err::<(),u8>(value) },
    { if value == 1 { Ok(()) } else { Err(value) } };
    let absent = policy::resume_sealed(None, seal);
    let ok = policy::resume_sealed(Some(1), seal);
    let failed = policy::resume_sealed(Some(7), seal);
    expect_true(matches!(absent, Ok(false)) && matches!(ok, Ok(true)) && matches!(failed, Err(7)));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn archived_tree_must_contain_the_report_and_own_all_its_inputs() {
    let tree = policy::archived_report_binding(true, true, true, false);
    let external = policy::archived_report_binding(true, true, false, true);
    let missing = policy::archived_report_binding(true, false, true, true);
    let file = policy::archived_report_binding(false, false, false, true);
    let unbound = policy::archived_report_binding(false, true, true, false);
    assert(tree && file && !external && !missing && !unbound);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn session_reads_distinguish_root_inputs_from_one_publication() {
    use policy::PublicationReadScope::*;
    expect_true(matches!(policy::publication_read_scope(Some(7u8), true), Inputs(7)));
    expect_true(matches!(policy::publication_read_scope(Some(9u8), false), Output(9)));
    expect_true(matches!(policy::publication_read_scope(None::<u8>, true), RootInputs));
    expect_true(matches!(policy::publication_read_scope(None::<u8>, false), MissingOutput));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn settlement_requires_the_live_original_selected_for_the_report_slot() {
    use policy::ReportSettlement::*;
    proof { reveal_strlit("original/a"); reveal_strlit("original/b");
        assert("original/a"@[9] != "original/b"@[9]); }
    expect_true(matches!(policy::report_settlement(true, Some("original/a"), "original/a"), Commit));
    expect_true(matches!(policy::report_settlement(true, Some("original/b"), "original/a"), Reject));
    expect_true(matches!(policy::report_settlement(true, None, "original/a"), Reject));
    expect_true(matches!(policy::report_settlement(false, None, "original/a"), Unmanaged));
}

proof fn two_creation_ticks_can_fill_the_storage_bound() {
    let live = seq![3nat, 3nat, 0nat];
    policy::rolling_storage_bound(live, 2, 3);
    reveal_with_fuel(policy::temporary_bytes_by_age, 4);
    assert(policy::temporary_bytes_by_age(live) == 6);
}

// Independently constrain the production decision on both sides of the deadline.
#[cfg(verus_keep_ghost)]
fn final_successful_slot_has_a_finite_local_consumer(deadline: u64, at: u64) {
    let successful = policy::local_slot_expired(deadline, at, true, true);
    let failed = policy::local_slot_expired(deadline, at, false, true);
    let pending = policy::local_slot_expired(deadline, at, true, false);
    let both = policy::local_slot_expired(deadline, at, false, false);
    assert(successful == (at >= deadline));
    assert(!failed && !pending && !both);
}

/// Even if every generation disappears on its next tick, the current
/// generation alone can exceed any proposed capacity without a size bound.
proof fn one_tick_disposal_allows_arbitrary_volume(limit: nat) {
    let live = seq![limit + 1, 0nat];
    reveal_with_fuel(policy::temporary_bytes_by_age, 3);
    assert(live[1] == 0 && policy::temporary_bytes_by_age(live) > limit);
}

/// For every proposed deadline there is a fair trace whose single file is
/// still present at that deadline. The file disappears one second later.
proof fn fairness_allows_arbitrarily_late_disposal(limit: nat) {
    let remaining = |second: nat| if second <= limit { 1nat } else { 0nat };
    assert forall|second: nat| #[trigger] remaining(second) > 0 implies
        exists|later: nat| second < later && #[trigger] remaining(later) < remaining(second) by {
        assert(remaining(limit + 1) == 0);
    }
    assert(policy::fair_retirement(remaining, 0));
    assert(remaining(limit) == 1);
}

/// A one-second service bound with two obligations is attained exactly.
proof fn two_effects_can_use_both_seconds() {
    let remaining = |second: nat| if second < 2 { (2 - second) as nat } else { 0nat };
    policy::retirement_within_service_bound(remaining, 0, 1);
    assert(remaining(1) == 1 && remaining(2) == 0);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn archive_handoff_requires_matching_publication_and_completed_obligations() {
    expect_true(policy::archived_slot_ready(true, true, 2, 2, false, false, false));
    expect_true(!policy::archived_slot_ready(false, true, 2, 2, false, false, false));
    expect_true(!policy::archived_slot_ready(true, false, 2, 2, false, false, false));
    expect_true(!policy::archived_slot_ready(true, true, 2, 0, false, false, false));
    expect_true(!policy::archived_slot_ready(true, true, 2, 2, true, false, false));
    expect_true(!policy::archived_slot_ready(true, true, 2, 2, false, true, false));
    expect_true(!policy::archived_slot_ready(true, true, 2, 2, false, false, true));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn boot_data_fallback_rejects_other_errors_mounts_and_unknown_devices() {
    expect_true(accounting::probe_boot_data(Some(22), 22, true));
    expect_true(!accounting::probe_boot_data(Some(5), 22, true));
    expect_true(!accounting::probe_boot_data(None, 22, true));
    expect_true(!accounting::probe_boot_data(Some(22), 22, false));
    expect_true(accounting::same_boot_data_device(Some(7), Some(7)));
    expect_true(!accounting::same_boot_data_device(Some(7), Some(8)));
    expect_true(!accounting::same_boot_data_device(None, Some(7)));
    expect_true(!accounting::same_boot_data_device(Some(7), None));
    expect_true(!accounting::same_boot_data_device(None, None));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn creation_window_and_expiry_clamp_keep_exact_time_boundaries() {
    expect_true(!accounting::within_creation_window(10, 20, 9));
    expect_true(accounting::within_creation_window(10, 20, 10));
    expect_true(accounting::within_creation_window(10, 20, 19));
    expect_true(!accounting::within_creation_window(10, 20, 20));
    expect_true(!accounting::within_creation_window(10, 20, u64::MAX));
    expect_true(!accounting::within_creation_window(0, 0, 0));
    expect_true(!accounting::within_creation_window(u64::MAX, u64::MAX, u64::MAX));
    expect_true(accounting::bounded_expiry(0, 20) == 0);
    expect_true(accounting::bounded_expiry(19, 20) == 19);
    expect_true(accounting::bounded_expiry(20, 20) == 20);
    expect_true(accounting::bounded_expiry(u64::MAX, 20) == 20);
    expect_true(accounting::bounded_expiry(u64::MAX, u64::MAX) == u64::MAX);
}

fn expect_retirement_deferral(metadata_room: bool, nodes: usize, node_limit: usize,
    elapsed_millis: u128, max_millis: u64, deferred: bool)
    requires deferred == (!metadata_room || nodes >= node_limit
        || elapsed_millis >= max_millis as u128),
{
    let reason = policy::retirement_deferral(metadata_room, nodes, node_limit,
        elapsed_millis, max_millis, false);
    match reason {
        Some(text) => {
            expect_true(deferred);
            let same = identifiers::equal_text(text,
                "retirement round budget exhausted; original not attempted");
            expect_true(same);
        },
        None => expect_true(!deferred),
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn retirement_admission_keeps_each_original_budget_boundary_and_full_reason() {
    expect_true(policy::retirement_time_available(true, 29, 25));
    expect_true(!policy::retirement_time_available(false, 29, 25));
    let admitted = policy::retirement_deferral(true, 0, 2, 29, 25, true);
    let full = policy::retirement_deferral(true, 2, 2, 29, 25, true);
    let no_metadata = policy::retirement_deferral(false, 0, 2, 29, 25, true);
    expect_true(admitted.is_none() && full.is_some() && no_metadata.is_some());
    expect_retirement_deferral(true, 0, 1, 0, 1, false);
    expect_retirement_deferral(true, 31, 32, 24, 25, false);
    expect_retirement_deferral(false, 0, 1, 0, 1, true);
    expect_retirement_deferral(true, 32, 32, 0, 25, true);
    expect_retirement_deferral(true, 33, 32, 0, 25, true);
    expect_retirement_deferral(true, 0, 32, 25, 25, true);
    expect_retirement_deferral(true, 0, 32, 26, 25, true);
    expect_retirement_deferral(true, 0, 0, 0, 25, true);
    expect_retirement_deferral(true, 0, 32, 0, 0, true);
    expect_retirement_deferral(true, usize::MAX - 1, usize::MAX,
        u64::MAX as u128 - 1, u64::MAX, false);
    expect_retirement_deferral(true, usize::MAX, usize::MAX,
        u128::MAX, u64::MAX, true);
}


fn skipped_disposal_checkpoint_preserves_state(tree: bool, remaining: usize)
    requires !tree || remaining == 0,
{
    let persist = |calls: u8| -> (out: (u8, Result<(), &str>))
        ensures out.0 == 1, out.1 == Err::<(), &str>("unexpected checkpoint"),
    { (1, Err("unexpected checkpoint")) };
    let (calls, result) = policy::checkpoint_disposal(0u8, tree, remaining, &persist);
    expect_true(calls == 0 && result.is_ok());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn disposal_checkpoint_skips_files_and_exhausted_tree_cursors() {
    skipped_disposal_checkpoint_preserves_state(false, 0);
    skipped_disposal_checkpoint_preserves_state(false, 1);
    skipped_disposal_checkpoint_preserves_state(false, usize::MAX);
    skipped_disposal_checkpoint_preserves_state(true, 0);
}

fn partial_tree_checkpoint_preserves_original_result(remaining: usize, error: &str)
    requires remaining > 0,
{
    let persist = |calls: u8| -> (out: (u8, Result<(), &str>))
        ensures out.0 == if calls == 0 { 1u8 } else { 2u8 },
            out.1 == Err::<(), &str>(error),
    { (if calls == 0 { 1 } else { 2 }, Err(error)) };
    let (calls, result) = policy::checkpoint_disposal(0u8, true, remaining, &persist);
    expect_true(calls == 1);
    match result {
        Err(actual) => {
            let same = identifiers::equal_text(actual, error);
            expect_true(same);
        },
        Ok(()) => { assert(false); panic!(); },
    }
    let persist_ok = |calls: u8| -> (out: (u8, Result<(), &str>))
        ensures out.0 == if calls == 0 { 1u8 } else { 2u8 }, out.1.is_ok(),
    { (if calls == 0 { 1 } else { 2 }, Ok(())) };
    let (calls, result) = policy::checkpoint_disposal(0u8, true, remaining, &persist_ok);
    expect_true(calls == 1 && result.is_ok());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn disposal_checkpoint_persists_partial_trees_once_and_preserves_complete_errors() {
    partial_tree_checkpoint_preserves_original_result(1, "");
    partial_tree_checkpoint_preserves_original_result(2, "checkpoint: 中\0original\nerror");
    partial_tree_checkpoint_preserves_original_result(usize::MAX, "original IO failure");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn absent_disposal_recovery_retains_its_original_phase_classification() {
    proof {
        reveal_strlit("disposing"); reveal_strlit("released"); reveal_strlit("");
        reveal_strlit("disposing\0tail");
        assert("released"@.len() != "disposing"@.len());
        assert(""@.len() != "disposing"@.len());
        assert("disposing\0tail"@.len() != "disposing"@.len());
    }
    let partial = policy::absent_disposal_fact("disposing");
    let same = identifiers::equal_text(partial, "absent-after-partial-disposal");
    expect_true(same);
    let released = policy::absent_disposal_fact("released");
    let same = identifiers::equal_text(released, "already-absent-before-disposal");
    expect_true(same);
    let empty = policy::absent_disposal_fact("");
    let same = identifiers::equal_text(empty, "already-absent-before-disposal");
    expect_true(same);
    let unknown = policy::absent_disposal_fact("disposing\0tail");
    let same = identifiers::equal_text(unknown, "already-absent-before-disposal");
    expect_true(same);
}

spec fn fixture_edge(rows: Seq<(String, Vec<String>)>, source: Seq<char>, target: Seq<char>) -> bool {
    exists|i: int, j: int| 0 <= i < rows.len() && 0 <= j < rows[i].1@.len()
        && rows[i].0@ == source && (#[trigger] rows[i].1@[j])@ == target
}

fn reference_fixture<'a>(rows: &'a [(String, Vec<String>)], source: &str, target: &str)
    -> (found: bool)
    ensures found == fixture_edge(rows@, source@, target@),
{
    let observe = |row: &'a (String, Vec<String>)| -> (out: (&'a str, &'a [String]))
        ensures out.0@ == row.0@, out.1@ == row.1@,
    { (row.0.as_str(), row.1.as_slice()) };
    let found = policy::objects_reference(rows, source, target, observe);
    proof {
        let trace = choose|trace: Seq<(&str, &[String])>| policy::output_reference_trace(
            rows, observe, source@, target@, found, trace);
        assert forall|i: int| 0 <= i < trace.len() implies
            trace[i].0@ == rows@[i].0@ && trace[i].1@ == rows@[i].1@ by {
            assert(observe.ensures((&rows@[i],), trace[i]));
        }
        if found {
            let i = trace.len() - 1;
            let j = choose|j: int| 0 <= j < trace[i].1@.len()
                && trace[i].1@[j]@ == target@;
            assert(rows@[i].0@ == source@ && rows@[i].1@[j]@ == target@);
            assert(fixture_edge(rows@, source@, target@));
        } else {
            assert forall|i: int, j: int| 0 <= i < rows.len() && 0 <= j < rows@[i].1@.len()
                implies rows@[i].0@ != source@ || rows@[i].1@[j]@ != target@ by {
                assert(!policy::output_edge_matches(trace[i], source@, target@));
            }
        }
    }
    found
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn output_references_require_both_complete_source_and_complete_target() {
    proof {
        reveal_strlit("source"); reveal_strlit("other"); reveal_strlit("target");
        reveal_strlit("absent");
        assert("source"@[0] != "other"@[0]);
        assert("source"@[0] != "absent"@[0]);
        assert("target"@[0] != "absent"@[0]);
    }
    let empty = reference_fixture(&Vec::new(), "source", "target");
    expect_true(!empty);
    let rows = vec![
        ("other".to_owned(), vec!["target".to_owned()]),
        ("source".to_owned(), vec!["absent".to_owned()]),
    ];
    let crossed = reference_fixture(&rows, "source", "target");
    let present = reference_fixture(&rows, "other", "target");
    let missing_source = reference_fixture(&rows, "absent", "target");
    assert(rows@[0].0@ == "other"@ && rows@[0].1@[0]@ == "target"@);
    assert(fixture_edge(rows@, "other"@, "target"@));
    assert(!crossed);
    assert(!missing_source);
    expect_true(!crossed && present && !missing_source);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn output_references_search_every_duplicate_source_and_reference_position() {
    proof {
        reveal_strlit("source"); reveal_strlit("other"); reveal_strlit("target");
        reveal_strlit("before"); reveal_strlit("after");
        assert("target"@[0] != "before"@[0] && "target"@[0] != "after"@[0]);
        assert("source"@[0] != "other"@[0]);
    }
    let rows = vec![
        ("source".to_owned(), Vec::new()),
        ("other".to_owned(), vec!["target".to_owned()]),
        ("source".to_owned(), vec!["before".to_owned(), "target".to_owned(), "after".to_owned()]),
        ("source".to_owned(), vec!["target".to_owned(), "target".to_owned()]),
    ];
    let target = reference_fixture(&rows, "source", "target");
    let final_reference = reference_fixture(&rows, "source", "after");
    let empty_row = vec![("source".to_owned(), Vec::new())];
    let empty_first = reference_fixture(&empty_row, "source", "target");
    assert(rows@[2].0@ == "source"@ && rows@[2].1@[1]@ == "target"@);
    assert(fixture_edge(rows@, "source"@, "target"@));
    assert(rows@[2].0@ == "source"@ && rows@[2].1@[2]@ == "after"@);
    assert(fixture_edge(rows@, "source"@, "after"@));
    expect_true(target && final_reference && !empty_first);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn output_references_preserve_empty_unicode_nul_and_case_sensitive_ids() {
    proof {
        reveal_strlit(""); reveal_strlit("source: é\0full\nend");
        reveal_strlit("target: 中\0tail\nend"); reveal_strlit("Source: é\0full\nend");
        reveal_strlit("target: 中\0tail\nEnd");
        assert("source: é\0full\nend"@[0] != "Source: é\0full\nend"@[0]);
        assert("target: 中\0tail\nend"@[15] != "target: 中\0tail\nEnd"@[15]);
    }
    let rows = vec![
        ("".to_owned(), vec!["".to_owned()]),
        ("source: é\0full\nend".to_owned(), vec!["target: 中\0tail\nend".to_owned()]),
    ];
    let empty_ids = reference_fixture(&rows, "", "");
    let full_ids = reference_fixture(&rows, "source: é\0full\nend", "target: 中\0tail\nend");
    let source_case = reference_fixture(&rows, "Source: é\0full\nend", "target: 中\0tail\nend");
    let target_case = reference_fixture(&rows, "source: é\0full\nend", "target: 中\0tail\nEnd");
    assert(rows@[0].0@ == ""@ && rows@[0].1@[0]@ == ""@);
    assert(fixture_edge(rows@, ""@, ""@));
    assert(rows@[1].0@ == "source: é\0full\nend"@ && rows@[1].1@[0]@ == "target: 中\0tail\nend"@);
    assert(fixture_edge(rows@, "source: é\0full\nend"@, "target: 中\0tail\nend"@));
    expect_true(empty_ids && full_ids && !source_case && !target_case);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recovery_accounting_never_substitutes_for_domain_completion() {
    expect_true(!accounting::accounting_releases(false, false));
    expect_true(!accounting::accounting_releases(false, true));
    expect_true(!accounting::accounting_releases(true, false));
    expect_true(accounting::accounting_releases(true, true));
}

#[cfg(verus_keep_ghost)]
fn transaction_recovery_distinguishes_leases_and_removal_paths() {
    use policy::{transaction_admission, transaction_binding, transaction_bytes, transaction_header};
    let fresh = transaction_binding(true, "reserving", 0, false, 0, 1,
        || -> (r:Result<bool,String>) requires false, { Ok(false) });
    let detached = transaction_binding(true, "active", 0, false, 0, 1,
        || Ok(true));
    let bound = transaction_binding(true, "retiring", 256, true, 1, 1,
        || -> (r:Result<bool,String>) ensures r == Ok::<bool,String>(true), { Ok(true) });
    let missing = transaction_binding(true, "retiring", 256, true, 0, 1,
        || -> (r:Result<bool,String>) requires false, { Ok(true) });
    let changed = transaction_binding(true, "active", 1, true, 1, 1,
        || -> (r:Result<bool,String>) ensures r == Ok::<bool,String>(false), { Ok(false) });
    assert(fresh is Ok && detached is Err && bound is Ok && missing is Err && changed is Err);
    let bad_path = transaction_header(Err("path".to_string()), false, "other", "a", "b");
    assert(bad_path is Err && bad_path->Err_0@ == "path"@);
    let volume = transaction_header(Ok(()), false, "other", "a", "b");
    assert(volume is Err && volume->Err_0@ == "retention transaction volume_attachment changed; preserve capability"@);
    let refused = transaction_admission(Some("retiring"), || -> (r:bool) requires false, { false });
    assert(refused is Err);
    let orphan = transaction_admission(None, || -> (r:bool) ensures r, { true });
    assert(orphan is Err);
    let full = transaction_bytes(Ok(()), 16384,
        || -> (r:Result<u8,String>) ensures r == Ok::<u8,String>(8), { Ok(8) });
    let blocked = transaction_bytes(Err("budget".to_string()), 16385,
        || -> (r:Result<u8,String>) requires false, { Ok(0) });
    assert(full == Ok::<u8,String>(8) && blocked is Err && blocked->Err_0@ == "budget"@);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn migration_custody_excludes_existing_capabilities_without_attaching_reservations() {
    proof {
        reveal_strlit("reserving"); reveal_strlit("creating");
        reveal_strlit("released"); reveal_strlit(""); reveal_strlit("inode:original");
        assert("creating"@.len() != "reserving"@.len());
    }
    let absent = policy::migration_custody("reserving", "", true);
    expect_true(absent.admitted && !absent.acquire && absent.expected.is_none());
    let unbound = policy::migration_custody("reserving", "", false);
    expect_true(unbound.admitted && unbound.acquire && unbound.expected.is_none());
    let unknown = policy::migration_custody("creating", "", false);
    expect_true(!unknown.admitted && unknown.acquire && unknown.expected.is_none());
    let missing_unknown = policy::migration_custody("creating", "", true);
    expect_true(!missing_unknown.admitted && !missing_unknown.acquire
        && missing_unknown.expected.is_none());
    let attached = policy::migration_custody("creating", "inode:original", false);
    expect_true(attached.admitted && attached.acquire);
    expect_true(policy::contains(&vec![attached.expected.unwrap().to_owned()], "inode:original"));
    let missing_attached = policy::migration_custody("creating", "inode:original", true);
    expect_true(missing_attached.admitted && missing_attached.acquire);
    expect_true(policy::contains(&vec![missing_attached.expected.unwrap().to_owned()], "inode:original"));
    let reserved_attached = policy::migration_custody("reserving", "inode:original", true);
    expect_true(reserved_attached.admitted && reserved_attached.acquire);
    expect_true(policy::contains(&vec![reserved_attached.expected.unwrap().to_owned()], "inode:original"));
    let completed = policy::migration_custody("released", "inode:original", false);
    expect_true(completed.admitted && completed.acquire);
    expect_true(policy::contains(&vec![completed.expected.unwrap().to_owned()], "inode:original"));
}

#[cfg(verus_keep_ghost)]
fn bounded_inputs_accept_the_limit_and_reject_the_next_byte() {
    expect_true(policy::commands::within_bound(0, 0));
    expect_true(!policy::commands::within_bound(1, 0));
    expect_true(policy::commands::within_bound(65536, 65536));
    expect_true(!policy::commands::within_bound(65537, 65536));
    expect_true(policy::commands::within_bound(1048576, 1048576));
    expect_true(!policy::commands::within_bound(1048577, 1048576));
    expect_true(policy::commands::within_bound(u64::MAX, u64::MAX));
    expect_true(!policy::commands::within_bound(u64::MAX, u64::MAX - 1));
}

fn expect_retirement_id(actual: &String, expected: &str)
    requires actual@ == expected@,
{
    let one = vec![actual.clone()];
    expect_true(policy::contains(&one, expected));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn retirement_selection_has_no_work_for_empty_or_terminal_records() {
    proof { reveal_with_fuel(policy::pending_retirement_values, 6); }
    let empty = policy::pending_retirements(&Vec::new());
    expect_true(empty.is_empty());
    let terminal = vec![("retired".to_owned(), true), ("also retired".to_owned(), true)];
    let done = policy::pending_retirements(&terminal);
    expect_true(done.is_empty());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn retirement_selection_preserves_every_active_record_in_order() {
    proof { reveal_with_fuel(policy::pending_retirement_values, 6); }
    let records = vec![("first".to_owned(), false), ("second".to_owned(), false)];
    let pending = policy::pending_retirements(&records);
    expect_true(pending.len() == 2);
    expect_retirement_id(&pending[0], "first");
    expect_retirement_id(&pending[1], "second");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn retirement_selection_keeps_byte_absent_records_until_state_is_terminal() {
    proof { reveal_with_fuel(policy::pending_retirement_values, 6); }
    let records = vec![
        ("finished".to_owned(), true),
        ("bytes removed; edges pending".to_owned(), false),
        ("unvisited".to_owned(), false),
        ("finished after".to_owned(), true),
    ];
    let pending = policy::pending_retirements(&records);
    expect_true(pending.len() == 2);
    expect_retirement_id(&pending[0], "bytes removed; edges pending");
    expect_retirement_id(&pending[1], "unvisited");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn retirement_selection_preserves_complete_ids_and_duplicate_observations() {
    proof { reveal_with_fuel(policy::pending_retirement_values, 6); }
    let records = vec![
        ("original: é\0full\nend".to_owned(), false),
        ("original: é\0full\nend".to_owned(), true),
        ("original: é\0full\nend".to_owned(), false),
        ("".to_owned(), false),
    ];
    let pending = policy::pending_retirements(&records);
    expect_true(pending.len() == 3);
    expect_retirement_id(&pending[0], "original: é\0full\nend");
    expect_retirement_id(&pending[1], "original: é\0full\nend");
    expect_retirement_id(&pending[2], "");
}

#[cfg(verus_keep_ghost)]
fn recovery_dispatch_preserves_the_original_and_its_only_receipt(original: u64, receipt: Result<u8,u8>) {
    use policy::commands::{Request, Evidence, machine_guard, dispatch};
    let request: Request<u8,u8,u8,u64> = Request::RecoverReport { recovery: original };
    let guard = machine_guard(&request, || -> (out: Result<u8,String>) requires false, { Ok(0) });
    assert(guard == Ok::<Option<u8>, String>(None));
    let response = dispatch(request,
        |_: Option<Vec<String>>, _: Vec<String>| -> (out: Result<u8,u8>) requires false, { Ok(1) },
        |_: Evidence, _: Option<Vec<String>>| -> (out: Result<u8,u8>) requires false, { Ok(2) },
        |_: Evidence| -> (out: Result<u8,u8>) requires false, { Ok(3) },
        |_: Evidence, _: Evidence, _: String| -> (out: Result<u8,u8>) requires false, { Ok(4) },
        |_: u8, _: Vec<String>, _: u8, _: String, _: String, _: u64, _: Option<u8>, _: bool,
            _: String| -> (out: Result<u8,u8>) requires false, { Ok(5) },
        |_: String, _: String, _: u64, _: String| -> (out: Result<u8,u8>) requires false, { Ok(6) },
        |id: u64| -> (out: Result<u8,u8>) requires id == original, ensures out == receipt, { receipt });
    assert(response == receipt);
}

#[cfg(verus_keep_ghost)]
fn maintenance_lock_and_expiry_reject_conflicts(slots: Vec<String>)
    requires slots.len() > 0,
{
    use policy::commands::{maintenance, acquire_root};
    let skip = || -> (r: Result<u8,String>) requires false, { Ok(0) };
    let no_paths = |_: Vec<String>| -> (r: Result<u8,String>) requires false, { Ok(1) };
    let nested = acquire_root(true, skip);
    assert(nested is Err);
    let conflict = maintenance(Some(Vec::new()), slots, no_paths, skip, no_paths);
    assert(conflict is Err && conflict->Err_0@ == "a selected-original round cannot expire local report slots"@);
    let selected = maintenance(Some(Vec::new()), Vec::new(),
        |paths: Vec<String>| -> (r: Result<u8,String>) requires paths.len() == 0,
            ensures r == Ok::<u8,String>(2), { Ok(2) }, skip, no_paths);
    assert(selected == Ok::<u8,String>(2));
}

#[cfg(verus_keep_ghost)]
fn release_requires_only_the_three_exact_fields(name: &str, sha: &str, other: &str)
    requires sha@ != other@,
{
    use policy::commands::release_receipt;
    let skip = || -> (r: Result<u8,String>) requires false, { Ok(1) };
    let extra = release_receipt(4, Some(name), Some(sha), Some("released"), name, sha, skip);
    let rebound = release_receipt(3, Some(name), Some(other), Some("released"), name, sha, skip);
    let valid = release_receipt(3, Some(name), Some(sha), Some("released"), name, sha,
        || -> (r: Result<u8,String>) ensures r == Ok::<u8,String>(7), { Ok(7) });
    assert(extra is Err && rebound is Err && valid == Ok::<u8,String>(7));
}

#[cfg(verus_keep_ghost)]
fn retention_limits_short_circuit_before_read_or_decode(bytes: Vec<u8>, request: &[u8])
    requires bytes.len() == 9, request.len() == 65537,
{
    use policy::commands::{bounded_input, read_limit, request_bytes};
    proof {
        reveal_strlit(""); reveal_strlit("size: "); reveal_strlit("x"); reveal_strlit("size: x");
        assert("file"@ =~= "file"@ + ""@);
        assert("size"@ =~= "size"@ + ""@);
        assert("size: x"@ =~= "size: "@ + "x"@);
    }
    let maximum = read_limit(u64::MAX);
    assert(maximum == u64::MAX);
    let skip = |_: u64| -> (r: Result<Vec<u8>,String>) requires false, { Ok(Vec::new()) };
    let denied = bounded_input(false, 0, 8, ("file", ""), ("size", ""), skip);
    let large = bounded_input(true, 9, 8, ("file", ""), ("size", ""), skip);
    let grown = bounded_input(true, 8, 8, ("file", ""), ("size", ""),
        |limit: u64| -> (r: Result<Vec<u8>,String>) requires limit == 9,
            ensures r == Ok::<Vec<u8>,String>(bytes), { Ok(bytes) });
    assert(denied is Err && denied->Err_0@ == "file"@ && large is Err && large->Err_0@ == "file"@);
    assert(grown is Err && grown->Err_0@ == "size"@);
    let path = bounded_input(true, 0, 0, ("file: ", "x"), ("size: ", "x"),
        |n: u64| -> (r: Result<Vec<u8>,String>) requires n == 1,
            ensures r is Ok && r->Ok_0.len() == 1, { Ok(vec![0u8]) });
    assert(path is Err && path->Err_0@ == "size: x"@);
    let invalid = request_bytes(request, |_: &[u8]| -> (r: Result<u8,String>) requires false, { Ok(0) });
    assert(invalid is Err && invalid->Err_0@ == "retention request bound"@);
}

#[cfg(verus_keep_ghost)]
fn delivery_retains_reference_failure_before_artifact_identity(error: String, path: &str) {
    use policy::commands::{delivery_path, delivery_source, upload_identity};
    let slot = delivery_path("collect", Some(path), Some("fallback"), None, None, None);
    assert(slot == Ok::<&str,&str>(path));
    let failed = delivery_source(Some("ref"), "ref", Some(path), Some("fallback"),
        || -> (r: Result<u8,String>) ensures r == Err::<u8,String>(error), { Err(error) },
        |_: &str| -> (r: Result<u8,String>) requires false, { Ok(1) });
    assert(failed == Err::<u8,String>(error));
    let skip = || -> (r: Option<String>) requires false, { None };
    let absent = upload_identity(None, skip);
    let invalid = upload_identity(Some(Err(())), skip);
    assert(absent == Err::<(u64,String),&str>("upload action artifact id missing"));
    assert(invalid == Err::<(u64,String),&str>("upload action artifact id invalid"));
}

#[cfg(verus_keep_ghost)]
fn default_policy_preserves_staging_failure(error: String) {
    use policy::commands::install_policy;
    let failed = install_policy(true, String::new(), String::new(),
        || -> (r: Result<u8,String>) ensures r == Err::<u8,String>(error), { Err(error) },
        |_: u8| -> (r: bool) requires false, { false },
        || -> (r: bool) requires false, { true });
    assert(failed == Err::<(),String>(error));
}

#[cfg(verus_keep_ghost)]
fn snapshot_observes_exact_length_and_keeps_the_guard_on_failure() {
    use policy::scoped_report::{slot_snapshot, snapshot_under_lease};
    let skip = |_: u64| -> (r: Result<(u8,u64),u8>) requires false, { Err(3u8) };
    let absent = slot_snapshot(Err((true, 4u8)), skip, 7);
    let denied = slot_snapshot(Err((false, 4u8)), skip, 7);
    let directory = slot_snapshot(Ok(None), skip, 7);
    assert(absent == Ok::<Option<u8>,u8>(None) && directory == absent);
    assert(denied == Err::<Option<u8>,u8>(4));
    let changed = slot_snapshot(Ok(Some(7)), |n: u64| -> (r: Result<(u8,u64),u8>)
        requires n == 8, ensures r == Ok::<(u8,u64),u8>((2,8)), { Ok((2u8,n)) }, 9);
    let maximum = slot_snapshot(Ok(Some(u64::MAX)), |n: u64| -> (r: Result<(u8,u64),u8>)
        requires n == u64::MAX, ensures r == Ok::<(u8,u64),u8>((3,u64::MAX)), { Ok((3u8,n)) }, 9);
    assert(changed == Err::<Option<u8>,u8>(9));
    assert(maximum == Ok::<Option<u8>,u8>(Some(3)));
    let failed = snapshot_under_lease(Ok(Some(3u8)), || -> (r: Result<Option<u8>,u8>)
        ensures r == Err::<Option<u8>,u8>(11), { Err(11u8) });
    assert(failed == (Some(3u8), None::<u8>, Some(11u8)));
    let busy = snapshot_under_lease(Err::<Option<u8>,u8>(6),
        || -> (r: Result<Option<u8>,u8>) requires false, { Ok(None) });
    assert(busy == (None::<u8>, None::<u8>, Some(6u8)));
}

#[cfg(verus_keep_ghost)]
fn failed_streams_preserve_only_the_trusted_prefix() {
    use policy::scoped_report::{stream_pair, before_launch, process_evidence};
    let skip = || -> (r: Result<u8,u8>) requires false, { Ok(1u8) };
    let first = stream_pair(Err(3u8), skip);
    let second = stream_pair(Ok(1u8), || -> (r: Result<u8,u8>)
        ensures r == Err::<u8,u8>(4), { Err(4u8) });
    assert(first is Err && first->Err_0.1 == 3 && first->Err_0.2 is None);
    assert(second is Err && second->Err_0.1 == 4 && second->Err_0.2 == Some(1u8));
    proof { reveal_strlit("a"); reveal_strlit("b"); assert("a"@[0] != "b"@[0]); }
    let bad = before_launch(&3u8, ("a","b"), ("b","a"), 7u8, 8u8, skip);
    let later = before_launch(&3u8, ("a","b"), ("a","a"), 7u8, 8u8, skip);
    assert(bad is Err && bad->Err_0.1 == 7 && bad->Err_0.2 is None);
    assert(later is Err && later->Err_0.1 == 8 && later->Err_0.2 == Some(&3u8));
    let preserved = process_evidence(9u8, Err(11u8));
    assert(preserved == 9);
}

#[cfg(verus_keep_ghost)]
fn restore_rejects_inline_or_wrong_digests_before_later_reads() {
    use policy::scoped_report::{has_inline, restore_streams, check_stream, restore_launch};
    broadcast use vstd::array::group_array_axioms;
    let inline = has_inline([false, false, false, true]);
    let denied = restore_streams(inline, 1u8, 9u8,
        |_: u8, _: &'static str| -> (r: Result<u8,u8>) requires false, { Ok(2u8) });
    assert(denied == Err::<u8,u8>(9));
    let failed = restore_streams(false, 1u8, 9u8,
        |state: u8, stream: &'static str| -> (r: Result<u8,u8>)
            requires state == 1 && stream@ == "stdout"@,
            ensures r == Err::<u8,u8>(5), { Err(5u8) });
    assert(failed == Err::<u8,u8>(5));
    let missing = check_stream("a", "a", None);
    let exact = check_stream("a", "a", Some("a"));
    assert(missing is Err && exact is Ok);
    let unchecked = restore_launch(None, |_: u8| -> (r: Result<(),u8>) requires false, { Err(1u8) });
    assert(unchecked is Ok);
}

#[cfg(verus_keep_ghost)]
fn recovery_checks_seal_and_full_producer_before_reading() {
    use policy::scoped_report::{read_sealed, large_report, full_bytes};
    let skip = || -> (r: Result<u8,String>) requires false, { Ok(0u8) };
    let no_full = |_: u64| -> (r: Result<u8,String>) requires false, { Ok(0u8) };
    let blocked = read_sealed(false, 67108865, skip, no_full);
    let exact = read_sealed(true, 67108864, || -> (r: Result<u8,String>)
        ensures r == Ok::<u8,String>(1), { Ok(1u8) }, no_full);
    let large = read_sealed(true, 67108865, skip, |n: u64| -> (r: Result<u8,String>)
        requires n == 67108865, ensures r == Ok::<u8,String>(2), { Ok(2u8) });
    assert(blocked is Err && exact == Ok::<u8,String>(1) && large == Ok::<u8,String>(2));
    let admitted = large_report(67108865, Some(67108865), Some(1));
    let over = large_report(67108865, Some(67108864), Some(1));
    let duplicate = large_report(67108865, Some(67108865), Some(2));
    let short = full_bytes(67108864, 67108865, || -> (r: bool) requires false, { true });
    assert(admitted is Ok && over is Err && duplicate is Err && short is Err);
}

#[cfg(verus_keep_ghost)]
fn transport_failure_skips_only_the_response() {
    use policy::scoped_report::{recover_identity, validate_local, validate_judge, recovery_bytes};
    let denied = validate_local(false, false, || -> (r: Result<(),String>) requires false, { Ok(()) });
    assert(denied is Err);
    let identity = recover_identity(true, 2, |retained: bool| -> (r: Result<u8,String>)
        requires retained, ensures r == Ok::<u8,String>(6), { Ok(6u8) },
        || -> (r: Result<u8,String>) requires false, { Ok(7u8) });
    assert(identity is Ok && identity->Ok_0.0@ == "check-original"@ && identity->Ok_0.1 == 6);
    let restored = validate_judge(true, true,
        || -> (r: Result<u8,u8>) ensures r == Ok::<u8,u8>(2), { Ok(2u8) },
        || -> (r: Result<u8,u8>) requires false, { Ok(1u8) },
        |p: &u8| -> (r: Result<(),u8>) requires *p == 2, ensures r == Err::<(),u8>(7), { Err(7u8) },
        |_: &u8| -> (r: Result<(),u8>) requires false, { Ok(()) });
    assert(restored == Err::<(),u8>(7));
    let full = recovery_bytes(3, 5u8, || -> (r: Result<u8,u8>) requires false, { Err(2u8) });
    assert(full == Ok::<u8,u8>(5));
}

#[cfg(verus_keep_ghost)]
fn recovery_does_not_rewrite_or_clear_after_an_error() {
    use policy::scoped_report::{publish_recovered, clear_recovery};
    let skip = || -> (r: Result<(),String>) requires false, { Ok(()) };
    let blocked = publish_recovered(policy::ReportSlot { allowed: false, already_published: false },
        Some(8u8), |_: Option<u8>| -> (r: Result<(),String>) requires false, { Ok(()) }, skip, skip, skip);
    assert(blocked is Err);
    let reused = publish_recovered(policy::ReportSlot { allowed: true, already_published: true },
        Some(8u8), |d: Option<u8>| -> (r: Result<(),String>) requires d is None, ensures r is Ok, { Ok(()) },
        skip, || -> (r: Result<(),String>) ensures r is Ok, { Ok(()) },
        || -> (r: Result<(),String>) ensures r is Ok, { Ok(()) });
    assert(reused == Ok::<bool,String>(true));
    let failed = publish_recovered(policy::ReportSlot { allowed: true, already_published: false },
        Some(8u8), |d: Option<u8>| -> (r: Result<(),String>) requires d == Some(8u8), ensures r is Ok, { Ok(()) },
        || -> (r: Result<(),String>) ensures r is Err && r->Err_0@ == "disk"@, { Err("disk".to_owned()) },
        skip, skip);
    let kept = clear_recovery(failed, Some(3u8),
        |_: u8| -> (r: Result<(),String>) requires false, { Ok(()) });
    assert(kept is Err && kept->Err_0@ == "disk"@);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn report_recovery_checks_current_formats_and_exit_boundaries() {
    proof {
        reveal_strlit("chrono-report-publication/v1"); reveal_strlit("wrong");
        reveal_strlit("chrono-check-report/v1"); reveal_strlit("chrono-check-report/v2");
        reveal_strlit("original"); reveal_strlit("other");
        assert("original"@[1] != "other"@[1]);
        assert("wrong"@[0] != "chrono-report-publication/v1"@[0]);
        assert("wrong"@[0] != "chrono-check-report/v1"@[0]);
        assert("wrong"@[0] != "chrono-check-report/v2"@[0]);
        assert("chrono-check-report/v1"@[21] != "chrono-check-report/v2"@[21]);
    }
    expect_true(policy::report_publication("chrono-report-publication/v1", 0));
    expect_true(policy::report_publication("chrono-report-publication/v1", 1));
    expect_true(policy::report_publication("chrono-report-publication/v1", 2));
    expect_true(!policy::report_publication("chrono-report-publication/v1", 3));
    expect_true(!policy::report_publication("chrono-report-publication/v1", 255));
    expect_true(!policy::report_publication("wrong", 0));
    expect_true(policy::recovered_report_kind(Some("chrono-check-report/v1"), None, Some("original"), None, "original") == 1);
    expect_true(policy::recovered_report_kind(Some("chrono-check-report/v2"), None, Some("original"), None, "original") == 2);
    expect_true(policy::recovered_report_kind(None, Some(1), None, Some("original"), "original") == 3);
    expect_true(policy::recovered_report_kind(Some("chrono-check-report/v2"), Some(1), Some("other"), Some("original"), "original") == 0);
    expect_true(policy::recovered_report_kind(None, Some(2), None, Some("original"), "original") == 0);
    expect_true(policy::recovered_report_kind(None, None, None, Some("original"), "original") == 0);
    expect_true(policy::recovered_report_kind(None, Some(1), None, None, "original") == 0);
    expect_true(policy::recovered_report_kind(Some("wrong"), Some(1), Some("original"), Some("original"), "original") == 0);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn report_recovery_requires_one_sealed_matching_operation_outcome() {
    proof {
        reveal_strlit("request"); reveal_strlit("requesT");
        assert("request"@[6] != "requesT"@[6]);
    }
    expect_true(policy::report_outcome(1, Some("request"), Some(0), "request", 0));
    expect_true(policy::report_outcome(1, Some("request"), Some(1), "request", 1));
    expect_true(policy::report_outcome(1, Some("request"), Some(2), "request", 2));
    expect_true(!policy::report_outcome(0, Some("request"), Some(0), "request", 0));
    expect_true(!policy::report_outcome(2, Some("request"), Some(0), "request", 0));
    expect_true(!policy::report_outcome(1, Some("requesT"), Some(0), "request", 0));
    expect_true(!policy::report_outcome(1, None, Some(0), "request", 0));
    expect_true(!policy::report_outcome(1, Some("request"), None, "request", 0));
    expect_true(!policy::report_outcome(1, Some("request"), Some(1), "request", 0));
    expect_true(!policy::report_outcome(1, Some("request"), Some(u64::MAX), "request", 2));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn report_slot_recovery_preserves_newer_reports_and_reuses_its_original() {
    proof {
        reveal_strlit("old"); reveal_strlit("new"); reveal_strlit("else");
        assert("old"@[0] != "new"@[0]);
        assert("old"@[0] != "else"@[0]);
        assert("new"@[0] != "else"@[0]);
    }
    let empty = policy::report_slot(None, None, "new");
    expect_true(empty.allowed && !empty.already_published);
    let unchanged = policy::report_slot(Some("old"), Some("old"), "new");
    expect_true(unchanged.allowed && !unchanged.already_published);
    let repeated = policy::report_slot(Some("new"), Some("old"), "new");
    expect_true(repeated.allowed && repeated.already_published);
    let initially_same = policy::report_slot(Some("new"), Some("new"), "new");
    expect_true(initially_same.allowed && initially_same.already_published);
    let newer = policy::report_slot(Some("else"), Some("old"), "new");
    expect_true(!newer.allowed && !newer.already_published);
    let removed = policy::report_slot(None, Some("old"), "new");
    expect_true(!removed.allowed && !removed.already_published);
    let replaced_empty = policy::report_slot(Some("else"), None, "new");
    expect_true(!replaced_empty.allowed && !replaced_empty.already_published);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn pending_domain_and_resumed_seal_remain_distinct_from_terminal_eligibility() {
    let pending = policy::domain_recovery(true, true);
    let absent = policy::domain_recovery(true, false);
    let unnamed = policy::domain_recovery(false, true);
    let terminal = policy::terminal_eligible(true, true);
    let unknown = policy::terminal_eligible(false, true);
    let unsealed = policy::terminal_eligible(true, false);
    let completed = policy::resumed_seal(true, true, false);
    let interrupted = policy::resumed_seal(true, true, true);
    let partial = policy::resumed_seal(true, false, false);
    expect_true(pending); expect_true(!absent); expect_true(!unnamed);
    expect_true(terminal); expect_true(!unknown); expect_true(!unsealed);
    expect_true(completed); expect_true(!interrupted); expect_true(!partial);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn current_roots_distinguish_unread_absent_nonmember_and_member_roles() {
    expect_true(!policy::current_roles_protect(&vec![]));
    expect_true(!policy::current_roles_protect(&vec![None, Some(Some(false))]));
    expect_true(policy::current_roles_protect(&vec![Some(None)]));
    expect_true(policy::current_roles_protect(&vec![Some(Some(true))]));
    expect_true(policy::current_roles_protect(&vec![None, Some(Some(false)), Some(None)]));
    expect_true(policy::current_roles_protect(&vec![Some(Some(false)), Some(Some(true)), None]));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn finalized_requires_sealed_released_or_disposing_output_and_no_retired_leases() {
    proof {
        reveal_strlit("released"); reveal_strlit("disposing");
        reveal_strlit("publishing"); reveal_strlit("released\0");
        assert("publishing"@[0] != "released"@[0]);
        assert("publishing"@[0] != "disposing"@[0]);
        assert("released\0"@.len() != "released"@.len());
        assert("released\0"@[0] != "disposing"@[0]);
    }
    expect_true(!policy::original_finalized(0, None));
    expect_true(policy::original_finalized(0, Some((true, "released"))));
    expect_true(policy::original_finalized(0, Some((true, "disposing"))));
    expect_true(!policy::original_finalized(0, Some((false, "released"))));
    expect_true(!policy::original_finalized(0, Some((true, "publishing"))));
    expect_true(!policy::original_finalized(0, Some((true, "released\0"))));
    expect_true(!policy::original_finalized(1, Some((true, "released"))));
    expect_true(!policy::original_finalized(usize::MAX, Some((true, "disposing"))));
    expect_true(policy::defer_declared_original(true, true));
    expect_true(!policy::defer_declared_original(false, true));
    expect_true(!policy::defer_declared_original(true, false));
    expect_true(!policy::defer_declared_original(false, false));
}

fn expect_expansion(actual: policy::FinalizedExpansion, expected: u8)
    requires match actual {
        policy::FinalizedExpansion::RetainOnly => expected == 0,
        policy::FinalizedExpansion::RootFrontier => expected == 1,
        policy::FinalizedExpansion::RetireFrontier => expected == 2,
        policy::FinalizedExpansion::Related => expected == 3,
    },
{
    let observed = match actual {
        policy::FinalizedExpansion::RetainOnly => 0u8,
        policy::FinalizedExpansion::RootFrontier => 1u8,
        policy::FinalizedExpansion::RetireFrontier => 2u8,
        policy::FinalizedExpansion::Related => 3u8,
    };
    expect_true(observed == expected);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn only_actual_roots_stop_expansion_and_rootless_cycles_remain_related() {
    proof {
        reveal_strlit("initial"); reveal_strlit("parent");
        reveal_strlit("initial\0"); reveal_strlit("é"); reveal_strlit("e\u{301}");
        assert("initial"@[0] != "parent"@[0]);
        assert("initial"@.len() != "initial\0"@.len());
        assert("é"@[0] != "e\u{301}"@[0]);
    }
    expect_expansion(policy::original_expansion(true, true, Some("initial"), "initial", 1, 1), 0);
    expect_expansion(policy::original_expansion(true, true, Some("initial"), "parent", 0, 1), 1);
    expect_expansion(policy::original_expansion(true, true, None, "parent", 0, 1), 1);
    expect_expansion(policy::original_expansion(false, true, Some("initial"), "initial", 0, 0), 2);
    expect_expansion(policy::original_expansion(false, true, Some("initial"), "initial", 1, 0), 3);
    expect_expansion(policy::original_expansion(false, true, Some("initial"), "initial", usize::MAX, 0), 3);
    expect_expansion(policy::original_expansion(false, true, Some("initial"), "initial", 0, 1), 3);
    expect_expansion(policy::original_expansion(false, true, Some("initial"), "parent", 0, 0), 2);
    expect_expansion(policy::original_expansion(true, true, Some("initial"), "initial\0", 0, 1), 1);
    expect_expansion(policy::original_expansion(false, true, Some("é"), "e\u{301}", 0, 0), 2);
    expect_expansion(policy::original_expansion(true, false, Some("initial"), "initial", 0, 1), 0);
    expect_expansion(policy::original_expansion(true, false, Some("initial"), "parent", 0, 1), 1);
    expect_expansion(policy::original_expansion(false, false, Some("initial"), "initial", 0, 0), 3);
    expect_expansion(policy::original_expansion(false, false, Some("initial"), "parent", 1, 0), 3);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn deferred_declarations_keep_exact_identity_and_are_consumed_once() {
    let mut deferred = policy::DeferredOriginal::new();
    expect_true(deferred.take().is_none());
    deferred.defer("parent λ\0\n".to_owned());
    match deferred.take() {
        Some(id) => expect_retirement_id(&id, "parent λ\0\n"),
        None => { panic!("deferred identity was lost" ); },
    }
    expect_true(deferred.take().is_none());
    deferred.defer("next".to_owned());
    match deferred.take() {
        Some(id) => expect_retirement_id(&id, "next"),
        None => { panic!("next identity was lost" ); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn discovered_frontier_keeps_actual_members_dependencies_and_retiring_originals() {
    expect_true(!policy::preserve_discovered_original(false, false, false));
    expect_true(policy::preserve_discovered_original(true, false, false));
    expect_true(policy::preserve_discovered_original(false, true, false));
    expect_true(policy::preserve_discovered_original(false, false, true));
    expect_true(policy::preserve_discovered_original(true, true, false));
    expect_true(policy::preserve_discovered_original(true, false, true));
    expect_true(policy::preserve_discovered_original(false, true, true));
    expect_true(policy::preserve_discovered_original(true, true, true));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn maintenance_paths_preserve_initial_roots_and_exclude_only_the_retiring_report() {
    expect_true(!policy::maintenance_path_required(false, false, false, false));
    expect_true(!policy::maintenance_path_required(false, true, false, false));
    expect_true(!policy::maintenance_path_required(false, false, true, false));
    expect_true(!policy::maintenance_path_required(false, true, true, false));
    expect_true(policy::maintenance_path_required(true, false, false, false));
    expect_true(policy::maintenance_path_required(true, true, false, false));
    expect_true(!policy::maintenance_path_required(true, false, true, false));
    expect_true(policy::maintenance_path_required(true, true, true, false));
    expect_true(!policy::maintenance_path_required(false, false, false, true));
    expect_true(!policy::maintenance_path_required(false, true, false, true));
    expect_true(!policy::maintenance_path_required(false, false, true, true));
    expect_true(!policy::maintenance_path_required(false, true, true, true));
    expect_true(policy::maintenance_path_required(true, false, false, true));
    expect_true(policy::maintenance_path_required(true, true, false, true));
    expect_true(!policy::maintenance_path_required(true, false, true, true));
    expect_true(!policy::maintenance_path_required(true, true, true, true));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn only_empty_retiring_reports_with_pending_edges_can_skip_path_exclusion() {
    expect_true(policy::metadata_only_retirement(true, true, true, true, true));
    expect_true(!policy::metadata_only_retirement(false, true, true, true, true));
    expect_true(!policy::metadata_only_retirement(true, false, true, true, true));
    expect_true(!policy::metadata_only_retirement(true, true, false, true, true));
    expect_true(!policy::metadata_only_retirement(true, true, true, false, true));
    expect_true(!policy::metadata_only_retirement(true, true, true, true, false));
    expect_true(!policy::metadata_only_retirement(false, false, false, false, false));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn metadata_path_readiness_preserves_empty_vacuity_and_the_retirement_guard()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    let empty = Vec::<String>::new();
    let loaded = std::collections::BTreeSet::<String>::new();
    expect_true(policy::metadata_path_ready(true, &empty, &loaded));
    expect_true(!policy::metadata_path_ready(false, &empty, &loaded));
    let pending = vec!["pending".to_owned()];
    expect_true(!policy::metadata_path_ready(false, &pending, &loaded));
    expect_true(!policy::metadata_path_ready(true, &pending, &loaded));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn metadata_path_readiness_rejects_missing_first_middle_and_last_references()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    broadcast use vstd::std_specs::btree::lemma_btree_set_insert_ensures_if_obeys_cmp_deep_eq;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    let first = "first".to_owned();
    let middle = "middle".to_owned();
    let last = "last".to_owned();
    proof {
        reveal_strlit("first"); reveal_strlit("middle"); reveal_strlit("last");
        assert(first@.len() != middle@.len());
        assert(first@.len() != last@.len());
        assert(middle@.len() != last@.len());
    }
    let references = vec![first.clone(), middle.clone(), last.clone()];
    let mut suffix = std::collections::BTreeSet::new();
    suffix.insert(middle.clone());
    suffix.insert(last.clone());
    expect_true(!policy::metadata_path_ready(true, &references, &suffix));
    let mut edges = std::collections::BTreeSet::new();
    edges.insert(first.clone());
    edges.insert(last.clone());
    expect_true(!policy::metadata_path_ready(true, &references, &edges));
    let mut prefix = std::collections::BTreeSet::new();
    prefix.insert(first.clone());
    prefix.insert(middle.clone());
    expect_true(!policy::metadata_path_ready(true, &references, &prefix));
    suffix.insert(first.clone());
    expect_true(policy::metadata_path_ready(true, &references, &suffix));
    expect_true(!policy::metadata_path_ready(false, &references, &suffix));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn metadata_path_readiness_keeps_full_text_duplicates_and_unrelated_loaded_edges()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    broadcast use vstd::std_specs::btree::lemma_btree_set_insert_ensures_if_obeys_cmp_deep_eq;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    let empty = "".to_owned();
    let embedded = "a\0\n".to_owned();
    let prefix = "a".to_owned();
    let unicode = "中é".to_owned();
    proof {
        reveal_strlit(""); reveal_strlit("a\0\n");
        reveal_strlit("a"); reveal_strlit("中é");
        assert(empty@.len() == 0); assert(embedded@.len() == 3);
        assert(prefix@.len() == 1); assert(unicode@.len() == 2);
    }
    let references = vec![unicode.clone(), embedded.clone(), empty.clone(),
        embedded.clone(), prefix.clone()];
    let mut loaded = std::collections::BTreeSet::new();
    loaded.insert(empty.clone());
    loaded.insert(embedded.clone());
    loaded.insert(unicode.clone());
    expect_true(!policy::metadata_path_ready(true, &references, &loaded));
    loaded.insert(prefix.clone());
    expect_true(policy::metadata_path_ready(true, &references, &loaded));
    loaded.insert("unrelated".to_owned());
    expect_true(policy::metadata_path_ready(true, &references, &loaded));
    let reordered = vec![prefix.clone(), empty.clone(), unicode.clone(), embedded.clone()];
    expect_true(policy::metadata_path_ready(true, &reordered, &loaded));
    let repeated = vec![embedded.clone(), embedded.clone(), embedded.clone()];
    expect_true(policy::metadata_path_ready(true, &repeated, &loaded));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn terminal_expiry_uses_producer_limits_and_saturates_batch_deadlines() {
    let ordinary = policy::producer_keep(7, None);
    let short = policy::producer_keep(7, Some(3));
    let long = policy::producer_keep(7, Some(19));
    let default = policy::requested_expiry(10, ordinary, false, 15);
    let override_keep = policy::requested_expiry(10, short, false, 15);
    let batch = policy::requested_expiry(10, short, true, 15);
    let longer = policy::requested_expiry(10, long, true, 15);
    let saturated = policy::requested_expiry(u64::MAX - 1, 0, true, 2);
    expect_true(default == 17 && override_keep == 13 && batch == 25 && longer == 29);
    expect_true(saturated == u64::MAX);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn quota_scope_and_capacity_bound_expiration_and_preserve_the_write_error() {
    use policy::{QuotaStep, commit_expiry, quota_step, terminal_expiry};
    assert!(matches!(quota_step(false, true, 1, 10, 1, 1, 10), QuotaStep::Preserve));
    assert!(matches!(quota_step(false, true, 0, 0, 1, 1, 10), QuotaStep::Preserve));
    assert!(matches!(quota_step(true, false, 1, 10, 1, 1, 10), QuotaStep::Preserve));
    assert!(matches!(quota_step(true, false, 1, 4, 6, 2, 10), QuotaStep::Keep(2, 10)));
    assert!(matches!(quota_step(true, true, 1, 10, 0, 1, 10), QuotaStep::Expire));
    assert!(matches!(quota_step(true, true, 0, u64::MAX, 1, 2, u64::MAX), QuotaStep::Expire));
    for (phase, sealed, identity, expires, accepted) in [
        ("released", false, "original", 9, false),
        ("sealing", true, "original", 9, false),
        ("released", true, "replacement", 9, false),
        ("released", true, "original", 8, true),
        ("released", true, "original", 7, true),
    ] {
        let plan = terminal_expiry(phase, sealed, identity, "original", expires, 8);
        assert_eq!(commit_expiry::<(), _>(plan, |_| panic!("unexpected save")), Ok(accepted));
    }
    for result in [Ok(()), Err("save failed")] {
        let plan = terminal_expiry("released", true, "original", "original", 9, 8);
        let mut writes = Vec::new();
        let actual = commit_expiry(plan, |at| {
            writes.push(at);
            result
        });
        assert_eq!(actual, result.map(|()| true));
        assert_eq!(writes, [8]);
    }
}

#[cfg(verus_keep_ghost)]
fn terminal_status_never_grants_a_different_producer_or_unsealed_bytes() {
    proof {
        reveal_strlit("a"); reveal_strlit("b");
        assert("a"@[0] != "b"@[0]);
    }
    expect_true(policy::status_member("a","b","a","b"));
    expect_true(!policy::status_member("a","b","b","b"));
    expect_true(!policy::status_member("a","b","a","a"));
    expect_true(policy::status_bytes(true,0) == Some(0u64));
    expect_true(policy::status_bytes(false,u64::MAX).is_none());
    let absent = policy::availability(true,0);
    let empty_scan = policy::availability(false,0);
    let present = policy::availability(true,1);
    assert(absent@ == "unavailable-or-retired"@);
    assert(empty_scan@ == "observed"@ && present@ == "observed"@);
}

#[cfg(verus_keep_ghost)]
fn quota_outcomes_preserve_failures_and_charge_after_the_last_expiry() {
    let expire = |_:u8| -> (result:u8) ensures result == 2 { 2 };
    let rejected = policy::charge_terminal(1,5,1u8,"released",true,u64::MAX,2,8,0,1,expire);
    assert(rejected == (1u64,5u64,2u8));
    let full = policy::charge_terminal(1,5,1u8,"released",true,4,2,8,1,1,expire);
    assert(full == (1u64,5u64,1u8));
    let kept = policy::charge_terminal(1,5,1u8,"released",true,3,2,8,1,1,expire);
    assert(kept == (2u64,8u64,1u8));
    let open = policy::charge_terminal(1,5,1u8,"released",false,4,2,8,0,1,expire);
    assert(open == (1u64,5u64,1u8));
    let (ids,errors) = policy::record_expiry(Err(91u8),1u8,Vec::new(),Vec::new());
    let (ids,errors) = policy::record_expiry(Ok(false),2u8,ids,errors);
    let (ids,errors) = policy::record_expiry(Ok(true),3u8,ids,errors);
    assert(ids@ == seq![3u8] && errors@ == seq![(1u8,91u8)]);
}

#[cfg(verus_keep_ghost)]
fn status_and_maintenance_propagate_the_first_rejection(error:String) {
    let held = policy::stable_read(Err(error),true,|| Ok(false),|| Ok(false));
    assert(held is Err && held->Err_0 == error);
    let changed = || -> (o:Result<bool,String>) ensures o == Ok::<bool,String>(false) { Ok(false) };
    let volume = policy::stable_read(Ok(()),true,changed,changed);
    assert(volume is Err && volume->Err_0@ == "retention volume attachment changed; preserve outputs"@);
    let policy = policy::stable_read(Ok(()),false,changed,changed);
    assert(policy is Err && policy->Err_0@ == "output retention policy changed; preserve outputs"@);
    let failed = policy::original_file(Ok(false));
    assert(failed is Err && failed->Err_0@ == "explicit original declaration is unavailable"@);
    let ids:Vec<String> = Vec::new();
    let pass = |_:u64,_:Option<&[String]>| -> Result<u8,String> { Ok(42) };
    let selected = policy::addressed_round(&ids,17,failed,pass);
    assert(selected is Err && selected->Err_0 == failed->Err_0);
    let missing = policy::expiry_target(None,|_:usize| Ok(true));
    assert(missing == Ok::<bool,String>(false));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn terminal_limits_keep_equal_bytes_and_reject_count_and_overflow() {
    let first = policy::terminal_budget(0, 0, 10, 1, 10);
    let full_count = policy::terminal_budget(1, 0, 1, 1, 10);
    let too_large = policy::terminal_budget(0, 0, 11, 1, 10);
    let full_bytes = policy::terminal_budget(0, 10, 1, 1, 10);
    let overflow = policy::terminal_budget(0, u64::MAX, 1, 2, u64::MAX);
    let zero = policy::terminal_budget(0, 0, 0, 0, 0);
    expect_true(first); expect_true(!full_count); expect_true(!too_large);
    expect_true(!full_bytes); expect_true(!overflow); expect_true(!zero);
}


fn expect_true(actual: bool)
    requires actual,
{
    if !actual { panic!(); }
}

fn expect_discovery(plan: policy::GateDiscovery, object: bool, role: bool, member: bool)
    requires plan.object_excluded == object, plan.role_excluded == role,
        plan.retain_member == member,
{
    expect_true(plan.object_excluded == object);
    expect_true(plan.role_excluded == role);
    expect_true(plan.retain_member == member);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn ordinary_discovery_excludes_before_reading_only_for_nonblocking_maintenance() {
    expect_discovery(policy::gate_discovery(false, false, false, false), false, false, false);
    expect_discovery(policy::gate_discovery(false, false, false, true), false, false, false);
    expect_discovery(policy::gate_discovery(false, false, true, false), false, false, false);
    expect_discovery(policy::gate_discovery(false, false, true, true), false, false, false);
    expect_discovery(policy::gate_discovery(false, true, false, false), true, true, false);
    expect_discovery(policy::gate_discovery(false, true, false, true), false, false, false);
    expect_discovery(policy::gate_discovery(false, true, true, false), false, false, false);
    expect_discovery(policy::gate_discovery(false, true, true, true), false, false, false);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn observation_discovery_always_excludes_the_role_and_preserves_member_dependencies() {
    expect_discovery(policy::gate_discovery(true, false, false, false), false, true, true);
    expect_discovery(policy::gate_discovery(true, false, false, true), false, true, true);
    expect_discovery(policy::gate_discovery(true, false, true, false), false, true, true);
    expect_discovery(policy::gate_discovery(true, false, true, true), false, true, true);
    expect_discovery(policy::gate_discovery(true, true, false, false), true, true, true);
    expect_discovery(policy::gate_discovery(true, true, false, true), false, true, true);
    expect_discovery(policy::gate_discovery(true, true, true, false), false, true, true);
    expect_discovery(policy::gate_discovery(true, true, true, true), false, true, true);
}

#[cfg(not(verus_keep_ghost))]
#[test]
#[should_panic]
fn runtime_expectations_keep_their_failure_branch() {
    expect_true(false);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn explicit_selection_is_nonempty_unique_and_bounded() {
    broadcast use vstd::array::group_array_axioms;
    proof { reveal_strlit("output-a"); reveal_strlit("output-b"); }
    let empty: Vec<String> = Vec::new();
    let one = vec!["output-a".to_owned()];
    let duplicate = vec!["output-a".to_owned(), "output-a".to_owned()];
    let two = vec!["output-a".to_owned(), "output-b".to_owned()];
    proof {
        assert("output-a"@[7] != "output-b"@[7]);
        assert(two[0]@ == "output-a"@ && two[1]@ == "output-b"@);
        assert forall|i: int, j: int| 0 <= i < j < two.len()
            implies two[i]@ != two[j]@ by { assert(i == 0 && j == 1); }
    }
    let e = policy::unique_selection(&empty, 512);
    let a = policy::unique_selection(&one, 1);
    let z = policy::unique_selection(&one, 0);
    let d = policy::unique_selection(&duplicate, 512);
    let b = policy::unique_selection(&two, 2);
    let over = policy::unique_selection(&two, 1);
    expect_true(!e); expect_true(a); expect_true(!z); expect_true(!d); expect_true(b); expect_true(!over);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn roles_are_complete_and_release_preserves_other_members() {
    broadcast use vstd::array::group_array_axioms;
    proof {
        reveal_strlit("recovery"); reveal_strlit("current");
        reveal_strlit("kept"); reveal_strlit("retired"); reveal_strlit("last");
        reveal_with_fuel(policy::removed, 4);
    }
    let roles = vec!["recovery".to_owned(), "current".to_owned()];
    let reversed = vec!["current".to_owned(), "recovery".to_owned()];
    let incomplete = vec!["recovery".to_owned()];
    proof {
        assert(roles[0]@ == "recovery"@ && roles[1]@ == "current"@);
        assert(incomplete[0]@ == "recovery"@);
        assert(policy::present(roles@, "current"@));
        assert(!policy::present(incomplete@, "current"@));
    }
    let complete = policy::same_members(&roles, &reversed);
    let short = policy::same_members(&roles, &incomplete);
    let extra = policy::same_members(&incomplete, &roles);
    expect_true(complete); expect_true(!short); expect_true(!extra);
    let members = vec!["kept".to_owned(), "retired".to_owned(), "last".to_owned()];
    let remaining = policy::without(&members, "retired");
    proof {
        reveal_strlit("kept"); reveal_strlit("retired"); reveal_strlit("last");
        assert("kept"@[0] != "retired"@[0] && "last"@[0] != "retired"@[0]);
        assert(members[0]@ == "kept"@ && members[1]@ == "retired"@ && members[2]@ == "last"@);
        reveal_with_fuel(policy::removed, 4);
        assert(members@.take(1).drop_last() =~= Seq::<String>::empty());
        assert(members@.take(1).last() == members@[0]);
        assert(members@.take(2).drop_last() =~= members@.take(1));
        assert(members@.drop_last() =~= members@.take(2));
        assert("kept"@ != "retired"@ && "last"@ != "retired"@);
        assert(policy::removed(Seq::<String>::empty(), "retired"@) =~= Seq::<String>::empty());
        assert(policy::removed(members@.take(1), "retired"@)
            == policy::removed(members@.take(1).drop_last(), "retired"@).push(members@.take(1).last()));
        assert(policy::removed(members@.take(1), "retired"@) =~= seq![members@[0]]);
        assert(policy::removed(members@.take(2), "retired"@) =~= seq![members@[0]]);
        assert(remaining@ =~= seq![members@[0], members@[2]]);
    }
    expect_true(remaining.len() == 2);
    assert(remaining[0]@ == "kept"@ && remaining[1]@ == "last"@);
    let kept = policy::contains(&remaining,"kept");
    let last = policy::contains(&remaining,"last");
    expect_true(kept && last);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn release_requires_closed_users_and_keeps_original_size_boundary() {
    broadcast use vstd::array::group_array_axioms;
    proof {
        reveal_strlit("recovery"); reveal_strlit("preserved"); reveal_strlit("");
        vstd::string::is_ascii_spec_bytes("recovery");
    }
    let roles = vec!["recovery".to_owned()];
    proof {
        assert(roles[0]@ == "recovery"@);
        assert forall|i: int| 0 <= i < "recovery"@.len()
            implies ("recovery"@[i] as u32) < 128 by {
            assert(i == 0 || i == 1 || i == 2 || i == 3
                || i == 4 || i == 5 || i == 6 || i == 7);
        }
        assert(vstd::string::is_ascii("recovery"));
        vstd::string::is_ascii_spec_bytes("recovery");
        assert(vstd::utf8::encode_utf8("recovery"@).len() == 8);
        assert(policy::bounded_roles(roles@));
    }
    let accepted = policy::valid_request(&roles, 1, "preserved", 4096, true, 1024, 1024);
    let live = policy::valid_request(&roles, 1, "preserved", 4096, false, 1024, 1024);
    let empty = policy::valid_request(&roles, 1, "", 0, true, 1024, 1024);
    let reason = policy::valid_request(&roles, 1, "preserved", 4097, true, 1024, 1024);
    let size = policy::valid_request(&roles, 1, "preserved", 4096, true, 1025, 1024);
    let bad_roles = vec!["".to_owned()];
    let bad = policy::valid_request(&bad_roles, 1, "preserved", 9, true, 0, 0);
    expect_true(accepted); expect_true(!live); expect_true(!empty); expect_true(!reason); expect_true(!size); expect_true(!bad);
    let global = policy::global_maintenance(None);
    let selected = vec!["output-a".to_owned()];
    let scoped = policy::global_maintenance(Some(&selected));
    expect_true(global && !scoped);
}


#[cfg(verus_keep_ghost)]
fn removal_observations_require_an_actual_birth(error: String) {
    let no_read = || -> Result<Option<bool>,String> requires false, { panic!(); };
    let no_write = || -> Result<(),String> requires false, { panic!(); };
    let lost = || -> (out:Result<(),String>) ensures out is Err, { Err("lost".to_string()) };
    let present = || -> (out:Result<Option<bool>,String>) ensures out == Ok::<Option<bool>,String>(Some(true)), { Ok(Some(true)) };
    let linked = || -> (out:Result<Option<bool>,String>) ensures out == Ok::<Option<bool>,String>(Some(false)), { Ok(Some(false)) };
    let born = policy::removal_birth(Ok(()),no_read,lost);
    let kept = policy::removal_birth(Err((true,error.clone())),present,no_write);
    let refused = policy::removal_birth(Err((true,error.clone())),linked,no_write);
    let failed = policy::removal_birth(Err((false,error.clone())),no_read,no_write);
    assert(born is Err && kept is Ok);
    assert(refused is Err && refused->Err_0@ == error@);
    assert(failed is Err && failed->Err_0@ == error@);
}

#[cfg(verus_keep_ghost)]
fn only_directory_removal_observes_initialization() {
    use policy::PathAccess::{RemoveDirectory,Transfer,Lookup,Reserve,Maintain};
    let first = policy::removal_observations(RemoveDirectory, 7u8, 0u8);
    let downgraded = policy::removal_observations(Transfer, 7u8, 0u8);
    let read = policy::removal_observations(Lookup, 7u8, 0u8);
    let publish = policy::removal_observations(Reserve, 7u8, 0u8);
    let sweep = policy::removal_observations(Maintain, 7u8, 0u8);
    assert(first == 7 && downgraded == 0 && read == 0 && publish == 0 && sweep == 0);
}

#[cfg(verus_keep_ghost)]
fn removal_reads_continue_after_downgrade_and_preserve_the_first_failure(error:String) {
    use policy::PathAccess::{RemoveDirectory,Transfer};
    let empty = policy::removal_capacity(0,1);
    let exact = policy::removal_capacity(1,1);
    let over = policy::removal_capacity(2,1);
    assert(empty is Err && exact is Ok && over is Err);
    let dir = policy::removal_kind(Ok((true,false)));
    let link = policy::removal_kind(Ok((true,true)));
    let missing = policy::removal_kind(Err((true,"missing".to_string())));
    let start = policy::removal_access(RemoveDirectory,dir);
    let absent = policy::removal_access(RemoveDirectory,missing);
    let linked = policy::removal_access(RemoveDirectory,link);
    assert(start == Ok::<policy::PathAccess,String>(RemoveDirectory));
    assert(absent == Ok::<policy::PathAccess,String>(Transfer) && linked == absent);
    let later = policy::removal_access(absent.unwrap(),Ok(Some(true)));
    assert(later == Ok::<policy::PathAccess,String>(Transfer));
    let failed = policy::removal_access(later.unwrap(),Err(error));
    assert(failed == Err::<policy::PathAccess,String>(error));
    let clear = || -> (r:Result<bool,String>) ensures r == Ok::<bool,String>(false) { Ok(false) };
    let busy = || -> (r:Result<bool,String>) ensures r == Ok::<bool,String>(true) { Ok(true) };
    let fault = || -> (r:Result<bool,String>) ensures r is Err && r->Err_0@ == "read"@
        { Err("read".to_string()) };
    let allowed = policy::removal_clear(Ok(false),clear);
    let prefix = policy::removal_clear(Ok(true),clear);
    let subtree = policy::removal_clear(Ok(false),busy);
    let first = policy::removal_clear(Err("first".to_string()),fault);
    let second = policy::removal_clear(Ok(true),fault);
    assert(allowed is Ok && prefix is Err && subtree is Err);
    assert(first is Err && first->Err_0@ == "first"@);
    assert(second is Err && second->Err_0@ == "read"@);
    let absent = policy::removal_marker_empty(Ok(None),fault);
    let occupied = policy::removal_marker_empty(Ok(Some(true)),busy);
    let marker = policy::removal_marker_empty(Ok(Some(true)),clear);
    assert(absent == Ok::<bool,String>(false) && occupied is Err && marker == Ok::<bool,String>(true));
}

#[cfg(verus_keep_ghost)]
fn retired_slots_only_shorten_the_locked_empty_address() {
    let unlocked = policy::slot_directory(Some(3u8),false);
    let missing = policy::slot_directory(None::<u8>,true);
    let held = policy::slot_directory(Some(3u8),true);
    assert(unlocked is Err && missing is Err && held == Ok::<u8,String>(3));
    let write = |at:u64| -> (r:Result<(),String>) ensures r is Err && (at == 4 ==> r->Err_0@ == "write"@)
        { Err(if at == 4 { "write".to_string() } else { "wrong time".to_string() }) };
    let absent = policy::slot_deadline("p",None,4,write);
    let live = policy::slot_deadline("p",Some(("p",true,None)),4,write);
    let old = policy::slot_deadline("p",Some(("p",false,Some(3))),4,write);
    let equal = policy::slot_deadline("p",Some(("p",false,Some(4))),4,write);
    let later = policy::slot_deadline("p",Some(("p",false,Some(5))),4,write);
    let unbounded = policy::slot_deadline("p",Some(("p",false,None)),4,write);
    assert(absent is Err && absent->Err_0@ == "archived slot address is missing"@);
    assert(live is Err && live->Err_0@ == "archived slot address changed"@);
    assert(old is Ok && equal is Ok);
    assert(later is Err && later->Err_0@ == "write"@);
    assert(unbounded is Err && unbounded->Err_0@ == "write"@);
}

#[cfg(verus_keep_ghost)]
fn retirement_charges_only_the_published_node() {
    let mut nodes:usize = 7;
    let publish = || -> (r:Result<u8,String>) ensures r == Ok::<u8,String>(9) { Ok(9) };
    let skip = policy::retire_metadata(&mut nodes,false,publish);
    assert(skip == Ok::<Option<u8>,String>(None) && nodes == 7);
    let failed = policy::retire_metadata(&mut nodes,true,
        || -> (r:Result<u8,String>) ensures r is Err { Err("publish".to_string()) });
    assert(failed is Err && nodes == 7);
    let done = policy::retire_metadata(&mut nodes,true,publish);
    assert(done == Ok::<Option<u8>,String>(Some(9)) && nodes == 8);
    let replaced = policy::retirement_identity(Ok("d".to_string()),"d",
        || -> (r:Result<String,String>) ensures r is Ok && r->Ok_0@ == "new"@ { Ok("new".to_string()) },
        "old", "empty path identity changed before retirement");
    proof { reveal_strlit("new"); reveal_strlit("old"); assert("new"@[0] != "old"@[0]); }
    assert(replaced is Err && replaced->Err_0@ == "empty path identity changed before retirement"@);
}

#[cfg(verus_keep_ghost)]
fn slot_sweeps_require_complete_admission_and_keep_the_selected_generation(error:String) {
    let valid = |_:&[String]| -> (r:Result<(),String>) ensures r == Ok::<(),String>(()) { Ok(()) };
    let empty: Vec<String> = Vec::new();
    let plain = policy::slot_request(&empty,false,0,0,valid);
    assert(plain is Ok && plain->Ok_0 is None);
    let slots = vec!["a".to_string(),"b".to_string()];
    proof {
        reveal_strlit("a"); reveal_strlit("b");
        assert("a"@[0] != "b"@[0]);
        assert(policy::unique(slots@));
    }
    let missing = policy::slot_request(&slots,false,2,2,valid);
    let short = policy::slot_request(&slots,true,2,1,valid);
    let crowded = policy::slot_request(&slots,true,1,2,valid);
    let repeated = vec!["a".to_string(),"a".to_string()];
    assert(!policy::unique(repeated@)) by { assert(repeated@[0]@ == repeated@[1]@); }
    let duplicate = policy::slot_request(&repeated,true,2,2,valid);
    assert(missing is Err && short is Err && crowded is Err && duplicate is Err);
    let selected = policy::slot_request(&slots,true,2,2,valid);
    assert(selected is Ok && selected->Ok_0 is Some && selected->Ok_0->Some_0@ == slots@);
    let visit = |_:&[String],at:u64| -> (r:Result<u64,String>)
        ensures r == Ok::<u64,String>(at) { Ok(at) };
    let run = |at:u64| -> (r:Result<u64,String>) ensures r == Ok::<u64,String>(at) { Ok(at) };
    let attach = |at:u64,earlier:u64| -> (n:u64) ensures n == if at == earlier { 1u64 } else { 0u64 }
        { if at == earlier { 1u64 } else { 0u64 } };
    let normal = policy::slot_sweep(plain.unwrap(),37,visit,run,attach);
    let combined = policy::slot_sweep(selected.unwrap(),37,visit,run,attach);
    assert(normal == Ok::<u64,String>(37) && combined == Ok::<u64,String>(1));
    let (status,reason) = policy::slot_decision(Err(error));
    assert(status@ == "not-established"@ && reason == Some(error));
}

#[cfg(verus_keep_ghost)]
fn report_bounds_preserve_the_first_error_and_exact_fit(error:String) {
    let malformed = policy::sweep_counter(None,1);
    let full = policy::sweep_counter(Some(u64::MAX),0);
    let overflow = policy::sweep_counter(Some(u64::MAX),1);
    assert(malformed is Err && malformed->Err_0@ == "sweep counter format"@);
    assert(full == Ok::<u64,String>(u64::MAX) && overflow is Err);
    let keep = policy::sweep_maximum(Some(20),19);
    let increase = policy::sweep_maximum(Some(19),20);
    assert(keep == Ok::<u64,String>(20) && increase == keep);
    let accept = |_:(),n:u64| -> (r:Result<(),String>)
        ensures r is Ok <==> n == 65536 { if n == 65536 { Ok(()) } else { Err("size".to_string()) } };
    let omit = |_:()| -> (r:Result<(),String>)
        ensures r is Err && r->Err_0@ == "omitted"@ { Err("omitted".to_string()) };
    let bad = policy::sweep_sample((),None,1,None,accept,omit);
    let equal = policy::sweep_sample((),Some(65535),1,Some(65536),accept,omit);
    let beyond = policy::sweep_sample((),Some(u64::MAX),1,Some(u64::MAX),accept,omit);
    assert(bad is Err && bad->Err_0@ == "sweep sample bytes"@);
    assert(equal is Ok && beyond is Err && beyond->Err_0@ == "omitted"@);
    let success = |_:(),_:u8| -> (r:Result<(),String>) ensures r is Ok { Ok(()) };
    let failure = |_:(),e:String| -> (r:Result<(),String>) ensures r == Err::<(),String>(e) { Err(e) };
    let rejected = policy::sweep_round(Err(error),Ok(1u8),success,failure);
    assert(rejected == Err::<(),String>(error));
    let charged = policy::sweep_round(Ok(()),rejected,|_:(),_:()| Ok(()),failure);
    assert(charged == Err::<(),String>(error));
}

#[cfg(verus_keep_ghost)]
fn metadata_admission_stops_at_either_limit_and_preserves_observation_errors(error:String) {
    let room = || -> (r:bool) ensures r { true };
    let full = || -> (r:bool) ensures !r { false };
    let clock = || -> (t:u128) ensures t == 7 { 7 };
    let last = policy::metadata_step(1,2,8,room,clock);
    let late = policy::metadata_step(1,2,7,room,clock);
    let bytes = policy::metadata_step(1,2,8,full,clock);
    let nodes = policy::metadata_step(2,2,8,room,clock);
    assert(last && !late && !bytes && !nodes);
    let pending = || -> (r:u8) ensures r == 0 { 0 };
    let gone = || -> (r:u8) ensures r == 1 { 1 };
    let kept = || -> (r:u8) ensures r == 2 { 2 };
    let failed = |_:String| -> (r:u8) ensures r == 3 { 3 };
    let dropped = policy::metadata_result(Ok(true),false,pending,gone,kept,failed);
    let staged = policy::metadata_result(Ok(true),true,pending,gone,kept,failed);
    let protected = policy::metadata_result(Ok(false),true,pending,gone,kept,failed);
    let unknown = policy::metadata_result(Err(error),true,pending,gone,kept,failed);
    assert(staged == (0u8,true) && dropped == (1u8,true));
    assert(protected == (2u8,false) && unknown == (3u8,true));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn sweep_observation_capacity_accepts_exact_fit_and_rejects_overflow() {
    expect_true(policy::observation_bytes_fit(0, 0, 0));
    expect_true(policy::observation_bytes_fit(0, 65536, 65536));
    expect_true(policy::observation_bytes_fit(65535, 1, 65536));
    expect_true(!policy::observation_bytes_fit(65536, 1, 65536));
    expect_true(!policy::observation_bytes_fit(1, 0, 0));
    expect_true(policy::observation_bytes_fit(u64::MAX, 0, u64::MAX));
    expect_true(!policy::observation_bytes_fit(u64::MAX, 1, u64::MAX));
    expect_true(!policy::observation_bytes_fit(1, u64::MAX, u64::MAX));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn object_order_and_returned_command_have_independent_boundaries() {
    let reserve = policy::observation_owner(false,true,true);
    let ordinary = policy::observation_owner(false,false,true);
    let unsealed = policy::observation_result(true,false,true,true,true);
    let replaced = policy::observation_result(true,true,true,true,false);
    let live = policy::settled_pr_command(true,false,true);
    let create = policy::settled_pr_command(false,true,true);
    let storage = policy::settled_pr_command(false,false,false);
    let failed_read = policy::settled_pr_command(false,false,true);
    expect_true(reserve && !ordinary && !unsealed && !replaced);
    expect_true(!live && !create && !storage && failed_read);
    let first = policy::next_observation(0);
    let last = policy::next_observation(u64::MAX);
    expect_true(first.is_some()); expect_true(first.unwrap() == 1); expect_true(last.is_none());
    let pending_wrong_epoch = policy::observation_epoch(true,false,1,3);
    let completed_new_epoch = policy::observation_epoch(false,false,9,1);
    expect_true(!pending_wrong_epoch && completed_new_epoch);
    let intact = policy::observation_order(64,3,2,true,true);
    let future = policy::observation_order(64,3,4,true,true);
    let absent = policy::observation_order(64,3,2,true,false);
    expect_true(intact && !future && !absent);
    let ordinary_edit = policy::observation_edit(true,false,false);
    let owner_edit = policy::observation_edit(true,true,false);
    expect_true(!ordinary_edit && owner_edit);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn actual_pr_facts_do_not_certify_a_failed_or_unverified_command() {
    proof { reveal_strlit("OPEN"); reveal_strlit("CLOSED"); reveal_strlit("MERGED"); reveal_strlit("unknown"); reveal_strlit("pr"); reveal_strlit("create"); reveal_strlit("checks"); }
    proof {
        assert("OPEN"@[0] != "CLOSED"@[0] && "OPEN"@[0] != "MERGED"@[0]);
        assert("unknown"@[0] != "OPEN"@[0] && "unknown"@[0] != "CLOSED"@[0] && "unknown"@[0] != "MERGED"@[0]);
        assert("create"@[1] != "checks"@[1]);
    }
    let open = policy::open_pr("OPEN");
    let closed = policy::observed_pr("CLOSED",false);
    let merged = policy::observed_pr("MERGED",false);
    let wrong = policy::observed_pr("unknown",false);
    let contradictory = policy::observed_pr("OPEN",false);
    expect_true(open && closed && merged && !wrong && !contradictory);
    let create = policy::creating_pr("pr","create");
    let query = policy::creating_pr("pr","checks");
    expect_true(create && !query);
    let failed = policy::continued_pr_handoff(true,false,true,true);
    let stale = policy::continued_pr_handoff(true,true,true,false);
    let passed = policy::continued_pr_handoff(true,true,true,true);
    expect_true(!failed && !stale && passed);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn older_observation_preserves_current_and_every_unrelated_pending_member() {
    broadcast use vstd::array::group_array_axioms;
    proof { reveal_strlit("unknown"); reveal_strlit("current"); reveal_strlit("request"); }
    let members = vec!["unknown".to_owned(),"current".to_owned(),"request".to_owned()];
    let id = "request".to_owned();
    let current = Some("current".to_owned());
    let old = policy::settle_observation_members(&members,&id,&current,9,Some((8,true)));
    let terminal = policy::settle_observation_members(&members,&id,&current,9,Some((10,false)));
    let active = policy::settle_observation_members(&members,&id,&current,9,Some((10,true)));
    proof {
        reveal_with_fuel(policy::removed,5);
        assert(members[0]@ == "unknown"@ && members[1]@ == "current"@ && members[2]@ == "request"@);
        assert("unknown"@[0] != "request"@[0] && "current"@[0] != "request"@[0]);
        assert("unknown"@[0] != "current"@[0] && "request"@[0] != "current"@[0]);
    }
    assert(old.accepted == 9 && policy::current_value(old.current) == Some("current"@));
    assert(terminal.accepted == 10 && terminal.current.is_none());
    assert(active.accepted == 10 && policy::current_value(active.current) == Some("request"@));
    expect_true(old.accepted == 9 && old.current.is_some());
    expect_true(terminal.accepted == 10 && terminal.current.is_none());
    expect_true(active.accepted == 10 && active.current.is_some());
    proof {
        assert(old.members@ =~= seq![members[0], members[1]]);
        assert(terminal.members@ =~= seq![members[0]]);
        assert(active.members@ =~= seq![members[0], id]);
    }
    let old_unknown = policy::contains(&old.members,"unknown");
    let old_current = policy::contains(&old.members,"current");
    let old_request = policy::contains(&old.members,"request");
    let closed_unknown = policy::contains(&terminal.members,"unknown");
    let closed_current = policy::contains(&terminal.members,"current");
    let active_request = policy::contains(&active.members,"request");
    expect_true(old_unknown && old_current && !old_request);
    expect_true(closed_unknown && !closed_current && active_request);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn observation_binding_requires_the_actual_role_output_epoch_and_nonzero_attempt() {
    proof {
        reveal_strlit("role"); reveal_strlit("else"); reveal_strlit("");
        assert("role"@[0] != "else"@[0]); assert("role"@.len() == 4 && ""@.len() == 0);
    }
    let request = policy::ObservationBinding { role:"role", epoch:"role", id:"role",
        path:"role", physical:"role", serial:9, attempt:3 };
    let correct = policy::ObservationBinding { role:"role", epoch:"role", id:"role",
        path:"role", physical:"role", serial:8, attempt:2 };
    let other_role = policy::ObservationBinding { role:"else", ..correct };
    let other_epoch = policy::ObservationBinding { epoch:"else", ..correct };
    let other_id = policy::ObservationBinding { id:"else", ..correct };
    let other_path = policy::ObservationBinding { path:"else", ..correct };
    let replaced = policy::ObservationBinding { physical:"else", ..correct };
    let future = policy::ObservationBinding { serial:10, ..correct };
    let zero = policy::ObservationBinding { attempt:0, ..correct };
    let match_ok = policy::matching_observation(&request,&correct);
    let role = policy::matching_observation(&request,&other_role);
    let epoch = policy::matching_observation(&request,&other_epoch);
    let id = policy::matching_observation(&request,&other_id);
    let path = policy::matching_observation(&request,&other_path);
    let physical = policy::matching_observation(&request,&replaced);
    let newer = policy::matching_observation(&request,&future);
    let invalid_attempt = policy::matching_observation(&request,&zero);
    expect_true(match_ok && !role && !epoch && !id && !path && !physical && !newer && !invalid_attempt);
    let maximum = policy::observation_role("role",256,1);
    let too_long = policy::observation_role("role",257,1);
    let blank = policy::observation_role("",0,1);
    let no_attempt = policy::observation_token("role",4,1,0);
    let no_serial = policy::observation_token("role",4,0,1);
    expect_true(maximum && !too_long && !blank && !no_attempt && !no_serial);
    let continued = policy::continued_observation(&correct,"role","role");
    let rebound = policy::continued_observation(&correct,"role","else");
    expect_true(continued && !rebound);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn absent_or_conflicting_native_exit_does_not_complete_the_operation() {
    let success = policy::process_exit_known(0,None);
    let failure = policy::process_exit_known(17,None);
    let largest_unix_exit = policy::process_exit_known(255,None);
    let killed = policy::process_exit_known(-1,Some(9));
    let terminated = policy::process_exit_known(-1,Some(15));
    let missing = policy::process_exit_known(-1,None);
    let invalid_code = policy::process_exit_known(-2,None);
    let conflicting = policy::process_exit_known(0,Some(9));
    let zero_signal = policy::process_exit_known(-1,Some(0));
    let invalid_signal = policy::process_exit_known(-1,Some(-1));
    expect_true(success && failure && largest_unix_exit && killed && terminated);
    expect_true(!missing && !invalid_code && !conflicting && !zero_signal && !invalid_signal);
    let unknown = policy::unknown_pr_operation(!missing,false);
    let settled = policy::settled_pr_command(!missing,false,true);
    expect_true(unknown && !settled);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn direct_exit_requires_joined_owned_work_before_recovery_can_release() {
    let success = policy::process_completion_known(0,None,true);
    let failure = policy::process_completion_known(17,None,true);
    let killed = policy::process_completion_known(-1,Some(9),true);
    let success_unjoined = policy::process_completion_known(0,None,false);
    let failure_unjoined = policy::process_completion_known(17,None,false);
    let killed_unjoined = policy::process_completion_known(-1,Some(9),false);
    let missing = policy::process_completion_known(-1,None,true);
    let conflicting = policy::process_completion_known(0,Some(9),true);
    let invalid_signal = policy::process_completion_known(-1,Some(0),true);
    expect_true(success && failure && killed);
    expect_true(!success_unjoined && !failure_unjoined && !killed_unjoined);
    expect_true(!missing && !conflicting && !invalid_signal);
    let unknown = policy::unknown_pr_operation(!success_unjoined,false);
    let settled = policy::settled_pr_command(!success_unjoined,false,true);
    expect_true(unknown && !settled);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn replay_or_missing_observation_keeps_the_current_original() {
    broadcast use vstd::array::group_array_axioms;
    proof { reveal_strlit("current"); reveal_strlit("unknown"); assert("current"@[0] != "unknown"@[0]); }
    let id = "current".to_owned();
    let members = vec!["unknown".to_owned(),id.clone()];
    let current = Some(id.clone());
    let replay = policy::settle_observation_members(&members,&id,&current,9,Some((9,false)));
    let failed = policy::settle_observation_members(&members,&id,&current,9,None);
    assert(replay.members@ == members@ && failed.members@ == members@);
    expect_true(replay.accepted == 9 && failed.accepted == 9);
    assert(policy::current_value(replay.current) == Some(id@));
    assert(policy::current_value(failed.current) == Some(id@));
    let replay_unknown = policy::contains(&replay.members,"unknown");
    let replay_current = policy::contains(&replay.members,"current");
    let failed_unknown = policy::contains(&failed.members,"unknown");
    let failed_current = policy::contains(&failed.members,"current");
    expect_true(replay.members.len() == 2 && replay_unknown && replay_current);
    expect_true(failed.members.len() == 2 && failed_unknown && failed_current);
    expect_true(replay.current.is_some() && failed.current.is_some());
    let producer = policy::observation_producer(true,true,true);
    let unreturned = policy::unknown_pr_operation(true,false);
    let unverified_create = policy::unknown_pr_operation(false,true);
    let complete = policy::unknown_pr_operation(false,false);
    expect_true(producer && unreturned && unverified_create && !complete);
    let valid_state = policy::object_state("chrono-pr-object-state/v1",false);
    let unknown_write = policy::object_state("chrono-pr-object-state/v1",true);
    expect_true(valid_state && !unknown_write);
}

}

#[cfg(not(verus_keep_ghost))]
mod originals {
    use chrono_harness::prepared::ArtifactTransport;
    use chrono_harness::retained_artifacts::{
        ArtifactCollection, bytes, copy_to, identity, resolve_map, transport_map,
    };
    use serde_json::{Value, json};

    const KEY: &str = ".chrono-harness/state/unit/result";
    const STORED: &str = ".chrono-harness/state/unit/blob";
    const MOVED: &str = ".chrono-harness/state/upload/blob";
    const INVALID: &str = "external artifact schema/digest";

    fn original() -> Value {
        json!({
            "schema": "chrono-retained-blob/v1", "storage": STORED,
            "sha256": "0123456789abcdef".repeat(4), "length": 3
        })
    }

    #[test]
    fn restage_map_cli_binds_original_storage_and_preserves_first_error() {
        use std::fs;

        let host = tempfile::tempdir().unwrap();
        let root = host.path().canonicalize().unwrap();
        let source = root.join(STORED);
        fs::create_dir_all(source.parent().unwrap()).unwrap();
        fs::write(&source, b"old").unwrap();
        let hash = chrono_harness::sha256(b"old");
        let directory = ".chrono-harness/state/upload/";
        let descriptor = json!({
            "schema":"chrono-retained-blob/v1", "storage":STORED, "sha256":hash, "length":3
        });
        let operation = |value: Value| json!({"operation":"restage-map", "artifacts":value, "directory":directory});
        let run = |frames: &[Value]| {
            let mut input = Vec::new();
            for frame in frames {
                serde_json::to_writer(&mut input, frame).unwrap();
                input.push(b'\n');
            }
            let command = chrono_harness::CommandSpec {
                program: env!("CARGO_BIN_EXE_chrono-harness-test-cli").into(),
                args: vec!["retained-artifacts-v1".into()],
                env: Default::default(),
                timeout_seconds: 5,
                output_limit_bytes: 65536,
            };
            let result = chrono_harness::run_process(&root, &command, &input).unwrap();
            assert_eq!(result.exit_code, 0, "{}", result.stderr);
            assert!(result.owned_work_joined);
            assert!(result.stderr_bytes.is_empty());
            assert_eq!(result.stdout_bytes.last(), Some(&b'\n'));
            result
                .stdout
                .lines()
                .map(|line| {
                    chrono_harness::decode::<Result<Value, String>>(line.as_bytes()).unwrap()
                })
                .collect::<Vec<_>>()
        };
        let frame = operation(json!({KEY:descriptor,"second":descriptor,"inline":{"hex":"00"}}));
        let expected = format!("{directory}blobs/{hash}");
        let accepted = Ok(json!({ STORED:{
            "schema":"chrono-retained-blob/v1", "storage":expected, "sha256":hash, "length":3
        }}));
        assert_eq!(run(&[frame.clone()]), [accepted.clone()]);
        assert_eq!(fs::read(root.join(&expected)).unwrap(), b"old");

        let mut invalid = descriptor.clone();
        invalid["schema"] = json!("wrong");
        fs::write(&source, b"new").unwrap();
        let rejected = operation(json!({"first":descriptor,"last":invalid}));
        let original_error = Err("restaged original artifact identity differs".into());
        assert_eq!(
            run(&[rejected, frame.clone()]),
            [original_error.clone(), original_error]
        );
        assert_eq!(fs::read(&source).unwrap(), b"new");
        assert_eq!(fs::read(root.join(&expected)).unwrap(), b"old");
        fs::write(&source, b"old").unwrap();
        assert_eq!(run(&[frame]), [accepted]);
    }

    fn upload() -> ArtifactTransport {
        ArtifactTransport {
            source_directory: ".chrono-harness/state/unit/".into(),
            directory: ".chrono-harness/state/upload/".into(),
        }
    }

    #[test]
    fn transport_checks_both_roots_then_the_exact_member_suffix() {
        use chrono_harness::prepared::{Original, original_path};

        let path = |name: &str, t: &ArtifactTransport| {
            let original = Original {
                path: name.to_owned(),
                sha256: "a".repeat(64),
            };
            original_path(&original, Some(t))
        };
        let mut t = upload();
        t.source_directory = ".chrono-harness/state/单元/".into();
        for tail in ["", "/file", "./file"] {
            let name = format!("{}{tail}", t.source_directory);
            assert_eq!(
                path(&name, &t).unwrap_err(),
                format!("invalid relative path: {tail:?}")
            );
        }
        let sibling = ".chrono-harness/state/单元2/file";
        assert_eq!(
            path(sibling, &t).unwrap_err(),
            "original evidence outside selected native upload root"
        );
        let name = ".chrono-harness/state/单元/包//./分片";
        assert_eq!(
            path(name, &t).unwrap(),
            ".chrono-harness/state/upload/包//./分片"
        );
        t.directory.pop();
        assert_eq!(
            path(sibling, &t).unwrap_err(),
            "artifact directory must end /"
        );
        t.source_directory = "elsewhere/".into();
        assert_eq!(
            path(sibling, &t).unwrap_err(),
            "unit reports and collection manifests must reside in .chrono-harness/state/"
        );
        assert_eq!(path("..", &t).unwrap_err(), "invalid relative path: \"..\"");
    }

    #[test]
    fn invalid_schema_precedes_bad_storage_and_io_for_all_readers() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let mut bad = original();
        bad["schema"] = json!("chrono-retained-blob/v2");
        bad["storage"] = json!("../escape");
        let map = json!({KEY: bad});
        let mut sink = Vec::new();
        let mut collection = ArtifactCollection::new(root, ".chrono-harness/state/upload/");
        assert_eq!(identity(root, &map, KEY, None).unwrap_err(), INVALID);
        assert_eq!(bytes(root, &map, KEY, None).unwrap_err(), INVALID);
        assert_eq!(
            copy_to(root, &map, KEY, None, &mut sink).unwrap_err(),
            INVALID
        );
        assert!(sink.is_empty());
        assert_eq!(collection.restage(&map, None).unwrap_err(), INVALID);
        assert_eq!(collection.include(&map, &upload()).unwrap_err(), INVALID);
        assert_eq!(transport_map(&map, Some(&upload())).unwrap_err(), INVALID);
        assert_eq!(resolve_map(&map, Some(&json!({}))).unwrap_err(), INVALID);
    }

    #[test]
    fn descriptor_decoding_digest_and_path_precede_nested_lookup() {
        assert_eq!(
            resolve_map(&Value::Null, None).unwrap_err(),
            "original artifact map missing"
        );
        for field in ["missing", "extra", "length", "schema"] {
            let mut bad = original();
            match field {
                "missing" => {
                    bad.as_object_mut().unwrap().remove("storage");
                }
                "extra" => bad["extra"] = json!(true),
                "length" => bad["length"] = json!(-1),
                _ => bad["schema"] = Value::Null,
            }
            let error = resolve_map(&json!({KEY:bad}), None).unwrap_err();
            assert!(
                error.starts_with("external artifact descriptor: "),
                "{error}"
            );
        }
        for hash in [
            "A".repeat(64),
            "g".repeat(64),
            "0".repeat(63),
            "0".repeat(65),
        ] {
            let mut bad = original();
            bad["sha256"] = json!(hash);
            assert_eq!(resolve_map(&json!({KEY:bad}), None).unwrap_err(), INVALID);
        }
        for (path, reason) in [
            ("../escape", "invalid relative path: \"../escape\""),
            (
                ".chrono-harness/state/../escape",
                "invalid relative path: \".chrono-harness/state/../escape\"",
            ),
            (
                "outside",
                "unit reports and collection manifests must reside in .chrono-harness/state/",
            ),
        ] {
            let mut bad = original();
            bad["storage"] = json!(path);
            assert_eq!(
                resolve_map(&json!({KEY:bad}), Some(&json!({}))).unwrap_err(),
                reason
            );
        }
    }

    #[test]
    fn replacement_requires_the_same_digest_and_length_at_the_storage_key() {
        let later = json!({"schema": null});
        let mixed = json!({"a": original(), "b": later});
        assert_eq!(
            resolve_map(&mixed, Some(&json!({}))).unwrap_err(),
            format!("missing nested original artifact {STORED}")
        );
        let map = json!({KEY:original(), "inline":{"bytes":"unchanged"}});
        let mut moved = original();
        moved["storage"] = json!(MOVED);
        let expected = json!({KEY:moved, "inline":{"bytes":"unchanged"}});
        assert_eq!(resolve_map(&map, None).unwrap(), map);
        assert_eq!(transport_map(&map, Some(&upload())).unwrap(), expected);
        assert_eq!(
            resolve_map(&map, Some(&json!({STORED:moved}))).unwrap(),
            expected
        );
        assert_eq!(map[KEY], original());
        assert_eq!(
            resolve_map(&map, Some(&json!({KEY:moved}))).unwrap_err(),
            format!("missing nested original artifact {STORED}")
        );
        for (field, value, error) in [
            (
                "length",
                json!(4),
                "nested original artifact identity differs",
            ),
            (
                "sha256",
                json!("f".repeat(64)),
                "nested original artifact identity differs",
            ),
            ("schema", json!("bad"), INVALID),
            (
                "storage",
                json!("../escape"),
                "invalid relative path: \"../escape\"",
            ),
        ] {
            let mut wrong = moved.clone();
            wrong[field] = value;
            assert_eq!(
                resolve_map(&map, Some(&json!({STORED:wrong}))).unwrap_err(),
                error
            );
        }
    }
}
