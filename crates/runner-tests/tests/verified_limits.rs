//! 直接调用真实实现的独立资源边界预期；相同测试体也参与整 crate 证明。
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
#[path = "process_fds.rs"]
mod descriptor_capacity;
#[cfg(verus_keep_ghost)]
#[path = "../../runner/src/verified_limits.rs"]
mod policy;
#[cfg(not(verus_keep_ghost))]
use chrono_harness::verified_limits as policy;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

#[cfg(not(verus_keep_ghost))]
#[test]
fn recorded_failure_retains_original_io_and_ordered_secondary_errors() {
    use chrono_harness::process_error::{Failure, NativeIoError, ReceivedError, RecordedError};
    use std::{error::Error, io};
    let plain = Failure::new("E_PLAIN", "plain");
    assert!(plain.source().is_none());
    assert!(plain.related().next().is_none());
    assert_eq!(
        serde_json::to_value(plain.record()).unwrap(),
        serde_json::json!({
            "schema": "chrono-error/v1",
            "error": {
                "type": std::any::type_name::<Failure>(),
                "code": "E_PLAIN", "message": "plain", "context": {}, "source": null
            }
        })
    );
    let nested = io::Error::other(Failure::new("E_INNER", "source"));
    let original = std::ptr::from_ref(nested.get_ref().unwrap());
    let wrapped = Failure::wrap("E_OUTER", "outer", NativeIoError::new(nested));
    let received = wrapped
        .source()
        .unwrap()
        .source()
        .unwrap()
        .downcast_ref::<io::Error>()
        .unwrap();
    assert_eq!(received.to_string(), "source");
    assert!(received.get_ref().unwrap().is::<Failure>());
    assert!(std::ptr::addr_eq(original, received.get_ref().unwrap()));
    let encoded = serde_json::to_value(wrapped.record()).unwrap();
    let projected = &encoded["error"]["source"]["source"]["source"];
    assert_eq!(projected["code"], "E_INNER");
    assert_eq!(projected["message"], "source");

    let failure = Failure::wrap(
        "E_PRIMARY",
        "primary",
        NativeIoError::new(io::Error::from_raw_os_error(5)),
    )
    .at("path", "first")
    .at("path", "actual")
    .with_related("cleanup", Failure::new("E_FIRST", "first"))
    .with_related("cleanup", Failure::new("E_SECOND", "second"));
    let raw = failure
        .source()
        .unwrap()
        .source()
        .unwrap()
        .downcast_ref::<io::Error>()
        .unwrap();
    assert_eq!(raw.raw_os_error(), Some(5));
    let record = failure.record();
    assert_eq!(record.error.code, "E_PRIMARY");
    assert_eq!(record.error.error_type, std::any::type_name::<Failure>());
    assert_eq!(record.error.native_code, None);
    assert_eq!(record.error.traceback, None);
    assert_eq!(failure.to_string(), "primary");
    assert_eq!(record.error.to_string(), failure.to_string());
    assert_eq!(record.error.context["path"], "actual");
    assert_eq!(record.error.context.len(), 1);
    assert_eq!(
        failure
            .related()
            .map(|(role, error)| (role, error.to_string()))
            .collect::<Vec<_>>(),
        [
            ("cleanup", "first".to_owned()),
            ("cleanup", "second".to_owned())
        ]
    );
    let cause = record.error.source.as_ref().unwrap();
    assert_eq!(cause.code, "E_NATIVE_IO");
    assert_eq!(cause.native_code, Some(5));
    assert_eq!(cause.source.as_ref().unwrap().native_code, Some(5));
    let related: Vec<_> = record
        .error
        .related
        .iter()
        .map(|item| (item.role.as_str(), item.error.code.as_str()))
        .collect();
    assert_eq!(related, [("cleanup", "E_FIRST"), ("cleanup", "E_SECOND")]);
    let wire = serde_json::to_vec(&record).unwrap();
    let received = ReceivedError::from(
        serde_json::from_slice::<chrono_harness::process_error::ErrorRecord>(&wire).unwrap(),
    );
    assert_eq!(received.to_string(), "primary");
    assert_eq!(received.error_node(), record.error);
    let node_only = ReceivedError::from(record.error.clone());
    assert_eq!(node_only.error_node(), received.error_node());
    assert_eq!(node_only.source().unwrap().to_string(), cause.message);
    assert_eq!(received.source().unwrap().to_string(), cause.message);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn io_record_marks_only_unrecognized_payloads() {
    use chrono_harness::process_error::{Failure, NativeIoError, RecordedError};
    use std::io;
    let typed = NativeIoError::new(io::Error::other(Failure::new("E_INNER", "inner"))).error_node();
    let io = typed.source.unwrap();
    assert_eq!(io.source.as_ref().unwrap().code, "E_INNER");
    assert!(!io.context.contains_key("custom_source"));
    let unknown = NativeIoError::new(io::Error::other("external"))
        .error_node()
        .source
        .unwrap();
    assert_eq!(unknown.context["custom_source"], "not_recorded");
    assert!(unknown.source.is_none());
    let native = NativeIoError::new(io::Error::from_raw_os_error(5))
        .error_node()
        .source
        .unwrap();
    assert!(!native.context.contains_key("custom_source"));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn command_validation_checks_late_environment_fields_before_launch() {
    use chrono_harness::{CommandSpec, validate_command};
    let mut command = CommandSpec {
        program: "fixture".into(),
        args: vec![String::new(), "x=y".into()],
        env: [("A".into(), "".into()), ("Z".into(), "x=y".into())].into(),
        timeout_seconds: 1,
        output_limit_bytes: 1,
    };
    validate_command(&command).unwrap();
    for (key, value) in [("Z", "x\0"), ("Z=", "x"), ("Z\0", "x"), ("", "x")] {
        let mut invalid = command.clone();
        invalid.env.insert(key.into(), value.into());
        assert_eq!(
            validate_command(&invalid).unwrap_err(),
            "invalid command/bounds"
        );
    }
    command.args.push("later\0argument".into());
    assert!(validate_command(&command).is_err());
    command.args.pop();
    command.output_limit_bytes = 0;
    assert!(validate_command(&command).is_err());
    command.output_limit_bytes = 67_108_864;
    validate_command(&command).unwrap();
    command.timeout_seconds = 0;
    assert!(validate_command(&command).is_err());
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn insufficient_rights_capacity_never_calls_the_socket() {
    let result = policy::send_packed(false, || panic!("sent a marker without rights"));
    assert_eq!(
        result.unwrap_err(),
        "retained descriptors exceed ancillary capacity"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn rejected_requests_and_empty_frames_skip_external_actions() {
    let header = policy::read_request::<(), _, _>(
        b"{}",
        true,
        |_| panic!("decoded an incomplete line"),
        |_| panic!("read body before a complete line"),
    );
    assert_eq!(
        header.unwrap_err(),
        "observed command requires a JSON line of at most 1 MiB"
    );
    let invalid = policy::read_request::<(), _, _>(
        b"{}\n",
        false,
        |_| Err("decode".into()),
        |_| panic!("read body after decode failure"),
    );
    assert_eq!(invalid.unwrap_err(), "decode");
    let failed = policy::deliver::<(), _>(Err("launch".into()), |_| panic!("published on error"));
    assert_eq!(failed.unwrap_err(), "launch");
    let empty = policy::forward_frame::<(), _>(b'E', &[], |_, _| panic!("wrote an empty frame"));
    assert_eq!(empty, Ok(0));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn terminal_and_pending_paths_do_not_touch_the_other_owner() {
    let mut status = Some(7);
    let result: Result<_, ()> = policy::resolve_status(
        &mut status,
        true,
        (),
        |_| panic!("joined again"),
        |_| panic!("probed a reaped child"),
    );
    assert_eq!(result, Ok(Some(7)));
    let pending = policy::collect_probe::<i32, (), _>(None, || panic!("joined before publication"));
    assert_eq!(pending, Ok(None));
    policy::cleanup_child(
        true,
        (),
        |_| panic!("killed twice"),
        |_| panic!("waited twice"),
    );
    let mut waited = false;
    policy::cleanup_child(
        false,
        Ok(()),
        |_| Err(std::io::ErrorKind::PermissionDenied),
        |termination| {
            assert_eq!(termination, Err(std::io::ErrorKind::PermissionDenied));
            waited = true;
        },
    );
    assert!(waited);
    let mut reaped = false;
    let direct = policy::apply_probe::<_, (), _, _, _>(
        policy::ProbeAction::Reaped(19),
        &mut reaped,
        |done| *done = true,
        |_| panic!("transferred after reap"),
    );
    assert!(reaped);
    assert_eq!(direct, Ok(Some(19)));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn exhausted_budget_never_writes_and_incomplete_copy_never_syncs() {
    let mut left = 0;
    let excess = policy::protocol::bounded_write(&mut left, 1, || panic!("write"), || 17);
    assert_eq!(excess, Err(17));
    for (copied, remaining) in [(2, 0), (3, 1)] {
        let failed = policy::protocol::complete_copy(3, copied, remaining, || panic!("sync"));
        assert_eq!(failed.unwrap_err(), "staged source length changed");
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn descriptor_errors_skip_later_native_calls() {
    assert!(!policy::admit_fd(2, |_| panic!("added stderr")));
    assert!(!policy::transfer_flag(-1, 1, true, |_| panic!(
        "wrote after failed read"
    )));
    let result = policy::replace_carriers(
        || {
            policy::transfer_group(&[3, 5], |fd| {
                assert_eq!(fd, 3);
                false
            })
        },
        || panic!("enabled a copy before retiring the originals"),
        || 19,
    );
    assert_eq!(result, Err(19));
    let absent = policy::inherited_list(None, |_| panic!("parsed an absent binding"), || 1);
    assert_eq!(absent, Ok(vec![]));
    let empty = policy::inherited_list(Some(""), |_| panic!("parsed an empty binding"), || 1);
    assert_eq!(empty, Err(1));
    assert!(policy::forward_once(true, || panic!("overwrote command binding")).is_err());
    let hit = policy::directory_held(&[3, 4], 8, 12, |fd| {
        assert_eq!(fd, 3);
        Ok((8, 12))
    });
    assert_eq!(hit, Ok(true));
}

verus! {

#[cfg(verus_keep_ghost)]
fn first_acquisition_is_not_ambient_search() {
    use policy::launch_policy::*;
    let no_search = || -> Result<u8,String> requires false, { panic!() };
    let no_binding = || -> u8 requires false, { panic!() };
    let ambient = Launch::Inherited.executable(1,false,
        || -> (r:Result<u8,String>) ensures r == Ok::<u8,String>(5), { Ok(5) },no_binding);
    let relative = Launch::First.executable(1,false,no_search,no_binding);
    let first = Launch::First.executable(1,true,no_search,
        || -> (n:u8) ensures n == 6, { 6 });
    let excess = Launch::Observed("a").executable(0,false,no_search,no_binding);
    assert(ambient == Ok::<u8,String>(5) && first == Ok::<u8,String>(6));
    assert(relative is Err && relative->Err_0@ == "bound executable must be absolute; no ambient PATH resolution"@);
    assert(excess is Err && excess->Err_0@ == "invalid immutable input transport bound"@);
    let digest = Launch::Observed("a").digest();
    let unbound = Launch::First.digest();
    assert(digest == Some("a") && unbound is None);
    let unreadable = checked_image(Err(3u8),Some("a"),|| -> u8 requires false, { panic!() });
    let different = checked_image(Ok("b".to_string()),Some("a"),
        || -> (e:u8) ensures e == 7, { 7 });
    assert(unreadable == Err::<String,u8>(3) && different == Err::<String,u8>(7));
}

#[cfg(verus_keep_ghost)]
fn missing_receipt_fields_precede_comparison() {
    use policy::launch_policy::*;
    let child = receipt_bounds(None,None,None,None);
    let launcher = receipt_bounds(Some(7),None,None,None);
    let timeout = receipt_bounds(Some(7),Some(9),None,None);
    let output = receipt_bounds(Some(7),Some(9),Some(3),None);
    assert(child == Err::<LaunchBounds,&str>("process receipt missing child identity"));
    assert(launcher == Err::<LaunchBounds,&str>("process receipt missing launcher identity"));
    assert(timeout == Err::<LaunchBounds,&str>("process receipt missing timeout bound"));
    assert(output == Err::<LaunchBounds,&str>("process receipt missing output bound"));
    let all = receipt_bounds(Some(7),Some(9),Some(3),Some(5));
    assert(all is Ok && all->Ok_0.child_pid == 7 && all->Ok_0.launcher_pid == 9
        && all->Ok_0.timeout_seconds == 3 && all->Ok_0.output_limit_bytes == 5);
}

#[cfg(verus_keep_ghost)]
fn publication_keeps_the_first_error_and_avoids_duplicate_launch_failures() {
    use policy::launch_policy::*;
    let duplicate = launch_failure(true,Err(5u8));
    let fresh = launch_failure(false,Err(7u8));
    assert(duplicate is None && fresh == Some(7u8));
    let attached = publication_cause(Some(3u8),7u8,
        |p:u8,e:u8| -> (v:(u8,u8)) requires p == 3 && e == 7, ensures v == (p,e), { (p,e) },
        |_:u8| -> (u8,u8) requires false, { panic!() });
    let new = publication_cause(None,7u8,
        |_:u8,_:u8| -> u8 requires false, { panic!() },
        |e:u8| -> (v:u8) ensures v == e, { e });
    assert(attached == (3u8,7u8) && new == 7);
    let absent = descriptor(None::<u8>,|| -> Option<u8> requires false, { panic!() },
        |_:u8,_:u8| -> u8 requires false, { panic!() });
    assert(absent is None);
}

#[cfg(verus_keep_ghost)]
fn evidence_preserves_first_path_error_and_refuses_unsafe_cleanup() {
    use policy::launch_policy::*;
    let paths = evidence_paths(
        || -> (r:Result<u8,u8>) ensures r == Ok::<u8,u8>(4), { Ok(4) },
        || -> (r:Result<u8,u8>) ensures r == Err::<u8,u8>(5), { Err(5) },
        || -> (r:Result<u8,u8>) ensures r == Err::<u8,u8>(6), { Err(6) });
    assert(paths == Err::<(u8,u8,u8),u8>(5));
    let native = |n:u8| -> (v:u8) ensures v == n, { n };
    let refuse = |link:bool| -> (v:u8) ensures v == if link { 2u8 } else { 3u8 },
        { if link { 2 } else { 3 } };
    let remove = || -> (r:Result<(),u8>) ensures r == Err::<(),u8>(4), { Err(4) };
    let link = cleanup_original(Ok((true,true)),native,refuse,remove);
    let file = cleanup_original(Ok((false,true)),native,refuse,remove);
    let absent = cleanup_original(Err((true,8u8)),native,refuse,remove);
    let denied = cleanup_original(Err((false,9u8)),native,refuse,remove);
    assert(link == Err::<(),u8>(2) && file == Err::<(),u8>(4));
    assert(absent is Ok && denied == Err::<(),u8>(9));
}

#[cfg(verus_keep_ghost)]
fn typed_cause_precedes_join_and_message() {
    use policy::process_failures::*;
    let chosen = primary(Some(5u8),Some(9u8),|_:u8| -> u8 requires false, { panic!() });
    let related = subsequent(chosen,7u8,
        |a:u8,b:u8| -> (v:u8) requires a == 5 && b == 7, ensures v == a, { a });
    let only = subsequent(None,8u8,|_:u8,_:u8| -> u8 requires false, { panic!() });
    let empty = join_message(String::new());
    let named = join_message("timeout".to_string());
    proof { reveal_strlit("timeout"); }
    assert(related == 5 && only == 8);
    assert(empty is None);
    assert(named is Some && named->Some_0@ == "timeout"@);
}

#[cfg(verus_keep_ghost)]
fn ordered_evidence_retains_every_occurrence() {
    use policy::process_failures::*;
    let all = evidence_order(Some(1u8),Some(2u8),vec![3u8,3u8],vec![4u8]);
    assert(all@ =~= seq![1u8,2u8,3u8,3u8,4u8]);
    let subset = evidence_order(None,None,Vec::new(),vec![6u8]);
    assert(subset@ =~= seq![6u8]);
    let mut items = Vec::new();
    push_related(&mut items,"read".to_string(),3u8);
    push_related(&mut items,"read".to_string(),9u8);
    let saved = project_related(&items,|_:&String,v:&u8| -> (r:u8) ensures r == *v, { *v });
    assert(saved.len() == 2 && saved@[0] == 3 && saved@[1] == 9);
}

#[cfg(verus_keep_ghost)]
fn io_payload_distinguishes_opaque_and_absent() {
    use policy::process_failures::*;
    let wrap = |_:u8,cause:u8| -> (r:u8) ensures r == cause, { cause };
    let mark = |_:u8| -> (r:u8) ensures r == 4, { 4 };
    let absent = io_payload(1u8,None::<u8>,|_:u8| -> Option<u8> requires false, { panic!() },wrap,mark);
    let opaque = io_payload(1u8,Some(3u8),|_:u8| -> (r:Option<u8>) ensures r is None, { None },wrap,mark);
    let typed = io_payload(1u8,Some(3u8),|v:u8| -> (r:Option<u8>) ensures r == Some(v), { Some(v) },wrap,mark);
    let signed = native_code(Some(-1));
    let missing = native_code(None);
    assert(absent == 1 && opaque == 4 && typed == 3 && signed == Some(-1i64) && missing is None);
}

#[cfg(verus_keep_ghost)]
fn signal_and_limit_keep_previous_failure() {
    use policy::process_failures::*;
    let previous = terminal_signal(Some("deadline".to_string()),
        || -> Option<i32> requires false, { panic!() },
        |_:i32| -> String requires false, { panic!() });
    assert(previous is Some && previous->Some_0@ == "deadline"@);
    let join = |_:String| -> (s:String) ensures s@ == "both"@, { "both".to_string() };
    let both = output_limit(previous,true,join);
    let original = output_limit(None,true,join);
    let once = output_limit(original,true,join);
    assert(both is Some && both->Some_0@ == "both"@);
    assert(once is Some && once->Some_0@ == "process output limit exceeded"@);
}

#[cfg(verus_keep_ghost)]
fn only_broken_pipe_is_ignored() {
    use policy::process_failures::*;
    let closed = |e:&u8| -> (r:bool) ensures r == (*e == 1), { *e == 1 };
    let record = |e:u8| -> (r:u8) ensures r == e, { e };
    let normal = input_failure(Ok(()),closed,record);
    let stopped = input_failure(Err(1u8),closed,record);
    let failed = input_failure(Err(2u8),closed,record);
    let no_source = record_source(None::<u8>,|_:u8| -> u8 requires false, { panic!() });
    assert(normal is None && stopped is None && failed == Some(2u8) && no_source is None);
}


#[cfg_attr(not(verus_keep_ghost), test)]
fn descriptor_transfer_changes_only_the_close_bit_and_preserves_write_failure() {
    assert((6i32 | 1i32) == 7i32) by (bit_vector);
    assert((7i32 & !1i32) == 6i32) by (bit_vector);
    assert((6i32 & !1i32) == 6i32) by (bit_vector);
    let retired = policy::transfer_flag(6, 1, true,
        |bits: i32| -> (rc: i32) requires bits == 7, ensures rc == 0,
        { expect_limit_true(bits == 7); 0 });
    let shared = policy::transfer_flag(7, 1, false,
        |bits: i32| -> (rc: i32) requires bits == 6, ensures rc == 0,
        { expect_limit_true(bits == 6); 0 });
    let failed = policy::transfer_flag(6, 1, false,
        |bits: i32| -> (rc: i32) requires bits == 6, ensures rc == -1,
        { expect_limit_true(bits == 6); -1 });
    expect_limit_true(retired && shared && !failed);
    let bound = policy::replace_carriers(
        || -> (ok: bool) ensures ok { true },
        || -> (ok: bool) ensures !ok { false },
        || -> (code: u8) ensures code == 43 { 43 });
    match bound { Err(e) => expect_limit_true(e == 43), _ => { panic!(); } }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn descriptor_ownership_respects_scope_identity_and_metadata_errors() {
    expect_limit_true(!policy::keep_scope(1, 1) && policy::keep_scope(2, 1));
    let duplicate = policy::admit_fd(3,
        |id: i32| -> (ok: bool) requires id == 3, ensures !ok,
        { expect_limit_true(id == 3); false });
    expect_limit_true(!duplicate);
    let fds = [3i32];
    expect_limit_true(policy::descriptors_present(&fds));
    let error = policy::directory_held(&fds, 9, 11,
        |_: i32| -> (r: Result<(u64, u64), String>)
            ensures r is Err && r->Err_0@ == "metadata"@
        { Err("metadata".to_string()) });
    match error { Err(e) => expect_limit_true(e.as_str() == "metadata"), _ => { panic!(); } }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn partial_writes_charge_actual_bytes_and_failed_writes_preserve_the_budget() {
    use policy::protocol::bounded_write;
    let mut left = 5u64;
    let written = bounded_write(&mut left, 5,
        || -> (r: Result<usize, u8>) ensures r == Ok::<usize, u8>(3) { Ok(3) },
        || -> (e: u8) ensures e == 9 { 9 });
    match written { Ok(n) => expect_limit_true(n == 3 && left == 2), _ => { panic!(); } }
    let failed = bounded_write(&mut left, 2,
        || -> (r: Result<usize, u8>) ensures r == Err::<usize, u8>(7) { Err(7) },
        || -> (e: u8) ensures e == 9 { 9 });
    match failed { Err(e) => expect_limit_true(e == 7 && left == 2), _ => { panic!(); } }
    let invalid = bounded_write(&mut left, 1,
        || -> (r: Result<usize, u8>) ensures r == Ok::<usize, u8>(2) { Ok(2) },
        || -> (e: u8) ensures e == 9 { 9 });
    match invalid { Err(e) => expect_limit_true(e == 9 && left == 2), _ => { panic!(); } }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn collection_enforces_cumulative_budget_and_truncation_precedes_owner_failure() {
    use policy::protocol::{charge_original, complete_copy, finish_publication};
    let mut left = 1u64;
    let mut first = Vec::new();
    first.push(9u8);
    let accepted = charge_original(&mut left, first);
    expect_limit_true(accepted.is_ok() && left == 0);
    let mut extra = Vec::new();
    extra.push(3u8);
    let rejected = charge_original(&mut left, extra);
    expect_limit_true(rejected.is_err() && left == 0);
    match finish_publication::<u8>(1, Err("owner".to_string())) {
        Err(e) => expect_limit_true(e.as_str() == "incomplete original content frame"),
        _ => { panic!(); }
    }
    match finish_publication::<u8>(0, Err("owner".to_string())) {
        Err(e) => expect_limit_true(e.as_str() == "owner"),
        _ => { panic!(); }
    }
    let synced = complete_copy(5, 5, 0, || -> (r: Result<(), String>)
        ensures r is Err && r->Err_0@ == "sync"@
    { Err("sync".to_string()) });
    match synced { Err(e) => expect_limit_true(e.as_str() == "sync"), _ => { panic!(); } }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn collection_distinguishes_eof_invalid_frame_budget_and_truncated_body() {
    use policy::Frame;
    match policy::frame_state(&[]) { Frame::End => {}, _ => { panic!(); } }
    match policy::frame_state(&[97u8]) { Frame::Invalid => {}, _ => { panic!(); } }
    match policy::frame_state(&[97u8, 10]) { Frame::Ready => {}, _ => { panic!(); } }
    let exact = policy::collect_original(0, 0, |len: u64| -> (r: Result<Vec<u8>, String>)
        requires len == 0,
        ensures r is Ok && r->Ok_0.len() == 0,
    { expect_limit_true(len == 0); Ok(Vec::new()) });
    expect_limit_true(exact.is_ok());
    let short = policy::collect_original(1, 1, |len: u64| -> (r: Result<Vec<u8>, String>)
        requires len == 1,
        ensures r is Ok && r->Ok_0.len() == 0,
    { expect_limit_true(len == 1); Ok(Vec::new()) });
    match short {
        Err(e) => expect_limit_true(e.as_str() == "truncated collection original"),
        _ => { panic!(); }
    }
    let over = policy::collect_original(2, 1, |_: u64| -> (r: Result<Vec<u8>, String>)
        ensures r is Ok
    { Ok(Vec::new()) });
    match over {
        Err(e) => expect_limit_true(e.as_str() == "original exceeds collection bound"),
        _ => { panic!(); }
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn cached_status_precedes_waiter_and_pending_waiter_blocks_direct_probe() {
    let mut cached = Some(7u8);
    let known = policy::resolve_status(&mut cached, true, (),
        |_: ()| -> (r: Result<Option<u8>, u8>) ensures r == Err::<Option<u8>, u8>(1) { Err(1) },
        |_: ()| -> (r: Result<Option<u8>, u8>) ensures r == Err::<Option<u8>, u8>(2) { Err(2) });
    match known { Ok(Some(s)) => expect_limit_true(s == 7), _ => { panic!(); } }
    let mut status: Option<u8> = None;
    let pending = policy::resolve_status(&mut status, true, (),
        |_: ()| -> (r: Result<Option<u8>, u8>) ensures r == Ok::<Option<u8>, u8>(None) { Ok(None) },
        |_: ()| -> (r: Result<Option<u8>, u8>) ensures r == Err::<Option<u8>, u8>(3) { Err(3) });
    expect_limit_true(status.is_none());
    match pending { Ok(None) => {}, _ => { panic!(); } }
    let failed = policy::resolve_status(&mut status, true, (),
        |_: ()| -> (r: Result<Option<u8>, u8>) ensures r == Err::<Option<u8>, u8>(4) { Err(4) },
        |_: ()| -> (r: Result<Option<u8>, u8>) ensures r == Err::<Option<u8>, u8>(5) { Err(5) });
    expect_limit_true(status.is_none());
    match failed { Err(e) => expect_limit_true(e == 4), _ => { panic!(); } }
    let result = policy::resolve_status(&mut status, false, 42u8,
        |_: u8| -> (r: Result<Option<u8>, u8>) ensures r == Err::<Option<u8>, u8>(6) { Err(6) },
        |id: u8| -> (r: Result<Option<u8>, u8>)
            ensures r == Ok::<Option<u8>, u8>(Some(id))
        { Ok(Some(id)) });
    match result { Ok(Some(s)) => expect_limit_true(s == 42), _ => { panic!(); } }
    match status { Some(s) => expect_limit_true(s == 42), _ => { panic!(); } }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn join_error_precedes_wait_error_and_spawn_failure_restores_the_owner() {
    let result = policy::collect_probe::<u8, u8, _>(Some(Err(11)),
        || -> (r: Result<(), u8>) ensures r == Err::<(), u8>(12) { Err(12) });
    match result { Err(e) => expect_limit_true(e == 12), _ => { panic!(); } }
    let actual = policy::collect_probe::<u8, u8, _>(Some(Err(11)),
        || -> (r: Result<(), u8>) ensures r is Ok { Ok(()) });
    match actual { Err(e) => expect_limit_true(e == 11), _ => { panic!(); } }
    let mut child: Option<u8> = None;
    let mut waiter: Option<u8> = None;
    let failed = policy::install_waiter(&mut child, &mut waiter, Err(9u8),
        || -> (x: Option<u8>) ensures x == Some(61u8) { Some(61) });
    match failed { Err(e) => expect_limit_true(e == 9), _ => { panic!(); } }
    match child { Some(id) => expect_limit_true(id == 61), _ => { panic!(); } }
    expect_limit_true(waiter.is_none());
    let mut transferred: Option<u8> = None;
    let ok = policy::install_waiter(&mut transferred, &mut waiter, Ok::<u8, u8>(3),
        || -> (x: Option<u8>) ensures x == Some(64u8) { Some(64) });
    expect_limit_true(ok.is_ok() && transferred.is_none());
    match waiter { Some(id) => expect_limit_true(id == 3), _ => { panic!(); } }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn only_a_live_direct_owner_can_signal_and_failed_wait_does_not_disarm_cleanup() {
    let mut joined = false;
    let failure = policy::mark_waited(&mut joined, Err::<u8, u8>(7));
    expect_limit_true(!joined && failure.is_err());
    let live = policy::signal_owned(joined, Some(23u8), |pid: u8| -> (r: Result<(), u8>)
        ensures r == Err::<(), u8>(pid)
    { Err(pid) });
    match live { Err(e) => expect_limit_true(e == 23), _ => { panic!(); } }
    let status = policy::mark_waited(&mut joined, Ok::<u8, u8>(17));
    expect_limit_true(joined && status.is_ok());
    let done = policy::signal_owned(joined, Some(23u8), |pid: u8| -> (r: Result<(), u8>)
        ensures r == Err::<(), u8>(pid)
    { Err(pid) });
    let moved = policy::signal_owned(false, None, |pid: u8| -> (r: Result<(), u8>)
        ensures r == Err::<(), u8>(pid)
    { Err(pid) });
    expect_limit_true(done.is_ok() && moved.is_ok());
    policy::cleanup_child(joined, 1u8,
        |_: u8| -> u8 requires false, { panic!() },
        |_: u8| requires false, { panic!() });
    policy::cleanup_child(false, 1u8,
        |i: u8| -> (j: u8) requires i == 1, ensures j == 2, { expect_limit_true(i == 1); 2 },
        |i: u8| requires i == 2, { expect_limit_true(i == 2); });
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn decode_failure_precedes_body_and_the_limit_reads_one_excess_byte() {
    let line = [10u8];
    let rejected = policy::read_request(&line, false,
        |_: &[u8]| -> (r: Result<u8, String>)
            ensures r is Err && r->Err_0@ == "decode"@
        { Err("decode".to_string()) },
        |_: u64| -> (r: Result<Vec<u8>, String>)
            ensures r is Err && r->Err_0@ == "read"@
        { Err("read".to_string()) });
    match rejected {
        Err(e) => expect_limit_true(e.as_str() == "decode"),
        Ok(_) => { panic!(); },
    }
    let accepted = policy::read_request(&line, true,
        |header: &[u8]| -> (r: Result<u8, String>)
            requires header.len() == 1,
            ensures r == Ok::<u8, String>(header@[0]),
        { Ok(header[0]) },
        |limit: u64| -> (r: Result<Vec<u8>, String>)
            requires limit == 67_108_865,
            ensures r is Ok && r->Ok_0.len() == 0,
        { expect_limit_true(limit == 67_108_865); Ok(Vec::new()) });
    match accepted {
        Ok((token, bytes)) => expect_limit_true(token == 10 && bytes.is_empty()),
        Err(_) => { panic!(); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn launch_identity_and_process_failure_have_distinct_delivery_rules() {
    let bound = policy::launch(Some("abc"),
        |s: &str| -> (n: usize)
            requires s@ == "abc"@,
            ensures n == 3,
        { expect_limit_true(s == "abc"); 3 },
        || -> (n: usize) ensures n == 7 { 7 });
    let plain = policy::launch(None,
        |_: &str| -> (n: usize) ensures n == 3 { 3 },
        || -> (n: usize) ensures n == 7 { 7 });
    expect_limit_true(bound == 3 && plain == 7);
    let absent = policy::record_bound(None, |_: &str| -> (r: Result<u8, String>)
        ensures r == Ok::<u8, String>(1)
    { Ok(1) });
    match absent {
        Err(e) => expect_limit_true(e.as_str() == "E_PROCESS: record-command-v1 requires expected_sha256"),
        Ok(_) => { panic!(); },
    }
    let failed = policy::stream_result(Some("timeout".to_string()), (137, Vec::new(), Vec::new()));
    let written = policy::deliver(failed, |_| -> (r: Result<(), String>)
        ensures r is Ok
    { Ok(()) });
    match written {
        Err(e) => expect_limit_true(e.as_str() == "timeout"),
        Ok(_) => { panic!(); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn timeout_and_frame_forwarding_preserve_exact_boundaries_and_write_errors() {
    match policy::admit_observed(1, 0, 1, 37u8) {
        Ok(id) => expect_limit_true(id == 37),
        Err(_) => { panic!(); },
    }
    match policy::admit_observed(1, 1, 1, 37u8) {
        Err(e) => expect_limit_true(e.as_str() == "acquisition timeout exceeds the declared command bound"),
        Ok(_) => { panic!(); },
    }
    let empty = policy::forward_frame(79, &[], |_: u8, _: &[u8]| -> (r: Result<(), u8>)
        ensures r == Err::<(), u8>(41)
    { Err(41) });
    match empty { Ok(n) => expect_limit_true(n == 0), Err(_) => { panic!(); } }
    let payload = [0u8, 255u8];
    let sent = policy::forward_frame(79, &payload, |tag: u8, bytes: &[u8]| -> (r: Result<(), u8>)
        requires tag == 79 && bytes.len() == 2 && bytes@[0] == 0 && bytes@[1] == 255,
        ensures r is Ok,
    { expect_limit_true(tag == 79 && bytes[0] == 0 && bytes[1] == 255); Ok(()) });
    match sent { Ok(n) => expect_limit_true(n == 2), Err(_) => { panic!(); } }
    let failed = policy::forward_frame(69, &payload, |_: u8, _: &[u8]| -> (r: Result<(), u8>)
        ensures r == Err::<(), u8>(41)
    { Err(41) });
    match failed { Err(e) => expect_limit_true(e == 41), Ok(_) => { panic!(); } }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn command_fields_reject_nul_and_only_keys_reject_equals_or_empty() {
    let empty: [u8; 0] = [];
    let equals = [97u8, 61u8, 98u8];
    let nul = [97u8, 0u8];
    expect_limit_true(!policy::valid_field(&empty, true));
    expect_limit_true(policy::valid_field(&empty, false));
    expect_limit_true(!policy::valid_field(&equals, true));
    expect_limit_true(policy::valid_field(&equals, false));
    expect_limit_true(!policy::valid_field(&nul, false));
    let args: Vec<String> = Vec::new();
    expect_limit_true(!policy::command_arguments(&empty, &args));
    expect_limit_true(!policy::command_arguments(&nul, &args));
    expect_limit_true(policy::command_arguments(&equals, &args));
}

// 前置条件由独立预期证明，普通 Rust 同时执行失败分支。
fn expect_limit_true(actual: bool)
    requires actual,
{
    if !actual {
        panic!();
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn terminal_sizes_preserve_the_identity_of_empty_and_unequal_streams() {
    let empty: [u8; 0] = [];
    let one = [255u8];
    let two = [0u8, 128];
    let both = policy::CapturedStreams { stdout_bytes: &one, stderr_bytes: &two }.sizes();
    expect_limit_true(both.stdout_size == 1 && both.stderr_size == 2);
    let only_stdout = policy::CapturedStreams { stdout_bytes: &one, stderr_bytes: &empty }.sizes();
    expect_limit_true(only_stdout.stdout_size == 1 && only_stdout.stderr_size == 0);
    let only_stderr = policy::CapturedStreams { stdout_bytes: &empty, stderr_bytes: &two }.sizes();
    expect_limit_true(only_stderr.stdout_size == 0 && only_stderr.stderr_size == 2);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn positive_timeout_accepts_the_complete_inclusive_output_boundary() {
    let minimum = policy::valid_execution_bounds(1, 1);
    let below_maximum = policy::valid_execution_bounds(30, 67_108_863);
    let maximum = policy::valid_execution_bounds(1, 67_108_864);
    let maximum_timeout = policy::valid_execution_bounds(u64::MAX, 67_108_864);
    expect_limit_true(minimum && below_maximum && maximum && maximum_timeout);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn zero_timeout_and_invalid_output_are_rejected_independently() {
    let zero_pair = policy::valid_execution_bounds(0, 0);
    let zero_timeout = policy::valid_execution_bounds(0, 1);
    let zero_timeout_at_maximum = policy::valid_execution_bounds(0, 67_108_864);
    let zero_output = policy::valid_execution_bounds(u64::MAX, 0);
    let above_maximum = policy::valid_execution_bounds(1, 67_108_865);
    let largest_output = policy::valid_execution_bounds(u64::MAX, usize::MAX);
    expect_limit_true(!zero_pair && !zero_timeout && !zero_timeout_at_maximum && !zero_output);
    expect_limit_true(!above_maximum && !largest_output);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn transport_output_uses_the_same_inclusive_byte_boundary() {
    let zero = policy::valid_output_limit(0);
    let minimum = policy::valid_output_limit(1);
    let maximum = policy::valid_output_limit(67_108_864);
    let above_maximum = policy::valid_output_limit(67_108_865);
    let largest = policy::valid_output_limit(usize::MAX);
    expect_limit_true(!zero && minimum && maximum && !above_maximum && !largest);
}


#[cfg_attr(not(verus_keep_ghost), test)]
fn request_bounds_preserve_line_termination_and_accept_empty_input() {
    expect_limit_true(!policy::command_header(&[]));
    expect_limit_true(policy::command_header(&[10u8]));
    expect_limit_true(!policy::command_header(&[10u8, 0u8]));
    expect_limit_true(policy::command_header(&[255u8, 10u8]));
    expect_limit_true(policy::command_input(0));
    expect_limit_true(policy::command_input(67_108_864));
    expect_limit_true(!policy::command_input(67_108_865));
}

#[cfg(verus_keep_ghost)]
fn inclusive_header_limit_and_first_excess(line: &[u8])
    requires line.len() >= 1_048_576,
        line@[line.len() - 1] == 10u8,
{
    let accepted = policy::command_header(line);
    assert(accepted == (line.len() == 1_048_576));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn acquisition_deadline_keeps_the_fractional_second() {
    expect_limit_true(policy::acquisition_within(0, 0, 0));
    expect_limit_true(policy::acquisition_within(8, 999_999_999, 9));
    expect_limit_true(policy::acquisition_within(9, 0, 9));
    expect_limit_true(!policy::acquisition_within(9, 1, 9));
    expect_limit_true(!policy::acquisition_within(10, 0, 9));
    expect_limit_true(!policy::acquisition_within(u64::MAX, 1, u64::MAX));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn only_an_unexpired_exit_hint_starts_the_wait_for_an_unavailable_status() {
    use policy::ProbeAction;
    match policy::probe_action::<i32, u8>(Ok(None), true, false) {
        Ok(ProbeAction::Join) => {},
        _ => panic!(),
    }
    match policy::probe_action::<i32, u8>(Ok(None), false, false) {
        Ok(ProbeAction::Pending) => {},
        _ => panic!(),
    }
    match policy::probe_action::<i32, u8>(Ok(None), true, true) {
        Ok(ProbeAction::Pending) => {},
        _ => panic!(),
    }
    match policy::probe_action::<i32, u8>(Ok(None), false, true) {
        Ok(ProbeAction::Pending) => {},
        _ => panic!(),
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn direct_status_or_native_error_precedes_both_hints() {
    use policy::ProbeAction;
    match policy::probe_action::<i32, u8>(Ok(Some(-19)), true, false) {
        Ok(ProbeAction::Reaped(code)) => expect_limit_true(code == -19),
        _ => panic!(),
    }
    match policy::probe_action::<i32, u8>(Err(77), true, false) {
        Err(error) => expect_limit_true(error == 77),
        _ => panic!(),
    }
}


#[cfg_attr(not(verus_keep_ghost), test)]
fn process_capabilities_leave_standard_streams_to_the_child() {
    expect_limit_true(!policy::ownership_source(-1));
    expect_limit_true(!policy::ownership_source(2));
    expect_limit_true(policy::ownership_source(3));
    expect_limit_true(policy::ownership_source(255));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn reserved_bash_slot_retries_once_and_preserves_second_failure() {
    let retained = policy::select_private_copy(254, 90u8, || -> (r: Result<u8, u8>)
        ensures r == Err::<u8, u8>(77)
    { Err(77) });
    match retained { Ok(id) => expect_limit_true(id == 90), Err(_) => panic!() }
    let replaced = policy::select_private_copy(255, 90u8, || -> (r: Result<u8, u8>)
        ensures r == Ok::<u8, u8>(91)
    { Ok(91) });
    match replaced { Ok(id) => expect_limit_true(id == 91), Err(_) => panic!() }
    let unavailable = policy::select_private_copy(255, 90u8, || -> (r: Result<u8, u8>)
        ensures r == Err::<u8, u8>(77)
    { Err(77) });
    match unavailable { Err(id) => expect_limit_true(id == 77), Ok(_) => panic!() }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn empty_batch_skips_the_socket_and_full_batch_requires_one_marker_byte() {
    use policy::BatchError;
    expect_limit_true(policy::DESCRIPTOR_BATCH == 32);
    let empty = policy::send_descriptor_batch(0, || -> (r: Result<usize, u8>)
        ensures r == Err::<usize, u8>(63)
    { Err(63) });
    match empty { Ok(n) => expect_limit_true(n == 0), Err(_) => panic!() }
    let full = policy::send_descriptor_batch(32, || -> (r: Result<usize, u8>)
        ensures r == Ok::<usize, u8>(1)
    { Ok(1) });
    match full { Ok(n) => expect_limit_true(n == 32), Err(_) => panic!() }
    let short = policy::send_descriptor_batch(1, || -> (r: Result<usize, u8>)
        ensures r == Ok::<usize, u8>(0)
    { Ok(0) });
    match short { Err(BatchError::MarkerLength) => {}, _ => panic!() }
    let extra = policy::send_descriptor_batch(31, || -> (r: Result<usize, u8>)
        ensures r == Ok::<usize, u8>(2)
    { Ok(2) });
    match extra { Err(BatchError::MarkerLength) => {}, _ => panic!() }
    let failed = policy::send_descriptor_batch(1, || -> (r: Result<usize, u8>)
        ensures r == Err::<usize, u8>(47)
    { Err(47) });
    match failed { Err(BatchError::Send(e)) => expect_limit_true(e == 47), _ => panic!() }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn rights_capacity_precedes_transmission_and_only_bad_lengths_replace_the_error() {
    use policy::{BatchError, descriptor_result, send_packed};
    let blocked = send_packed(false, || -> (r: Result<usize, String>)
        ensures r == Ok::<usize, String>(1)
    { Ok(1) });
    match blocked {
        Err(e) => expect_limit_true(e.as_str() == "retained descriptors exceed ancillary capacity"),
        Ok(_) => panic!(),
    }
    let sent = send_packed(true, || -> (r: Result<usize, String>)
        ensures r == Ok::<usize, String>(1)
    { Ok(1) });
    match sent { Ok(n) => expect_limit_true(n == 1), Err(_) => panic!() }
    let failed = send_packed(true, || -> (r: Result<usize, String>)
        ensures r is Err && r->Err_0@ == "socket closed"@
    { Err("socket closed".to_string()) });
    match failed {
        Err(e) => match descriptor_result(Err(BatchError::Send(e))) {
            Err(source) => expect_limit_true(source.as_str() == "socket closed"),
            Ok(_) => panic!(),
        },
        Ok(_) => panic!(),
    }
    match descriptor_result(Err(BatchError::MarkerLength)) {
        Err(e) => expect_limit_true(e.as_str() == "retained descriptor transfer was incomplete"),
        Ok(_) => panic!(),
    }
    match descriptor_result(Ok(32)) {
        Ok(n) => expect_limit_true(n == 32),
        Err(_) => panic!(),
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn removal_scope_rejects_reopening_and_preserves_acquisition_results() {
    use policy::AcquisitionError;
    let held = policy::acquire_removal(true, || -> (r: Result<Option<u8>, u8>)
        ensures r == Ok::<Option<u8>, u8>(Some(7u8))
    { Ok(Some(7)) });
    match held { Err(AcquisitionError::AlreadyOpen) => {}, _ => panic!() }
    let opened = policy::acquire_removal(false, || -> (r: Result<Option<u8>, u8>)
        ensures r == Ok::<Option<u8>, u8>(Some(17u8))
    { Ok(Some(17)) });
    match opened { Ok(Some(token)) => expect_limit_true(token == 17), _ => panic!() }
    let absent = policy::acquire_removal(false, || -> (r: Result<Option<u8>, u8>)
        ensures r == Ok::<Option<u8>, u8>(None)
    { Ok(None) });
    match absent { Ok(None) => {}, _ => panic!() }
    let failed = policy::acquire_removal(false, || -> (r: Result<Option<u8>, u8>)
        ensures r == Err::<Option<u8>, u8>(21u8)
    { Err(21) });
    match failed { Err(AcquisitionError::Owner(code)) => expect_limit_true(code == 21), _ => panic!() }
}

}

verus! {
#[cfg_attr(not(verus_keep_ghost), test)]
fn only_the_first_frame_gets_session_initialization() {
    let mut pending = 7u8;
    let first = policy::protocol::take_initial_writes(&mut pending, 0u8);
    let second = policy::protocol::take_initial_writes(&mut pending, 0u8);
    if first != 7 || second != 0 || pending != 0 { panic!() }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn only_verified_removal_can_return_its_own_writes() {
    let failed = policy::protocol::checked_removal(Err("lost".to_string()),true,0u8,
        || -> Result<u8,String> requires false, { panic!() });
    let ordinary = policy::protocol::checked_removal(Ok(()),false,0u8,
        || -> Result<u8,String> requires false, { panic!() });
    let observed = policy::protocol::checked_removal(Ok(()),true,0u8,
        || -> (out:Result<u8,String>) ensures out == Ok::<u8,String>(2), { Ok(2) });
    if !failed.is_err() || !matches!(ordinary,Ok(0)) || !matches!(observed,Ok(2)) { panic!() }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn stage_cleanup_requires_the_exact_unmanaged_identity() {
    let inspect = |_s: u8| -> (out: (u8, Option<((u64,u64),(u64,u64))>))
        ensures out == (1u8, Some(((7u64, 8u64), (7u64, 8u64)))),
    { (1, Some(((7, 8), (7, 8)))) };
    let replaced = |_s: u8| -> (out: (u8, Option<((u64,u64),(u64,u64))>))
        ensures out == (1u8, Some(((7u64, 8u64), (7u64, 9u64)))),
    { (1, Some(((7, 8), (7, 9)))) };
    let remove = |_s: u8| -> (out: u8) ensures out == 2, { 2 };
    let managed = policy::protocol::discard_stage(0, true, inspect, remove);
    let changed = policy::protocol::discard_stage(0, false, replaced, remove);
    let matched = policy::protocol::discard_stage(0, false, inspect, remove);
    if managed != 0 || changed != 1 || matched != 2 { panic!(); }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn collection_and_staging_keep_their_distinct_limits() {
    let exact = policy::protocol::collection_read(67108864, true,
        |n: u64| -> (r: Result<u64, String>) ensures r == Ok::<u64, String>(n), { Ok(n) });
    if !matches!(exact, Ok(67108864)) { panic!(); }
    let excess = policy::protocol::collection_read(67108865, false,
        |_: u64| -> Result<u64, String> requires false, { panic!() });
    let mismatch = policy::protocol::stage_copy(1, 0,
        || -> Result<(), String> requires false, { panic!() });
    if excess.is_ok() || mismatch.is_ok() || policy::protocol::stage_limit(0) != 1
        || policy::protocol::stage_limit(u64::MAX) != u64::MAX { panic!(); }
}
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn only_a_single_sealed_original_can_acquire_protection() {
    use policy::protocol::handoff;
    for records in [&[][..], &[1u8, 2][..]] {
        let result = handoff::<_, u8, _, _>(records, |_| panic!("lookup"), |_| panic!("protect"));
        assert_eq!(
            result.unwrap_err(),
            "existing unknown output requires its original custodian"
        );
    }
    let unsealed = handoff(&[2u8], |r| Ok((*r, false)), |_| panic!("protect"));
    assert_eq!(unsealed.unwrap_err(), "output original is not sealed");
    let failed = handoff(&[2u8], |r| Ok((*r, true)), |_| Err("lease lost".into()));
    assert_eq!(failed.unwrap_err(), "lease lost");
    assert_eq!(
        handoff(
            &[2u8],
            |r| Ok((*r, true)),
            |r| {
                assert_eq!(*r, 2);
                Ok(())
            }
        ),
        Ok(2)
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn repeated_directory_and_failed_slots_skip_follow_up_effects() {
    let duplicate = policy::protocol::begin_directory::<u8, u8, _, _>(
        true,
        true,
        true,
        || panic!("create"),
        |_| panic!("identity"),
    );
    assert_eq!(duplicate.err().unwrap(), "original directory already open");
    let local = policy::protocol::begin_directory::<_, u8, _, _>(
        false,
        false,
        false,
        || Ok(9u8),
        |_| panic!("identity"),
    )
    .unwrap();
    assert!(matches!(
        local,
        (9, policy::protocol::DirectoryReply::Local(false))
    ));
    let rooted = policy::protocol::begin_directory::<_, u8, _, _>(
        false,
        true,
        true,
        || Ok(9u8),
        |_| Err("identity".into()),
    );
    assert_eq!(rooted.err().unwrap(), "identity");
    let failed =
        policy::protocol::maintenance::<u8, _>(Err("slots".into()), true, |_| panic!("sweep"));
    assert_eq!(failed, Err("slots".into()));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn a_complete_bad_operation_gets_a_reply_but_an_incomplete_frame_ends_the_session() {
    let host = tempfile::tempdir().unwrap();
    let input = concat!(
        "{}\n",
        "{\"operation\":\"read-bounded-text\",\"path\":\"absent\",\"limit\":67108865}\n",
        "{\"operation\":\"explicit-read-scopes\"}\n",
        "{\"operation\":\"explicit-read-scopes\"}"
    );
    let mut output = Vec::new();
    let error = chrono_harness::retained_artifacts::session::serve(
        host.path(),
        input.as_bytes(),
        &mut output,
    )
    .unwrap_err();
    assert_eq!(error, "invalid retained operation frame");
    let replies = String::from_utf8(output).unwrap();
    let rows = replies
        .lines()
        .map(|line| serde_json::from_str::<Result<(), String>>(line).unwrap())
        .collect::<Vec<_>>();
    assert_eq!(rows.len(), 3);
    assert!(rows[0].is_err());
    assert_eq!(rows[1], Err("collection text limit exceeds 64 MiB".into()));
    assert_eq!(rows[2], Ok(()));
}

#[cfg(verus_keep_ghost)]
verus! {
fn inherited_offer_is_bound_to_the_parent_and_a_different_operation() {
    proof {
        reveal_strlit("a");
        reveal_strlit("b");
        assert("a"@[0] != "b"@[0]);
    }
    let inherited = policy::inherited_data_offer("a", "a", "a", "b");
    let changed = policy::inherited_data_offer("a", "b", "a", "b");
    let addressed = policy::inherited_data_offer("a", "a", "b", "b");
    assert(inherited && !changed && !addressed);
    let new_scope = policy::mark_child_offer(false,Some("a"),"a");
    let wrong = policy::mark_child_offer(false,Some("a"),"b");
    let explicit = policy::mark_child_offer(true,Some("a"),"a");
    let invalid = policy::mark_child_offer(false,None,"a");
    assert(new_scope && !wrong && !explicit && !invalid);
}

fn addressed_short_response_checks_the_independent_original_bound() {
    let small = policy::addressed_response(true,true,true,512,512);
    let fit = policy::addressed_response(true,true,true,513,512);
    let edge = policy::addressed_response(true,true,true,67108864,67108864);
    let large = policy::addressed_response(true,true,true,67108865,512);
    let ambiguous = policy::addressed_response(true,false,true,513,512);
    let denied = policy::addressed_response(false,true,true,513,512);
    assert(!small && fit && edge && !large && !ambiguous && !denied);
    let nested = policy::original_response_matches(513,513,true,true,true);
    let mismatch = policy::original_response_matches(513,514,true,true,false);
    let truncated = policy::original_response_matches(513,513,false,true,false);
    let saved = policy::original_response_matches(513,513,true,true,false);
    assert(!nested && !mismatch && !truncated && saved);
}

fn bulk_admission_is_independent_of_command_and_logical_limits() {
    use policy::bulk::*;
    let below = file_mode(67108863,67108864,134217728);
    let exact = file_mode(67108864,67108864,134217728);
    let above = file_mode(67108865,67108864,134217728);
    assert(below == Ok::<bool,&str>(false));
    assert(exact == Ok::<bool,&str>(true) && above == Ok::<bool,&str>(true));
    let low = file_mode(41943040,33554432,67108864);
    let denied = file_mode(41943040,33554432,33554432);
    assert(low == Ok::<bool,&str>(true) && denied.is_err());
    let link = private_file(true,true,2,384,67,68);
    let changed = accept(41943040,33554432,67108864,true,false);
    let missing = accept(41943040,33554432,67108864,false,true);
    assert(link.is_err() && changed.is_err() && missing.is_err());
    let failed = publish(true, || -> (r: Result<Vec<u8>,u8>) ensures r == Err::<Vec<u8>,u8>(3), { Err(3) },
        |_bytes: Option<Vec<u8>>| -> Result<(),u8> requires false, { panic!(); });
    assert(failed == Err::<(),u8>(3));
}
}

#[cfg(not(verus_keep_ghost))]
mod bulk_transport {
    use chrono_bulk::{ENV, Exchange, Receiver};
    use std::{
        collections::BTreeMap,
        fs,
        os::unix::fs::{PermissionsExt, symlink},
        path::PathBuf,
    };

    #[test]
    fn one_shot_evidence_preserves_frame_endings_and_compiler_paths() {
        use std::{
            io::Write,
            process::{Command, Stdio},
        };
        let path = "r".repeat(192);
        let bytes = format!("out.d: {path}\n").into_bytes();
        let compiler = serde_json::json!({"operation":"dependency-header","dependency":bytes});
        let evidence = serde_json::json!({"operation":"decode-json","text":format!("\"{path}\"")});
        for (op, input, result) in [
            (
                "compiler-output-v1",
                compiler.to_string(),
                serde_json::json!([b"out", [path.as_bytes()]]).to_string(),
            ),
            (
                "judge-evidence-v1",
                format!("{evidence}\n"),
                format!("{}\n", serde_json::json!({"Ok":path})),
            ),
        ] {
            let call = Exchange::new(op, input.as_bytes(), 128, 128, 4096, 4096).unwrap();
            let mut env = BTreeMap::new();
            call.configure(&mut env);
            let mut child = Command::new(env!("CARGO_BIN_EXE_chrono-harness-test-cli"))
                .arg(op)
                .envs(env)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            child
                .stdin
                .take()
                .unwrap()
                .write_all(call.input(input.as_bytes()))
                .unwrap();
            let output = child.wait_with_output().unwrap();
            assert!(
                output.status.success(),
                "{op}: {}",
                String::from_utf8_lossy(&output.stderr)
            );
            assert_eq!(output.stdout.len(), 80);
            assert_eq!(call.finish(output.stdout).unwrap(), result.as_bytes());
        }
    }

    #[test]
    fn installed_query_uses_fresh_inner_identity_and_keeps_child_error() {
        use std::{
            io::Write,
            process::{Command, Stdio},
        };
        for (environment, fail) in [
            ("inherited", false),
            ("search-path", false),
            ("search-path", true),
        ] {
            let root = tempfile::tempdir().unwrap();
            let value = serde_json::json!({"key":"x".repeat(160),"fail":fail});
            let query = serde_json::json!({
                "root":root.path(),"environment":environment,
                "program":env!("CARGO_BIN_EXE_chrono-test-cli-child"),
                "operation":"bulk-query","input":value
            });
            let input = serde_json::to_vec(&query).unwrap();
            let call = Exchange::new("installed-query-v1", &input, 128, 128, 4096, 4096).unwrap();
            let mut env = BTreeMap::new();
            call.configure(&mut env);
            let mut child = Command::new(env!("CARGO_BIN_EXE_chrono-harness-test-cli"))
                .current_dir(root.path())
                .arg("installed-query-v1")
                .envs(env)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            child
                .stdin
                .take()
                .unwrap()
                .write_all(call.input(&input))
                .unwrap();
            let out = child.wait_with_output().unwrap();
            if fail {
                assert_eq!(out.status.code(), Some(2));
                assert!(out.stdout.is_empty());
                assert!(
                    String::from_utf8(out.stderr)
                        .unwrap()
                        .contains("query rejected after write")
                );
            } else {
                assert_eq!(
                    out.status.code(),
                    Some(0),
                    "{:?}",
                    String::from_utf8_lossy(&out.stderr)
                );
                assert_eq!(out.stdout.len(), 80);
                assert_eq!(
                    call.finish(out.stdout).unwrap(),
                    serde_json::to_vec(&value).unwrap()
                );
            }
        }
    }

    #[test]
    fn ordinary_commands_separate_inherited_offers_from_explicit_child_offers() {
        use std::io::Write;
        use std::process::{Command, Stdio};
        let (outer, _, _) = start(b"parent", 128, 4096);
        let mut vars = BTreeMap::new();
        outer.configure(&mut vars);
        let old_digest = chrono_harness::sha256(vars[ENV].as_bytes());
        let next =
            Exchange::new("inspect-offer", b"ordinary child", 128, 4096, 4096, 4096).unwrap();
        let mut explicit = BTreeMap::new();
        next.configure(&mut explicit);
        let digest = chrono_harness::sha256(explicit[ENV].as_bytes());
        for (child_env, expected) in [
            (BTreeMap::new(), serde_json::json!(["original", null, null])),
            (
                explicit.clone(),
                serde_json::json!(["original", explicit[ENV], digest]),
            ),
            (
                vars.clone(),
                serde_json::json!(["original", vars[ENV], null]),
            ),
        ] {
            let cmd = serde_json::json!({
                "program": env!("CARGO_BIN_EXE_chrono-test-cli-child"),
                "args":["inspect-offer"],"env":child_env,
                "timeout_seconds":10,"output_limit_bytes":4096
            });
            let mut process = Command::new(env!("CARGO_BIN_EXE_chrono-harness-test-cli"))
                .arg("run-command-v1")
                .env_clear()
                .envs(&vars)
                .env("CHRONO_BULK_DATA_SHA256", &old_digest)
                .env("KEPT", "original")
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            write!(process.stdin.take().unwrap(), "{cmd}\nordinary child").unwrap();
            let result = process.wait_with_output().unwrap();
            assert!(
                result.status.success() && result.stderr.is_empty(),
                "{result:?}"
            );
            let mut parts = result.stdout.splitn(2, |b| *b == b'\n');
            let header: serde_json::Value = serde_json::from_slice(parts.next().unwrap()).unwrap();
            let received = parts.next().unwrap();
            assert_eq!(header["exit_code"], 0, "{received:?}");
            assert_eq!(header["stdout_length"], received.len());
            assert_eq!(header["stderr_length"], 0);
            assert_eq!(
                serde_json::from_slice::<serde_json::Value>(received).unwrap(),
                expected
            );
        }
    }

    #[test]
    fn service_distinguishes_parent_data_from_a_fresh_wrong_or_matching_offer() {
        use std::io::Write;
        use std::process::{Command, Stdio};
        let input = br#"{"operation":"decode-json","text":"true"}
"#;
        let (parent, _, _) = start(b"outer query", 128, 4096);
        let mut env = BTreeMap::new();
        parent.configure(&mut env);
        let digest = chrono_harness::sha256(env[ENV].as_bytes());
        let invoke = |env: &BTreeMap<String, String>| {
            let mut process = Command::new(env!("CARGO_BIN_EXE_chrono-harness-test-cli"))
                .arg("judge-evidence-v1")
                .env_clear()
                .envs(env)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap();
            process.stdin.take().unwrap().write_all(input).unwrap();
            process.wait_with_output().unwrap()
        };
        let wrong = invoke(&env);
        assert_eq!(wrong.status.code(), Some(2));
        assert!(wrong.stdout.is_empty());
        env.insert("CHRONO_BULK_DATA_SHA256".into(), digest);
        let inherited = invoke(&env);
        assert!(inherited.status.success(), "{inherited:?}");
        assert_eq!(inherited.stdout, b"{\"Ok\":true}\n");
        let (other, _, _) = start(b"outer query", 128, 4096);
        other.configure(&mut env);
        let mismatched = invoke(&env);
        assert_eq!(mismatched.status.code(), Some(2));
        assert!(mismatched.stdout.is_empty());
        let fresh = Exchange::new("judge-evidence-v1", input, 128, 128, 128, 128).unwrap();
        fresh.configure(&mut env);
        let result = invoke(&env);
        assert!(result.status.success(), "{result:?}");
        assert_eq!(fresh.finish(result.stdout).unwrap(), inherited.stdout);
    }

    fn start(input: &[u8], pipe: u64, max: u64) -> (Exchange, Receiver, PathBuf) {
        let call = Exchange::new("query", input, pipe, pipe, max, max).unwrap();
        let mut env = BTreeMap::from([(ENV.to_string(), "old".to_string())]);
        call.configure(&mut env);
        let text = &env[ENV];
        let directory = serde_json::from_str::<serde_json::Value>(text).unwrap()["directory"]
            .as_str()
            .unwrap()
            .into();
        assert!(Receiver::parse("other", text, max, max).is_err());
        let peer = Receiver::parse("query", text, max, max).unwrap();
        (call, peer, directory)
    }

    #[test]
    fn independent_channels_preserve_original_bytes_and_release_storage() {
        for (n, m) in [
            (0, 1),
            (127, 128),
            (128, 129),
            (129, 128),
            (129, 130),
            (512, 511),
        ] {
            let input = vec![0xa5; n];
            let output = vec![0xff; m];
            let (call, peer, dir) = start(&input, 128, 512);
            assert_eq!(dir.join("request").exists(), n > 128);
            let wire = call.input(&input);
            assert_eq!(wire.len(), if n > 128 { 80 } else { n });
            assert_eq!(peer.read(wire).unwrap(), input);
            let mut stdout = vec![];
            peer.write(&mut stdout, &output).unwrap();
            assert_eq!(dir.join("response").exists(), m > 128);
            assert_eq!(stdout.len(), if m > 128 { 80 } else { m });
            assert_eq!(call.finish(stdout).unwrap(), output);
            assert!(!dir.exists());
        }
    }

    #[test]
    fn independent_limits_trailing_bytes_bad_writers_and_cancellation() {
        assert!(Exchange::new("query", &[1; 129], 128, 128, 128, 256).is_err());
        let (call, peer, dir) = start(b"0", 1, 256);
        assert!(peer.read(&b"1"[..]).is_err());
        assert!(peer.read(&b"00"[..]).is_err());
        assert_eq!(peer.read(call.input(b"0")).unwrap(), b"0");
        assert!(peer.write(Vec::new(), b"22").is_err());
        assert!(peer.write(&mut [0u8; 0][..], b"1").is_err());
        drop(call);
        assert!(!dir.exists());
        let (call, peer, dir) = start(&[1; 129], 128, 256);
        let mut env = BTreeMap::new();
        call.configure(&mut env);
        assert!(Receiver::parse("query", &env[ENV], 128, 256).is_err());
        let small = Receiver::parse("query", &env[ENV], 256, 128).unwrap();
        assert!(small.write(Vec::new(), &[2; 129]).is_err());
        let mut frame = call.input(&[]).to_vec();
        frame.push(0);
        assert!(peer.read(&frame[..]).is_err());
        fs::write(dir.join("request"), [2; 129]).unwrap();
        assert!(peer.read(call.input(&[])).is_err());
        fs::write(dir.join("response"), "existing").unwrap();
        let mut out = Vec::new();
        assert!(peer.write(&mut out, &[2; 129]).is_err());
        assert!(out.is_empty());
        assert!(call.finish(b"{}".to_vec()).is_err());
        assert!(!dir.exists());
    }

    #[test]
    fn a_receipt_cannot_authorize_other_files_or_a_second_call() {
        for fault in [
            "missing",
            "truncated",
            "corrupt",
            "replaced",
            "public",
            "hardlink",
            "symlink",
            "receipt",
            "trailing",
            "other",
        ] {
            let (call, peer, dir) = start(b"{}", 128, 512);
            let path = dir.join("response");
            let other = dir.join("copy");
            let mut out = Vec::new();
            peer.write(&mut out, &[3; 129]).unwrap();
            match fault {
                "missing" => fs::remove_file(&path).unwrap(),
                "truncated" => fs::write(&path, [3; 128]).unwrap(),
                "corrupt" => fs::write(&path, [4; 129]).unwrap(),
                "replaced" => {
                    fs::rename(&path, &other).unwrap();
                    fs::copy(other, &path).unwrap();
                }
                "public" => fs::set_permissions(&path, fs::Permissions::from_mode(0o644)).unwrap(),
                "hardlink" => fs::hard_link(&path, other).unwrap(),
                "symlink" => {
                    fs::rename(&path, &other).unwrap();
                    symlink(other, &path).unwrap();
                }
                "receipt" => out[19] ^= 1,
                "trailing" => out.push(b' '),
                "other" => {
                    let (_another, writer, _) = start(b"{}", 128, 512);
                    out.clear();
                    writer.write(&mut out, &[3; 129]).unwrap();
                }
                _ => unreachable!(),
            }
            assert!(call.finish(out).is_err(), "{fault}");
            assert!(!dir.exists());
        }
    }

    #[test]
    fn paired_large_values_switch_at_the_final_byte_boundary() {
        const T: usize = 67_108_864;
        let bytes = vec![b'x'; T + 1];
        for (n, pipe, file) in [
            (T - 1, T, false),
            (T, T, true),
            (T + 1, T, true),
            (40 << 20, 32 << 20, true),
            (40 << 20, T, false),
        ] {
            let start_time = std::time::Instant::now();
            let payload = &bytes[..n];
            let (call, peer, dir) = start(payload, pipe as u64, 2 * T as u64);
            let wire = call.input(payload);
            assert_eq!(wire.len(), if file { 80 } else { n });
            assert_eq!(peer.read(wire).unwrap(), payload);
            let mut out = Vec::new();
            peer.write(&mut out, payload).unwrap();
            assert_eq!(out.len(), if file { 80 } else { n });
            assert_eq!(call.finish(out).unwrap(), payload);
            assert!(!dir.exists());
            eprintln!(
                "bulk bytes={n} pipe={pipe} file={file} elapsed={:?}",
                start_time.elapsed()
            );
        }
    }
}
