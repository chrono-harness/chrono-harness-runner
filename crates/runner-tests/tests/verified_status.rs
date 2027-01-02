//! 实际 CI／协议状态的独立比较、退出码及 finding 边界预期。
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
#[path = "cli_contract.rs"]
mod cli_contract;
#[cfg(verus_keep_ghost)]
#[path = "../../runner/src/verified_status.rs"]
mod policy;
#[cfg(verus_keep_ghost)]
#[path = "registration_reports.rs"]
mod registration_reports;
#[cfg(not(verus_keep_ghost))]
use chrono_harness::full as streams;
#[cfg(not(verus_keep_ghost))]
use chrono_harness::verified_identifiers as scope_text;
#[cfg(not(verus_keep_ghost))]
use chrono_harness::verified_status as policy;
use core::cmp::Ordering;
#[cfg(verus_keep_ghost)]
use policy::full as streams;
#[cfg(verus_keep_ghost)]
use policy::identifiers as scope_text;
use policy::snapshot_export as export;
use policy::{Status, WireStatus};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::btree_map_inv;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::cmp::OrdSpec;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

verus! {

#[cfg(verus_keep_ghost)]
fn predecessor_replay_uses_the_first_matching_response() {
    let rows = [10u8,20u8,21u8];
    let matches = |row: &u8| -> (out:bool) ensures out == (*row >= 20), { *row >= 20 };
    let decode = |row: &u8| -> (out:Result<(u8,WireStatus),String>)
        requires *row >= 20,
        ensures out == Ok((*row, if *row == 20 { WireStatus::Fail } else { WireStatus::Warn })),
    { Ok((*row, if *row == 20 { WireStatus::Fail } else { WireStatus::Warn })) };
    let failed = streams::predecessor_result(&rows,matches,decode);
    assert(failed is Err && failed->Err_0 is Failed);
    let admitted = streams::predecessor_result(&rows,
        |row: &u8| -> (out:bool) ensures out == (*row == 21), { *row == 21 }, decode);
    assert(admitted == Ok((21u8,WireStatus::Warn)));
    let absent = streams::predecessor_result(&rows,
        |_: &u8| -> (out:bool) ensures !out, { false },
        |_: &u8| -> Result<(u8,WireStatus),String> requires false, { Err(String::new()) });
    assert(absent is Err && absent->Err_0 is Missing);
}

#[cfg(verus_keep_ghost)]
fn request_outputs_preserve_scope_and_first_failure() {
    let write = |_:u8,v:u8| -> (out:u8) ensures out == v, { v };
    let history = |_:u8| -> (out:u8) ensures out == 7, { 7 };
    let impact = |r:&u8| -> (out:Result<Option<u8>,&'static str>)
        requires *r == 7, ensures out == Ok(Some(9u8)), { Ok(Some(9)) };
    let assign = |_:u8,v:Option<u8>| -> (out:u8) ensures out == v.unwrap_or(0), { v.unwrap_or(0) };
    let unscoped = streams::request_outputs(false,1u8,
        |_:&u8| -> Result<Option<u8>,&'static str> requires false, { Err("units") },
        write,history,impact,assign);
    assert(unscoped == Ok(9u8));
    let bad = streams::request_outputs(true,1u8,
        |_:&u8| -> (out:Result<Option<u8>,&'static str>) ensures out == Err("units"), { Err("units") },
        |_:u8,_:u8| -> u8 requires false, { 0 },
        |_:u8| -> u8 requires false, { 0 },
        |_:&u8| -> Result<Option<u8>,&'static str> requires false, { Err("impact") },
        |_:u8,_:Option<u8>| -> u8 requires false, { 0 });
    assert(bad == Err("units"));
}

#[cfg(verus_keep_ghost)]
fn retained_replay_rejects_original_identity_before_later_decoding() {
    let status = WireStatus::Pass;
    let row = streams::RetainedIdentity {
        state: Some("executed"), transport_failure: false, request_id: Some("request"),
        request_digest: Some("digest"), exit: Some(0), stdin: "other", executable_digest: "unused",
        process_exit: 0, actual_protocol: "protocol", actual_request: "request", actual_judge: "judge",
        status: &status, protocol: "protocol", request: "request", digest: "digest", judge: "judge",
    };
    proof { reveal_strlit("other"); reveal_strlit("digest"); assert("other"@ != "digest"@); }
    let matched = streams::retained_identity(&row,
        || -> (out:Result<bool,String>) ensures out == Ok(true), { Ok(true) },
        || -> bool requires false, { false },
        || -> bool requires false, { false },
        || -> Result<bool,String> requires false, { Err(String::new()) },
        || -> bool requires false, { false });
    assert(matched == Ok(false));
    let result = streams::retained_accept(matched,"judge",
        || -> Result<(),String> requires false, { Err(String::new()) });
    proof {
        reveal_strlit("E_RETAINED_JUDGES: original request/process/response differs: ");
        reveal_strlit("judge");
        reveal_strlit("E_RETAINED_JUDGES: original request/process/response differs: judge");
        assert("E_RETAINED_JUDGES: original request/process/response differs: "@ + "judge"@
            =~= "E_RETAINED_JUDGES: original request/process/response differs: judge"@);
    }
    assert(result is Err && result->Err_0@ == "E_RETAINED_JUDGES: original request/process/response differs: judge"@);
    let mismatch = streams::retained_initial(Ok(1u8),
        |_:&u8| -> (out:Result<bool,String>) ensures out == Ok(false), { Ok(false) },
        || -> Result<u8,String> requires false, { Ok(0) });
    assert(mismatch is Err && mismatch->Err_0@ == "E_RETAINED_JUDGES: template is not original first stdin"@);
    let levels = streams::retained_process(&WireStatus::Warn,&[],
        || -> Result<u8,String> requires false, { Ok(0) });
    assert(levels is Err && levels->Err_0@ == "E_RETAINED_JUDGES: response status/findings differ"@);
}

#[cfg(verus_keep_ghost)]
proof fn replay_step_at<'a,R:'a,B,T,S,F:Fn(S,Option<T>,&'a R,B)->Result<S,String>>(
    records:&'a [R], bindings:Seq<B>, first:T, states:Seq<S>, visit:F, i:int,
)
    requires streams::replay_steps(records,bindings,first,states,visit), 0 <= i < states.len()-1,
    ensures visit.ensures((states[i],streams::replay_first(first,i),&records@[i],bindings[i]),Ok(states[i+1])),
{
}

#[cfg(verus_keep_ghost)]
fn retained_replay_consumes_only_the_initial_request_and_stops_at_first_error() {
    let records = [1u8,2,3];
    let bindings = vec![10u8,20,30];
    let ghost ordered = bindings@;
    assert(ordered =~= seq![10u8,20,30]);
    assert(records@ =~= seq![1u8,2,3]);
    let visit = |state:u8,first:Option<u8>,row:&u8,binding:u8| -> (out:Result<u8,String>)
        ensures if *row == 1 && binding == 10 && first == Some(9u8) && state == 0 { out == Ok(5u8) }
            else if *row == 2 && binding == 20 && first is None && state == 5 { out is Err && out->Err_0@ == "second"@ }
            else { out is Err && out->Err_0@ == "unexpected"@ },
    {
        if *row == 1 && binding == 10 && first == Some(9) && state == 0 { Ok(5) }
        else if *row == 2 && binding == 20 && first.is_none() && state == 5 { Err("second".to_string()) }
        else { Err("unexpected".to_string()) }
    };
    let replay = streams::replay_retained(&records,bindings,9u8,0u8,visit);
    proof {
        let states = choose|states:Seq<u8>| (#[trigger] states[0]) == 0
            && streams::replay_steps(&records,ordered,9u8,states,visit)
            && match replay {
                Ok(s) => states.len() == records.len()+1 && states.last() == s,
                Err(e) => states.len() <= records.len() && visit.ensures((states.last(),
                    streams::replay_first(9u8,states.len()-1),&records@[states.len()-1],ordered[states.len()-1]),Err(e)),
            };
        assert(streams::replay_steps(&records,ordered,9u8,states,visit));
        assert(states.len() >= 2) by {
            if states.len() == 1 {
                assert(states.last() == 0);
                assert(visit.ensures((0,Some(9),&records@[0],10),Err(replay->Err_0)));
            }
        }
        replay_step_at(&records,ordered,9u8,states,visit,0);
        assert(visit.ensures((0,Some(9),&records@[0],10),Ok(states[1])));
        assert(states[1] == 5);
        assert(states.len() == 2) by {
            if states.len() > 2 {
                replay_step_at(&records,ordered,9u8,states,visit,1);
                assert(visit.ensures((5,None,&records@[1],20),Ok(states[2])));
            }
        }
        assert(visit.ensures((5,None,&records@[1],20),Err(replay->Err_0)));
    }
    assert(replay is Err && replay->Err_0@ == "second"@);
}

#[cfg(verus_keep_ghost)]
fn output_receipt_binds_both_streams() {
    let stdout = [11u8];
    let stderr = [23u8];
    let digest = |input: &[u8]| -> (out: String)
        ensures out@ == if input.len() == 1 && input[0] == 11u8 { "first"@ } else { "second"@ },
    { if input.len() == 1 && input[0] == 11u8 { "first".to_string() } else { "second".to_string() } };
    let text = |input: &[u8], shown: &str| -> (ok: bool)
        ensures ok == (shown@ == if input.len() == 1 && input[0] == 11u8 { "out"@ } else { "err"@ }),
    { if input.len() == 1 && input[0] == 11u8 { shown == "out" } else { shown == "err" } };
    let original = streams::output_receipt(&stdout,&stderr,"first","second","out","err",digest,text);
    let mixed = streams::output_receipt(&stdout,&stderr,"first","first","out","err",digest,text);
    let wrong = streams::output_receipt(&stdout,&stderr,"first","second","out","out",digest,text);
    assert(original is Ok);
    assert(mixed == Err::<(),&str>("output receipt differs from retained bytes"));
    assert(wrong == Err::<(),&str>("output receipt differs from retained bytes"));
}

#[cfg(verus_keep_ghost)]
fn process_failure_precedes_response_replay() {
    let same = streams::transport_evidence("exit",Some("exit"),
        || -> Result<(),String> requires false, { Ok(()) });
    let other = streams::transport_evidence("exit",Some("timeout"),
        || -> Result<(),String> requires false, { Ok(()) });
    let valid = streams::transport_evidence("invalid",None,
        || -> (r: Result<(),String>) ensures r is Ok, { Ok(()) });
    let bad = streams::transport_evidence("invalid",None,
        || -> (r: Result<(),String>) ensures r is Err, { Err("bad JSON".to_string()) });
    assert(same is Ok && bad is Ok);
    assert(other == Err::<(),&str>("transport failure differs from process failure evidence"));
    assert(valid == Err::<(),&str>("transport failure accompanies a valid protocol response"));
}

#[cfg(verus_keep_ghost)]
fn report_diagnostics_are_lazy_and_preserve_the_first_failure() {
    let exact = streams::report_limit(Ok(4),4,1,0,
        |_:u64| -> Result<String,String> requires false, { Err(String::new()) });
    let bad = streams::report_limit(Err("bad length".to_string()),0,1,0,
        |_:u64| -> Result<String,String> requires false, { Err(String::new()) });
    let missing = streams::report_limit(Ok(5),4,1,0,
        |_:u64| -> Result<String,String> requires false, { Err(String::new()) });
    let large = streams::report_limit(Ok(5),4,1,1,
        |n:u64| -> (r:Result<String,String>) requires n == 5,
            ensures r is Ok && r->Ok_0@ == "details"@,
        { Ok("details".to_string()) });
    let invalid = streams::report_limit(Ok(5),4,1,1,
        |n:u64| -> (r:Result<String,String>) requires n == 5,
            ensures r is Err && r->Err_0@ == "short metadata"@,
        { Err("short metadata".to_string()) });
    assert(exact == Ok::<(),String>(()));
    assert(bad is Err && bad->Err_0@ == "bad length"@);
    assert(missing is Err && missing->Err_0@ == "physical and original judge counts differ"@);
    assert(large is Err && large->Err_0@ == "details"@);
    assert(invalid is Err && invalid->Err_0@ == "short metadata"@);
    let last = streams::count_bytes(u64::MAX - 2,2);
    let overflow = streams::count_bytes(u64::MAX,1);
    assert(last == Ok::<u64,&str>(u64::MAX));
    assert(overflow == Err::<u64,&str>("report size overflow"));
}

#[cfg(verus_keep_ghost)]
fn interrupted_session_refuses_partial_observations() {
    let unknown = streams::collection_marker(true, 1, 1, Some(None));
    let recent = streams::collection_marker(true, 1, 100, Some(Some(86399)));
    let directory = streams::collection_marker(false, 1, 1024, None);
    let linked = streams::collection_marker(true, 2, 1024, None);
    let large = streams::collection_marker(true, 1, 1025, Some(Some(86400)));
    let expired = streams::collection_marker(true, 1, 1024, Some(Some(86400)));
    let live = streams::collection_marker(true, 1, 1024, None);
    assert(!unknown && !recent && !directory && !linked && !large);
    assert(expired && live);

    let reader = streams::reader_departed(1, 3, |_:i32| -> Option<i32> requires false, { None });
    assert(!reader);
    let denied = streams::reader_departed(2, 3,
        |_:i32| -> (n:Option<i32>) ensures n == Some(1i32), { Some(1) });
    assert(!denied);
    let other = streams::held_session(true, (1,2), (2,2), || -> bool requires false, { true });
    assert(!other);
    let mount = streams::collection_entry(false, 2, 1,
        || -> Result<Option<u64>,u8> requires false, { Ok(None) });
    assert(mount == Ok::<bool,u8>(false));
}

#[cfg(verus_keep_ghost)]
fn interrupted_session_never_removes_after_refusal() {
    let failed = streams::remove_idle_session(Ok(true),
        || -> (r:Result<(),u8>) ensures r == Err::<(),u8>(7), { Err(7) },
        || -> Result<bool,u8> requires false, { Ok(true) },
        || -> Result<(),u8> requires false, { Ok(()) });
    assert(failed == Err::<Option<&str>,u8>(7));

    let changed = streams::remove_idle_session(Ok(true),
        || -> (r:Result<(),u8>) ensures r.is_ok(), { Ok(()) },
        || -> (r:Result<bool,u8>) ensures r == Ok::<bool,u8>(false), { Ok(false) },
        || -> Result<(),u8> requires false, { Ok(()) });
    assert(changed == Ok::<Option<&str>,u8>(Some("identity or reader changed")));

    let mut totals = streams::CollectionCounts { removed: 0, retained: 0, failed: 0 };
    let result: Result<Option<&str>,String> = Ok(Some("identity or reader changed"));
    let row = streams::collection_outcome(&mut totals, &result);
    assert(row == ("retained","identity or reader changed"));
    assert(totals.retained == 1 && totals.removed == 0 && totals.failed == 0);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn declared_path_and_process_failures_are_distinct() {
    let name: &[u8] = &[103,105,116];
    let path: &[u8] = &[46,47,103,105,116];
    match policy::search_path(name, None) {
        Err(e) => expect_status_text(e.as_str(), "tool resolution requires declared PATH"),
        Ok(_) => { panic!(); },
    }
    match policy::search_path(name, Some("")) {
        Ok(s) => expect_status_text(s, ""), Err(_) => { panic!(); },
    }
    match policy::search_path(path, None) {
        Ok(s) => expect_status_text(s, ""), Err(_) => { panic!(); },
    }
    match policy::search_path(path, Some("bin")) {
        Ok(s) => expect_status_text(s, "bin"), Err(_) => { panic!(); },
    }
    expect_status_true(policy::require_process(Ok(true)).is_ok());
    match policy::require_process(Ok(false)) {
        Err(e) => expect_status_text(e.as_str(), "E_PROCESS_EVIDENCE: unsuccessful or inconsistent retained process"),
        Ok(_) => { panic!(); },
    }
    match policy::require_process(Err("encoding".to_string())) {
        Err(e) => expect_status_text(e.as_str(), "encoding"), Ok(_) => { panic!(); },
    }
}

#[cfg(verus_keep_ghost)]
fn process_representation_distinguishes_absence_null_and_conflicts() {
    let raw = streams::process_format(None,true);
    let null = streams::process_format(Some(None),true);
    let v1 = streams::process_format(Some(Some("chrono-retained-process/v1")),false);
    let v2 = streams::process_format(Some(Some("chrono-retained-process/v2")),false);
    assert(raw == Ok::<Option<bool>,String>(None));
    assert(null is Err && null->Err_0@ == "unsupported retained process encoding"@);
    proof {
        reveal_strlit("chrono-retained-process/v1");
        reveal_strlit("chrono-retained-process/v2");
        assert("chrono-retained-process/v1"@[25] != "chrono-retained-process/v2"@[25]);
    }
    assert(v1 == Ok::<Option<bool>,String>(Some(false)));
    assert(v2 == Ok::<Option<bool>,String>(Some(true)));
    let duplicate = streams::stream_format(true,true,false,false);
    let shadow = streams::stream_format(false,false,false,true);
    assert(duplicate is Err && shadow is Err);
}

#[cfg(verus_keep_ghost)]
fn original_stream_requires_complete_inflation_before_digest() {
    let reject = |_:&Vec<u8>| -> bool requires false, { false };
    let tail = streams::inflated(vec![7u8,0],1,true,3,4,1,reject);
    let short = streams::inflated(vec![7u8,0],1,true,4,4,0,reject);
    assert(tail is Err && tail->Err_0@ == "process compressed stream/length differs"@);
    assert(short is Err && short->Err_0@ == "process compressed stream/length differs"@);
    let probe = vec![7u8,0];
    assert(probe@.take(1) =~= seq![7u8]);
    let valid = streams::inflated(probe,1,true,4,4,1,
        |raw:&Vec<u8>| -> (ok:bool) requires raw@ == seq![7u8], ensures ok, { true });
    assert(valid is Ok && valid->Ok_0@ == seq![7u8]);
    let corrupt = streams::inflated(vec![0u8],0,true,3,3,0,
        |_:&Vec<u8>| -> (ok:bool) ensures !ok, { false });
    assert(corrupt is Err && corrupt->Err_0@ == "process original stream digest differs"@);
}

#[cfg(verus_keep_ghost)]
fn only_packed_overflow_retries_the_whole_process() {
    let fits = streams::retry_plain(67_108_864);
    let over = streams::retry_plain(67_108_865);
    assert(!fits && over);
    let fail = streams::finish_encoding(Err(Some("stderr".to_string())),
        || -> Result<u8,String> requires false, { Ok(0) });
    let retry = streams::finish_encoding(Err(None),
        || -> (r:Result<u8,String>) ensures r == Ok::<u8,String>(11), { Ok(11) });
    assert(fail is Err && fail->Err_0@ == "stderr"@);
    assert(retry == Ok::<u8,String>(11));
    let alias = streams::encoding_input(false,true,67_108_865);
    assert(alias is Err && alias->Err_0@ == "process stream aliases or digest differ from original bytes"@);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn sharing_requires_the_complete_retained_observation() {
    let encoding = Some("chrono-retained-process/v2");
    match streams::stream_source(encoding, Some(1), Some("d"), Some("ab")) {
        Some((d, n, p)) => {
            expect_status_text(d, "d");
            expect_status_true(n == 1);
            expect_status_text(p, "ab");
        },
        None => { panic!(); },
    }
    expect_status_true(streams::stream_source(encoding, Some(0), Some("d"), Some("ab")).is_none());
    expect_status_true(streams::stream_source(None, Some(1), Some("d"), Some("ab")).is_none());
    expect_status_true(streams::stream_source(encoding, Some(1), Some("d"), None).is_none());
    expect_status_true(streams::stream_source(encoding, Some(1), None, Some("ab")).is_none());
    expect_status_true(streams::environment_source(false, true, Some("d")).is_none());
    expect_status_true(streams::environment_source(true, false, Some("d")).is_none());
    expect_status_true(streams::environment_source(true, true, Some("d")).is_some());
    expect_status_true(streams::shared_environment(2, Some(true)) == Some(2usize));
    expect_status_true(streams::shared_environment(2, None).is_none());
    expect_status_true(streams::shared_environment(2, Some(false)).is_none());
    expect_status_true(streams::shared_stream(7, 1, "ab", Some(1), Some("ab")) == Some(7usize));
    expect_status_true(streams::shared_stream(7, 1, "ab", Some(2), Some("ab")).is_none());
    proof { reveal_strlit("ab"); reveal_strlit("ac"); }
    expect_status_true(streams::shared_stream(7, 1, "ab", Some(1), Some("ac")).is_none());
    expect_status_true(streams::retained_response(Some("warn"), encoding).is_some());
    expect_status_true(streams::retained_response(None, encoding).is_none());
    expect_status_true(streams::retained_response(Some("warn"), None).is_none());
}

#[cfg(verus_keep_ghost)]
fn request_reference_preserves_first_source_and_first_error()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    let mut entries = std::collections::BTreeMap::new();
    let key = "digest".to_string();
    let first = key.clone();
    let ghost stored = first;
    assert(entries@.dom() == Set::<String>::empty());
    streams::retain_first(&mut entries,first,|| -> (out:usize) ensures out==7, {7});
    assert(entries@.contains_key(stored) && entries@[stored]==7);
    let second = key.clone();
    assert(stored@ == second@);
    assert(exists|k:String| #[trigger] entries@.contains_key(k) && k@ == second@);
    let ghost before = entries@;
    streams::retain_first(&mut entries,second,|| -> usize requires false, {panic!();});
    assert(entries@ == before);
    assert(entries@.contains_key(stored) && entries@[stored]==7);

    let invalid = streams::reference_index(true,false,Some(None));
    assert(invalid is Err && invalid->Err_0@ == "invalid request Git environment source"@);
    let no_digest = |_: &u8| -> Result<bool,String> requires false, {panic!();};
    let conflict = streams::restore_environment(Some(Some((&7u8,false))),true,no_digest);
    assert(conflict is Err && conflict->Err_0@ == "conflicting request Git environment source"@);
    let no_read = |_: &u8| -> Result<(),String> requires false, {panic!();};
    let denied = streams::validate_reference(true,true,true,true,false,&7u8,no_read);
    assert(denied is Err && denied->Err_0@ == "Git process refers outside the admitted request"@);
    let original = streams::restore_references(7u8,
        |_:u8| -> (out:Result<u8,String>) ensures out is Err && out->Err_0@=="original environment"@,
        {Err("original environment".to_string())},
        |_:u8| -> Result<u8,String> requires false, {panic!();});
    assert(original is Err && original->Err_0@=="original environment"@);
}

#[cfg(verus_keep_ghost)]
fn opening_and_snapshot_preserve_actual_observation_before_the_first_error() {
    use policy::acquired_blobs::{complete_opening,snapshot_parse,snapshot_parsed,snapshot_parse_witness,snapshot_prefix,snapshot_external};
    let invoked = |s:u8, _:Vec<String>| -> (r:(u8,Result<u8,String>)) requires s==7,
        ensures r.0==8 && r.1 is Err && r.1->Err_0@=="original command error"@,
        {(8,Err("original command error".to_string()))};
    let observe = |s:u8| -> (out:u8) requires s==8, ensures out==9, {9};
    let check = |s:u8,_:u8| -> (out:Result<u8,String>) requires false,
        ensures out is Ok ==> out->Ok_0==s, {panic!();};
    let refused = complete_opening(7u8,vec![],invoked,observe,check);
    assert(refused is Err && refused->Err_0@=="original command error"@);
    let parse = |_:&str| -> (out:Result<u8,String>) ensures out is Err && out->Err_0@=="bad original row"@,
        {Err("bad original row".to_string())};
    let metadata = "bad\ntail";
    let split = scope_text::ascii_split_head(metadata,10);
    let mut objects = vec![7u8];
    let parsed = snapshot_parse(metadata,1,&mut objects,parse);
    proof {
        reveal(snapshot_parsed);
        reveal(snapshot_parse_witness);
        reveal(snapshot_prefix);
        let original = scope_text::ascii_split_records(metadata.spec_bytes(),10,true);
        let values = objects@.skip(1);
        let (rows, failed) = choose|witness:(Seq<&str>,Option<&str>)|
            #[trigger] snapshot_parse_witness(original,1,values,parse,parsed,witness);
        assert(rows.len()==0) by {
            if rows.len()>0 {
                assert(parse.ensures((rows[0],),Ok::<u8,String>(values[0])));
            }
        }
        reveal_with_fuel(scope_text::ascii_split_records,1);
        assert(original == seq![split.0.spec_bytes()] + match split.1 {
            Some(tail) => scope_text::ascii_split_records(tail.spec_bytes(),10,true),
            None => seq![],
        });
        assert(original.len()>0);
        assert(failed is Some);
        assert(parse.ensures((failed->Some_0,),Err::<u8,String>(parsed->Err_0)));
        assert(objects@.len() == 1);
        assert(parsed is Err);
        assert(parsed->Err_0@=="bad original row"@);
    }
    let no_scratch = |_:u8| -> Result<u8,String> requires false, {panic!();};
    let fail = snapshot_external(7u8,
        |_:u8| -> (out:Result<u8,String>) ensures out is Err && out->Err_0@=="inline failure"@,
        {Err("inline failure".to_string())},1,no_scratch);
    assert(fail is Err && fail->Err_0@=="inline failure"@);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn judge_delivery_keeps_admitted_outputs_and_the_first_error() {
    let evaluator = |limits: u8, input: u8, outputs: &u8| -> (out: Result<u8, String>)
        ensures if limits == 7 && input == 11 && *outputs == 3 { out == Ok::<u8, String>(41) }
            else { out matches Err(error) && error@ == "evaluation"@ },
    {
        if limits == 7 && input == 11 && *outputs == 3 { Ok(41) } else { Err("evaluation".to_string()) }
    };
    let unavailable = policy::prepared_decision(Err("transport".to_string()), "run", evaluator);
    expect_status_true(unavailable.0.is_none());
    match unavailable.1 { Err(e) => expect_status_text(&e, "transport"), Ok(_) => { panic!(); } }
    proof { reveal_strlit("other"); reveal_strlit("run"); }
    let other = "other".to_string();
    assert(other@ == "other"@);
    assert(other@.len() == 5);
    assert("run"@.len() == 3);
    assert(other@ != "run"@);
    let mismatch: Result<(u8, String, u8, Result<u8, String>), String> = Ok((7, other, 3, Err("input".to_string())));
    let rejected = policy::prepared_decision(mismatch, "run", evaluator);
    expect_status_true(rejected.0.is_none());
    match rejected.1 { Err(e) => expect_status_text(&e, "E_PROTOCOL: prepared input identity"), Ok(_) => { panic!(); } }
    let input = policy::prepared_decision(Ok((7, "run".to_string(), 3, Err("input".to_string()))), "run", evaluator);
    expect_status_true(input.0 == Some(3));
    match input.1 { Err(e) => expect_status_text(&e, "input"), Ok(_) => { panic!(); } }
    let failed = policy::prepared_decision(Ok((7, "run".to_string(), 3, Ok(10))), "run", evaluator);
    expect_status_true(failed.0 == Some(3));
    match failed.1 { Err(e) => expect_status_text(&e, "evaluation"), Ok(_) => { panic!(); } }
    let success = policy::prepared_decision(Ok((7, "run".to_string(), 3, Ok(11))), "run", evaluator);
    expect_status_true(success.0 == Some(3));
    match success.1 { Ok(value) => expect_status_true(value == 41), Err(_) => { panic!(); } }
    let duplicate = |value: &u8| -> (out: bool) ensures out == (*value == 3), { *value == 3 };
    match policy::admit_decision(Err("decode".to_string()), duplicate) {
        Err(e) => expect_status_text(&e, "decode"), Ok(_) => { panic!(); },
    }
    match policy::admit_decision(Ok(3), duplicate) {
        Err(e) => expect_status_text(&e, "E_PROTOCOL: duplicate judge output"), Ok(_) => { panic!(); },
    }
    match policy::admit_decision(Ok(4), duplicate) {
        Ok(value) => expect_status_true(value == 4), Err(_) => { panic!(); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn retained_response_findings_keep_the_original_error_stage() {
    let errors = [finding("error")];
    let warnings = [finding("warning")];
    proof {
        reveal_strlit("warning"); reveal_strlit("error");
        assert("error"@.len() == 5 && "warning"@.len() == 7);
        known_levels(errors@, seq!["error"@]);
        known_levels(warnings@, seq!["warning"@]);
    }
    expect_status_true(policy::retained_finding_levels(&WireStatus::Pass, &[]));
    expect_status_true(!policy::retained_finding_levels(&WireStatus::Warn, &[]));
    expect_status_true(!policy::retained_finding_levels(&WireStatus::Pass, &warnings));
    expect_status_true(policy::retained_finding_levels(&WireStatus::Warn, &warnings));
    expect_status_true(!policy::retained_finding_levels(&WireStatus::Fail, &errors));
    expect_status_true(policy::retained_finding_levels(&WireStatus::Fail, &[]));
    expect_status_true(policy::retained_finding_levels(&WireStatus::Error, &warnings));
}


#[cfg_attr(not(verus_keep_ghost), test)]
fn retained_process_checks_keep_the_observed_result_and_original_digest_error() {
    let yes = || -> (out: bool) ensures out, { true };
    let no = || -> (out: bool) ensures !out, { false };
    let accepted = || -> (out: Result<bool, String>) ensures out == Ok::<bool, String>(true), { Ok(true) };
    let different = || -> (out: Result<bool, String>) ensures out == Ok::<bool, String>(false), { Ok(false) };
    let error = || -> (out: Result<bool, String>) ensures out matches Err(message) && message@ == "encoding error"@, {
        Err("encoding error".to_string())
    };
    let valid = policy::retained_process_matches(0, false, yes, yes, accepted);
    let exit = policy::retained_process_matches(7, false, yes, yes, error);
    let failure = policy::retained_process_matches(0, true, yes, yes, error);
    let digest = policy::retained_process_matches(0, false, no, yes, error);
    let text = policy::retained_process_matches(0, false, yes, no, error);
    let environment = policy::retained_process_matches(0, false, yes, yes, different);
    let original = policy::retained_process_matches(0, false, yes, yes, error);
    expect_status_true(matches!(valid, Ok(true)));
    expect_status_true(matches!(exit, Ok(false)));
    expect_status_true(matches!(failure, Ok(false)));
    expect_status_true(matches!(digest, Ok(false)));
    expect_status_true(matches!(text, Ok(false)));
    expect_status_true(matches!(environment, Ok(false)));
    match original {
        Err(message) => expect_status_true(scope_text::equal_text(message.as_str(), "encoding error")),
        Ok(_) => { panic!(); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn cloning_the_actual_report_result_preserves_every_field() {
    let original = policy::CheckResult {
        id: "build".to_string(), status: Status::Blocked,
        cause: "original report".to_string(), exit_code: Some(-7),
    };
    let cloned = original.clone();
    expect_status_true(scope_text::equal_text(cloned.id.as_str(), "build"));
    expect_status_true(matches!(cloned.status, Status::Blocked));
    expect_status_true(cloned.exit_code == Some(-7i32));
    expect_status_true(scope_text::equal_text(cloned.cause.as_str(), "original report"));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn fixed_source_read_selects_only_the_eligible_path_and_preserves_inputs() {
    let batched = policy::fixed_source_read::select_fixed_source_read(
        true, (7u8, 9u8),
        |_input: (u8, u8)| -> (u8, u8) requires false, { panic!(); },
        |input: (u8, u8)| -> (out: (u8, u8)) ensures out == input, { input },
    );
    expect_status_true(batched.0 == 7 && batched.1 == 9);
    let fallback = policy::fixed_source_read::select_fixed_source_read(
        false, (3u8, 5u8),
        |input: (u8, u8)| -> (out: (u8, u8)) ensures out == input, { input },
        |_input: (u8, u8)| -> (u8, u8) requires false, { panic!(); },
    );
    expect_status_true(fallback.0 == 3 && fallback.1 == 5);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn admission_errors_and_batch_positions_survive_delivery() {
    use policy::fixed_source_read::{read_admitted, blob_payloads};
    let denied = read_admitted("../x", Err("invalid".to_string()),
        |_: &str| -> Result<Vec<u8>, String> requires false, { panic!(); });
    match denied {
        Err(e) => expect_status_text(e.as_str(), "invalid"),
        Ok(_) => { panic!(); },
    }
    let failed = read_admitted("source", Ok(()),
        |p: &str| -> (r: Result<Vec<u8>, String>)
            ensures r is Err && r->Err_0@ == p@,
        { Err(p.to_string()) });
    match failed {
        Err(e) => expect_status_text(e.as_str(), "source"),
        Ok(_) => { panic!(); },
    }
    let raw = blob_payloads(vec![
        ("a".to_string(), vec![0u8, 255]), ("b".to_string(), Vec::new()),
        ("a".to_string(), vec![0u8, 255]),
    ]);
    expect_status_true(raw.len() == 3);
    expect_status_true(raw[0].len() == 2 && raw[0][0] == 0 && raw[0][1] == 255);
    expect_status_true(raw[1].is_empty());
    expect_status_true(raw[2].len() == 2 && raw[2][0] == 0 && raw[2][1] == 255);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn sequential_reads_stop_at_the_first_unavailable_path() {
    use policy::fixed_source_read::read_each;
    let paths = vec!["ok".to_string(), String::new(), "later".to_string()];
    let read = |path: &String| -> (r: Result<Vec<u8>, String>)
        ensures if path@ == "ok"@ { r is Ok }
            else { r is Err && r->Err_0@ == path@ },
    {
        if scope_text::equal_text(path.as_str(), "ok") { Ok(vec![19u8]) }
        else { Err(path.clone()) }
    };
    let inputs = paths.as_slice();
    let out = read_each(inputs, read);
    proof {
        reveal_strlit("ok");
        assert(paths@[1]@.len() == 0);
        assert(paths@[1]@ != "ok"@);
        if out is Ok {
            assert(read.ensures((&paths@[1],), Ok::<Vec<u8>, String>(out->Ok_0@[1])));
            assert(false);
        }
        let e = out->Err_0;
        let prior = choose|prefix: Seq<Vec<u8>>| #[trigger]
            policy::fixed_source_read::first_read_error(inputs, read, prefix, e);
        if prior.len() > 1 {
            assert(read.ensures((&paths@[1],), Ok::<Vec<u8>, String>(prior[1])));
            assert(paths@[1]@ == "ok"@);
            assert(false);
        }
        assert(prior.len() == 1);
        assert(e@ == paths@[1]@);
    }
    match out {
        Err(e) => expect_status_true(e.is_empty()),
        Ok(_) => { panic!(); },
    }
}

#[cfg(verus_keep_ghost)]
fn receipt_offsets_distinguish_empty_payloads_from_the_delimiter() {
    use policy::acquired_blobs::{append_group, shown_blob, group_prefix, RegistryBlob};
    let paths = vec!["first".to_string(), "empty".to_string(), "last".to_string()];
    let stream: &[u8] = &[72,10,72,42,10];
    let first = shown_blob(&paths[0], 5, vec![255u8,0]);
    let prior = vec![first];
    let decode = |i:usize, o:usize| -> (r:Result<(usize,usize),&'static str>)
        ensures r == (if i == 1 && o == 0 { Ok((1usize,1usize)) }
            else if i == 2 && o == 2 { Ok((3usize,4usize)) }
            else { Err("wrong offset") }),
    {
        if i == 1 && o == 0 { Ok((1,1)) }
        else if i == 2 && o == 2 { Ok((3,4)) }
        else { Err("wrong offset") }
    };
    let out = append_group(paths.as_slice(), 3, 9, stream, prior, decode);
    proof {
        if out is Err {
            let e = out->Err_0;
            let (rows, offsets) = choose|rows:Seq<RegistryBlob>, offsets:Seq<usize>|
                #[trigger] group_prefix(paths@,9,stream@,prior@,rows,offsets,decode)
                && rows.len() <= 3 && (if rows.len() < 3 {
                    decode.ensures((rows.len() as usize,offsets.last()),Err(e))
                } else { offsets.last() != stream.len() && e == "trailing batch blob output" });
            assert(rows.len() > 1);
            assert(rows[1].coordinates() == (9usize,1usize,1usize));
            assert(offsets[1] == 2);
            assert(rows.len() > 2);
            assert(rows[2].coordinates() == (9usize,3usize,4usize));
            assert(offsets[2] == 5);
            assert(false);
        }
        let rows = out->Ok_0@;
        let offsets = choose|offsets:Seq<usize>|
            #[trigger] group_prefix(paths@,9,stream@,prior@,rows,offsets,decode)
            && offsets.last() == stream.len();
        assert(rows.take(1)[0] == rows[0]);
        assert(rows[0].coordinates() == (5usize,0usize,2usize));
        assert(rows[0].payload() =~= seq![255u8,0u8]);
        assert(rows[1].coordinates() == (9usize,1usize,1usize));
        assert(rows[1].name() == "empty"@ && rows[1].payload().len() == 0);
        assert(offsets[1] == 2);
        assert(rows[2].coordinates() == (9usize,3usize,4usize));
        assert(rows[2].name() == "last"@);
        assert(rows[2].payload() =~= seq![42u8]);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn acquired_source_bytes_preserve_order_duplicates_empty_and_missing_paths() {
    let mut bytes: std::collections::BTreeMap<String, Vec<u8>> = std::collections::BTreeMap::new();
    bytes.insert("root".to_string(), vec![0u8, 255u8, 10u8]);
    bytes.insert("other".to_string(), Vec::new());
    let paths = vec!["root".to_string(), "other".to_string(), "root".to_string()];
    let rows = policy::ordered_acquired_blobs(paths.as_slice(), &bytes).unwrap();
    expect_status_true(rows.len() == 3);
    expect_status_text(rows[0].0.as_str(), "root");
    expect_status_text(rows[1].0.as_str(), "other");
    expect_status_text(rows[2].0.as_str(), "root");
    expect_status_true(scope_text::equal_bytes(rows[0].1.as_slice(), &[0u8, 255u8, 10u8]));
    expect_status_true(rows[1].1.len() == 0);
    expect_status_true(scope_text::equal_bytes(rows[2].1.as_slice(), &[0u8, 255u8, 10u8]));
    let empty: Vec<String> = Vec::new();
    let rows = policy::ordered_acquired_blobs(empty.as_slice(), &bytes).unwrap();
    expect_status_true(rows.len() == 0);
    let missing = vec!["missing".to_string()];
    proof { reveal_strlit("root"); reveal_strlit("other"); reveal_strlit("missing"); }
    let rejected = policy::ordered_acquired_blobs(missing.as_slice(), &bytes);
    expect_status_true(rejected.is_none());
}

struct ExportFixture {
    trace: Vec<u8>,
    valid: bool,
    failure: u8,
    later: u8,
    failure_file: usize,
    error: String,
    empty: bool,
    empty_first: bool,
    symbolic: bool,
    current: String,
    paths: Vec<String>,
    prefetched: Vec<String>,
}

spec fn export_fx_texts(values: Seq<String>) -> Seq<Seq<char>> {
    values.map(|i: int, value: String| value@)
}

spec fn export_fx_fixed(after: ExportFixture, before: ExportFixture) -> bool {
    after.failure == before.failure && after.later == before.later
        && after.failure_file == before.failure_file && after.empty_first == before.empty_first
        && after.error@ == before.error@ && after.empty == before.empty
        && after.symbolic == before.symbolic
}

spec fn export_fx_kept(after: ExportFixture, before: ExportFixture) -> bool {
    export_fx_fixed(after, before) && after.current@ == before.current@
        && after.paths@.len() == before.paths@.len()
        && after.prefetched@.len() == before.prefetched@.len()
        && export_fx_texts(after.paths@) == export_fx_texts(before.paths@)
        && export_fx_texts(after.prefetched@) == export_fx_texts(before.prefetched@)
}

spec fn export_fx_bytes(empty: bool, symbolic: bool) -> Seq<u8> {
    if empty { seq![] } else if symbolic { seq![116u8, 97, 114, 103, 101, 116, 0, 10] }
    else { seq![0u8, 255, 10, 0] }
}

spec fn export_fx_failure(state: ExportFixture, phase: u8) -> bool {
    (state.failure == phase || state.later == phase)
        && (state.failure_file == 0 || state.paths@.len() == state.failure_file)
}

spec fn export_fx_empty(state: ExportFixture) -> bool {
    state.empty || (state.empty_first && state.paths@.len() == 1)
}

fn export_fx_is_empty(state: &ExportFixture) -> (out: bool)
    ensures out == export_fx_empty(*state),
{ state.empty || (state.empty_first && state.paths.len() == 1) }

fn export_fx_payload(empty: bool, symbolic: bool) -> (out: Vec<u8>)
    ensures out@ == export_fx_bytes(empty, symbolic),
{
    if empty { Vec::new() } else if symbolic { vec![116u8, 97, 114, 103, 101, 116, 0, 10] }
    else { vec![0u8, 255, 10, 0] }
}

fn export_fx_initial(failure: u8, later: u8, error: &str, empty: bool, symbolic: bool)
    -> (out: ExportFixture)
    ensures out.trace@ == Seq::<u8>::empty(), out.valid, out.failure == failure,
        out.later == later, out.error@ == error@, out.empty == empty, out.symbolic == symbolic,
        out.failure_file == 0, !out.empty_first,
        out.paths@.len() == 0, out.prefetched@.len() == 0, out.current@ == ""@,
{
    ExportFixture { trace: Vec::new(), valid: true, failure, later, error: error.to_owned(),
        failure_file: 0, empty, empty_first: false, symbolic,
        current: "".to_owned(), paths: Vec::new(), prefetched: Vec::new() }
}

fn export_fx_step(mut state: ExportFixture, phase: u8, valid: bool)
    -> (out: (ExportFixture, bool))
    ensures export_fx_kept(out.0, state), out.0.trace@ == state.trace@.push(phase),
        out.0.valid == (state.valid && valid),
        out.1 == export_fx_failure(state, phase),
{
    let failed = (state.failure == phase || state.later == phase)
        && (state.failure_file == 0 || state.paths.len() == state.failure_file);
    state.valid = state.valid && valid;
    state.trace.push(phase);
    (state, failed)
}

fn export_fx_locate(state: ExportFixture, path: &String)
    -> (out: (ExportFixture, Result<String, String>))
    ensures export_fx_fixed(out.0, state), out.0.valid == state.valid,
        out.0.trace@ == state.trace@.push(1u8), out.0.current@ == path@,
        export_fx_texts(out.0.paths@) == export_fx_texts(state.paths@).push(path@),
        out.0.paths@.len() == state.paths@.len() + 1,
        export_fx_texts(out.0.prefetched@) == export_fx_texts(state.prefetched@),
        out.0.prefetched@.len() == state.prefetched@.len(),
        match out.1 {
            Err(error) => export_fx_failure(state, 1) && error@ == state.error@,
            Ok(actual) => !export_fx_failure(state, 1) && actual@ == path@,
        },
{
    let (mut state, failed) = export_fx_step(state, 1, true);
    state.current = path.clone();
    state.paths.push(path.clone());
    let result = if failed { Err(state.error.clone()) } else { Ok(path.clone()) };
    (state, result)
}

fn export_fx_parent(state: ExportFixture, path: &String)
    -> (out: (ExportFixture, Option<String>))
    ensures export_fx_kept(out.0, state), out.0.trace@ == state.trace@.push(2u8),
        out.0.valid == (state.valid && path@ == state.current@),
        match out.1 {
            None => export_fx_failure(state, 2),
            Some(actual) => !export_fx_failure(state, 2) && actual@ == path@,
        },
{
    let valid = scope_text::equal_text(path.as_str(), state.current.as_str());
    let (state, failed) = export_fx_step(state, 2, valid);
    (state, if failed { None } else { Some(path.clone()) })
}

fn export_fx_create(state: ExportFixture, path: String)
    -> (out: (ExportFixture, Result<(), String>))
    ensures export_fx_kept(out.0, state), out.0.trace@ == state.trace@.push(3u8),
        out.0.valid == (state.valid && (path@ == state.current@)),
        match out.1 {
            Err(error) => export_fx_failure(state, 3) && error@ == state.error@,
            Ok(()) => !export_fx_failure(state, 3),
        },
{
    let valid = scope_text::equal_text(path.as_str(), state.current.as_str());
    let (state, failed) = export_fx_step(state, 3, valid);
    let result = if failed { Err(state.error.clone()) } else { Ok(()) };
    (state, result)
}

fn export_fx_write(state: ExportFixture, path: &String, bytes: Vec<u8>)
    -> (out: (ExportFixture, Result<(), String>))
    ensures export_fx_kept(out.0, state), out.0.trace@ == state.trace@.push(7u8),
        out.0.valid == (state.valid && (path@ == state.current@ && bytes@ == export_fx_bytes(export_fx_empty(state), state.symbolic) && !state.symbolic)),
        match out.1 {
            Err(error) => export_fx_failure(state, 7) && error@ == state.error@,
            Ok(()) => !export_fx_failure(state, 7),
        },
{
    let valid = scope_text::equal_text(path.as_str(), state.current.as_str())
        && scope_text::equal_bytes(bytes.as_slice(), export_fx_payload(export_fx_is_empty(&state), state.symbolic).as_slice())
        && !state.symbolic;
    let (state, failed) = export_fx_step(state, 7, valid);
    let result = if failed { Err(state.error.clone()) } else { Ok(()) };
    (state, result)
}

fn export_fx_link(state: ExportFixture, path: &String, text: String)
    -> (out: (ExportFixture, Result<(), String>))
    ensures export_fx_kept(out.0, state), out.0.trace@ == state.trace@.push(6u8),
        out.0.valid == (state.valid && (path@ == state.current@ && state.symbolic
            && text@ == (if export_fx_empty(state) { ""@ } else { "target\0\n"@ }))),
        match out.1 {
            Err(error) => export_fx_failure(state, 6) && error@ == state.error@,
            Ok(()) => !export_fx_failure(state, 6),
        },
{
    let valid = scope_text::equal_text(path.as_str(), state.current.as_str()) && state.symbolic
        && scope_text::equal_text(text.as_str(), if export_fx_is_empty(&state) { "" } else { "target\0\n" });
    let (state, failed) = export_fx_step(state, 6, valid);
    let result = if failed { Err(state.error.clone()) } else { Ok(()) };
    (state, result)
}

fn export_fx_permissions(state: ExportFixture, path: &String, readonly: bool)
    -> (out: (ExportFixture, Result<(), String>))
    ensures export_fx_kept(out.0, state), out.0.trace@ == state.trace@.push(10u8),
        out.0.valid == (state.valid && (path@ == state.current@ && readonly)),
        match out.1 {
            Err(error) => export_fx_failure(state, 10) && error@ == state.error@,
            Ok(()) => !export_fx_failure(state, 10),
        },
{
    let valid = scope_text::equal_text(path.as_str(), state.current.as_str()) && readonly;
    let (state, failed) = export_fx_step(state, 10, valid);
    let result = if failed { Err(state.error.clone()) } else { Ok(()) };
    (state, result)
}

fn export_fx_read(state: ExportFixture, path: &String)
    -> (out: (ExportFixture, Result<Vec<u8>, String>))
    ensures export_fx_kept(out.0, state), out.0.trace@ == state.trace@.push(4u8),
        out.0.valid == (state.valid && path@ == state.current@),
        match out.1 {
            Err(error) => export_fx_failure(state, 4) && error@ == state.error@,
            Ok(bytes) => !export_fx_failure(state, 4)
                && bytes@ == export_fx_bytes(export_fx_empty(state), state.symbolic),
        },
{
    let valid = scope_text::equal_text(path.as_str(), state.current.as_str());
    let (state, failed) = export_fx_step(state, 4, valid);
    let result = if failed { Err(state.error.clone()) }
        else { Ok(export_fx_payload(export_fx_is_empty(&state), state.symbolic)) };
    (state, result)
}

fn export_fx_decode(state: ExportFixture, bytes: Vec<u8>)
    -> (out: (ExportFixture, Result<String, String>))
    ensures export_fx_kept(out.0, state), out.0.trace@ == state.trace@.push(5u8),
        out.0.valid == (state.valid && state.symbolic && bytes@ == export_fx_bytes(export_fx_empty(state), state.symbolic)),
        match out.1 {
            Err(error) => export_fx_failure(state, 5) && error@ == state.error@,
            Ok(text) => !export_fx_failure(state, 5)
                && text@ == (if export_fx_empty(state) { ""@ } else { "target\0\n"@ }),
        },
{
    let valid = state.symbolic && scope_text::equal_bytes(bytes.as_slice(),
        export_fx_payload(export_fx_is_empty(&state), state.symbolic).as_slice());
    let (state, failed) = export_fx_step(state, 5, valid);
    let result = if failed { Err(state.error.clone()) }
        else { Ok(if export_fx_is_empty(&state) { "".to_owned() } else { "target\0\n".to_owned() }) };
    (state, result)
}

fn export_fx_metadata(state: ExportFixture, path: &String)
    -> (out: (ExportFixture, Result<bool, String>))
    ensures export_fx_kept(out.0, state), out.0.trace@ == state.trace@.push(8u8),
        out.0.valid == (state.valid && path@ == state.current@),
        match out.1 {
            Err(error) => export_fx_failure(state, 8) && error@ == state.error@,
            Ok(readonly) => !export_fx_failure(state, 8) && !readonly,
        },
{
    let valid = scope_text::equal_text(path.as_str(), state.current.as_str());
    let (state, failed) = export_fx_step(state, 8, valid);
    let result = if failed { Err(state.error.clone()) } else { Ok(false) };
    (state, result)
}

fn export_fx_readonly(state: ExportFixture, old: bool, readonly: bool)
    -> (out: (ExportFixture, bool))
    ensures export_fx_kept(out.0, state), out.0.trace@ == state.trace@.push(9u8),
        out.0.valid == (state.valid && !old && readonly), out.1 == readonly,
{
    let (state, _) = export_fx_step(state, 9, !old && readonly);
    (state, readonly)
}

fn export_fx_prefetch(state: ExportFixture, paths: &Vec<String>)
    -> (out: (ExportFixture, Result<(), String>))
    ensures export_fx_fixed(out.0, state), out.0.trace@ == state.trace@.push(11u8),
        out.0.valid == state.valid, out.0.current@ == state.current@,
        export_fx_texts(out.0.paths@) == export_fx_texts(state.paths@),
        out.0.paths@.len() == state.paths@.len(),
        export_fx_texts(out.0.prefetched@) == export_fx_texts(paths@),
        out.0.prefetched@.len() == paths@.len(),
        match out.1 {
            Err(error) => export_fx_failure(state, 11) && error@ == state.error@,
            Ok(()) => !export_fx_failure(state, 11),
        },
{
    let (mut state, failed) = export_fx_step(state, 11, true);
    state.prefetched = paths.clone();
    let result = if failed { Err(state.error.clone()) } else { Ok(()) };
    (state, result)
}

fn export_expect_total(state: &ExportFixture, result: &Result<u64, String>,
    trace: &[u8], error: Option<&str>, total: u64)
    requires state.valid, state.trace@ =~= trace@,
        match (result, error) {
            (Ok(actual), None) => *actual == total,
            (Err(actual), Some(expected)) => actual@ == expected@,
            _ => false,
        },
{
    expect_status_true(state.valid);
    expect_status_true(scope_text::equal_bytes(state.trace.as_slice(), trace));
    match (result, error) {
        (Ok(actual), None) => { expect_status_true(*actual == total); },
        (Err(actual), Some(expected)) => {
            expect_status_true(scope_text::equal_text(actual.as_str(), expected));
        },
        _ => { panic!("unexpected snapshot result"); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn snapshot_bytes_zero_exact_limit_and_overflow_priority() {
    match export::byte_total(0, 0, 0) { Ok(value) => expect_status_true(value == 0), Err(_) => { panic!("zero"); } }
    match export::byte_total(3, 4, 7) { Ok(value) => expect_status_true(value == 7), Err(_) => { panic!("exact"); } }
    match export::byte_total(u64::MAX, 0, u64::MAX) {
        Ok(value) => expect_status_true(value == u64::MAX), Err(_) => { panic!("maximum"); },
    }
    match export::byte_total(3, 4, 6) {
        Err(error) => expect_status_true(scope_text::equal_text(error.as_str(),
            "snapshot output byte capacity exceeded before writing")),
        Ok(_) => { panic!("capacity"); },
    }
    match export::byte_total(u64::MAX, 1, 0) {
        Err(error) => expect_status_true(scope_text::equal_text(error.as_str(), "snapshot byte accounting overflow")),
        Ok(_) => { panic!("overflow"); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn snapshot_file_preserves_binary_bytes_full_path_and_readonly_order() {
    proof {
        reveal(export::file_result); reveal(export::parent_result); reveal(export::read_result);
        reveal(export::payload_result); reveal(export::regular_result);
        reveal(export::symbolic_result); reveal(export::counted);
        reveal(export_fx_kept); reveal(export_fx_fixed); reveal(export_fx_bytes); reveal(export_fx_texts);
        reveal(export_fx_failure); reveal(export_fx_empty);
    }
    let path = "path café\0\n".to_owned();
    let kind = "blob".to_owned();
    let mode = "100755".to_owned();
    proof {
        reveal_strlit("100755"); reveal_strlit("120000");
        assert(mode@[1] != "120000"@[1]);
    }
    let state = export_fx_initial(0, 0, "", false, false);
    let ghost initial = state;
    let io = export::SnapshotExportIo {
        prefetch: export_fx_prefetch, locate: export_fx_locate, parent: export_fx_parent,
        create_parent: export_fx_create, read: export_fx_read, decode: export_fx_decode,
        symlink: export_fx_link, write: export_fx_write, metadata: export_fx_metadata,
        readonly: export_fx_readonly, permissions: export_fx_permissions,
    };
    let out = export::file(state, &path, &kind, &mode, 4, 8, true, &io);
    proof {
        assert(export::file_result(initial, &path, &kind, &mode, 4, 8, true, &io, out));
    }
    export_expect_total(&out.0, &out.1, &[1u8, 2, 3, 4, 7, 8, 9, 10], None, 8);
    proof {
        assert(export_fx_texts(initial.paths@) =~= Seq::<Seq<char>>::empty());
        assert(export_fx_texts(out.0.paths@) =~= seq![path@]);
        assert(export_fx_texts(out.0.paths@).len() == out.0.paths@.len());
        assert(export_fx_texts(out.0.paths@)[0] == out.0.paths@[0]@);
    }
    expect_status_true(out.0.paths.len() == 1);
    expect_status_true(scope_text::equal_text(out.0.paths[0].as_str(), path.as_str()));
}

fn snapshot_regular_first_error(phase: u8, error: &str)
    requires phase == 1 || phase == 2 || phase == 3 || phase == 4
        || phase == 7 || phase == 8 || phase == 10,
{
    proof {
        reveal(export::file_result); reveal(export::parent_result); reveal(export::read_result);
        reveal(export::payload_result); reveal(export::regular_result);
        reveal(export::symbolic_result); reveal(export::counted);
        reveal(export_fx_kept); reveal(export_fx_fixed); reveal(export_fx_bytes); reveal(export_fx_texts);
        reveal(export_fx_failure); reveal(export_fx_empty);
    }
    let path = "path café\0\n".to_owned();
    let kind = "blob".to_owned();
    let mode = "100644".to_owned();
    proof {
        reveal_strlit("100644"); reveal_strlit("120000");
        assert(mode@[1] != "120000"@[1]);
    }
    let state = export_fx_initial(phase, 10, error, false, false);
    let ghost initial = state;
    let io = export::SnapshotExportIo {
        prefetch: export_fx_prefetch, locate: export_fx_locate, parent: export_fx_parent,
        create_parent: export_fx_create, read: export_fx_read, decode: export_fx_decode,
        symlink: export_fx_link, write: export_fx_write, metadata: export_fx_metadata,
        readonly: export_fx_readonly, permissions: export_fx_permissions,
    };
    let out = export::file(state, &path, &kind, &mode, 0, 4, true, &io);
    proof {
        assert(export::file_result(initial, &path, &kind, &mode, 0, 4, true, &io, out));
    }
    match phase {
        1 => export_expect_total(&out.0, &out.1, &[1u8], Some(error), 0),
        2 => export_expect_total(&out.0, &out.1, &[1u8, 2], Some("snapshot parent"), 0),
        3 => export_expect_total(&out.0, &out.1, &[1u8, 2, 3], Some(error), 0),
        4 => export_expect_total(&out.0, &out.1, &[1u8, 2, 3, 4], Some(error), 0),
        7 => export_expect_total(&out.0, &out.1, &[1u8, 2, 3, 4, 7], Some(error), 0),
        8 => export_expect_total(&out.0, &out.1, &[1u8, 2, 3, 4, 7, 8], Some(error), 0),
        _ => export_expect_total(&out.0, &out.1, &[1u8, 2, 3, 4, 7, 8, 9, 10], Some(error), 0),
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn snapshot_each_regular_error_stops_and_keeps_empty_or_full_original_error() {
    snapshot_regular_first_error(1, "");
    snapshot_regular_first_error(2, "ignored original");
    snapshot_regular_first_error(3, "目录 é\0原错\n");
    snapshot_regular_first_error(4, "读取 é\0原错\n");
    snapshot_regular_first_error(7, "写入 é\0原错\n");
    snapshot_regular_first_error(8, "metadata é\0原错\n");
    snapshot_regular_first_error(10, "permissions é\0原错\n");
}

fn snapshot_regular_capacity(empty: bool, previous: u64, limit: u64)
    requires empty ==> previous == 0 && limit == 0,
        !empty ==> ((previous == 0 && limit == 0) || (previous == 7 && limit == 10)
            || (previous == u64::MAX && limit == 0)),
{
    proof {
        reveal(export::file_result); reveal(export::parent_result); reveal(export::read_result);
        reveal(export::payload_result); reveal(export::regular_result);
        reveal(export::symbolic_result); reveal(export::counted);
        reveal(export_fx_kept); reveal(export_fx_fixed); reveal(export_fx_bytes); reveal(export_fx_texts);
        reveal(export_fx_failure); reveal(export_fx_empty);
    }
    let path = "容量/é".to_owned();
    let kind = "blob".to_owned();
    let mode = "100644".to_owned();
    proof {
        reveal_strlit("100644"); reveal_strlit("120000");
        assert(mode@[1] != "120000"@[1]);
    }
    let state = export_fx_initial(0, 0, "", empty, false);
    let ghost initial = state;
    let io = export::SnapshotExportIo {
        prefetch: export_fx_prefetch, locate: export_fx_locate, parent: export_fx_parent,
        create_parent: export_fx_create, read: export_fx_read, decode: export_fx_decode,
        symlink: export_fx_link, write: export_fx_write, metadata: export_fx_metadata,
        readonly: export_fx_readonly, permissions: export_fx_permissions,
    };
    let out = export::file(state, &path, &kind, &mode, previous, limit, true, &io);
    proof {
        assert(export::file_result(initial, &path, &kind, &mode, previous, limit, true, &io, out));
    }
    if empty {
        export_expect_total(&out.0, &out.1, &[1u8, 2, 3, 4, 7, 8, 9, 10], None, 0);
    } else if previous == u64::MAX {
        export_expect_total(&out.0, &out.1, &[1u8, 2, 3, 4],
            Some("snapshot byte accounting overflow"), 0);
    } else {
        export_expect_total(&out.0, &out.1, &[1u8, 2, 3, 4],
            Some("snapshot output byte capacity exceeded before writing"), 0);
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn snapshot_capacity_is_checked_after_reading_and_before_any_write() {
    snapshot_regular_capacity(true, 0, 0);
    snapshot_regular_capacity(false, 0, 0);
    snapshot_regular_capacity(false, 7, 10);
    snapshot_regular_capacity(false, u64::MAX, 0);
}

fn snapshot_symbolic_case(phase: u8, supported: bool)
    requires phase == 0 || phase == 5 || phase == 6,
{
    proof {
        reveal(export::file_result); reveal(export::parent_result); reveal(export::read_result);
        reveal(export::payload_result); reveal(export::regular_result);
        reveal(export::symbolic_result); reveal(export::counted);
        reveal(export_fx_kept); reveal(export_fx_fixed); reveal(export_fx_bytes); reveal(export_fx_texts);
        reveal(export_fx_failure); reveal(export_fx_empty);
    }
    let path = "alias café\0\n".to_owned();
    let kind = "blob".to_owned();
    let mode = "120000".to_owned();
    let out = export::file(export_fx_initial(phase, if phase == 5 { 6 } else { 0 },
        "symlink é\0原错\n", false, true), &path, &kind, &mode, 0, 8, supported, &export::SnapshotExportIo {
        prefetch: export_fx_prefetch, locate: export_fx_locate, parent: export_fx_parent,
        create_parent: export_fx_create, read: export_fx_read, decode: export_fx_decode,
        symlink: export_fx_link, write: export_fx_write, metadata: export_fx_metadata,
        readonly: export_fx_readonly, permissions: export_fx_permissions,
    });
    if !supported {
        export_expect_total(&out.0, &out.1, &[1u8, 2, 3, 4],
            Some("E_INPUT_UNSUPPORTED: symlink snapshot"), 0);
    } else if phase == 5 {
        export_expect_total(&out.0, &out.1, &[1u8, 2, 3, 4, 5], Some("symlink é\0原错\n"), 0);
    } else if phase == 6 {
        export_expect_total(&out.0, &out.1, &[1u8, 2, 3, 4, 5, 6], Some("symlink é\0原错\n"), 0);
    } else {
        export_expect_total(&out.0, &out.1, &[1u8, 2, 3, 4, 5, 6], None, 8);
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn snapshot_symbolic_platform_decode_and_link_keep_original_precedence() {
    snapshot_symbolic_case(0, true);
    snapshot_symbolic_case(5, true);
    snapshot_symbolic_case(6, true);
    snapshot_symbolic_case(5, false);
}

fn snapshot_kind_or_mode(kind: &str, mode: &str)
    requires kind@ != "blob"@ || mode@ != "120000"@,
{
    proof {
        reveal(export::file_result); reveal(export::parent_result); reveal(export::read_result);
        reveal(export::payload_result); reveal(export::regular_result);
        reveal(export::symbolic_result); reveal(export::counted);
        reveal(export_fx_kept); reveal(export_fx_fixed); reveal(export_fx_bytes); reveal(export_fx_texts);
        reveal(export_fx_failure); reveal(export_fx_empty);
    }
    let path = "full café\0\n".to_owned();
    let kind = kind.to_owned();
    let mode = mode.to_owned();
    let state = export_fx_initial(0, 0, "", false, false);
    let ghost initial = state;
    let io = export::SnapshotExportIo {
        prefetch: export_fx_prefetch, locate: export_fx_locate, parent: export_fx_parent,
        create_parent: export_fx_create, read: export_fx_read, decode: export_fx_decode,
        symlink: export_fx_link, write: export_fx_write, metadata: export_fx_metadata,
        readonly: export_fx_readonly, permissions: export_fx_permissions,
    };
    let out = export::file(state, &path, &kind, &mode, 0, 4, true, &io);
    proof {
        assert(export::file_result(initial, &path, &kind, &mode, 0, 4, true, &io, out));
        if kind@ != "blob"@ {
            assert(out == (initial, Ok::<u64, String>(0)));
            assert(out.0.trace@ == Seq::<u8>::empty());
        }
    }
    if scope_text::equal_text(kind.as_str(), "blob") {
        export_expect_total(&out.0, &out.1, &[1u8, 2, 3, 4, 7, 8, 9, 10], None, 4);
    } else { export_expect_total(&out.0, &out.1, &[], None, 0); }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn snapshot_kind_and_mode_compare_complete_text() {
    proof {
        reveal_strlit("blob"); reveal_strlit("blob\0"); reveal_strlit("Blob"); reveal_strlit("blob-extra");
        reveal_strlit("120000"); reveal_strlit("120000\0"); reveal_strlit("120000-extra");
        assert("blob"@.len() != "blob\0"@.len());
        assert("blob"@[0] != "Blob"@[0]);
        assert("blob"@.len() != "blob-extra"@.len());
        assert("120000"@.len() != "120000\0"@.len());
        assert("120000"@.len() != "120000-extra"@.len());
    }
    snapshot_kind_or_mode("blob\0", "120000");
    snapshot_kind_or_mode("Blob", "120000");
    snapshot_kind_or_mode("blob-extra", "120000");
    snapshot_kind_or_mode("blob", "120000\0");
    snapshot_kind_or_mode("blob", "120000-extra");
}


fn export_expect_snapshot(state: &ExportFixture, result: &Result<(), String>,
    trace: &[u8], error: Option<&str>)
    requires state.valid, state.trace@ =~= trace@,
        match (result, error) {
            (Ok(()), None) => true,
            (Err(actual), Some(expected)) => actual@ == expected@,
            _ => false,
        },
{
    expect_status_true(state.valid);
    expect_status_true(scope_text::equal_bytes(state.trace.as_slice(), trace));
    match (result, error) {
        (Ok(()), None) => {},
        (Err(actual), Some(expected)) => {
            expect_status_text(actual.as_str(), expected);
        },
        _ => { panic!("unexpected snapshot result"); },
    }
}

fn export_expect_paths(actual: &Vec<String>, expected: &[&str])
    requires actual@.len() == expected@.len(),
        forall|i: int| 0 <= i < actual@.len() ==> actual@[i]@ == expected@[i]@,
{
    expect_status_true(actual.len() == expected.len());
    let mut i = 0;
    while i < actual.len()
        invariant 0 <= i <= actual.len(), actual.len() == expected.len(),
            forall|j: int| 0 <= j < actual@.len() ==> actual@[j]@ == expected@[j]@,
        decreases actual.len() - i,
    {
        expect_status_text(actual[i].as_str(), expected[i]);
        i += 1;
    }
}

proof fn export_rows_count(rows: Seq<(&policy::TreePath, &policy::TreeEntry)>)
    requires policy::tree_rows_ordered(rows),
    ensures policy::tree_rows_view(rows).no_duplicates(),
        rows.len() == policy::tree_rows_view(rows).to_set().len(),
{
    assert forall|i: int, j: int| 0 <= i < j < rows.len()
        implies policy::tree_rows_view(rows)[i] != policy::tree_rows_view(rows)[j] by {
        scope_text::byte_lt_strict(rows[i].0.bytes(), rows[j].0.bytes());
    }
    policy::tree_rows_view(rows).unique_seq_to_set();
}

fn snapshot_empty_tree_case(reusable: bool, failed: bool)
{
    proof { reveal(export::file_result); reveal(export::parent_result); reveal(export::read_result);
        reveal(export::payload_result); reveal(export::regular_result);
        reveal(export::symbolic_result); reveal(export::counted);
        reveal(export_fx_kept); reveal(export_fx_fixed); reveal(export_fx_bytes); reveal(export_fx_texts);
        reveal(export_fx_failure); reveal(export_fx_empty);
        reveal(export::rows_result); reveal(export::files_result); reveal(export::prefix);
        reveal_with_fuel(export::blob_paths, 4); }
    let tree = policy::Tree::new();
    let state = export_fx_initial(if failed { 11 } else { 0 }, 0, "预取 é\0原错\n", false, false);
    let ghost initial = state;
    let io = export::SnapshotExportIo {
        prefetch: export_fx_prefetch, locate: export_fx_locate, parent: export_fx_parent,
        create_parent: export_fx_create, read: export_fx_read, decode: export_fx_decode,
        symlink: export_fx_link, write: export_fx_write, metadata: export_fx_metadata,
        readonly: export_fx_readonly, permissions: export_fx_permissions,
    };
    let out = export::snapshot(state, &tree, reusable, 0, false, &io);
    proof {
        let rows = choose|rows: Seq<(&policy::TreePath, &policy::TreeEntry)>|
            policy::tree_rows_view(rows).to_set() == tree@.kv_pairs()
                && policy::tree_rows_ordered(rows)
                && export::rows_result(rows, initial, reusable, 0, false, &io, out);
        export_rows_count(rows);
        assert(tree@.kv_pairs() =~= Set::empty());
        assert(rows.len() == 0);
        assert(export::blob_paths(rows, 0) =~= Seq::<Seq<char>>::empty());
        assert(export_fx_texts(initial.paths@) =~= Seq::<Seq<char>>::empty());
        assert(export_fx_texts(initial.prefetched@) =~= Seq::<Seq<char>>::empty());
        assert(export_fx_texts(out.0.paths@) =~= Seq::<Seq<char>>::empty());
        assert(export_fx_texts(out.0.prefetched@) =~= Seq::<Seq<char>>::empty());
    }
    if reusable {
        export_expect_snapshot(&out.0, &out.1, &[11u8],
            if failed { Some("预取 é\0原错\n") } else { None });
    } else {
        export_expect_snapshot(&out.0, &out.1, &[], None);
    }
    export_expect_paths(&out.0.paths, &[]);
    export_expect_paths(&out.0.prefetched, &[]);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn snapshot_empty_tree_preserves_optional_empty_prefetch_and_first_error() {
    snapshot_empty_tree_case(false, false);
    snapshot_empty_tree_case(false, true);
    snapshot_empty_tree_case(true, false);
    snapshot_empty_tree_case(true, true);
}

fn snapshot_non_blob_tree_case(kind: &str, reusable: bool)
    requires kind@ != "blob"@,
{
    proof { reveal(export::file_result); reveal(export::parent_result); reveal(export::read_result);
        reveal(export::payload_result); reveal(export::regular_result);
        reveal(export::symbolic_result); reveal(export::counted);
        reveal(export_fx_kept); reveal(export_fx_fixed); reveal(export_fx_bytes); reveal(export_fx_texts);
        reveal(export_fx_failure); reveal(export_fx_empty);
        reveal(export::rows_result); reveal(export::files_result); reveal(export::prefix);
        reveal_with_fuel(export::blob_paths, 4); policy::tree_path_obeys_cmp(); }
    let mut tree = policy::Tree::new();
    let key = policy::TreePath::from_text("not blob é\0\n");
    let ghost expected_key = key;
    expect_tree_insert_ok(policy::insert_git_tree_entry(&mut tree, key, "120000", "oid", kind));
    let state = export_fx_initial(0, 0, "", false, false);
    let ghost initial = state;
    let io = export::SnapshotExportIo {
        prefetch: export_fx_prefetch, locate: export_fx_locate, parent: export_fx_parent,
        create_parent: export_fx_create, read: export_fx_read, decode: export_fx_decode,
        symlink: export_fx_link, write: export_fx_write, metadata: export_fx_metadata,
        readonly: export_fx_readonly, permissions: export_fx_permissions,
    };
    let out = export::snapshot(state, &tree, reusable, 0, false, &io);
    proof {
        let rows = choose|rows: Seq<(&policy::TreePath, &policy::TreeEntry)>|
            policy::tree_rows_view(rows).to_set() == tree@.kv_pairs()
                && policy::tree_rows_ordered(rows)
                && export::rows_result(rows, initial, reusable, 0, false, &io, out);
        export_rows_count(rows);
        broadcast use Set::lemma_map_contains;
        assert(tree@.contains_pair(expected_key, tree@[expected_key]));
        assert(tree@.dom() =~= set![expected_key]);
        assert(tree@.kv_pairs() =~= set![(expected_key, tree@[expected_key])]);
        assert(rows.len() == 1);
        assert(policy::tree_rows_view(rows).to_set().contains(policy::tree_rows_view(rows)[0]));
        assert(*rows[0].0 == expected_key && *rows[0].1 == tree@[expected_key]);
        assert(export::blob_paths(rows, 1) =~= Seq::<Seq<char>>::empty());
        let source = if reusable {
            let (paths, prefetched) = choose|paths: Vec<String>, prefetched: (ExportFixture, Result<(), String>)|
                paths@.map(|i: int, path: String| path@) == export::blob_paths(rows, rows.len() as int)
                    && io.prefetch.ensures((initial, &paths), prefetched)
                    && match prefetched.1 {
                        Err(_) => out == prefetched,
                        Ok(()) => export::files_result(rows, prefetched.0, 0, false, &io, out),
                    };
            assert(paths@.len() == 0);
            assert(prefetched.1 is Ok);
            prefetched.0
        } else { initial };
        let states = choose|states: Seq<(ExportFixture, u64)>|
            export::prefix(rows, states, source, 0, false, &io)
                && match out.1 {
                    Ok(()) => states.len() == rows.len() + 1 && out.0 == states.last().0,
                    Err(error) => states.len() <= rows.len()
                        && export::file_result(states.last().0, &rows[states.len() - 1].0.text,
                            &rows[states.len() - 1].1.kind, &rows[states.len() - 1].1.mode,
                            states.last().1, 0, false, &io, (out.0, Err::<u64, String>(error))),
                };
        assert(states[0] == (source, 0u64));
        assert(out.1 is Ok);
        assert(states.len() == 2);
        assert(export::file_result(states[0].0, &rows[0].0.text, &rows[0].1.kind,
            &rows[0].1.mode, states[0].1, 0, false, &io,
            (states[1].0, Ok::<u64, String>(states[1].1))));
        assert(out.0 == source);
    }
    if reusable { export_expect_snapshot(&out.0, &out.1, &[11u8], None); }
    else { export_expect_snapshot(&out.0, &out.1, &[], None); }
    export_expect_paths(&out.0.paths, &[]);
    export_expect_paths(&out.0.prefetched, &[]);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn snapshot_non_blob_rows_never_reach_file_io_or_prefetch_list() {
    proof {
        reveal_strlit("blob"); reveal_strlit("blob\0"); reveal_strlit("Blob"); reveal_strlit("blob-extra");
        assert("blob"@.len() != "blob\0"@.len()); assert("blob"@[0] != "Blob"@[0]);
        assert("blob"@.len() != "blob-extra"@.len());
    }
    snapshot_non_blob_tree_case("blob\0", false);
    snapshot_non_blob_tree_case("Blob", true);
    snapshot_non_blob_tree_case("blob-extra", true);
}


proof fn export_fixture_path_order(a: &str, b: &str)
    requires a@.len() > 0, b@.len() > 0,
        (a@[0] as u32) < 128, (b@[0] as u32) < 128,
        (a@[0] as u32) < (b@[0] as u32),
    ensures scope_text::byte_lt(a.spec_bytes(), b.spec_bytes()),
{
    reveal_with_fuel(vstd::utf8::encode_utf8, 1);
    vstd::utf8::char_is_scalar(a@[0]);
    vstd::utf8::char_is_scalar(b@[0]);
    let x = a@[0] as u32;
    let y = b@[0] as u32;
    assert((x & 0x7f) as u8 == x as u8) by (bit_vector) requires x < 128u32;
    assert((y & 0x7f) as u8 == y as u8) by (bit_vector) requires y < 128u32;
    assert(vstd::utf8::encode_scalar(x) =~= seq![x as u8]);
    assert(vstd::utf8::encode_scalar(y) =~= seq![y as u8]);
    assert(a.spec_bytes() == vstd::utf8::encode_utf8(a@));
    assert(b.spec_bytes() == vstd::utf8::encode_utf8(b@));
    assert(a.spec_bytes()[0] == x as u8);
    assert(b.spec_bytes()[0] == y as u8);
    assert(scope_text::byte_prefix(a.spec_bytes(), b.spec_bytes(), 0));
}

proof fn export_rows_three(rows: Seq<(&policy::TreePath, &policy::TreeEntry)>,
    a: (policy::TreePath, policy::TreeEntry), b: (policy::TreePath, policy::TreeEntry),
    c: (policy::TreePath, policy::TreeEntry))
    requires policy::tree_rows_ordered(rows),
        policy::tree_rows_view(rows).to_set() == set![a, b, c],
        scope_text::byte_lt(a.0.bytes(), b.0.bytes()),
        scope_text::byte_lt(b.0.bytes(), c.0.bytes()),
    ensures rows.len() == 3, policy::tree_rows_view(rows) == seq![a, b, c],
{
    scope_text::byte_lt_transitive(a.0.bytes(), b.0.bytes(), c.0.bytes());
    scope_text::byte_lt_strict(a.0.bytes(), b.0.bytes());
    scope_text::byte_lt_strict(a.0.bytes(), c.0.bytes());
    scope_text::byte_lt_strict(b.0.bytes(), c.0.bytes());
    scope_text::byte_lt_asymmetric(a.0.bytes(), b.0.bytes());
    scope_text::byte_lt_asymmetric(a.0.bytes(), c.0.bytes());
    scope_text::byte_lt_asymmetric(b.0.bytes(), c.0.bytes());
    let expected = seq![a, b, c];
    assert(expected.no_duplicates());
    expected.unique_seq_to_set();
    export_rows_count(rows);
    assert(rows.len() == 3);
    let values = policy::tree_rows_view(rows);
    assert(values.to_set().contains(values[0]));
    assert(values.to_set().contains(values[1]));
    assert(values.to_set().contains(values[2]));
    assert(values[0] != values[1] && values[0] != values[2] && values[1] != values[2]);
    assert(scope_text::byte_lt(rows[0].0.bytes(), rows[1].0.bytes()));
    assert(scope_text::byte_lt(rows[0].0.bytes(), rows[2].0.bytes()));
    assert(scope_text::byte_lt(rows[1].0.bytes(), rows[2].0.bytes()));
    assert(values[0] == a && values[1] == b && values[2] == c);
    assert(values =~= expected);
}

spec fn export_fixture_tree_keys(tree: Map<policy::TreePath, policy::TreeEntry>, middle_blob: bool,
    ka: policy::TreePath, km: policy::TreePath, kz: policy::TreePath) -> bool {
    tree.contains_key(ka) && tree.contains_key(km) && tree.contains_key(kz)
        && ka@ == "a/é"@ && km@ == "m"@ && kz@ == "z\0\n"@
        && tree.kv_pairs() == set![(ka, tree[ka]), (km, tree[km]), (kz, tree[kz])]
        && policy::tree_entry_fields(&tree[ka]) == ("100644"@, "a oid"@, "blob"@)
        && policy::tree_entry_fields(&tree[km]) == ("100644"@, "m oid"@,
            if middle_blob { "blob"@ } else { "tree"@ })
        && policy::tree_entry_fields(&tree[kz]) == ("100644"@, "z oid"@, "blob"@)
}

fn export_fixture_tree(middle_blob: bool) -> (out: policy::Tree)
    ensures btree_map_inv(&out),
        exists|ka: policy::TreePath, km: policy::TreePath, kz: policy::TreePath|
        export_fixture_tree_keys(out@, middle_blob, ka, km, kz),
{
    proof {
        reveal(export_fixture_tree_keys);
        policy::tree_path_obeys_cmp();
        reveal_strlit("a/é"); reveal_strlit("m"); reveal_strlit("z\0\n");
        assert("a/é"@[0] != "m"@[0]); assert("a/é"@[0] != "z\0\n"@[0]);
        assert("m"@[0] != "z\0\n"@[0]);
    }
    let mut tree = policy::Tree::new();
    // 故意逆序插入；真实 BTreeMap 决定导出的全文字节顺序。
    let z = policy::TreePath::from_text("z\0\n");
    let ghost kz = z;
    expect_tree_insert_ok(policy::insert_git_tree_entry(&mut tree, z, "100644", "z oid", "blob"));
    let m = policy::TreePath::from_text("m");
    let ghost km = m;
    expect_tree_insert_ok(policy::insert_git_tree_entry(&mut tree, m, "100644", "m oid",
        if middle_blob { "blob" } else { "tree" }));
    let a = policy::TreePath::from_text("a/é");
    let ghost ka = a;
    expect_tree_insert_ok(policy::insert_git_tree_entry(&mut tree, a, "100644", "a oid", "blob"));
    proof {
        reveal(export_fixture_tree_keys);
        assert(tree@.contains_key(ka) && tree@.contains_key(km) && tree@.contains_key(kz));
        broadcast use Set::lemma_map_contains;
        assert(tree@.contains_pair(ka, tree@[ka]));
        assert(tree@.contains_pair(km, tree@[km]));
        assert(tree@.contains_pair(kz, tree@[kz]));
        assert(tree@.kv_pairs() =~= set![(ka, tree@[ka]), (km, tree@[km]), (kz, tree@[kz])]);
        assert(policy::tree_entry_fields(&tree@[ka]) == ("100644"@, "a oid"@, "blob"@));
        assert(policy::tree_entry_fields(&tree@[km]) == ("100644"@, "m oid"@,
            if middle_blob { "blob"@ } else { "tree"@ }));
        assert(policy::tree_entry_fields(&tree@[kz]) == ("100644"@, "z oid"@, "blob"@));
        assert(export_fixture_tree_keys(tree@, middle_blob, ka, km, kz));
    }
    tree
}

proof fn export_fixture_prefix_step<B, L, A, C, R, D, Y, W, G, O, F>(
    rows: Seq<(&policy::TreePath, &policy::TreeEntry)>, states: Seq<(ExportFixture, u64)>,
    source: ExportFixture, limit: u64, io: &export::SnapshotExportIo<B, L, A, C, R, D, Y, W, G, O, F>, i: int)
    where B: Fn(ExportFixture, &Vec<String>) -> (ExportFixture, Result<(), String>),
    L: Fn(ExportFixture, &String) -> (ExportFixture, Result<String, String>),
    A: Fn(ExportFixture, &String) -> (ExportFixture, Option<String>),
    C: Fn(ExportFixture, String) -> (ExportFixture, Result<(), String>),
    R: Fn(ExportFixture, &String) -> (ExportFixture, Result<Vec<u8>, String>),
    D: Fn(ExportFixture, Vec<u8>) -> (ExportFixture, Result<String, String>),
    Y: Fn(ExportFixture, &String, String) -> (ExportFixture, Result<(), String>),
    W: Fn(ExportFixture, &String, Vec<u8>) -> (ExportFixture, Result<(), String>),
    G: Fn(ExportFixture, &String) -> (ExportFixture, Result<bool, String>),
    O: Fn(ExportFixture, bool, bool) -> (ExportFixture, bool),
    F: Fn(ExportFixture, &String, bool) -> (ExportFixture, Result<(), String>)
    requires export::prefix(rows, states, source, limit, true, io), 0 <= i < states.len() - 1,
    ensures export::file_result(states[i].0, &rows[i].0.text, &rows[i].1.kind,
        &rows[i].1.mode, states[i].1, limit, true, io,
        (states[i + 1].0, Ok::<u64, String>(states[i + 1].1))),
{
    hide(export::file_result);
    reveal(export::prefix);
}

#[verifier::prophetic]
spec fn export_fx_regular_io<B, L, A, C, R, D, Y, W, G, O, F>(
    io: &export::SnapshotExportIo<B, L, A, C, R, D, Y, W, G, O, F>) -> bool
    where B: Fn(ExportFixture, &Vec<String>) -> (ExportFixture, Result<(), String>),
    L: Fn(ExportFixture, &String) -> (ExportFixture, Result<String, String>),
    A: Fn(ExportFixture, &String) -> (ExportFixture, Option<String>),
    C: Fn(ExportFixture, String) -> (ExportFixture, Result<(), String>),
    R: Fn(ExportFixture, &String) -> (ExportFixture, Result<Vec<u8>, String>),
    D: Fn(ExportFixture, Vec<u8>) -> (ExportFixture, Result<String, String>),
    Y: Fn(ExportFixture, &String, String) -> (ExportFixture, Result<(), String>),
    W: Fn(ExportFixture, &String, Vec<u8>) -> (ExportFixture, Result<(), String>),
    G: Fn(ExportFixture, &String) -> (ExportFixture, Result<bool, String>),
    O: Fn(ExportFixture, bool, bool) -> (ExportFixture, bool),
    F: Fn(ExportFixture, &String, bool) -> (ExportFixture, Result<(), String>)
{ (forall|s: ExportFixture, path: &String, out: (ExportFixture, Result<String, String>)|
        #[trigger] io.locate.ensures((s, path), out) ==> export_fx_locate.ensures((s, path), out))
    && (forall|s: ExportFixture, path: &String, out: (ExportFixture, Option<String>)|
        #[trigger] io.parent.ensures((s, path), out) ==> export_fx_parent.ensures((s, path), out))
    && (forall|s: ExportFixture, path: String, out: (ExportFixture, Result<(), String>)|
        #[trigger] io.create_parent.ensures((s, path), out) ==> export_fx_create.ensures((s, path), out))
    && (forall|s: ExportFixture, path: &String, out: (ExportFixture, Result<Vec<u8>, String>)|
        #[trigger] io.read.ensures((s, path), out) ==> export_fx_read.ensures((s, path), out))
    && (forall|s: ExportFixture, path: &String, bytes: Vec<u8>, out: (ExportFixture, Result<(), String>)|
        #[trigger] io.write.ensures((s, path, bytes), out) ==> export_fx_write.ensures((s, path, bytes), out))
    && (forall|s: ExportFixture, path: &String, out: (ExportFixture, Result<bool, String>)|
        #[trigger] io.metadata.ensures((s, path), out) ==> export_fx_metadata.ensures((s, path), out))
    && (forall|s: ExportFixture, old: bool, readonly: bool, out: (ExportFixture, bool)|
        #[trigger] io.readonly.ensures((s, old, readonly), out) ==> export_fx_readonly.ensures((s, old, readonly), out))
    && (forall|s: ExportFixture, path: &String, readonly: bool, out: (ExportFixture, Result<(), String>)|
        #[trigger] io.permissions.ensures((s, path, readonly), out) ==> export_fx_permissions.ensures((s, path, readonly), out)) }

spec fn export_fx_next_length(state: ExportFixture) -> int {
    if state.empty || (state.empty_first && state.paths@.len() == 0) { 0 } else { 4 }
}

spec fn export_fx_regular_effect(state: ExportFixture, relative: &String, previous: u64,
    expected: u8, out: (ExportFixture, Result<u64, String>)) -> bool
{
    export_fx_fixed(out.0, state) && out.0.valid == state.valid
        && out.0.current@ == relative@
        && out.0.paths@.len() == state.paths@.len() + 1
        && export_fx_texts(out.0.paths@) == export_fx_texts(state.paths@).push(relative@)
        && out.0.prefetched@.len() == state.prefetched@.len()
        && export_fx_texts(out.0.prefetched@) == export_fx_texts(state.prefetched@)
        && out.0.trace@ =~= state.trace@ + (if expected == 0 { seq![1u8, 2, 3, 4, 7, 8, 9, 10] }
            else if expected == 8 { seq![1u8, 2, 3, 4, 7, 8] } else { seq![1u8, 2, 3, 4] })
        && match out.1 {
            Ok(total) => expected == 0 && total == previous as int + export_fx_next_length(state),
            Err(error) => expected != 0 && error@ == if expected == 12 {
                "snapshot output byte capacity exceeded before writing"@
            } else { state.error@ },
        }
}

proof fn export_fixture_regular_step<B, L, A, C, R, D, Y, W, G, O, F>(
    state: ExportFixture, relative: &String, kind: &String, mode: &String,
    previous: u64, limit: u64, io: &export::SnapshotExportIo<B, L, A, C, R, D, Y, W, G, O, F>,
    expected: u8, out: (ExportFixture, Result<u64, String>))
    where B: Fn(ExportFixture, &Vec<String>) -> (ExportFixture, Result<(), String>),
    L: Fn(ExportFixture, &String) -> (ExportFixture, Result<String, String>),
    A: Fn(ExportFixture, &String) -> (ExportFixture, Option<String>),
    C: Fn(ExportFixture, String) -> (ExportFixture, Result<(), String>),
    R: Fn(ExportFixture, &String) -> (ExportFixture, Result<Vec<u8>, String>),
    D: Fn(ExportFixture, Vec<u8>) -> (ExportFixture, Result<String, String>),
    Y: Fn(ExportFixture, &String, String) -> (ExportFixture, Result<(), String>),
    W: Fn(ExportFixture, &String, Vec<u8>) -> (ExportFixture, Result<(), String>),
    G: Fn(ExportFixture, &String) -> (ExportFixture, Result<bool, String>),
    O: Fn(ExportFixture, bool, bool) -> (ExportFixture, bool),
    F: Fn(ExportFixture, &String, bool) -> (ExportFixture, Result<(), String>)
    requires export_fx_regular_io(io), kind@ == "blob"@, mode@ == "100644"@, !state.symbolic,
        state.failure == 0 || state.failure == 4 || state.failure == 8,
        state.later == 0 || state.later == 8,
        previous as int + export_fx_next_length(state) <= u64::MAX,
        if expected == 0 {
            previous as int + export_fx_next_length(state) <= limit
                && (state.failure == 0 && state.later == 0
                    || state.failure_file != 0 && state.failure_file != state.paths@.len() + 1)
        } else if expected == 12 {
            previous as int + export_fx_next_length(state) > limit
                && state.failure == 0 && state.later == 0
        } else {
            (expected == 4 || expected == 8) && state.failure == expected
                && state.later == (if expected == 4 { 8u8 } else { 0u8 })
                && state.failure_file == state.paths@.len() + 1
                && previous as int + export_fx_next_length(state) <= limit
        },
        export::file_result(state, relative, kind, mode, previous, limit, true, io, out),
    ensures export_fx_regular_effect(state, relative, previous, expected, out),
{
    reveal(export_fx_regular_io); reveal(export_fx_regular_effect);
    reveal(export_fx_next_length);
    reveal(export_fx_fixed); reveal(export_fx_kept); reveal(export_fx_texts);
    reveal(export_fx_empty); reveal(export_fx_failure); reveal(export_fx_bytes);
    reveal(export::file_result); reveal(export::parent_result); reveal(export::read_result);
    reveal(export::payload_result); reveal(export::regular_result); reveal(export::counted);
    reveal_strlit("100644"); reveal_strlit("120000");
    assert("100644"@[1] != "120000"@[1]);

    let located = choose|located: (ExportFixture, Result<String, String>)|
        io.locate.ensures((state, relative), located)
            && match located.1 {
                Err(error) => out == (located.0, Err::<u64, String>(error)),
                Ok(path) => export::parent_result(located.0, &path, relative, mode,
                    previous, limit, true, io, out),
            };
    assert(export_fx_locate.ensures((state, relative), located));
    assert(export_fx_fixed(located.0, state));
    assert(located.1 is Ok);
    let path = located.1->Ok_0;
    let parent = choose|parent: (ExportFixture, Option<String>)|
        io.parent.ensures((located.0, &path), parent)
            && match parent.1 {
                None => out.0 == parent.0 && match out.1 {
                    Err(error) => error@ == "snapshot parent"@, _ => false,
                },
                Some(directory) => exists|created: (ExportFixture, Result<(), String>)|
                    io.create_parent.ensures((parent.0, directory), created)
                        && match created.1 {
                            Err(error) => out == (created.0, Err::<u64, String>(error)),
                            Ok(()) => export::read_result(created.0, &path, relative, mode,
                                previous, limit, true, io, out),
                        },
            };
    assert(export_fx_parent.ensures((located.0, &path), parent));
    assert(parent.1 is Some);
    let directory = parent.1->Some_0;
    let created = choose|created: (ExportFixture, Result<(), String>)|
        io.create_parent.ensures((parent.0, directory), created) && match created.1 {
            Err(error) => out == (created.0, Err::<u64, String>(error)),
            Ok(()) => export::read_result(created.0, &path, relative, mode,
                previous, limit, true, io, out),
        };
    assert(export_fx_create.ensures((parent.0, directory), created));
    assert(created.1 is Ok);
    let read = choose|read: (ExportFixture, Result<Vec<u8>, String>)|
        io.read.ensures((created.0, relative), read) && match read.1 {
            Err(error) => out == (read.0, Err::<u64, String>(error)),
            Ok(bytes) => export::payload_result(read.0, &path, mode, bytes,
                previous, limit, true, io, out),
        };
    assert(export_fx_read.ensures((created.0, relative), read));
    assert((read.1 is Err) == (expected == 4));
    if expected == 4 {
        assert(export_fx_fixed(out.0, state));
        assert(out.0.valid == state.valid);
        assert(out.0.current@ == relative@);
        assert(out.0.paths@.len() == state.paths@.len() + 1);
        assert(export_fx_texts(out.0.paths@) == export_fx_texts(state.paths@).push(relative@));
        assert(out.0.prefetched@.len() == state.prefetched@.len());
        assert(export_fx_texts(out.0.prefetched@) == export_fx_texts(state.prefetched@));
        assert(out.0.trace@ =~= state.trace@ + seq![1u8, 2, 3, 4]);
        assert(out.1 is Err && out.1->Err_0@ == state.error@);
        assert(export_fx_regular_effect(state, relative, previous, expected, out));
        return;
    }
    let bytes = read.1->Ok_0;
    assert(bytes@.len() == export_fx_next_length(state));
    if expected == 12 {
        assert(export_fx_fixed(out.0, state));
        assert(out.0.valid == state.valid);
        assert(out.0.current@ == relative@);
        assert(out.0.paths@.len() == state.paths@.len() + 1);
        assert(export_fx_texts(out.0.paths@) == export_fx_texts(state.paths@).push(relative@));
        assert(out.0.prefetched@.len() == state.prefetched@.len());
        assert(export_fx_texts(out.0.prefetched@) == export_fx_texts(state.prefetched@));
        assert(out.0.trace@ =~= state.trace@ + seq![1u8, 2, 3, 4]);
        assert(out.1 is Err && out.1->Err_0@ == "snapshot output byte capacity exceeded before writing"@);
        assert(export_fx_regular_effect(state, relative, previous, expected, out));
        return;
    }
    let total = (previous as int + export_fx_next_length(state)) as u64;
    let completed = choose|completed: (ExportFixture, Result<(), String>)|
        export::counted(total, completed, out)
            && export::regular_result(read.0, &path, bytes, io, completed);
    let written = choose|written: (ExportFixture, Result<(), String>)|
        io.write.ensures((read.0, &path, bytes), written) && match written.1 {
            Err(_) => completed == written,
            Ok(()) => exists|metadata: (ExportFixture, Result<bool, String>)|
                io.metadata.ensures((written.0, &path), metadata) && match metadata.1 {
                    Err(error) => completed == (metadata.0, Err::<(), String>(error)),
                    Ok(permissions) => exists|changed: (ExportFixture, bool)|
                        io.readonly.ensures((metadata.0, permissions, true), changed)
                            && io.permissions.ensures((changed.0, &path, changed.1), completed),
                },
        };
    assert(export_fx_write.ensures((read.0, &path, bytes), written));
    assert(written.1 is Ok);
    let metadata = choose|metadata: (ExportFixture, Result<bool, String>)|
        io.metadata.ensures((written.0, &path), metadata) && match metadata.1 {
            Err(error) => completed == (metadata.0, Err::<(), String>(error)),
            Ok(permissions) => exists|changed: (ExportFixture, bool)|
                io.readonly.ensures((metadata.0, permissions, true), changed)
                    && io.permissions.ensures((changed.0, &path, changed.1), completed),
        };
    assert(export_fx_metadata.ensures((written.0, &path), metadata));
    assert((metadata.1 is Err) == (expected == 8));
    if expected == 8 {
        assert(export_fx_regular_effect(state, relative, previous, expected, out));
        return;
    }
    let permissions = metadata.1->Ok_0;
    let changed = choose|changed: (ExportFixture, bool)|
        io.readonly.ensures((metadata.0, permissions, true), changed)
            && io.permissions.ensures((changed.0, &path, changed.1), completed);
    assert(export_fx_readonly.ensures((metadata.0, permissions, true), changed));
    assert(export_fx_permissions.ensures((changed.0, &path, changed.1), completed));
    assert(expected == 0);
    assert(export_fx_fixed(out.0, state));
        assert(out.0.valid == state.valid);
        assert(out.0.current@ == relative@);
        assert(out.0.paths@.len() == state.paths@.len() + 1);
        assert(export_fx_texts(out.0.paths@) == export_fx_texts(state.paths@).push(relative@));
        assert(out.0.prefetched@.len() == state.prefetched@.len());
        assert(export_fx_texts(out.0.prefetched@) == export_fx_texts(state.prefetched@));
    assert(out.0.trace@ =~= state.trace@ + seq![1u8, 2, 3, 4, 7, 8, 9, 10]);
    assert(out.1 is Ok && out.1->Ok_0 == previous as int + export_fx_next_length(state));
    assert(export_fx_regular_effect(state, relative, previous, expected, out));
}

proof fn export_fixture_rows(
    rows: Seq<(&policy::TreePath, &policy::TreeEntry)>,
    tree: Map<policy::TreePath, policy::TreeEntry>, middle_blob: bool,
    ka: policy::TreePath, km: policy::TreePath, kz: policy::TreePath,
)
    requires export_fixture_tree_keys(tree, middle_blob, ka, km, kz),
        policy::tree_rows_view(rows).to_set() == tree.kv_pairs(),
        policy::tree_rows_ordered(rows),
    ensures rows.len() == 3,
        *rows[0].0 == ka, *rows[0].1 == tree[ka],
        *rows[1].0 == km, *rows[1].1 == tree[km],
        *rows[2].0 == kz, *rows[2].1 == tree[kz],
        rows[0].0.text@ == "a/é"@, rows[1].0.text@ == "m"@, rows[2].0.text@ == "z\0\n"@,
        rows[0].1.kind@ == "blob"@, rows[1].1.kind@ == if middle_blob { "blob"@ } else { "tree"@ },
        rows[2].1.kind@ == "blob"@,
        rows[0].1.mode@ == "100644"@, rows[1].1.mode@ == "100644"@, rows[2].1.mode@ == "100644"@,
        export::blob_paths(rows, 3) == if middle_blob {
            seq!["a/é"@, "m"@, "z\0\n"@]
        } else { seq!["a/é"@, "z\0\n"@] },
{
    hide(scope_text::byte_lt);
    hide(vstd::utf8::encode_utf8);
    reveal(export_fixture_tree_keys);
    reveal_strlit("a/é"); reveal_strlit("m"); reveal_strlit("z\0\n");
    reveal_strlit("blob"); reveal_strlit("tree");
    assert("blob"@[0] != "tree"@[0]);
    export_fixture_path_order("a/é", "m");
    export_fixture_path_order("m", "z\0\n");
    let ra = (ka, tree[ka]);
    let rm = (km, tree[km]);
    let rz = (kz, tree[kz]);
    assert(tree.kv_pairs() =~= set![ra, rm, rz]);
    assert(ka.bytes() == "a/é".spec_bytes());
    assert(km.bytes() == "m".spec_bytes());
    assert(kz.bytes() == "z\0\n".spec_bytes());
    export_rows_three(rows, ra, rm, rz);
    assert(*rows[0].0 == ka && *rows[0].1 == tree[ka]);
    assert(*rows[1].0 == km && *rows[1].1 == tree[km]);
    assert(*rows[2].0 == kz && *rows[2].1 == tree[kz]);
    assert(rows[0].1.kind@ == "blob"@);
    assert(rows[1].1.kind@ == if middle_blob { "blob"@ } else { "tree"@ });
    assert(rows[2].1.kind@ == "blob"@);
    assert(export::blob_paths(rows, 3) =~= if middle_blob {
        seq!["a/é"@, "m"@, "z\0\n"@]
    } else { seq!["a/é"@, "z\0\n"@] }) by { reveal_with_fuel(export::blob_paths, 4); }
}

#[verifier::spinoff_prover]
fn snapshot_multiple_files_case(middle_blob: bool, empty_first: bool, limit: u64,
    failure: u8, error: &str)
    requires if middle_blob { !empty_first && limit == 12 && (failure == 4 || failure == 8) }
        else { (failure == 0 || failure == 11)
            && ((empty_first && limit == 4) || (!empty_first && (limit == 7 || limit == 8))) },
{
    hide(export_fx_regular_io);
    hide(scope_text::byte_lt);
    hide(export::file_result); hide(export::parent_result); hide(export::read_result);
    hide(export::payload_result); hide(export::regular_result);
    hide(export::symbolic_result); hide(export::counted);
    hide(vstd::utf8::encode_utf8);
    proof {
        reveal(export_fx_regular_effect); reveal(export_fx_next_length);
        reveal(export_fx_kept); reveal(export_fx_fixed); reveal(export_fx_bytes); reveal(export_fx_texts);
        reveal(export_fx_failure); reveal(export_fx_empty);
        reveal(export::rows_result); reveal(export::files_result); reveal(export::prefix);
        policy::tree_path_obeys_cmp();
        reveal_strlit("a/é"); reveal_strlit("m"); reveal_strlit("z\0\n");
        reveal(export_fixture_tree_keys);
        reveal_strlit("100644"); reveal_strlit("120000"); reveal_strlit("blob"); reveal_strlit("tree");
        assert("100644"@[1] != "120000"@[1]);
        assert("blob"@[0] != "tree"@[0]);
    }
    let tree = export_fixture_tree(middle_blob);
    let ghost (ka, km, kz) = choose|ka: policy::TreePath, km: policy::TreePath, kz: policy::TreePath|
        export_fixture_tree_keys(tree@, middle_blob, ka, km, kz);
    let mut state = export_fx_initial(failure, if failure == 4 { 8 } else { 0 }, error, false, false);
    state.empty_first = empty_first;
    if middle_blob { state.failure_file = 2; }
    let ghost initial = state;
    let io = export::SnapshotExportIo {
        prefetch: export_fx_prefetch, locate: export_fx_locate, parent: export_fx_parent,
        create_parent: export_fx_create, read: export_fx_read, decode: export_fx_decode,
        symlink: export_fx_link, write: export_fx_write, metadata: export_fx_metadata,
        readonly: export_fx_readonly, permissions: export_fx_permissions,
    };
    proof { assert(export_fx_regular_io(&io)) by { reveal(export_fx_regular_io); } }
    let out = export::snapshot(state, &tree, true, limit, true, &io);
    proof {
        reveal(export_fixture_tree_keys);
        let rows = choose|rows: Seq<(&policy::TreePath, &policy::TreeEntry)>|
            policy::tree_rows_view(rows).to_set() == tree@.kv_pairs()
                && policy::tree_rows_ordered(rows)
                && export::rows_result(rows, initial, true, limit, true, &io, out);
        export_fixture_rows(rows, tree@, middle_blob, ka, km, kz);
        let (paths, prefetched) = choose|paths: Vec<String>, prefetched: (ExportFixture, Result<(), String>)|
            paths@.map(|i: int, path: String| path@) == export::blob_paths(rows, 3)
                && io.prefetch.ensures((initial, &paths), prefetched)
                && match prefetched.1 {
                    Err(_) => out == prefetched,
                    Ok(()) => export::files_result(rows, prefetched.0, limit, true, &io, out),
                };
        if failure != 11 {
            assert(prefetched.1 is Ok);
            let source = prefetched.0;
            let states = choose|states: Seq<(ExportFixture, u64)>|
                export::prefix(rows, states, source, limit, true, &io)
                    && match out.1 {
                        Ok(()) => states.len() == 4 && out.0 == states.last().0,
                        Err(error) => states.len() <= 3
                            && export::file_result(states.last().0, &rows[states.len() - 1].0.text,
                                &rows[states.len() - 1].1.kind, &rows[states.len() - 1].1.mode,
                                states.last().1, limit, true, &io, (out.0, Err::<u64, String>(error))),
                    };
            assert(states[0] == (source, 0u64));
            assert(states.len() >= 2) by {
                if states.len() == 1 {
                    assert(out.1 is Err);
                    export_fixture_regular_step(source, &rows[0].0.text, &rows[0].1.kind,
                        &rows[0].1.mode, 0, limit, &io, 0, (out.0, Err::<u64, String>(out.1->Err_0)));
                    assert(false);
                }
            }
            export_fixture_prefix_step(rows, states, source, limit, &io, 0);
            export_fixture_regular_step(source, &rows[0].0.text, &rows[0].1.kind,
                        &rows[0].1.mode, 0, limit, &io, 0, (states[1].0, Ok::<u64, String>(states[1].1)));
            assert(states[1].0.valid);
            assert(states[1].0.trace@ =~= seq![11u8, 1, 2, 3, 4, 7, 8, 9, 10]);
            assert(states[1].0.paths@.len() == 1);
            assert(export_fx_texts(states[1].0.paths@) =~= seq!["a/é"@]);
            assert(states[1].1 == (if empty_first { 0u64 } else { 4u64 }));
            if middle_blob {
                if states.len() > 2 {
                    export_fixture_prefix_step(rows, states, source, limit, &io, 1);
                    export_fixture_regular_step(states[1].0, &rows[1].0.text, &rows[1].1.kind,
                        &rows[1].1.mode, states[1].1, limit, &io, failure, (states[2].0, Ok::<u64, String>(states[2].1)));
                    assert(false);
                }
                assert(states.len() == 2);
                assert(out.1 is Err);
                export_fixture_regular_step(states[1].0, &rows[1].0.text, &rows[1].1.kind,
                        &rows[1].1.mode, states[1].1, limit, &io, failure, (out.0, Err::<u64, String>(out.1->Err_0)));
            } else {
                assert(states.len() >= 3) by { reveal(export::file_result); }
                export_fixture_prefix_step(rows, states, source, limit, &io, 1);
                assert(states[2] == states[1]) by { reveal(export::file_result); }
                if states.len() == 4 {
                    export_fixture_prefix_step(rows, states, source, limit, &io, 2);
                    export_fixture_regular_step(states[2].0, &rows[2].0.text, &rows[2].1.kind,
                        &rows[2].1.mode, states[2].1, limit, &io, if limit == 7 { 12 } else { 0 }, (states[3].0, Ok::<u64, String>(states[3].1)));
                }
                if limit == 7 {
                    assert(states.len() == 3);
                    assert(out.1 is Err);
                    export_fixture_regular_step(states[2].0, &rows[2].0.text, &rows[2].1.kind,
                        &rows[2].1.mode, states[2].1, limit, &io, 12, (out.0, Err::<u64, String>(out.1->Err_0)));
                } else {
                    assert(out.1 is Ok) by {
                        if out.1 is Err {
                            assert(states.len() == 3);
                            export_fixture_regular_step(states[2].0, &rows[2].0.text, &rows[2].1.kind,
                        &rows[2].1.mode, states[2].1, limit, &io, 0, (out.0, Err::<u64, String>(out.1->Err_0)));
                            assert(false);
                        }
                    }
                    assert(states.len() == 4);
                }
            }
        }
        assert(export_fx_texts(out.0.prefetched@) =~= export::blob_paths(rows, 3));
        if failure != 11 {
            let last = if middle_blob { "m"@ } else { "z\0\n"@ };
            assert(export_fx_texts(out.0.paths@) =~= seq!["a/é"@, last]);
            assert(out.0.paths@.len() == 2);
            assert(out.0.paths@[0]@ == "a/é"@ && out.0.paths@[1]@ == last);
        }
        assert(export_fx_texts(out.0.prefetched@)[0] == out.0.prefetched@[0]@);
        assert(export_fx_texts(out.0.prefetched@)[1] == out.0.prefetched@[1]@);
        if middle_blob {
            assert(export_fx_texts(out.0.prefetched@)[2] == out.0.prefetched@[2]@);
        }
    }
    if middle_blob {
        if failure == 4 {
            export_expect_snapshot(&out.0, &out.1,
                &[11u8, 1, 2, 3, 4, 7, 8, 9, 10, 1, 2, 3, 4], Some(error));
        } else {
            export_expect_snapshot(&out.0, &out.1,
                &[11u8, 1, 2, 3, 4, 7, 8, 9, 10, 1, 2, 3, 4, 7, 8], Some(error));
        }
        export_expect_paths(&out.0.paths, &["a/é", "m"]);
        export_expect_paths(&out.0.prefetched, &["a/é", "m", "z\0\n"]);
    } else {
        if failure == 11 {
            export_expect_snapshot(&out.0, &out.1, &[11u8], Some(error));
            export_expect_paths(&out.0.paths, &[]);
        } else if limit == 7 {
            export_expect_snapshot(&out.0, &out.1,
                &[11u8, 1, 2, 3, 4, 7, 8, 9, 10, 1, 2, 3, 4],
                Some("snapshot output byte capacity exceeded before writing"));
            export_expect_paths(&out.0.paths, &["a/é", "z\0\n"]);
        } else {
            export_expect_snapshot(&out.0, &out.1,
                &[11u8, 1, 2, 3, 4, 7, 8, 9, 10, 1, 2, 3, 4, 7, 8, 9, 10], None);
            export_expect_paths(&out.0.paths, &["a/é", "z\0\n"]);
        }
        export_expect_paths(&out.0.prefetched, &["a/é", "z\0\n"]);
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn snapshot_multiple_files_preserve_real_tree_order_distinct_bytes_and_exact_capacity() {
    snapshot_multiple_files_case(false, false, 8, 0, "");
    snapshot_multiple_files_case(false, true, 4, 0, "");
    snapshot_multiple_files_case(false, false, 7, 0, "");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn snapshot_prefetch_failure_and_later_file_failure_preserve_only_the_real_prefix() {
    snapshot_multiple_files_case(false, false, 8, 11, "");
    snapshot_multiple_files_case(true, false, 12, 4, "后项读取 é\0原错\n");
    snapshot_multiple_files_case(true, false, 12, 8, "后项metadata é\0原错\n");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn local_directory_release_respects_owner_and_descendant_lifetimes() {
    expect_status_true(policy::reopen_existing_lease(true, None));
    expect_status_true(!policy::reopen_existing_lease(true, Some("known")));
    expect_status_true(!policy::reopen_existing_lease(false, None));
    expect_status_true(!policy::reopen_existing_lease(false, Some("known")));
    expect_status_true(policy::physical_lease_entry(true, false));
    expect_status_true(!policy::physical_lease_entry(false, false));
    expect_status_true(!policy::physical_lease_entry(true, true));
    expect_status_true(!policy::physical_lease_entry(false, true));
    expect_status_true(policy::release_local_directory(true, 10, 10));
    expect_status_true(!policy::release_local_directory(true, 10, 11));
    expect_status_true(!policy::release_local_directory(false, 10, 10));
    expect_status_true(!policy::release_local_directory(false, 10, 11));
}

struct CheckoutFixture {
    trace: Vec<u8>,
    failure: u8,
    error: String,
}

fn checkout_fixture_step(mut state: CheckoutFixture, phase: u8) -> (out: (CheckoutFixture, bool))
    ensures out.0.trace@ == state.trace@.push(phase),
        out.0.failure == state.failure, out.0.error@ == state.error@,
        out.1 == (state.failure == phase),
{
    let failed = state.failure == phase;
    state.trace.push(phase);
    (state, failed)
}

fn checkout_fixture_head(state: CheckoutFixture) -> (out: (CheckoutFixture, Result<String, String>))
    ensures out.0.trace@ == state.trace@.push(1u8),
        out.0.failure == state.failure, out.0.error@ == state.error@,
        policy::oid_text_result(out.1) == if state.failure == 1 { Err(state.error@) }
            else { Ok("HEAD café\0\n"@) },
{
    let (state, failed) = checkout_fixture_step(state, 1);
    let observed = if failed { Err(state.error.clone()) } else { Ok("HEAD café\0\n".to_owned()) };
    (state, observed)
}

fn checkout_fixture_tracked(state: CheckoutFixture) -> (out: (CheckoutFixture, Result<Vec<String>, String>))
    ensures out.0.trace@ == state.trace@.push(2u8),
        out.0.failure == state.failure, out.0.error@ == state.error@,
        match out.1 {
            Err(error) => state.failure == 2 && error@ == state.error@,
            Ok(rows) => state.failure != 2 && rows.len() == 2
                && rows[0]@ == "tracked café\0\n"@ && rows[1]@ == "A"@,
        },
{
    let (state, failed) = checkout_fixture_step(state, 2);
    let observed = if failed { Err(state.error.clone()) }
        else { Ok(vec!["tracked café\0\n".to_owned(), "A".to_owned()]) };
    (state, observed)
}

fn checkout_fixture_untracked(state: CheckoutFixture) -> (out: (CheckoutFixture, Result<Vec<String>, String>))
    ensures out.0.trace@ == state.trace@.push(3u8),
        out.0.failure == state.failure, out.0.error@ == state.error@,
        match out.1 {
            Err(error) => state.failure == 3 && error@ == state.error@,
            Ok(rows) => state.failure != 3 && rows.len() == 3
                && rows[0]@ == "z"@ && rows[1]@ == "A"@ && rows[2]@ == "z"@,
        },
{
    let (state, failed) = checkout_fixture_step(state, 3);
    let observed = if failed { Err(state.error.clone()) }
        else { Ok(vec!["z".to_owned(), "A".to_owned(), "z".to_owned()]) };
    (state, observed)
}

fn checkout_fixture_ignored(state: CheckoutFixture) -> (out: (CheckoutFixture, Result<Vec<String>, String>))
    ensures out.0.trace@ == state.trace@.push(5u8),
        out.0.failure == state.failure, out.0.error@ == state.error@,
        match out.1 {
            Err(error) => state.failure == 5 && error@ == state.error@,
            Ok(rows) => state.failure != 5 && rows.len() == 3
                && rows[0]@ == "A"@ && rows[1]@ == "é"@ && rows[2]@ == ""@,
        },
{
    let (state, failed) = checkout_fixture_step(state, 5);
    let observed = if failed { Err(state.error.clone()) }
        else { Ok(vec!["A".to_owned(), "é".to_owned(), "".to_owned()]) };
    (state, observed)
}

fn checkout_fixture_flags(state: CheckoutFixture) -> (out: (CheckoutFixture, Result<Vec<policy::IndexFlag>, String>))
    ensures out.0.trace@ == state.trace@.push(4u8),
        out.0.failure == state.failure, out.0.error@ == state.error@,
        match out.1 {
            Err(error) => state.failure == 4 && error@ == state.error@,
            Ok(rows) => state.failure != 4 && rows.len() == 1
                && rows[0].path@ == "flags café\0\n"@ && rows[0].tag@ == "S\0\n"@,
        },
{
    let (state, failed) = checkout_fixture_step(state, 4);
    let observed = if failed { Err(state.error.clone()) }
        else { Ok(vec![policy::IndexFlag { path: "flags café\0\n".to_owned(), tag: "S\0\n".to_owned() }]) };
    (state, observed)
}

fn checkout_fixture_initial(failure: u8, error: &str) -> (out: CheckoutFixture)
    ensures out.trace@ == Seq::<u8>::empty(), out.failure == failure, out.error@ == error@,
{
    CheckoutFixture { trace: Vec::new(), failure, error: error.to_owned() }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_collection_preserves_all_observed_values_and_exact_stage_order() {
    let (state, result) = policy::collect_checkout(checkout_fixture_initial(0, "unused"),
        checkout_fixture_head, checkout_fixture_tracked, checkout_fixture_untracked, checkout_fixture_flags);
    expect_status_true(state.trace.len() == 4);
    expect_status_true(state.trace[0] == 1 && state.trace[1] == 2
        && state.trace[2] == 3 && state.trace[3] == 4);
    match result {
        Err(_) => { expect_status_true(false); },
        Ok(checkout) => {
            expect_status_text(checkout.head.as_str(), "HEAD café\0\n");
            expect_status_true(checkout.r#tracked.len() == 2 && checkout.untracked.len() == 3);
            expect_status_text(checkout.r#tracked[0].as_str(), "tracked café\0\n");
            expect_status_text(checkout.r#tracked[1].as_str(), "A");
            expect_status_text(checkout.untracked[0].as_str(), "z");
            expect_status_text(checkout.untracked[1].as_str(), "A");
            expect_status_text(checkout.untracked[2].as_str(), "z");
            expect_status_true(checkout.index_flags.len() == 1);
            expect_status_text(checkout.index_flags[0].path.as_str(), "flags café\0\n");
            expect_status_text(checkout.index_flags[0].tag.as_str(), "S\0\n");
            let cloned = checkout.clone();
            expect_status_true(cloned.eq(&checkout));
        },
    }
}

fn checkout_fixture_rejects_at_original_phase(failure: u8, error: &str)
    requires 1 <= failure <= 4,
{
    let (state, result) = policy::collect_checkout(checkout_fixture_initial(failure, error),
        checkout_fixture_head, checkout_fixture_tracked, checkout_fixture_untracked, checkout_fixture_flags);
    expect_status_true(state.trace.len() == failure as usize);
    expect_status_true(state.trace[0] == 1);
    if failure >= 2 { expect_status_true(state.trace[1] == 2); }
    if failure >= 3 { expect_status_true(state.trace[2] == 3); }
    if failure >= 4 { expect_status_true(state.trace[3] == 4); }
    match result {
        Ok(_) => { expect_status_true(false); },
        Err(actual) => { expect_status_text(actual.as_str(), error); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_collection_stops_at_each_first_error_and_preserves_complete_errors() {
    checkout_fixture_rejects_at_original_phase(1, "");
    checkout_fixture_rejects_at_original_phase(2, "tracked café\0\n");
    checkout_fixture_rejects_at_original_phase(3, "untracked café\0\n");
    checkout_fixture_rejects_at_original_phase(4, "flags café\0\n");
}

fn checkout_fixture_both_inventories(state: CheckoutFixture)
    -> (out: (CheckoutFixture, Result<Vec<String>, String>))
    ensures out.0.trace@ == if state.failure == 3 { state.trace@.push(3u8) }
            else { state.trace@.push(3u8).push(5u8) },
        out.0.failure == state.failure, out.0.error@ == state.error@,
        match out.1 {
            Err(error) => (state.failure == 3 || state.failure == 5) && error@ == state.error@,
            Ok(_) => state.failure != 3 && state.failure != 5,
        },
{
    policy::collect_checkout_untracked(state, checkout_fixture_untracked, checkout_fixture_ignored)
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_ignored_failure_stops_before_index_flags() {
    let (state, result) = policy::collect_checkout(checkout_fixture_initial(5, "ignored café\0\n"),
        checkout_fixture_head, checkout_fixture_tracked,
        checkout_fixture_both_inventories, checkout_fixture_flags);
    expect_status_true(state.trace.len() == 4);
    expect_status_true(state.trace[0] == 1 && state.trace[1] == 2
        && state.trace[2] == 3 && state.trace[3] == 5);
    match result {
        Ok(_) => { expect_status_true(false); },
        Err(error) => { expect_status_text(error.as_str(), "ignored café\0\n"); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_untracked_failure_does_not_read_ignored_inventory() {
    let (state, result) = policy::collect_checkout_untracked(checkout_fixture_initial(3, ""),
        checkout_fixture_untracked, checkout_fixture_ignored);
    expect_status_true(state.trace.len() == 1 && state.trace[0] == 3);
    match result {
        Ok(_) => { expect_status_true(false); },
        Err(error) => { expect_status_text(error.as_str(), ""); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_success_reads_both_inventories_before_merging() {
    let input = checkout_fixture_initial(0, "unused");
    let ghost initial = input;
    let (state, result) = policy::collect_checkout_untracked(input,
        checkout_fixture_untracked, checkout_fixture_ignored);
    expect_status_true(state.trace.len() == 2 && state.trace[0] == 3 && state.trace[1] == 5);
    match result {
        Err(_) => { expect_status_true(false); },
        Ok(paths) => {
            proof {
                let first = choose|first: (CheckoutFixture, Result<Vec<String>, String>)|
                    checkout_fixture_untracked.ensures((initial,), first)
                        && policy::checkout_inventory_result(first, checkout_fixture_ignored, (state, Ok::<Vec<String>, String>(paths)));
                assert(first.1.is_ok());
                let normal = first.1->Ok_0;
                let second = choose|second: (CheckoutFixture, Result<Vec<String>, String>)|
                    checkout_fixture_ignored.ensures((first.0,), second)
                        && policy::checkout_ignored_result(normal, second, (state, Ok::<Vec<String>, String>(paths)));
                assert(second.1.is_ok());
                let ignored = second.1->Ok_0;
                assert(policy::checkout_paths_merged(paths@, normal@, ignored@));
                let all = normal@ + ignored@;
                assert(all.len() == 6 && all[5]@ == ""@ && all[4]@ == "é"@
                    && all[1]@ == "A"@ && all[0]@ == "z"@);
                assert(policy::checkout_path_prefix(normal@ + ignored@, 6, ""@));
                assert(policy::checkout_path_prefix(normal@ + ignored@, 6, "é"@));
                assert(policy::checkout_path_prefix(normal@ + ignored@, 6, "A"@));
                assert(policy::checkout_path_prefix(normal@ + ignored@, 6, "z"@));
            }
            assert(policy::checkout_path_prefix(paths@, paths.len() as int, ""@));
            assert(policy::checkout_path_prefix(paths@, paths.len() as int, "é"@));
            assert(policy::checkout_path_prefix(paths@, paths.len() as int, "A"@));
            assert(policy::checkout_path_prefix(paths@, paths.len() as int, "z"@));
            expect_status_true(0 < paths.len() && paths.len() <= 6);
        },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_value_equality_includes_every_field() {
    proof {
        reveal(policy::checkout_equal);
        reveal(policy::checkout_texts_equal);
        reveal_strlit("same"); reveal_strlit("different");
        reveal_strlit("tracked"); reveal_strlit("tracked extra");
        reveal_strlit("untracked"); reveal_strlit("untracked extra");
        reveal_strlit("p"); reveal_strlit("p extra");
        reveal_strlit("H"); reveal_strlit("H extra");
        reveal_strlit("A"); reveal_strlit("a");
        assert("tracked"@.len() == 7 && "tracked extra"@.len() == 13);
        assert("untracked"@.len() == 9 && "untracked extra"@.len() == 15);
        assert("p"@.len() == 1 && "p extra"@.len() == 7);
        assert("H"@.len() == 1 && "H extra"@.len() == 7);
    }
    let original = policy::Checkout { head: "same".to_owned(),
        r#tracked: vec!["tracked".to_owned()], untracked: vec!["untracked".to_owned()],
        index_flags: vec![policy::IndexFlag { path: "p".to_owned(), tag: "H".to_owned() }] };
    let mut head = original.clone();
    head.head = "different".to_owned();
    assert(head.head@ == "different"@ && original.head@ == "same"@);
    assert(head.head@ != original.head@);
    assert(!policy::checkout_equal(&head, &original));
    expect_status_true(head.ne(&original));
    let mut tracked_state = original.clone();
    tracked_state.r#tracked = vec!["tracked extra".to_owned()];
    assert(tracked_state.r#tracked@[0]@ == "tracked extra"@);
    assert(original.r#tracked@[0]@ == "tracked"@);
    assert(tracked_state.r#tracked@[0]@ != original.r#tracked@[0]@);
    assert(!policy::checkout_texts_equal(tracked_state.r#tracked@, original.r#tracked@));
    assert(!policy::checkout_equal(&tracked_state, &original));
    expect_status_true(tracked_state.ne(&original));
    let mut untracked = original.clone();
    untracked.untracked = vec!["untracked extra".to_owned()];
    assert(untracked.untracked@[0]@ == "untracked extra"@);
    assert(original.untracked@[0]@ == "untracked"@);
    assert(untracked.untracked@[0]@ != original.untracked@[0]@);
    assert(!policy::checkout_texts_equal(untracked.untracked@, original.untracked@));
    assert(!policy::checkout_equal(&untracked, &original));
    expect_status_true(untracked.ne(&original));
    let mut path = original.clone();
    path.index_flags = vec![policy::IndexFlag { path: "p extra".to_owned(), tag: "H".to_owned() }];
    assert(!policy::index_flags_equal(&path.index_flags[0], &original.index_flags[0]));
    assert(!policy::checkout_equal(&path, &original));
    expect_status_true(path.ne(&original));
    let mut tag = original.clone();
    tag.index_flags = vec![policy::IndexFlag { path: "p".to_owned(), tag: "H extra".to_owned() }];
    assert(!policy::index_flags_equal(&tag.index_flags[0], &original.index_flags[0]));
    assert(!policy::checkout_equal(&tag, &original));
    expect_status_true(tag.ne(&original));

    let empty = policy::Checkout { head: "".to_owned(), r#tracked: Vec::new(),
        untracked: Vec::new(), index_flags: Vec::new() };
    expect_status_true(empty.clone().eq(&empty));
    let mut extra = empty.clone();
    extra.r#tracked = vec!["".to_owned()];
    expect_status_true(extra.ne(&empty));
    let mut missing = original.clone();
    missing.untracked = Vec::new();
    expect_status_true(missing.ne(&original));
    let mut missing_flag = original.clone();
    missing_flag.index_flags = Vec::new();
    expect_status_true(missing_flag.ne(&original));
    let mut ordered = original.clone();
    ordered.r#tracked = vec!["A".to_owned(), "a".to_owned()];
    let mut reversed = ordered.clone();
    reversed.r#tracked = vec!["a".to_owned(), "A".to_owned()];
    assert("A"@[0] != "a"@[0]);
    assert(reversed.r#tracked@[0]@ == "a"@ && ordered.r#tracked@[0]@ == "A"@);
    assert(!policy::checkout_texts_equal(reversed.r#tracked@, ordered.r#tracked@));
    assert(!policy::checkout_equal(&reversed, &ordered));
    expect_status_true(reversed.ne(&ordered));
}

struct OidVerificationFixture {
    phase: u8,
    expected: String,
    commit: Result<String, String>,
    tree: Result<String, String>,
}

spec fn oid_fixture_commit(state: OidVerificationFixture, _key: Seq<char>)
    -> (OidVerificationFixture, Result<Seq<char>, Seq<char>>)
{
    (OidVerificationFixture { phase: 1, expected: state.expected,
        commit: state.commit, tree: state.tree }, policy::oid_text_result(state.commit))
}

spec fn oid_fixture_tree(state: OidVerificationFixture, _key: Seq<char>)
    -> (OidVerificationFixture, Result<Seq<char>, Seq<char>>)
{
    (OidVerificationFixture { phase: 2, expected: state.expected,
        commit: state.commit, tree: state.tree }, policy::oid_text_result(state.tree))
}

spec fn oid_fixture_record(state: OidVerificationFixture, _key: Seq<char>)
    -> OidVerificationFixture
{
    OidVerificationFixture { phase: 3, expected: state.expected,
        commit: state.commit, tree: state.tree }
}

fn oid_fixture_read_commit(state: OidVerificationFixture, key: &str)
    -> (out: (OidVerificationFixture, Result<String, String>))
    requires state.phase == 0, state.expected@ == key@,
    ensures policy::oid_read_result(out) == oid_fixture_commit(state, key@),
{
    expect_status_text(key, state.expected.as_str());
    let observed = match &state.commit {
        Ok(text) => Ok(text.clone()), Err(error) => Err(error.clone()),
    };
    (OidVerificationFixture { phase: 1, expected: state.expected,
        commit: state.commit, tree: state.tree }, observed)
}

fn oid_fixture_read_tree(state: OidVerificationFixture, key: &str)
    -> (out: (OidVerificationFixture, Result<String, String>))
    requires state.phase == 1, state.expected@ == key@,
    ensures policy::oid_read_result(out) == oid_fixture_tree(state, key@),
{
    expect_status_text(key, state.expected.as_str());
    let observed = match &state.tree {
        Ok(text) => Ok(text.clone()), Err(error) => Err(error.clone()),
    };
    (OidVerificationFixture { phase: 2, expected: state.expected,
        commit: state.commit, tree: state.tree }, observed)
}

fn oid_fixture_record_key(state: OidVerificationFixture, key: &str)
    -> (out: OidVerificationFixture)
    requires state.phase == 2, state.expected@ == key@,
    ensures out == oid_fixture_record(state, key@),
{
    expect_status_text(key, state.expected.as_str());
    OidVerificationFixture { phase: 3, expected: state.expected,
        commit: state.commit, tree: state.tree }
}

fn oid_fixture_run(oid: &str, commit: Result<String, String>, tree: Result<String, String>)
    -> (out: (OidVerificationFixture, Result<String, String>))
    ensures out.0.expected@ == oid@,
        (out.0.phase, policy::oid_text_result(out.1))
            == oid_fixture_expected(oid@, policy::oid_text_result(commit), policy::oid_text_result(tree)),
{
    let state = OidVerificationFixture { phase: 0, expected: oid.to_owned(), commit, tree };
    policy::verify_oid(state, oid, oid_fixture_read_commit, oid_fixture_read_tree,
        oid_fixture_record_key)
}

spec fn oid_fixture_expected(
    oid: Seq<char>, commit: Result<Seq<char>, Seq<char>>, tree: Result<Seq<char>, Seq<char>>,
) -> (u8, Result<Seq<char>, Seq<char>>) {
    if !scope_text::oid(vstd::utf8::encode_utf8(oid)) {
        (0, Err("expected full nonzero lowercase commit OID"@))
    } else {
        match commit {
            Err(error) => (1, Err(error)),
            Ok(text) => if text != oid { (1, Err("OID is not a commit"@)) }
                else { match tree {
                    Err(error) => (2u8, Err(error)),
                    Ok(value) => if scope_text::oid(vstd::utf8::encode_utf8(value)) {
                        (3u8, Ok(value))
                    } else { (2u8, Ok(value)) },
                } },
        }
    }
}

fn oid_fixture_error(result: Result<String, String>, expected: &str)
    requires match result { Err(error) => error@ == expected@, Ok(_) => false },
{
    match result {
        Ok(_) => { expect_status_true(false); },
        Err(error) => { expect_status_text(error.as_str(), expected); },
    }
}

proof fn oid_fixture_rejects_nonhex_ascii_prefix(text: &str)
    requires text@.len() > 0, (text@[0] as u32) < 128,
        !scope_text::oid_byte((text@[0] as u32) as u8),
    ensures !scope_text::oid(text.spec_bytes()),
{
    let scalar = text@[0] as u32;
    assert(scalar < 128 ==> (scalar & 0x7fu32) == scalar) by(bit_vector);
    assert(vstd::utf8::has_width_1_encoding(scalar));
    assert(vstd::utf8::leading_byte_width_1(scalar) == scalar as u8);
    assert(vstd::utf8::encode_scalar(scalar) == seq![scalar as u8]);
    assert(text.spec_bytes() =~= seq![scalar as u8]
        + vstd::utf8::encode_utf8(text@.drop_first()));
    assert(text.spec_bytes()[0] == scalar as u8);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn oid_verification_rejects_invalid_input_before_any_observation() {
    proof {
        reveal(oid_fixture_expected);
        reveal_strlit("invalid: é\0key\n");
        oid_fixture_rejects_nonhex_ascii_prefix("invalid: é\0key\n");
        assert(!scope_text::oid(vstd::utf8::encode_utf8("invalid: é\0key\n"@)));
    }
    let out = oid_fixture_run("invalid: é\0key\n", Err("commit unavailable".to_owned()),
        Err("tree unavailable".to_owned()));
    expect_status_true(out.0.phase == 0);
    expect_status_text(out.0.expected.as_str(), "invalid: é\0key\n");
    oid_fixture_error(out.1, "expected full nonzero lowercase commit OID");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn oid_verification_preserves_the_first_complete_commit_error() {
    proof {
        reveal(oid_fixture_expected);
        reveal_strlit("1111111111111111111111111111111111111111");
        assert(vstd::string::is_ascii("1111111111111111111111111111111111111111"));
        vstd::string::is_ascii_spec_bytes("1111111111111111111111111111111111111111");
        assert("1111111111111111111111111111111111111111".spec_bytes()[0] == 49);
    }
    let out = oid_fixture_run("1111111111111111111111111111111111111111",
        Err("commit: é\0original\n".to_owned()), Err("tree must not run".to_owned()));
    expect_status_true(out.0.phase == 1);
    oid_fixture_error(out.1, "commit: é\0original\n");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn oid_verification_rejects_a_different_complete_commit_before_tree_read() {
    proof {
        reveal(oid_fixture_expected);
        reveal_strlit("1111111111111111111111111111111111111111");
        reveal_strlit("1111111111111111111111111111111111111111\0extra");
        assert(vstd::string::is_ascii("1111111111111111111111111111111111111111"));
        vstd::string::is_ascii_spec_bytes("1111111111111111111111111111111111111111");
        assert("1111111111111111111111111111111111111111".spec_bytes()[0] == 49);
    }
    let out = oid_fixture_run("1111111111111111111111111111111111111111",
        Ok("1111111111111111111111111111111111111111\0extra".to_owned()),
        Err("tree must not run".to_owned()));
    expect_status_true(out.0.phase == 1);
    oid_fixture_error(out.1, "OID is not a commit");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn oid_verification_preserves_the_complete_tree_error_without_recording() {
    proof {
        reveal(oid_fixture_expected);
        reveal_strlit("1111111111111111111111111111111111111111");
        assert(vstd::string::is_ascii("1111111111111111111111111111111111111111"));
        vstd::string::is_ascii_spec_bytes("1111111111111111111111111111111111111111");
        assert("1111111111111111111111111111111111111111".spec_bytes()[0] == 49);
    }
    let out = oid_fixture_run("1111111111111111111111111111111111111111",
        Ok("1111111111111111111111111111111111111111".to_owned()),
        Err("tree: é\0original\n".to_owned()));
    expect_status_true(out.0.phase == 2);
    oid_fixture_error(out.1, "tree: é\0original\n");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn oid_verification_returns_malformed_tree_without_recording() {
    proof {
        reveal(oid_fixture_expected);
        reveal_strlit("1111111111111111111111111111111111111111");
        reveal_strlit("not-a-tree: é\0original\n");
        oid_fixture_rejects_nonhex_ascii_prefix("not-a-tree: é\0original\n");
        assert(vstd::string::is_ascii("1111111111111111111111111111111111111111"));
        vstd::string::is_ascii_spec_bytes("1111111111111111111111111111111111111111");
        assert("1111111111111111111111111111111111111111".spec_bytes()[0] == 49);
        assert(scope_text::oid("1111111111111111111111111111111111111111".spec_bytes()));
        assert(!scope_text::oid("not-a-tree: é\0original\n".spec_bytes()));
        assert(oid_fixture_expected("1111111111111111111111111111111111111111"@,
            Ok("1111111111111111111111111111111111111111"@),
            Ok("not-a-tree: é\0original\n"@)).0 == 2);
    }
    let out = oid_fixture_run("1111111111111111111111111111111111111111",
        Ok("1111111111111111111111111111111111111111".to_owned()),
        Ok("not-a-tree: é\0original\n".to_owned()));
    expect_status_true(out.0.phase == 2);
    match out.1 {
        Ok(tree) => { expect_status_text(tree.as_str(), "not-a-tree: é\0original\n"); },
        Err(_) => { expect_status_true(false); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn oid_verification_records_the_original_key_after_both_successful_reads() {
    proof {
        reveal(oid_fixture_expected);
        reveal_strlit("1111111111111111111111111111111111111111");
        reveal_strlit("2222222222222222222222222222222222222222222222222222222222222222");
        assert(vstd::string::is_ascii("1111111111111111111111111111111111111111"));
        assert(vstd::string::is_ascii("2222222222222222222222222222222222222222222222222222222222222222"));
        vstd::string::is_ascii_spec_bytes("1111111111111111111111111111111111111111");
        vstd::string::is_ascii_spec_bytes("2222222222222222222222222222222222222222222222222222222222222222");
        assert("1111111111111111111111111111111111111111".spec_bytes()[0] == 49);
        assert("2222222222222222222222222222222222222222222222222222222222222222".spec_bytes()[0] == 50);
    }
    let out = oid_fixture_run("1111111111111111111111111111111111111111",
        Ok("1111111111111111111111111111111111111111".to_owned()),
        Ok("2222222222222222222222222222222222222222222222222222222222222222".to_owned()));
    expect_status_true(out.0.phase == 3);
    expect_status_text(out.0.expected.as_str(), "1111111111111111111111111111111111111111");
    match out.1 {
        Ok(tree) => { expect_status_text(tree.as_str(),
            "2222222222222222222222222222222222222222222222222222222222222222"); },
        Err(_) => { expect_status_true(false); },
    }
}

// 实际借用接口在仓外；此 fixture 独立记录查询／登记的原键和严格调用次数。
struct OidReuseFixture {
    calls: u8,
    observed: String,
    hit: bool,
}

fn oid_reuse_query(cache: OidReuseFixture, oid: &str)
    -> (out: (OidReuseFixture, bool))
    requires cache.calls == 0,
    ensures out.0.calls == 1, out.0.observed@ == oid@,
        out.0.hit == cache.hit, out.1 == cache.hit,
{
    let hit = cache.hit;
    (OidReuseFixture { calls: 1, observed: oid.to_owned(), hit }, hit)
}

fn oid_reuse_record(cache: OidReuseFixture, oid: &str) -> (out: OidReuseFixture)
    requires cache.calls == 0,
    ensures out.calls == 1, out.observed@ == oid@, out.hit == cache.hit,
{
    OidReuseFixture { calls: 1, observed: oid.to_owned(), hit: cache.hit }
}

fn oid_reuse_never_query(_cache: OidReuseFixture, _oid: &str)
    -> (OidReuseFixture, bool)
    requires false,
{ panic!(); }

fn oid_reuse_never_record(_cache: OidReuseFixture, _oid: &str) -> OidReuseFixture
    requires false,
{ panic!(); }

fn oid_reuse_bound_query_contract(oid: &str, hit: bool) {
    let cache = OidReuseFixture { calls: 0, observed: "prior".to_owned(), hit };
    let out = policy::can_reuse_oid(true, cache, oid, oid_reuse_query);
    expect_status_true(out.1 == hit);
    expect_status_true(out.0.calls == 1);
    expect_status_true(out.0.hit == hit);
    expect_status_text(out.0.observed.as_str(), oid);
}

fn oid_reuse_unbound_query_contract(oid: &str, hit: bool) {
    let cache = OidReuseFixture { calls: u8::MAX,
        observed: "unchanged: é\0original\n".to_owned(), hit };
    let out = policy::can_reuse_oid(false, cache, oid, oid_reuse_never_query);
    expect_status_true(!out.1);
    expect_status_true(out.0.calls == u8::MAX);
    expect_status_true(out.0.hit == hit);
    expect_status_text(out.0.observed.as_str(), "unchanged: é\0original\n");
}

fn oid_reuse_bound_record_contract(oid: &str, hit: bool) {
    let cache = OidReuseFixture { calls: 0, observed: "prior".to_owned(), hit };
    let out = policy::record_verified_oid(true, cache, oid, oid_reuse_record);
    expect_status_true(out.calls == 1);
    expect_status_true(out.hit == hit);
    expect_status_text(out.observed.as_str(), oid);
}

fn oid_reuse_unbound_record_contract(oid: &str, hit: bool) {
    let cache = OidReuseFixture { calls: u8::MAX,
        observed: "unchanged: é\0original\n".to_owned(), hit };
    let out = policy::record_verified_oid(false, cache, oid, oid_reuse_never_record);
    expect_status_true(out.calls == u8::MAX);
    expect_status_true(out.hit == hit);
    expect_status_text(out.observed.as_str(), "unchanged: é\0original\n");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn oid_reuse_bound_hit_queries_the_original_key_once() {
    oid_reuse_bound_query_contract("1111111111111111111111111111111111111111", true);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn oid_reuse_bound_miss_preserves_the_external_result() {
    oid_reuse_bound_query_contract("key: é\0original\n", false);
    oid_reuse_bound_query_contract("", false);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn oid_reuse_unbound_does_not_query_or_accept_a_hit() {
    oid_reuse_unbound_query_contract("key: é\0original\n", true);
    oid_reuse_unbound_query_contract("", false);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn oid_reuse_bound_records_the_complete_original_key_once() {
    oid_reuse_bound_record_contract("1111111111111111111111111111111111111111", true);
    oid_reuse_bound_record_contract("key: é\0original\n", false);
    oid_reuse_bound_record_contract("", true);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn oid_reuse_unbound_does_not_borrow_or_change_the_cache() {
    oid_reuse_unbound_record_contract("key: é\0original\n", true);
    oid_reuse_unbound_record_contract("", false);
}


// 记录实际回调参数和严格次序；此 fixture 不冒充 Serde JSON 对象的内部模型。
struct SelectionProjectionFixture {
    phase: u8,
    retained: String,
    removed: String,
    field: String,
    value: String,
}

fn selection_projection_remove(state: SelectionProjectionFixture, key: &str)
    -> (out: SelectionProjectionFixture)
    requires state.phase == 0,
    ensures out.phase == 1, out.retained == state.retained,
        out.removed@ == key@, out.field == state.field, out.value == state.value,
{
    SelectionProjectionFixture {
        phase: 1, retained: state.retained, removed: key.to_owned(),
        field: state.field, value: state.value,
    }
}

fn selection_projection_insert(state: SelectionProjectionFixture, key: &str, value: &str)
    -> (out: SelectionProjectionFixture)
    requires state.phase == 1,
    ensures out.phase == 2, out.retained == state.retained,
        out.removed == state.removed, out.field@ == key@, out.value@ == value@,
{
    SelectionProjectionFixture {
        phase: 2, retained: state.retained, removed: state.removed,
        field: key.to_owned(), value: value.to_owned(),
    }
}

fn selection_projection_never_remove(state: SelectionProjectionFixture, key: &str)
    -> (out: SelectionProjectionFixture)
    requires false,
    ensures false,
{
    panic!();
}

fn selection_projection_never_insert(state: SelectionProjectionFixture, key: &str, value: &str)
    -> (out: SelectionProjectionFixture)
    requires false,
    ensures false,
{
    panic!();
}

fn selection_projection_fixture(state: SelectionProjectionFixture)
    -> (out: SelectionProjectionFixture)
    requires state.phase == 0,
    ensures out.phase == 2, out.retained == state.retained,
        out.removed@ == "sha256"@, out.field@ == "schema"@,
        out.value@ == "chrono-registry-selection/v1"@,
{
    let result = policy::normalize_registry_selection_object(
        Some(state), selection_projection_remove, selection_projection_insert,
    );
    match result {
        None => { panic!(); },
        Some(out) => {
            proof {
                let (middle, removed, field, value) = choose|
                    middle: SelectionProjectionFixture, removed: &str, field: &str, value: &str|
                    removed@ == "sha256"@ && field@ == "schema"@
                    && value@ == "chrono-registry-selection/v1"@
                    && selection_projection_remove.ensures((state, removed), middle)
                    && selection_projection_insert.ensures((middle, field, value), out);
            }
            out
        },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn selection_projection_without_object_never_calls_either_interface() {
    let out = policy::normalize_registry_selection_object(
        None::<SelectionProjectionFixture>,
        selection_projection_never_remove, selection_projection_never_insert,
    );
    expect_status_true(out.is_none());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn selection_projection_preserves_empty_metadata_and_exact_schema() {
    let out = selection_projection_fixture(SelectionProjectionFixture {
        phase: 0, retained: "".to_owned(), removed: "old digest".to_owned(),
        field: "old field".to_owned(), value: "old schema".to_owned(),
    });
    expect_status_true(out.phase == 2);
    expect_status_text(out.retained.as_str(), "");
    expect_status_text(out.removed.as_str(), "sha256");
    expect_status_text(out.field.as_str(), "schema");
    expect_status_text(out.value.as_str(), "chrono-registry-selection/v1");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn selection_projection_preserves_unicode_nul_and_lf_metadata() {
    let out = selection_projection_fixture(SelectionProjectionFixture {
        phase: 0, retained: "原始/é\0\n完整尾部".to_owned(), removed: "摘要\0\n".to_owned(),
        field: "schema\0suffix".to_owned(), value: "chrono-git-config-selection/v1".to_owned(),
    });
    expect_status_true(out.phase == 2);
    expect_status_text(out.retained.as_str(), "原始/é\0\n完整尾部");
    expect_status_text(out.removed.as_str(), "sha256");
    expect_status_text(out.field.as_str(), "schema");
    expect_status_text(out.value.as_str(), "chrono-registry-selection/v1");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn selection_projection_already_matching_schema_still_performs_both_operations() {
    let out = selection_projection_fixture(SelectionProjectionFixture {
        phase: 0, retained: "retained".to_owned(), removed: "sha256".to_owned(),
        field: "schema".to_owned(), value: "chrono-registry-selection/v1".to_owned(),
    });
    expect_status_true(out.phase == 2);
    expect_status_text(out.retained.as_str(), "retained");
    expect_status_text(out.removed.as_str(), "sha256");
    expect_status_text(out.field.as_str(), "schema");
    expect_status_text(out.value.as_str(), "chrono-registry-selection/v1");
}

// 这些分支在普通 Rust 测试中也执行；证明不能替代真实调用的断言。
fn expect_status_true(actual: bool)
    requires actual,
{
    if !actual {
        panic!();
    }
}

fn expect_status_text(actual: &str, expected: &str)
    requires actual@ == expected@,
{
    let equal = scope_text::equal_text(actual, expected);
    expect_status_true(equal);
}

fn expect_optional_text(actual: &Option<String>, expected: &Option<String>)
    requires policy::optional_text(actual) == policy::optional_text(expected),
{
    match (actual, expected) {
        (Some(actual), Some(expected)) => {
            expect_status_text(actual.as_str(), expected.as_str());
        },
        (None, None) => {},
        _ => { panic!(); },
    }
}

fn expect_some_text(actual: &Option<String>, expected: &str)
    requires policy::optional_text(actual) == Some(expected@),
{
    match actual {
        Some(actual) => { expect_status_text(actual.as_str(), expected); },
        None => { panic!(); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_snapshot_completion_keeps_empty_documents_and_absent_selection()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    let bytes: std::collections::BTreeMap<String, Vec<u8>> = std::collections::BTreeMap::new();
    let values: std::collections::BTreeMap<String, u64> = std::collections::BTreeMap::new();
    let out = policy::registry_snapshot_complete(
        "".to_owned(), "入口é\0\n尾部".to_owned(), None, Ok((bytes, values)),
    );
    match out {
        Err(_) => { panic!(); },
        Ok(snapshot) => {
            expect_status_text(snapshot.entry_path.as_str(), "");
            expect_status_text(snapshot.effective_path.as_str(), "入口é\0\n尾部");
            expect_status_true(snapshot.bytes.len() == 0 && snapshot.values.len() == 0);
            expect_status_true(snapshot.selection.is_none());
        },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_snapshot_completion_keeps_complete_documents_and_identity()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    let entry = "a/entry\0\n".to_owned();
    let effective = "b/目标é\0\n".to_owned();
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
        reveal_strlit("a/entry\0\n"); reveal_strlit("b/目标é\0\n");
        assert(entry@.len() != effective@.len());
        assert(entry != effective);
    }
    let mut bytes = std::collections::BTreeMap::new();
    let mut values = std::collections::BTreeMap::new();
    bytes.insert(entry.clone(), vec![0u8, 255, 10]);
    bytes.insert(effective.clone(), vec![17u8, 0, 254]);
    values.insert(entry.clone(), u64::MAX);
    values.insert(effective.clone(), 0u64);
    let out = policy::registry_snapshot_complete(
        entry.clone(), effective.clone(), Some(71u64), Ok((bytes, values)),
    );
    match out {
        Err(_) => { panic!(); },
        Ok(snapshot) => {
            expect_status_text(snapshot.entry_path.as_str(), entry.as_str());
            expect_status_text(snapshot.effective_path.as_str(), effective.as_str());
            expect_status_true(snapshot.bytes.len() == 2 && snapshot.values.len() == 2);
            expect_registry_pair(&snapshot.bytes, &snapshot.values, &entry, &[0u8, 255, 10], u64::MAX);
            expect_registry_pair(&snapshot.bytes, &snapshot.values, &effective, &[17u8, 0, 254], 0u64);
            match snapshot.selection {
                Some(value) => { expect_status_true(value == 71u64); },
                None => { panic!(); },
            }
        },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_snapshot_completion_returns_the_full_original_error() {
    let out = policy::registry_snapshot_complete::<u64>(
        "入口".to_owned(), "目标".to_owned(), Some(u64::MAX),
        Err("registry 失败é\0\n完整尾部".to_owned()),
    );
    match out {
        Ok(_) => { panic!(); },
        Err(error) => { expect_status_text(error.as_str(), "registry 失败é\0\n完整尾部"); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_snapshot_completion_keeps_empty_failure_distinct_from_success() {
    let out = policy::registry_snapshot_complete::<u64>(
        "".to_owned(), "".to_owned(), None, Err("".to_owned()),
    );
    match out {
        Ok(_) => { panic!(); },
        Err(error) => { expect_status_text(error.as_str(), ""); },
    }
}

fn expect_order(actual: Ordering, expected: Ordering)
    requires actual == expected,
{
    let equal = match (actual, expected) {
        (Ordering::Less, Ordering::Less) => true,
        (Ordering::Equal, Ordering::Equal) => true,
        (Ordering::Greater, Ordering::Greater) => true,
        _ => false,
    };
    expect_status_true(equal);
}

#[cfg(verus_keep_ghost)]
fn report_scope_invokes_only_the_matching_branch(unit_id: &str, manifest_path: &str) {
    use policy::scopes::Scope;
    let unit = Scope::Unit { unit: unit_id.to_owned() };
    let from_unit = unit.dispatch_report_path(
        |actual: &String| -> (out: Result<String, String>)
            requires actual@ == unit_id@,
            ensures out is Ok && out->Ok_0@ == unit_id@,
            { Ok(actual.clone()) },
        |_: &String| -> Result<String, String> requires false, { Ok(String::new()) },
    );
    assert(from_unit is Ok && from_unit->Ok_0@ == unit_id@);

    let collect = Scope::Collect { manifest: manifest_path.to_owned() };
    let from_collect = collect.dispatch_report_path(
        |_: &String| -> Result<String, String> requires false, { Ok(String::new()) },
        |actual: &String| -> (out: Result<String, String>)
            requires actual@ == manifest_path@,
            ensures out is Err && out->Err_0@ == manifest_path@,
            { Err(actual.clone()) },
    );
    assert(from_collect is Err && from_collect->Err_0@ == manifest_path@);
}

fn scope_preserves_full_text(text: &str) {
    use policy::scopes::Selection;
    let unit = policy::scopes::Scope::Unit { unit: text.to_owned() };
    let collect = policy::scopes::Scope::Collect { manifest: text.to_owned() };
    let cloned_unit = unit.clone();
    let cloned_collect = collect.clone();
    expect_status_true(cloned_unit.eq(&unit));
    expect_status_true(cloned_collect.eq(&collect));
    expect_status_true(!unit.eq(&collect));
    expect_status_true(!collect.eq(&unit));

    let short_unit = unit.short_argv();
    let full_unit = unit.argv();
    let short_collect = collect.short_argv();
    let full_collect = collect.argv();
    expect_status_true(short_unit.len() == 2);
    expect_status_true(scope_text::equal_text(short_unit[0].as_str(), "--unit"));
    expect_status_true(scope_text::equal_text(short_unit[1].as_str(), text));
    expect_status_true(scope_text::equal_text(full_unit[0].as_str(), "--unit"));
    expect_status_true(scope_text::equal_text(full_unit[1].as_str(), text));
    expect_status_true(short_collect.len() == 1);
    expect_status_true(scope_text::equal_text(short_collect[0].as_str(), "--collect"));
    expect_status_true(scope_text::equal_text(full_collect[0].as_str(), "--collect"));
    expect_status_true(scope_text::equal_text(full_collect[1].as_str(), text));
    let request = Selection::Unit { unit: text.to_owned() };
    let args = request.argv();
    expect_status_true(args.len() == 2);
    expect_status_text(args[0].as_str(), "--unit");
    expect_status_text(args[1].as_str(), text);
    expect_status_true(!request.matches(&None));
    expect_status_true(request.matches(&Some(unit)));
    expect_status_true(!request.matches(&Some(cloned_collect)));
    expect_status_true(Selection::Collect.matches(&Some(collect)));
    expect_status_true(!Selection::Collect.matches(&Some(cloned_unit)));
}

fn distinct_scope_texts(first: &str, second: &str)
    requires first@ != second@,
{
    let a = policy::scopes::Scope::Unit { unit: first.to_owned() };
    let b = policy::scopes::Scope::Unit { unit: second.to_owned() };
    let c = policy::scopes::Scope::Collect { manifest: first.to_owned() };
    let d = policy::scopes::Scope::Collect { manifest: second.to_owned() };
    expect_status_true(!a.eq(&b));
    expect_status_true(!b.eq(&a));
    expect_status_true(!c.eq(&d));
    expect_status_true(!d.eq(&c));
    let request = policy::scopes::Selection::Unit { unit: first.to_owned() };
    expect_status_true(!request.matches(&Some(b)));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn scope_arguments_and_cloning_keep_complete_text_and_variant() {
    scope_preserves_full_text("");
    scope_preserves_full_text("runner");
    scope_preserves_full_text(".chrono-harness/state/with spaces/清单.json");
    scope_preserves_full_text("--collect\0\n\r");
    scope_preserves_full_text("é");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn scope_equality_rejects_prefix_case_and_unicode_normalization() {
    proof {
        reveal_strlit("unit"); reveal_strlit("unit\0");
        reveal_strlit("é"); reveal_strlit("e\u{301}");
        reveal_strlit("A"); reveal_strlit("a");
        assert("unit"@.len() == 4 && "unit\0"@.len() == 5);
        assert("é"@.len() == 1 && "e\u{301}"@.len() == 2);
        assert("A"@[0] != "a"@[0]);
    }
    distinct_scope_texts("unit", "unit\0");
    distinct_scope_texts("é", "e\u{301}");
    distinct_scope_texts("A", "a");
}

fn expect(a: &Status, b: &Status, expected: bool)
    requires expected == (*a == *b),
{
    let observed = a.eq(b);
    assert(observed == expected);
    expect_status_true(observed == expected);
    let cloned = a.clone();
    assert(cloned == *a);
    expect_status_true(cloned.eq(a));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn all_status_pairs_preserve_variant_identity_and_cloning() {
    expect(&Status::Passed, &Status::Passed, true);
    expect(&Status::Passed, &Status::Failed, false);
    expect(&Status::Passed, &Status::NotRequired, false);
    expect(&Status::Passed, &Status::Blocked, false);
    expect(&Status::Failed, &Status::Passed, false);
    expect(&Status::Failed, &Status::Failed, true);
    expect(&Status::Failed, &Status::NotRequired, false);
    expect(&Status::Failed, &Status::Blocked, false);
    expect(&Status::NotRequired, &Status::Passed, false);
    expect(&Status::NotRequired, &Status::Failed, false);
    expect(&Status::NotRequired, &Status::NotRequired, true);
    expect(&Status::NotRequired, &Status::Blocked, false);
    expect(&Status::Blocked, &Status::Passed, false);
    expect(&Status::Blocked, &Status::Failed, false);
    expect(&Status::Blocked, &Status::NotRequired, false);
    expect(&Status::Blocked, &Status::Blocked, true);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn severity_maximum_keeps_all_sixteen_expected_results() {
    let pp = WireStatus::Pass.maximum(WireStatus::Pass);
    let pw = WireStatus::Pass.maximum(WireStatus::Warn);
    let pf = WireStatus::Pass.maximum(WireStatus::Fail);
    let pe = WireStatus::Pass.maximum(WireStatus::Error);
    assert(pp == WireStatus::Pass && pw == WireStatus::Warn
        && pf == WireStatus::Fail && pe == WireStatus::Error);
    expect_status_true(pp.eq(&WireStatus::Pass) && pw.eq(&WireStatus::Warn)
        && pf.eq(&WireStatus::Fail) && pe.eq(&WireStatus::Error));
    let wp = WireStatus::Warn.maximum(WireStatus::Pass);
    let ww = WireStatus::Warn.maximum(WireStatus::Warn);
    let wf = WireStatus::Warn.maximum(WireStatus::Fail);
    let we = WireStatus::Warn.maximum(WireStatus::Error);
    assert(wp == WireStatus::Warn && ww == WireStatus::Warn
        && wf == WireStatus::Fail && we == WireStatus::Error);
    expect_status_true(wp.eq(&WireStatus::Warn) && ww.eq(&WireStatus::Warn)
        && wf.eq(&WireStatus::Fail) && we.eq(&WireStatus::Error));
    let fp = WireStatus::Fail.maximum(WireStatus::Pass);
    let fw = WireStatus::Fail.maximum(WireStatus::Warn);
    let ff = WireStatus::Fail.maximum(WireStatus::Fail);
    let fe = WireStatus::Fail.maximum(WireStatus::Error);
    assert(fp == WireStatus::Fail && fw == WireStatus::Fail
        && ff == WireStatus::Fail && fe == WireStatus::Error);
    expect_status_true(fp.eq(&WireStatus::Fail) && fw.eq(&WireStatus::Fail)
        && ff.eq(&WireStatus::Fail) && fe.eq(&WireStatus::Error));
    let ep = WireStatus::Error.maximum(WireStatus::Pass);
    let ew = WireStatus::Error.maximum(WireStatus::Warn);
    let ef = WireStatus::Error.maximum(WireStatus::Fail);
    let ee = WireStatus::Error.maximum(WireStatus::Error);
    assert(ep == WireStatus::Error && ew == WireStatus::Error
        && ef == WireStatus::Error && ee == WireStatus::Error);
    expect_status_true(ep.eq(&WireStatus::Error) && ew.eq(&WireStatus::Error)
        && ef.eq(&WireStatus::Error) && ee.eq(&WireStatus::Error));
}

fn severity_maximum_keeps_idempotence_commutativity_and_associativity(
    a: WireStatus, b: WireStatus, c: WireStatus,
) {
    let aa = a.clone().maximum(a.clone());
    assert(aa == a);
    expect_status_true(aa.eq(&a));
    let ab = a.clone().maximum(b.clone());
    let ba = b.clone().maximum(a.clone());
    assert(ab == ba);
    expect_status_true(ab.eq(&ba));
    let left = ab.maximum(c.clone());
    let bc = b.maximum(c);
    let right = a.maximum(bc);
    assert(left == right);
    expect_status_true(left.eq(&right));
}

fn protocol_pair(a: &WireStatus, b: &WireStatus, expected: Ordering)
    requires expected == a.order_spec(b),
        (expected == Ordering::Equal) == (*a == *b),
{
    let cmp = a.cmp(b);
    let partial = a.partial_cmp(b);
    let equal = a.eq(b);
    let cloned = a.clone();
    assert(cmp == expected);
    expect_order(cmp, expected);
    assert(partial == Some(expected));
    match partial {
        Some(value) => { expect_order(value, expected); },
        None => { panic!(); },
    }
    assert(equal == (expected == Ordering::Equal));
    let expected_equal = match expected { Ordering::Equal => true, _ => false };
    expect_status_true(equal == expected_equal);
    assert(cloned == *a);
    expect_status_true(cloned.eq(a));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn protocol_state_order_keeps_all_sixteen_pairs_and_exact_exits() {
    protocol_pair(&WireStatus::Pass, &WireStatus::Pass, Ordering::Equal);
    protocol_pair(&WireStatus::Pass, &WireStatus::Warn, Ordering::Less);
    protocol_pair(&WireStatus::Pass, &WireStatus::Fail, Ordering::Less);
    protocol_pair(&WireStatus::Pass, &WireStatus::Error, Ordering::Less);
    protocol_pair(&WireStatus::Warn, &WireStatus::Pass, Ordering::Greater);
    protocol_pair(&WireStatus::Warn, &WireStatus::Warn, Ordering::Equal);
    protocol_pair(&WireStatus::Warn, &WireStatus::Fail, Ordering::Less);
    protocol_pair(&WireStatus::Warn, &WireStatus::Error, Ordering::Less);
    protocol_pair(&WireStatus::Fail, &WireStatus::Pass, Ordering::Greater);
    protocol_pair(&WireStatus::Fail, &WireStatus::Warn, Ordering::Greater);
    protocol_pair(&WireStatus::Fail, &WireStatus::Fail, Ordering::Equal);
    protocol_pair(&WireStatus::Fail, &WireStatus::Error, Ordering::Less);
    protocol_pair(&WireStatus::Error, &WireStatus::Pass, Ordering::Greater);
    protocol_pair(&WireStatus::Error, &WireStatus::Warn, Ordering::Greater);
    protocol_pair(&WireStatus::Error, &WireStatus::Fail, Ordering::Greater);
    protocol_pair(&WireStatus::Error, &WireStatus::Error, Ordering::Equal);
    let pass = WireStatus::Pass.exit_code();
    let warn = WireStatus::Warn.exit_code();
    let fail = WireStatus::Fail.exit_code();
    let error = WireStatus::Error.exit_code();
    assert(pass == 0 && warn == 0 && fail == 1 && error == 2);
    expect_status_true(pass == 0 && warn == 0 && fail == 1 && error == 2);
}

// 任意完整文本和任意 i32 退出码；预期直接列出协议四态的数字合同。
fn header_exits(protocol: &str, id: &str, judge: &str, exit: i32) {
    let pass = policy::wire_header_matches(
        protocol, id, judge, &WireStatus::Pass, exit, protocol, id, judge);
    let warn = policy::wire_header_matches(
        protocol, id, judge, &WireStatus::Warn, exit, protocol, id, judge);
    let fail = policy::wire_header_matches(
        protocol, id, judge, &WireStatus::Fail, exit, protocol, id, judge);
    let error = policy::wire_header_matches(
        protocol, id, judge, &WireStatus::Error, exit, protocol, id, judge);
    assert(pass == (exit == 0) && warn == (exit == 0)
        && fail == (exit == 1) && error == (exit == 2));
    expect_status_true(pass == (exit == 0) && warn == (exit == 0)
        && fail == (exit == 1) && error == (exit == 2));
}

fn mismatched_headers(a: &str, b: &str)
    requires a@ != b@,
{
    let protocol = policy::wire_header_matches(
        b, a, a, &WireStatus::Pass, 0, a, a, a);
    let request = policy::wire_header_matches(
        a, b, a, &WireStatus::Pass, 0, a, a, a);
    let judge = policy::wire_header_matches(
        a, a, b, &WireStatus::Pass, 0, a, a, a);
    assert(!protocol && !request && !judge);
    expect_status_true(!protocol && !request && !judge);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn response_header_keeps_empty_full_text_and_integer_boundaries() {
    header_exits("", "", "", 0);
    header_exits("chrono-judge/v1", "请求\0", "é", 0);
    header_exits("chrono-judge/v1", "请求\0", "é", 1);
    header_exits("chrono-judge/v1", "请求\0", "é", 2);
    header_exits("chrono-judge/v1", "请求\0", "é", -1);
    header_exits("chrono-judge/v1", "请求\0", "é", i32::MIN);
    header_exits("chrono-judge/v1", "请求\0", "é", i32::MAX);
    proof {
        reveal_strlit("request"); reveal_strlit("request\0");
        reveal_strlit("é"); reveal_strlit("e\u{301}");
        assert("request"@.len() == 7 && "request\0"@.len() == 8);
        assert("é"@.len() == 1 && "e\u{301}"@.len() == 2);
    }
    mismatched_headers("request", "request\0");
    mismatched_headers("é", "e\u{301}");
}

fn finding(level: &str) -> (out: policy::Finding)
    ensures out.level@ == level@, out.code@ == "fixture"@,
        out.message@ == "independent expectation"@,
        out.delta_refs@ == Seq::<String>::empty(), out.causes@ == Seq::<String>::empty(),
{
    policy::Finding { code: "fixture".to_owned(), level: level.to_owned(),
        message: "independent expectation".to_owned(), delta_refs: Vec::new(), causes: Vec::new() }
}

fn append_case(mut status: WireStatus, severity: WireStatus, expected: WireStatus)
    requires expected == (if status.rank_spec() >= severity.rank_spec() { status } else { severity }),
{
    let mut rows: Vec<policy::Finding> = Vec::new();
    policy::append_finding(&mut status, &mut rows, severity, finding("error"));
    assert(status == expected);
    expect_status_true(status.eq(&expected));
    assert(rows.len() == 1 && rows@[0].level@ == "error"@);
    expect_status_true(rows.len() == 1);
    expect_status_text(rows[0].level.as_str(), "error");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recording_finding_keeps_the_highest_of_all_sixteen_status_pairs() {
    append_case(WireStatus::Pass, WireStatus::Pass, WireStatus::Pass);
    append_case(WireStatus::Pass, WireStatus::Warn, WireStatus::Warn);
    append_case(WireStatus::Pass, WireStatus::Fail, WireStatus::Fail);
    append_case(WireStatus::Pass, WireStatus::Error, WireStatus::Error);
    append_case(WireStatus::Warn, WireStatus::Pass, WireStatus::Warn);
    append_case(WireStatus::Warn, WireStatus::Warn, WireStatus::Warn);
    append_case(WireStatus::Warn, WireStatus::Fail, WireStatus::Fail);
    append_case(WireStatus::Warn, WireStatus::Error, WireStatus::Error);
    append_case(WireStatus::Fail, WireStatus::Pass, WireStatus::Fail);
    append_case(WireStatus::Fail, WireStatus::Warn, WireStatus::Fail);
    append_case(WireStatus::Fail, WireStatus::Fail, WireStatus::Fail);
    append_case(WireStatus::Fail, WireStatus::Error, WireStatus::Error);
    append_case(WireStatus::Error, WireStatus::Pass, WireStatus::Error);
    append_case(WireStatus::Error, WireStatus::Warn, WireStatus::Error);
    append_case(WireStatus::Error, WireStatus::Fail, WireStatus::Error);
    append_case(WireStatus::Error, WireStatus::Error, WireStatus::Error);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn recording_findings_keeps_history_duplicates_and_complete_fields() {
    let first = finding("info");
    let next = policy::Finding {
        code: "根\0".to_owned(), level: "warning".to_owned(), message: "é\0".to_owned(),
        delta_refs: vec!["/根\0".to_owned(), "".to_owned(), "/根\0".to_owned()],
        causes: vec!["z".to_owned(), "原因\0".to_owned()],
    };
    let mut rows = vec![first, next.clone()];
    let mut status = WireStatus::Error;
    policy::append_finding(&mut status, &mut rows, WireStatus::Warn, next);
    assert(status == WireStatus::Error && rows.len() == 3);
    expect_status_true(status.eq(&WireStatus::Error) && rows.len() == 3);
    assert(rows@[0].level@ == "info"@);
    expect_status_text(rows[0].level.as_str(), "info");
    assert(rows@[1].code@ == rows@[2].code@ && rows@[2].code@ == "根\0"@);
    expect_status_text(rows[1].code.as_str(), "根\0");
    expect_status_text(rows[2].code.as_str(), "根\0");
    assert(rows@[1].level@ == rows@[2].level@ && rows@[2].level@ == "warning"@);
    expect_status_text(rows[1].level.as_str(), "warning");
    expect_status_text(rows[2].level.as_str(), "warning");
    assert(rows@[1].message@ == rows@[2].message@ && rows@[2].message@ == "é\0"@);
    expect_status_text(rows[1].message.as_str(), "é\0");
    expect_status_text(rows[2].message.as_str(), "é\0");
    assert(rows@[1].delta_refs@ == rows@[2].delta_refs@);
    assert(rows@[2].delta_refs.len() == 3);
    expect_status_true(rows[1].delta_refs.len() == 3 && rows[2].delta_refs.len() == 3);
    assert(rows@[2].delta_refs@[0]@ == "/根\0"@ && rows@[2].delta_refs@[1]@ == ""@
        && rows@[2].delta_refs@[2]@ == "/根\0"@);
    expect_status_true(rows[1].delta_refs.len() == 3 && rows[2].delta_refs.len() == 3);
    expect_status_text(rows[1].delta_refs[0].as_str(), "/根\0");
    expect_status_text(rows[1].delta_refs[1].as_str(), "");
    expect_status_text(rows[1].delta_refs[2].as_str(), "/根\0");
    expect_status_text(rows[2].delta_refs[0].as_str(), "/根\0");
    expect_status_text(rows[2].delta_refs[1].as_str(), "");
    expect_status_text(rows[2].delta_refs[2].as_str(), "/根\0");
    assert(rows@[1].causes@ == rows@[2].causes@ && rows@[2].causes.len() == 2);
    assert(rows@[2].causes@[0]@ == "z"@ && rows@[2].causes@[1]@ == "原因\0"@);
    expect_status_true(rows[1].causes.len() == 2 && rows[2].causes.len() == 2);
    expect_status_text(rows[1].causes[0].as_str(), "z");
    expect_status_text(rows[1].causes[1].as_str(), "原因\0");
    expect_status_text(rows[2].causes[0].as_str(), "z");
    expect_status_text(rows[2].causes[1].as_str(), "原因\0");
}

fn expected_statuses(findings: &[policy::Finding], pass: bool, warn: bool, fail: bool, error: bool)
    requires
        pass == policy::finding_status_agreement(&WireStatus::Pass, findings@),
        warn == policy::finding_status_agreement(&WireStatus::Warn, findings@),
        fail == policy::finding_status_agreement(&WireStatus::Fail, findings@),
        error == policy::finding_status_agreement(&WireStatus::Error, findings@),
{
    let observed_pass = policy::findings_match_status(&WireStatus::Pass, findings);
    let observed_warn = policy::findings_match_status(&WireStatus::Warn, findings);
    let observed_fail = policy::findings_match_status(&WireStatus::Fail, findings);
    let observed_error = policy::findings_match_status(&WireStatus::Error, findings);
    assert(observed_pass == pass && observed_warn == warn
        && observed_fail == fail && observed_error == error);
    expect_status_true(observed_pass == pass && observed_warn == warn
        && observed_fail == fail && observed_error == error);
}

proof fn level_projection(rows: Seq<policy::Finding>, levels: Seq<Seq<char>>, level: Seq<char>)
    requires rows.len() == levels.len(),
        forall|i: int| 0 <= i < rows.len() ==> (#[trigger] rows[i]).level@ == levels[i],
    ensures policy::finding_level_present(rows, level) == levels.contains(level),
{
    if policy::finding_level_present(rows, level) {
        let i = choose|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).level@ == level;
        assert(levels[i] == level);
        assert(levels.contains(level));
    }
    if levels.contains(level) {
        let i = choose|i: int| 0 <= i < levels.len() && #[trigger] levels[i] == level;
        assert(rows[i].level@ == level);
        assert(policy::finding_level_present(rows, level));
    }
}

proof fn known_levels(rows: Seq<policy::Finding>, levels: Seq<Seq<char>>)
    requires rows.len() == levels.len(),
        forall|i: int| 0 <= i < rows.len() ==> (#[trigger] rows[i]).level@ == levels[i],
    ensures
        policy::finding_level_present(rows, "error"@) == levels.contains("error"@),
        policy::finding_level_present(rows, "warning"@) == levels.contains("warning"@),
{
    level_projection(rows, levels, "error"@);
    level_projection(rows, levels, "warning"@);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn protocol_findings_cover_the_complete_presence_truth_table() {
    proof {
        reveal_strlit("info"); reveal_strlit("warning"); reveal_strlit("error");
        assert("info"@.len() == 4 && "warning"@.len() == 7 && "error"@.len() == 5);
    }
    let empty: Vec<policy::Finding> = Vec::new();
    expected_statuses(&empty, true, false, false, false);
    let only_info = vec![finding("info"), finding("info")];
    proof {
        known_levels(only_info@, seq!["info"@, "info"@]);
        assert(!policy::finding_level_present(only_info@, "error"@));
        assert(!policy::finding_level_present(only_info@, "warning"@));
        assert(policy::finding_status_agreement(&WireStatus::Pass, only_info@));
    }
    expected_statuses(&only_info, true, false, false, false);
    let warning = vec![finding("info"), finding("warning"), finding("warning")];
    proof { known_levels(warning@, seq!["info"@, "warning"@, "warning"@]); }
    expected_statuses(&warning, false, true, false, false);
    let error = vec![finding("error"), finding("info"), finding("error")];
    proof { known_levels(error@, seq!["error"@, "info"@, "error"@]); }
    expected_statuses(&error, false, false, true, true);
    let both = vec![finding("warning"), finding("error"), finding("info")];
    proof { known_levels(both@, seq!["warning"@, "error"@, "info"@]); }
    expected_statuses(&both, false, false, true, true);
    let reversed = vec![finding("error"), finding("warning")];
    proof { known_levels(reversed@, seq!["error"@, "warning"@]); }
    expected_statuses(&reversed, false, false, true, true);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn protocol_level_matching_uses_the_entire_real_field() {
    proof {
        reveal_strlit("info"); reveal_strlit("warning"); reveal_strlit("error");
        reveal_strlit("ERROR"); reveal_strlit("warning\0"); reveal_strlit("警告"); reveal_strlit("");
        assert("info"@.len() == 4 && "warning"@.len() == 7 && "error"@.len() == 5);
        assert("ERROR"@.len() == 5 && "warning\0"@.len() == 8
            && "警告"@.len() == 2 && ""@.len() == 0);
        assert("ERROR"@[0] != "error"@[0]);
    }
    let irrelevant = vec![finding("ERROR"), finding("warning\0"), finding("警告"), finding("")];
    proof { known_levels(irrelevant@, seq!["ERROR"@, "warning\0"@, "警告"@, ""@]); }
    expected_statuses(&irrelevant, true, false, false, false);
    let misleading_fields = policy::Finding {
        code: "error".to_owned(), level: "info".to_owned(), message: "warning".to_owned(),
        delta_refs: vec!["error".to_owned()], causes: vec!["warning".to_owned()],
    };
    let rows = vec![misleading_fields];
    proof { known_levels(rows@, seq!["info"@]); }
    expected_statuses(&rows, true, false, false, false);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn actual_finding_clone_keeps_complete_fields_and_reference_order() {
    let original = policy::Finding {
        code: "根\0".to_owned(), level: "warning".to_owned(), message: "é\0".to_owned(),
        delta_refs: vec!["/根\0".to_owned(), "".to_owned(), "/根\0".to_owned()],
        causes: vec!["z".to_owned(), "原因\0".to_owned()],
    };
    let copied = original.clone();
    assert(copied.code@ == "根\0"@ && copied.level@ == "warning"@ && copied.message@ == "é\0"@);
    expect_status_text(copied.code.as_str(), "根\0");
    expect_status_text(copied.level.as_str(), "warning");
    expect_status_text(copied.message.as_str(), "é\0");
    assert(copied.delta_refs.len() == 3 && copied.causes.len() == 2);
    expect_status_true(copied.delta_refs.len() == 3 && copied.causes.len() == 2);
    assert(copied.delta_refs@[0]@ == "/根\0"@ && copied.delta_refs@[1]@ == ""@
        && copied.delta_refs@[2]@ == "/根\0"@);
    assert(copied.causes@[0]@ == "z"@ && copied.causes@[1]@ == "原因\0"@);
    expect_status_text(copied.delta_refs[0].as_str(), "/根\0");
    expect_status_text(copied.delta_refs[1].as_str(), "");
    expect_status_text(copied.delta_refs[2].as_str(), "/根\0");
    expect_status_text(copied.causes[0].as_str(), "z");
    expect_status_text(copied.causes[1].as_str(), "原因\0");
}

fn finding_fields_preserve_nonempty_full_text(code: &str, message: &str, reference: &str)
    requires code@.len() > 0, message@.len() > 0,
{
    let refs = vec![reference.to_owned(), reference.to_owned()];
    let info = policy::Finding { code: code.to_owned(), message: message.to_owned(),
        level: "info".to_owned(), delta_refs: refs, causes: vec!["".to_owned()] };
    let accepted = policy::valid_finding_fields(&info);
    assert(accepted);
    expect_status_true(accepted);
    let warning = policy::Finding { level: "warning".to_owned(), ..info.clone() };
    let accepted = policy::valid_finding_fields(&warning);
    assert(accepted);
    expect_status_true(accepted);
    let error = policy::Finding { level: "error".to_owned(), ..info.clone() };
    let accepted = policy::valid_finding_fields(&error);
    assert(accepted);
    expect_status_true(accepted);
    assert(info.delta_refs.len() == 2 && info.delta_refs@[0]@ == reference@
        && info.delta_refs@[1]@ == reference@);
    expect_status_true(info.delta_refs.len() == 2);
    expect_status_text(info.delta_refs[0].as_str(), reference);
    expect_status_text(info.delta_refs[1].as_str(), reference);
}

fn empty_finding_fields_are_rejected(code: &str, message: &str, level: &str) {
    proof { reveal_strlit(""); }
    let refs = vec!["/records/x".to_owned()];
    let no_code = policy::Finding { code: "".to_owned(), message: message.to_owned(),
        level: level.to_owned(), delta_refs: refs.clone(), causes: Vec::new() };
    let accepted = policy::valid_finding_fields(&no_code);
    assert(!accepted);
    expect_status_true(!accepted);
    let no_message = policy::Finding { code: code.to_owned(), message: "".to_owned(),
        level: level.to_owned(), delta_refs: refs, causes: Vec::new() };
    let accepted = policy::valid_finding_fields(&no_message);
    assert(!accepted);
    expect_status_true(!accepted);
    let no_refs = policy::Finding { code: code.to_owned(), message: message.to_owned(),
        level: level.to_owned(), delta_refs: Vec::new(), causes: Vec::new() };
    let accepted = policy::valid_finding_fields(&no_refs);
    assert(!accepted);
    expect_status_true(!accepted);
}

fn noncanonical_finding_level_is_rejected(level: &str)
    requires level@ != "info"@, level@ != "warning"@, level@ != "error"@,
{
    let finding = policy::Finding { code: "E".to_owned(), message: "m".to_owned(),
        level: level.to_owned(), delta_refs: vec!["/x".to_owned()], causes: Vec::new() };
    let accepted = policy::valid_finding_fields(&finding);
    assert(!accepted);
    expect_status_true(!accepted);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn finding_fields_keep_exact_levels_and_independent_empty_boundaries() {
    proof {
        reveal_strlit("E"); reveal_strlit("message"); reveal_strlit("根\0");
        reveal_strlit("é\n"); reveal_strlit(" "); reveal_strlit("\0");
        reveal_strlit(""); reveal_strlit("info"); reveal_strlit("warning"); reveal_strlit("error");
        reveal_strlit("Info"); reveal_strlit("warning "); reveal_strlit("error\0");
        reveal_strlit("information");
        assert(""@.len() == 0 && "info"@.len() == 4 && "warning"@.len() == 7
            && "error"@.len() == 5);
        assert("Info"@.len() == 4 && "Info"@[0] != "info"@[0]);
        assert("warning "@.len() == 8 && "error\0"@.len() == 6 && "information"@.len() == 11);
    }
    finding_fields_preserve_nonempty_full_text("E", "message", "/records/x");
    finding_fields_preserve_nonempty_full_text("根\0", "é\n", "");
    finding_fields_preserve_nonempty_full_text(" ", "\0", "路径\0");
    empty_finding_fields_are_rejected("E", "message", "info");
    empty_finding_fields_are_rejected("", "", "warning");
    noncanonical_finding_level_is_rejected("");
    noncanonical_finding_level_is_rejected("Info");
    noncanonical_finding_level_is_rejected("warning ");
    noncanonical_finding_level_is_rejected("error\0");
    noncanonical_finding_level_is_rejected("information");
}

proof fn zero_evidence_digest_is_valid()
    ensures policy::identifiers::digest_format(vstd::utf8::encode_utf8(
        "0000000000000000000000000000000000000000000000000000000000000000"@)),
{
    reveal_strlit("0000000000000000000000000000000000000000000000000000000000000000");
    assert(vstd::string::is_ascii("0000000000000000000000000000000000000000000000000000000000000000"));
    vstd::string::is_ascii_spec_bytes("0000000000000000000000000000000000000000000000000000000000000000");
    assert("0000000000000000000000000000000000000000000000000000000000000000"@.len() == 64);
}

fn evidence_kind_keeps_arbitrary_nonempty_text(kind: &str)
    requires kind@.len() > 0,
{
    proof {
        zero_evidence_digest_is_valid(); unicode_evidence_prefix_encoding();
        assert(".chrono-harness/state/".spec_bytes().len() == 22);
        assert(".chrono-harness/state/".spec_bytes().take(22) =~= ".chrono-harness/state/".spec_bytes());
        assert(policy::identifiers::digest_format(
            "0000000000000000000000000000000000000000000000000000000000000000".spec_bytes()));
        assert(policy::evidence_identity(".chrono-harness/state/", kind,
            "0000000000000000000000000000000000000000000000000000000000000000"));
    }
    let accepted = policy::valid_evidence_identity(".chrono-harness/state/", kind,
        "0000000000000000000000000000000000000000000000000000000000000000");
    assert(accepted);
    expect_status_true(accepted);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn evidence_identity_keeps_exact_prefix_and_nonempty_kind() {
    proof {
        reveal_strlit(".chrono-harness/state/"); reveal_strlit("report"); reveal_strlit("原件\0");
        reveal_strlit(".chrono-harness/state/../x");
        reveal_strlit(""); reveal_strlit(".chrono-harness/state"); reveal_strlit(".chrono-harness/states/x");
        reveal_strlit("/.chrono-harness/state/x"); reveal_strlit(".chrono-harness/State/x");
        reveal_strlit(".chrono-harness/state/x");
        zero_evidence_digest_is_valid(); unicode_evidence_prefix_encoding();
        assert(vstd::string::is_ascii(".chrono-harness/state/"));
        assert(vstd::string::is_ascii(""));
        assert(vstd::string::is_ascii(".chrono-harness/state"));
        assert(vstd::string::is_ascii(".chrono-harness/states/x"));
        assert(vstd::string::is_ascii("/.chrono-harness/state/x"));
        assert(vstd::string::is_ascii(".chrono-harness/State/x"));
        assert(vstd::string::is_ascii(".chrono-harness/state/x"));
        assert(vstd::string::is_ascii(".chrono-harness/state/../x"));
        assert(""@.len() == 0 && "report"@.len() == 6 && "原件\0"@.len() == 3);
        assert(".chrono-harness/state"@.len() == 21 && ".chrono-harness/states/x"@.len() == 24);
        assert("/.chrono-harness/state/x"@.len() == 24 && ".chrono-harness/State/x"@.len() == 23);
        vstd::string::is_ascii_spec_bytes(".chrono-harness/state/");
        vstd::string::is_ascii_spec_bytes("");
        vstd::string::is_ascii_spec_bytes(".chrono-harness/state");
        vstd::string::is_ascii_spec_bytes(".chrono-harness/states/x");
        vstd::string::is_ascii_spec_bytes("/.chrono-harness/state/x");
        vstd::string::is_ascii_spec_bytes(".chrono-harness/State/x");
        vstd::string::is_ascii_spec_bytes(".chrono-harness/state/x");
        vstd::string::is_ascii_spec_bytes(".chrono-harness/state/../x");
        assert(".chrono-harness/state/../x".spec_bytes().take(22)
            =~= ".chrono-harness/state/".spec_bytes());
        assert(".chrono-harness/states/x".spec_bytes()[21] == 115);
        assert(".chrono-harness/state/".spec_bytes()[21] == 47);
        assert("/.chrono-harness/state/x".spec_bytes()[0] == 47
            && ".chrono-harness/state/".spec_bytes()[0] == 46);
        assert(".chrono-harness/State/x".spec_bytes()[16] == 83
            && ".chrono-harness/state/".spec_bytes()[16] == 115);
    }
    let zero = "0000000000000000000000000000000000000000000000000000000000000000";
    evidence_kind_keeps_arbitrary_nonempty_text("report");
    evidence_kind_keeps_arbitrary_nonempty_text("原件\0");
    let accepted = policy::valid_evidence_identity(".chrono-harness/state/../x", "report", zero);
    assert(accepted);
    expect_status_true(accepted);
    let empty = policy::valid_evidence_identity("", "report", zero);
    let short = policy::valid_evidence_identity(".chrono-harness/state", "report", zero);
    let similar = policy::valid_evidence_identity(".chrono-harness/states/x", "report", zero);
    let absolute = policy::valid_evidence_identity("/.chrono-harness/state/x", "report", zero);
    let case = policy::valid_evidence_identity(".chrono-harness/State/x", "report", zero);
    assert(!empty);
    expect_status_true(!empty); assert(!short);
    expect_status_true(!short); assert(!similar);
    expect_status_true(!similar); assert(!absolute);
    expect_status_true(!absolute); assert(!case);
    expect_status_true(!case);
    let no_kind = policy::valid_evidence_identity(".chrono-harness/state/x", "", zero);
    assert(!no_kind);
    expect_status_true(!no_kind);
}

proof fn evidence_utf8_concat(prefix: Seq<char>, suffix: Seq<char>)
    ensures vstd::utf8::encode_utf8(prefix + suffix)
        == vstd::utf8::encode_utf8(prefix) + vstd::utf8::encode_utf8(suffix),
    decreases prefix.len(),
{
    if prefix.len() > 0 {
        evidence_utf8_concat(prefix.drop_first(), suffix);
        assert((prefix + suffix).drop_first() =~= prefix.drop_first() + suffix);
    } else {
        assert(prefix + suffix =~= suffix);
    }
}

proof fn unicode_evidence_prefix_encoding()
    ensures vstd::utf8::encode_utf8(".chrono-harness/state/"@).len() == 22,
        vstd::utf8::encode_utf8(".chrono-harness/state/中文\0"@).len() >= 22,
        vstd::utf8::encode_utf8(".chrono-harness/state/中文\0"@).take(22)
            == vstd::utf8::encode_utf8(".chrono-harness/state/"@),
{
    reveal_strlit(".chrono-harness/state/");
    reveal_strlit(".chrono-harness/state/中文\0");
    let prefix = ".chrono-harness/state/"@;
    let suffix = seq!['中', '文', '\0'];
    assert(".chrono-harness/state/中文\0"@ =~= prefix + suffix);
    assert(vstd::utf8::is_ascii_chars(prefix));
    vstd::utf8::is_ascii_chars_encode_utf8(prefix);
    evidence_utf8_concat(prefix, suffix);
    assert((vstd::utf8::encode_utf8(prefix) + vstd::utf8::encode_utf8(suffix)).take(22)
        =~= vstd::utf8::encode_utf8(prefix));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn evidence_identity_keeps_unicode_and_nul_suffix() {
    proof {
        unicode_evidence_prefix_encoding(); zero_evidence_digest_is_valid();
        reveal_strlit("report"); assert("report"@.len() == 6);
    }
    let accepted = policy::valid_evidence_identity(".chrono-harness/state/中文\0", "report",
        "0000000000000000000000000000000000000000000000000000000000000000");
    assert(accepted);
    expect_status_true(accepted);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn evidence_identity_rejects_missing_short_long_and_uppercase_digest() {
    proof {
        reveal_strlit("");
        reveal_strlit("000000000000000000000000000000000000000000000000000000000000000");
        reveal_strlit("00000000000000000000000000000000000000000000000000000000000000000");
        reveal_strlit("A000000000000000000000000000000000000000000000000000000000000000");
        assert(vstd::string::is_ascii(""));
        assert(vstd::string::is_ascii("000000000000000000000000000000000000000000000000000000000000000"));
        assert(vstd::string::is_ascii("00000000000000000000000000000000000000000000000000000000000000000"));
        assert(vstd::string::is_ascii("A000000000000000000000000000000000000000000000000000000000000000"));
        assert(""@.len() == 0);
        assert("000000000000000000000000000000000000000000000000000000000000000"@.len() == 63);
        assert("00000000000000000000000000000000000000000000000000000000000000000"@.len() == 65);
        assert("A000000000000000000000000000000000000000000000000000000000000000"@.len() == 64);
        assert("A000000000000000000000000000000000000000000000000000000000000000"@[0] == 'A');
        vstd::string::is_ascii_spec_bytes("");
        vstd::string::is_ascii_spec_bytes("000000000000000000000000000000000000000000000000000000000000000");
        vstd::string::is_ascii_spec_bytes("00000000000000000000000000000000000000000000000000000000000000000");
        vstd::string::is_ascii_spec_bytes("A000000000000000000000000000000000000000000000000000000000000000");
        assert("A000000000000000000000000000000000000000000000000000000000000000".spec_bytes()[0] == 65);
        assert(!policy::identifiers::oid_byte(
            "A000000000000000000000000000000000000000000000000000000000000000".spec_bytes()[0]));
    }
    let no_digest = policy::valid_evidence_identity(".chrono-harness/state/x", "report", "");
    let short_digest = policy::valid_evidence_identity(".chrono-harness/state/x", "report",
        "000000000000000000000000000000000000000000000000000000000000000");
    let long_digest = policy::valid_evidence_identity(".chrono-harness/state/x", "report",
        "00000000000000000000000000000000000000000000000000000000000000000");
    let upper_digest = policy::valid_evidence_identity(".chrono-harness/state/x", "report",
        "A000000000000000000000000000000000000000000000000000000000000000");
    assert(!no_digest);
    expect_status_true(!no_digest); assert(!short_digest);
    expect_status_true(!short_digest); assert(!long_digest);
    expect_status_true(!long_digest); assert(!upper_digest);
    expect_status_true(!upper_digest);
}

fn delta_clone_keeps_every_field(value: &policy::Delta) {
    let copied = value.clone();
    assert(copied.kind == value.kind && copied.path == value.path);
    expect_status_text(copied.kind.as_str(), value.kind.as_str());
    expect_status_text(copied.path.as_str(), value.path.as_str());
    assert(copied.old_blob == value.old_blob && copied.new_blob == value.new_blob);
    expect_optional_text(&copied.old_blob, &value.old_blob);
    expect_optional_text(&copied.new_blob, &value.new_blob);
    assert(copied.old_mode == value.old_mode && copied.new_mode == value.new_mode);
    expect_optional_text(&copied.old_mode, &value.old_mode);
    expect_optional_text(&copied.new_mode, &value.new_mode);
    let equal = copied.eq(value);
    assert(equal);
    expect_status_true(equal);
}

fn delta_equality_distinguishes_each_complete_field(left: &str, right: &str)
    requires left@ != right@,
{
    let original = policy::Delta { kind: left.to_owned(), path: left.to_owned(),
        old_blob: Some(left.to_owned()), new_blob: Some(left.to_owned()),
        old_mode: Some(left.to_owned()), new_mode: Some(left.to_owned()) };
    delta_clone_keeps_every_field(&original);
    let kind = policy::Delta { kind: right.to_owned(), ..original.clone() };
    let path = policy::Delta { path: right.to_owned(), ..original.clone() };
    let old_blob = policy::Delta { old_blob: Some(right.to_owned()), ..original.clone() };
    let new_blob = policy::Delta { new_blob: Some(right.to_owned()), ..original.clone() };
    let old_mode = policy::Delta { old_mode: Some(right.to_owned()), ..original.clone() };
    let new_mode = policy::Delta { new_mode: Some(right.to_owned()), ..original.clone() };
    let equal = original.eq(&kind); assert(!equal);
    expect_status_true(!equal);
    let equal = original.eq(&path); assert(!equal);
    expect_status_true(!equal);
    let equal = original.eq(&old_blob); assert(!equal);
    expect_status_true(!equal);
    let equal = original.eq(&new_blob); assert(!equal);
    expect_status_true(!equal);
    let equal = original.eq(&old_mode); assert(!equal);
    expect_status_true(!equal);
    let equal = original.eq(&new_mode); assert(!equal);
    expect_status_true(!equal);
    let missing = policy::Delta { old_blob: None, ..original.clone() };
    let equal = original.eq(&missing); assert(!equal);
    expect_status_true(!equal);
    let missing = policy::Delta { new_blob: None, ..original.clone() };
    let equal = original.eq(&missing); assert(!equal);
    expect_status_true(!equal);
    let missing = policy::Delta { old_mode: None, ..original.clone() };
    let equal = original.eq(&missing); assert(!equal);
    expect_status_true(!equal);
    let missing = policy::Delta { new_mode: None, ..original.clone() };
    let equal = original.eq(&missing); assert(!equal);
    expect_status_true(!equal);
}

proof fn finding_reference_member_at(entries: &[policy::Delta], at: int, reference: Seq<char>)
    requires 0 <= at < entries.len(), entries[at].path@ == reference,
    ensures policy::reference_allowed(reference, Some(entries)),
{
    let delta = Some(entries);
    match delta {
        Some(rows) => {
            assert(rows == entries);
            assert(rows[at].path@ == reference);
            assert(exists|i: int| 0 <= i < rows.len() && #[trigger] rows[i].path@ == reference) by {
                assert(0 <= at < rows.len() && rows[at].path@ == reference);
            }
            assert(policy::reference_allowed(reference, delta));
        },
        None => {},
    }
}

fn any_listed_path_is_accepted(path: &str, kind: &str, metadata: &str) {
    let entry = policy::Delta { kind: kind.to_owned(), path: path.to_owned(),
        old_blob: Some(metadata.to_owned()), new_blob: None,
        old_mode: None, new_mode: Some(metadata.to_owned()) };
    delta_clone_keeps_every_field(&entry);
    let entries = vec![entry];
    let slice = entries.as_slice();
    proof {
        assert(slice@.len() == 1 && slice@[0].path@ == path@);
        finding_reference_member_at(slice, 0, path@);
        assert(policy::reference_allowed(path@, Some(slice)));
    }
    let accepted = policy::valid_finding_reference(path, Some(slice));
    assert(accepted);
    expect_status_true(accepted);
}

fn unlisted_relative_reference_is_rejected(reference: &str, path: &str)
    requires
        reference.spec_bytes().len() == 0 || reference.spec_bytes()[0] != 47,
        reference@ != path@,
{
    let entries = vec![policy::Delta { kind: "".to_owned(), path: path.to_owned(),
        old_blob: None, new_blob: None, old_mode: None, new_mode: None }];
    let accepted = policy::valid_finding_reference(reference, Some(entries.as_slice()));
    assert(!accepted);
    expect_status_true(!accepted);
    let initial = policy::valid_finding_reference(reference, None);
    assert(!initial);
    expect_status_true(!initial);
    let empty: Vec<policy::Delta> = Vec::new();
    let accepted = policy::valid_finding_reference(reference, Some(empty.as_slice()));
    assert(!accepted);
    expect_status_true(!accepted);
}

fn record_pointer_is_accepted_in_both_modes(reference: &str)
    requires policy::record_reference(reference@),
{
    let initial = policy::valid_finding_reference(reference, None);
    let empty: Vec<policy::Delta> = Vec::new();
    let ordinary = policy::valid_finding_reference(reference, Some(empty.as_slice()));
    assert(initial && ordinary);
    expect_status_true(initial && ordinary);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn reference_membership_keeps_exact_text_and_initial_scope() {
    proof {
        reveal_strlit(""); reveal_strlit("x"); reveal_strlit("X"); reveal_strlit("x/y");
        reveal_strlit("/"); reveal_strlit("/records/a");
        assert(vstd::string::is_ascii("")); assert(vstd::string::is_ascii("x"));
        assert(vstd::string::is_ascii("X")); assert(vstd::string::is_ascii("x/y"));
        assert(vstd::string::is_ascii("/")); assert(vstd::string::is_ascii("/records/a"));
        vstd::string::is_ascii_spec_bytes(""); vstd::string::is_ascii_spec_bytes("x");
        vstd::string::is_ascii_spec_bytes("X"); vstd::string::is_ascii_spec_bytes("x/y");
        vstd::string::is_ascii_spec_bytes("/"); vstd::string::is_ascii_spec_bytes("/records/a");
        assert(""@.len() == 0 && "x"@.len() == 1 && "x/y"@.len() == 3);
        assert("X"@[0] == 'X' && "x"@[0] == 'x');
        assert("x".spec_bytes()[0] == 120 && "x/y".spec_bytes()[0] == 120);
        assert("/".spec_bytes()[0] == 47 && "/records/a".spec_bytes()[0] == 47);
        assert forall|i:int| 0 <= i < "/records/a".spec_bytes().len()
            implies #[trigger] "/records/a".spec_bytes()[i] != 126 by {
            assert("/records/a".spec_bytes() == seq![47u8, 114, 101, 99, 111, 114, 100, 115, 47, 97]);
        }
    }
    delta_equality_distinguishes_each_complete_field("x", "X");
    delta_equality_distinguishes_each_complete_field("", "x");
    any_listed_path_is_accepted("", "", "");
    any_listed_path_is_accepted("中文\0", "unknown", "arbitrary\0metadata");
    any_listed_path_is_accepted("é", "", "");
    any_listed_path_is_accepted("e\u{301}", "", "");
    unlisted_relative_reference_is_rejected("", "x");
    unlisted_relative_reference_is_rejected("x", "X");
    unlisted_relative_reference_is_rejected("x/y", "x");
    record_pointer_is_accepted_in_both_modes("/");
    record_pointer_is_accepted_in_both_modes("/records/a");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn finding_reference_list_checks_every_position_and_preserves_duplicates() {
    proof {
        reveal_strlit("x"); reveal_strlit("y"); reveal_strlit("/a");
        assert(vstd::string::is_ascii("x")); assert(vstd::string::is_ascii("y"));
        assert(vstd::string::is_ascii("/a"));
        vstd::string::is_ascii_spec_bytes("x"); vstd::string::is_ascii_spec_bytes("y");
        vstd::string::is_ascii_spec_bytes("/a");
        assert("x".spec_bytes()[0] == 120 && "y".spec_bytes()[0] == 121);
        assert("/a".spec_bytes()[0] == 47 && "x"@[0] != "y"@[0]);
    }
    let entries = vec![policy::Delta { kind: "".to_owned(), path: "x".to_owned(),
        old_blob: None, new_blob: None, old_mode: None, new_mode: None }];
    let finding = policy::Finding { code: "".to_owned(), level: "".to_owned(),
        message: "".to_owned(), delta_refs: vec!["/a".to_owned(), "x".to_owned(),
            "x".to_owned(), "/a".to_owned()], causes: Vec::new() };
    let slice = entries.as_slice();
    proof {
        assert(slice@.len() == 1 && slice@[0].path@ == "x"@);
        assert(finding.delta_refs@.len() == 4);
        assert(finding.delta_refs@[0]@ == "/a"@ && finding.delta_refs@[3]@ == "/a"@);
        assert(finding.delta_refs@[1]@ == "x"@ && finding.delta_refs@[2]@ == "x"@);
        assert(policy::record_reference("/a"@));
        assert(!policy::record_reference("x"@) && !policy::record_reference("y"@));
        assert(policy::reference_allowed("/a"@, Some(slice)));
        assert(policy::reference_allowed("x"@, Some(slice))) by {
            assert(slice[0].path@ == "x"@);
            assert(exists|j: int| 0 <= j < slice.len() && slice[j].path@ == "x"@);
        }
        assert(!policy::reference_allowed("y"@, Some(slice))) by {
            assert forall|j: int| 0 <= j < slice.len() implies slice[j].path@ != "y"@ by {
                assert(j == 0);
            }
        }
        assert forall|i: int| 0 <= i < finding.delta_refs@.len()
            implies policy::reference_allowed(#[trigger] finding.delta_refs@[i]@, Some(slice)) by {
            if i == 0 || i == 3 {
                assert(finding.delta_refs@[i]@ == "/a"@);
                assert(policy::record_reference(finding.delta_refs@[i]@));
            } else {
                assert(finding.delta_refs@[i]@ == slice@[0].path@);
                assert(exists|j: int| 0 <= j < slice@.len()
                    && slice@[j].path@ == finding.delta_refs@[i]@);
            }
        }
        assert(!policy::reference_allowed(finding.delta_refs@[1]@, None));
    }
    let accepted = policy::valid_finding_references(&finding, Some(slice));
    assert(accepted);
    expect_status_true(accepted);
    let initial = policy::valid_finding_references(&finding, None);
    assert(!initial);
    expect_status_true(!initial);
    let first = policy::Finding { delta_refs: vec!["y".to_owned(), "x".to_owned()], ..finding.clone() };
    let middle = policy::Finding { delta_refs: vec!["x".to_owned(), "y".to_owned(), "x".to_owned()], ..finding.clone() };
    let last = policy::Finding { delta_refs: vec!["x".to_owned(), "y".to_owned()], ..finding.clone() };
    proof {
        assert(first.delta_refs@.len() == 2 && first.delta_refs@[0]@ == "y"@);
        assert(middle.delta_refs@.len() == 3 && middle.delta_refs@[1]@ == "y"@);
        assert(last.delta_refs@.len() == 2 && last.delta_refs@[1]@ == "y"@);
        assert(!policy::reference_allowed(first.delta_refs@[0]@, Some(slice)));
        assert(!policy::reference_allowed(middle.delta_refs@[1]@, Some(slice)));
        assert(!policy::reference_allowed(last.delta_refs@[1]@, Some(slice)));
    }
    let accepted = policy::valid_finding_references(&first, Some(slice)); assert(!accepted);
    expect_status_true(!accepted);
    let accepted = policy::valid_finding_references(&middle, Some(slice)); assert(!accepted);
    expect_status_true(!accepted);
    let accepted = policy::valid_finding_references(&last, Some(slice)); assert(!accepted);
    expect_status_true(!accepted);
    let records = policy::Finding { delta_refs: vec!["/a".to_owned(), "/a".to_owned()], ..finding.clone() };
    let accepted = policy::valid_finding_references(&records, None); assert(accepted);
    expect_status_true(accepted);
    let empty = policy::Finding { delta_refs: Vec::new(), ..finding };
    let accepted = policy::valid_finding_references(&empty, None); assert(accepted);
    expect_status_true(accepted);
    let fields = policy::valid_finding_fields(&empty); assert(!fields);
    expect_status_true(!fields);
}

fn tree_entry(mode: &str, oid: &str, kind: &str) -> (out: policy::TreeEntry)
    ensures out.mode@ == mode@, out.oid@ == oid@, out.kind@ == kind@,
{
    policy::TreeEntry { mode: mode.to_owned(), oid: oid.to_owned(), kind: kind.to_owned() }
}

fn expect_tree_slot(
    tree: &policy::Tree, path: &policy::TreePath, mode: &str, oid: &str, kind: &str,
)
    requires btree_map_inv(tree), tree@.contains_key(*path),
        policy::tree_entry_fields(&tree@[*path]) == (mode@, oid@, kind@),
{
    proof { policy::tree_path_obeys_cmp(); }
    match tree.get(path) {
        Some(entry) => {
            expect_status_text(entry.mode.as_str(), mode);
            expect_status_text(entry.oid.as_str(), oid);
            expect_status_text(entry.kind.as_str(), kind);
        },
        None => { panic!(); },
    }
}

fn expect_tree_insert_ok(out: Result<(), String>)
    requires out.is_ok(),
{
    match out { Ok(()) => {}, Err(_) => { panic!(); } }
}

fn expect_tree_duplicate(out: Result<(), String>)
    requires match out {
        Err(message) => message@ == "duplicate Git tree path"@,
        Ok(()) => false,
    },
{
    match out {
        Err(message) => { expect_status_text(message.as_str(), "duplicate Git tree path"); },
        Ok(()) => { panic!(); },
    }
}

// 预期独立列出完整字段、数量、失败文本及失败后的状态，不由生产函数生成。
fn git_tree_insert_preserves_other_paths_and_rejects_every_duplicate(a: &str, b: &str)
    requires a@ != b@,
{
    proof { policy::tree_path_obeys_cmp(); }
    let mut tree = policy::Tree::new();
    let first = policy::TreePath::from_text(a);
    let second = policy::TreePath::from_text(b);
    let inserted = first.clone();
    let out = policy::insert_git_tree_entry(&mut tree, inserted, "100644", "first\0", "blob");
    expect_tree_insert_ok(out);
    expect_status_true(tree.len() == 1);
    expect_tree_slot(&tree, &first, "100644", "first\0", "blob");
    let inserted = second.clone();
    let out = policy::insert_git_tree_entry(&mut tree, inserted, "", "", "tree");
    expect_tree_insert_ok(out);
    expect_status_true(tree.len() == 2);
    expect_tree_slot(&tree, &first, "100644", "first\0", "blob");
    expect_tree_slot(&tree, &second, "", "", "tree");

    // 重新构造及 clone 都有独立存储；重复按全文判断，不按地址或条目字段判断。
    let same_path = policy::TreePath::from_text(a);
    assert(tree@.contains_key(first) && first@ == same_path@);
    assert(exists|key: policy::TreePath| #[trigger] tree@.contains_key(key) && key@ == same_path@);
    let out = policy::insert_git_tree_entry(&mut tree, same_path, "100755", "第二\0", "commit");
    expect_tree_duplicate(out);
    expect_status_true(tree.len() == 2);
    expect_tree_slot(&tree, &first, "100755", "第二\0", "commit");
    expect_tree_slot(&tree, &second, "", "", "tree");
    let same_path = first.clone();
    assert(tree@.contains_key(first));
    assert(exists|key: policy::TreePath| #[trigger] tree@.contains_key(key) && key@ == same_path@);
    let out = policy::insert_git_tree_entry(&mut tree, same_path, "100755", "第二\0", "commit");
    expect_tree_duplicate(out);
    expect_status_true(tree.len() == 2);
    expect_tree_slot(&tree, &first, "100755", "第二\0", "commit");
    expect_tree_slot(&tree, &second, "", "", "tree");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn git_tree_insert_keeps_full_path_identity_and_exact_duplicate_state() {
    proof {
        reveal_strlit(""); reveal_strlit("a"); reveal_strlit("a\0");
        reveal_strlit("目录/é"); reveal_strlit("目录/e\u{301}");
        assert(""@.len() != "a"@.len());
        assert("a"@.len() != "a\0"@.len());
        assert("目录/é"@.len() != "目录/e\u{301}"@.len());
    }
    git_tree_insert_preserves_other_paths_and_rejects_every_duplicate("", "a");
    git_tree_insert_preserves_other_paths_and_rejects_every_duplicate("a", "a\0");
    git_tree_insert_preserves_other_paths_and_rejects_every_duplicate("目录/é", "目录/e\u{301}");
}

// 独立 fixture 明确列出字段及分隔位置；不调用生产解析来生成预期。
proof fn tree_fixture_row(raw: &str, path: &str)
    requires
        vstd::string::is_ascii(raw), vstd::string::is_ascii(path),
        raw@ == "100644 blob 0000000000000000000000000000000000000001\t"@ + path@,
    ensures policy::git_tree_row_spec(raw.spec_bytes()) ==
        if policy::paths::relative_path(path.spec_bytes()) {
            Ok((path.spec_bytes(), "100644".spec_bytes(),
                "0000000000000000000000000000000000000001".spec_bytes(), "blob".spec_bytes()))
        } else { Err(policy::GitInventoryErrorView::InvalidPath(path.spec_bytes())) },
{
    reveal(policy::git_tree_row_spec);
    let meta = "100644 blob 0000000000000000000000000000000000000001";
    let tail = "blob 0000000000000000000000000000000000000001";
    let oid = "0000000000000000000000000000000000000001";
    reveal_strlit("100644 blob 0000000000000000000000000000000000000001\t");
    reveal_strlit("100644 blob 0000000000000000000000000000000000000001");
    reveal_strlit("blob 0000000000000000000000000000000000000001");
    reveal_strlit("0000000000000000000000000000000000000001");
    reveal_strlit("100644"); reveal_strlit("blob");
    assert(vstd::string::is_ascii(meta) && vstd::string::is_ascii(tail)
        && vstd::string::is_ascii(oid) && vstd::string::is_ascii("100644")
        && vstd::string::is_ascii("blob"));
    vstd::string::is_ascii_spec_bytes(raw);
    vstd::string::is_ascii_spec_bytes(path);
    vstd::string::is_ascii_spec_bytes(meta);
    vstd::string::is_ascii_spec_bytes(tail);
    vstd::string::is_ascii_spec_bytes(oid);
    vstd::string::is_ascii_spec_bytes("100644");
    vstd::string::is_ascii_spec_bytes("blob");
    scope_text::ascii_separator_end_is(raw.spec_bytes(), 9, 52);
    assert(raw.spec_bytes().take(52) =~= meta.spec_bytes());
    assert(raw.spec_bytes().skip(53) =~= path.spec_bytes());
    scope_text::ascii_separator_end_is(meta.spec_bytes(), 32, 6);
    scope_text::ascii_separator_end_is(tail.spec_bytes(), 32, 4);
    scope_text::ascii_separator_end_is(oid.spec_bytes(), 32, 40);
    assert(meta.spec_bytes().take(6) =~= "100644".spec_bytes());
    assert(meta.spec_bytes().skip(7) =~= tail.spec_bytes());
    assert(tail.spec_bytes().take(4) =~= "blob".spec_bytes());
    assert(tail.spec_bytes().skip(5) =~= oid.spec_bytes());
    assert(oid.spec_bytes().take(40) =~= oid.spec_bytes());
    reveal_with_fuel(scope_text::ascii_split_records, 4);
    assert(scope_text::ascii_split_records(meta.spec_bytes(), 32, true)
        =~= seq!["100644".spec_bytes(), "blob".spec_bytes(), oid.spec_bytes()]);
    assert forall|i: int| 0 <= i < oid.spec_bytes().len()
        implies scope_text::oid_byte(#[trigger] oid.spec_bytes()[i]) by {
        assert(oid.spec_bytes()[i] == 48 || oid.spec_bytes()[i] == 49);
    }
    assert(oid.spec_bytes()[39] == 49);
    assert(scope_text::oid(oid.spec_bytes()));
}

proof fn tree_fixture_entry_fields(key: policy::TreePath, entry: policy::TreeEntry, path: &str)
    requires policy::git_tree_entry_matches(key, entry, (path.spec_bytes(),
        "100644".spec_bytes(), "0000000000000000000000000000000000000001".spec_bytes(),
        "blob".spec_bytes())),
    ensures key@ == path@, policy::tree_entry_fields(&entry) == ("100644"@,
        "0000000000000000000000000000000000000001"@, "blob"@),
{
    vstd::utf8::encode_utf8_decode_utf8(key@);
    vstd::utf8::encode_utf8_decode_utf8(path@);
    vstd::utf8::encode_utf8_decode_utf8(entry.mode@);
    vstd::utf8::encode_utf8_decode_utf8(entry.oid@);
    vstd::utf8::encode_utf8_decode_utf8(entry.kind@);
    vstd::utf8::encode_utf8_decode_utf8("100644"@);
    vstd::utf8::encode_utf8_decode_utf8("0000000000000000000000000000000000000001"@);
    vstd::utf8::encode_utf8_decode_utf8("blob"@);
}

fn expect_tree_parse_error(rows: &[&str], first: usize, expected: &str)
    requires first < rows.len(), policy::git_tree_prefix_valid(rows@, first as int),
        policy::git_tree_error_at(rows@, first as int, policy::GitInventoryErrorView::Message(expected@)),
{
    proof { policy::git_tree_error_blocks_prefix(rows@, first as int,
        policy::GitInventoryErrorView::Message(expected@), rows.len() as int); }
    match policy::parse_git_tree_rows(rows) {
        Err(error) => {
            proof {
                let j = choose|j: int| 0 <= j < rows.len() && policy::git_tree_prefix_valid(rows@, j)
                    && policy::git_tree_error_at(rows@, j, error.view());
                policy::git_tree_first_error_unique(rows@, first as int,
                    policy::GitInventoryErrorView::Message(expected@), j, error.view());
            }
            match error {
                policy::GitInventoryError::Message(message) => {
                    let rendered = policy::GitInventoryError::Message(message).render(copy_tree_fixture_path);
                    expect_status_text(rendered.as_str(), expected);
                },
                _ => { panic!(); },
            }
        },
        Ok(_) => { panic!(); },
    }
}

fn copy_tree_fixture_path(path: &str) -> (out: String)
    ensures out@ == path@,
{ path.to_owned() }

fn expect_tree_path_error(rows: &[&str], first: usize, expected: &str)
    requires first < rows.len(), policy::git_tree_prefix_valid(rows@, first as int),
        policy::git_tree_error_at(rows@, first as int, policy::GitInventoryErrorView::InvalidPath(expected.spec_bytes())),
{
    proof { policy::git_tree_error_blocks_prefix(rows@, first as int,
        policy::GitInventoryErrorView::InvalidPath(expected.spec_bytes()), rows.len() as int); }
    match policy::parse_git_tree_rows(rows) {
        Err(error) => {
            proof {
                let j = choose|j: int| 0 <= j < rows.len() && policy::git_tree_prefix_valid(rows@, j)
                    && policy::git_tree_error_at(rows@, j, error.view());
                policy::git_tree_first_error_unique(rows@, first as int,
                    policy::GitInventoryErrorView::InvalidPath(expected.spec_bytes()), j, error.view());
            }
            match error {
                policy::GitInventoryError::InvalidPath(path) => {
                    proof {
                        vstd::utf8::encode_utf8_decode_utf8(path@);
                        vstd::utf8::encode_utf8_decode_utf8(expected@);
                    }
                    expect_status_text(path, expected);
                    let rendered = policy::GitInventoryError::InvalidPath(path).render(copy_tree_fixture_path);
                    expect_status_text(rendered.as_str(), expected);
                },
                _ => { panic!(); },
            }
        },
        Ok(_) => { panic!(); },
    }
}

proof fn empty_metadata_tree_fixture(raw: &str, path: &str)
    requires vstd::string::is_ascii(raw), vstd::string::is_ascii(path), raw@ == "  \t"@ + path@,
    ensures policy::git_tree_row_spec(raw.spec_bytes()) ==
        if policy::paths::relative_path(path.spec_bytes()) {
            Err::<policy::GitTreeRowBytes, policy::GitInventoryErrorView>(
                policy::GitInventoryErrorView::Message("expected full nonzero lowercase commit OID"@))
        } else { Err(policy::GitInventoryErrorView::InvalidPath(path.spec_bytes())) },
{
    reveal(policy::git_tree_row_spec);
    reveal_strlit("  \t"); reveal_strlit("  "); reveal_strlit(" "); reveal_strlit("");
    broadcast use vstd::string::is_ascii_spec_bytes;
    assert(vstd::string::is_ascii("  ") && vstd::string::is_ascii(" ") && vstd::string::is_ascii(""));
    scope_text::ascii_separator_end_is(raw.spec_bytes(), 9, 2);
    assert(raw.spec_bytes().take(2) =~= "  ".spec_bytes());
    assert(raw.spec_bytes().skip(3) =~= path.spec_bytes());
    scope_text::ascii_separator_end_is("  ".spec_bytes(), 32, 0);
    scope_text::ascii_separator_end_is(" ".spec_bytes(), 32, 0);
    scope_text::ascii_separator_end_is("".spec_bytes(), 32, 0);
    assert("  ".spec_bytes().take(0) =~= "".spec_bytes());
    assert("  ".spec_bytes().skip(1) =~= " ".spec_bytes());
    assert(" ".spec_bytes().take(0) =~= "".spec_bytes());
    assert(" ".spec_bytes().skip(1) =~= "".spec_bytes());
    assert("".spec_bytes().take(0) =~= "".spec_bytes());
    reveal_with_fuel(scope_text::ascii_split_records, 4);
    assert(scope_text::ascii_split_records("  ".spec_bytes(), 32, true)
        =~= seq!["".spec_bytes(), "".spec_bytes(), "".spec_bytes()]);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn tree_parser_keeps_first_error_and_exact_path() {
    let good = "100644 blob 0000000000000000000000000000000000000001\ta";
    let bad_path = "100644 blob 0000000000000000000000000000000000000001\ta/../b\0tail";
    proof {
        reveal(policy::git_tree_row_spec);
        reveal_strlit("100644 blob 0000000000000000000000000000000000000001\t");
        reveal_strlit("100644 blob 0000000000000000000000000000000000000001\ta");
        reveal_strlit("100644 blob 0000000000000000000000000000000000000001\ta/../b\0tail");
        reveal_strlit("a"); reveal_strlit("a/../b\0tail"); reveal_strlit("missing");
        reveal_strlit("bad\t"); reveal_strlit("bad"); reveal_strlit("");
        reveal_strlit("  \t"); reveal_strlit("  \ta"); reveal_strlit("  \t/"); reveal_strlit("/");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii(good) && vstd::string::is_ascii(bad_path)
            && vstd::string::is_ascii("a") && vstd::string::is_ascii("a/../b\0tail")
            && vstd::string::is_ascii("missing") && vstd::string::is_ascii("bad\t")
            && vstd::string::is_ascii("bad") && vstd::string::is_ascii(""));
        assert(vstd::string::is_ascii("  \t") && vstd::string::is_ascii("  \ta")
            && vstd::string::is_ascii("  \t/") && vstd::string::is_ascii("/"));
        assert(good@ =~= "100644 blob 0000000000000000000000000000000000000001\t"@ + "a"@);
        assert(bad_path@ =~= "100644 blob 0000000000000000000000000000000000000001\t"@ + "a/../b\0tail"@);
        tree_fixture_row(good, "a"); tree_fixture_row(bad_path, "a/../b\0tail");
        assert("  \t"@ =~= "  \t"@ + ""@);
        assert("  \ta"@ =~= "  \t"@ + "a"@);
        assert("  \t/"@ =~= "  \t"@ + "/"@);
        empty_metadata_tree_fixture("  \t", "");
        empty_metadata_tree_fixture("  \ta", "a");
        empty_metadata_tree_fixture("  \t/", "/");
        scope_text::ascii_separator_end_is("missing".spec_bytes(), 9, 7);
        scope_text::ascii_separator_end_is("bad\t".spec_bytes(), 9, 3);
        scope_text::ascii_separator_end_is("bad".spec_bytes(), 32, 3);
        assert("bad\t".spec_bytes().take(3) =~= "bad".spec_bytes());
        assert("bad\t".spec_bytes().skip(4) =~= "".spec_bytes());
        assert("bad".spec_bytes().take(3) =~= "bad".spec_bytes());
        assert(scope_text::ascii_split_records("bad".spec_bytes(), 32, true).len() == 1);
        assert(policy::paths::relative_path("a".spec_bytes()));
        assert("a/../b\0tail".spec_bytes()[6] == 0);
        assert(policy::paths::parent_component_at("a/../b\0tail".spec_bytes(), 2));
        assert(!policy::paths::relative_path("a/../b\0tail".spec_bytes()));
    }
    expect_tree_parse_error(&[good, "missing", bad_path], 1, "invalid Git tree row");
    expect_tree_parse_error(&["bad\t", "missing"], 0, "invalid Git tree metadata");
    expect_tree_path_error(&[good, bad_path, "missing"], 1, "a/../b\0tail");
    let duplicate = [good, good, "missing"];
    proof {
        assert(policy::git_tree_row_at(duplicate@, 0).is_ok());
        assert(policy::git_tree_row_at(duplicate@, 0) == policy::git_tree_row_at(duplicate@, 1));
        assert(exists|j: int| #![trigger policy::git_tree_row_at(duplicate@, j)]
            0 <= j < 1 && (policy::git_tree_row_at(duplicate@, j)->Ok_0).0
            == (policy::git_tree_row_at(duplicate@, 1)->Ok_0).0) by {
            assert((policy::git_tree_row_at(duplicate@, 0)->Ok_0).0
                == (policy::git_tree_row_at(duplicate@, 1)->Ok_0).0);
        }
        assert(policy::git_tree_error_at(duplicate@, 1,
            policy::GitInventoryErrorView::Message("duplicate Git tree path"@)));
    }
    expect_tree_parse_error(&duplicate, 1, "duplicate Git tree path");
    expect_tree_parse_error(&[good, "missing", good], 1, "invalid Git tree row");
    expect_tree_path_error(&["  \t", good], 0, "");
    expect_tree_path_error(&["  \t/", "missing"], 0, "/");
    expect_tree_parse_error(&["  \ta", "missing"], 0, "expected full nonzero lowercase commit OID");
}

fn expect_fixture_tree_member(tree: &policy::Tree, path: &str)
    requires vstd::std_specs::btree::btree_map_wf(tree),
        exists|key: policy::TreePath| tree@.contains_key(key) && key@ == path@
        && policy::tree_entry_fields(&tree@[key]) == ("100644"@,
            "0000000000000000000000000000000000000001"@, "blob"@),
{
    proof { policy::tree_path_obeys_cmp(); }
    let mut iterator = tree.iter();
    let ghost items = iterator.remaining();
    let ghost all = items.unref();
    let ghost mut consumed = 0int;
    assert(all.map(|i: int, row: (policy::TreePath, policy::TreeEntry)| row.0)
        =~= items.map_values(|row: (&policy::TreePath, &policy::TreeEntry)| *row.0));
    let ghost expected = choose|key: policy::TreePath| tree@.contains_key(key)
        && key@ == path@ && policy::tree_entry_fields(&tree@[key]) == ("100644"@,
            "0000000000000000000000000000000000000001"@, "blob"@);
    proof {
        assert(tree@.contains_key(expected));
        assert(tree@.kv_pairs().contains((expected, tree@[expected])));
        assert(all.to_set().contains((expected, tree@[expected])));
    }
    let ghost expected_index = choose|j: int| 0 <= j < all.len() && all[j] == (expected, tree@[expected]);
    let mut found = false;
    loop
        invariant
            iterator.remaining() == items.skip(consumed), all == items.unref(), 0 <= consumed <= all.len(),
            all.to_set() == tree@.kv_pairs(),
            0 <= expected_index < all.len(), all[expected_index].0@ == path@,
            policy::tree_entry_fields(&all[expected_index].1) == ("100644"@,
                "0000000000000000000000000000000000000001"@, "blob"@),
            vstd::std_specs::btree::increasing_seq(all.map(|i: int, row: (policy::TreePath, policy::TreeEntry)| row.0)),
            found == (exists|i: int| 0 <= i < consumed && (#[trigger] all[i]).0@ == path@),
        decreases all.len() - consumed,
    {
        match iterator.next() {
            None => {
                proof {
                    assert(0 <= expected_index < consumed);
                    assert(exists|i: int| 0 <= i < consumed && (#[trigger] all[i]).0@ == path@);
                }
                expect_status_true(found); return;
            },
            Some((key, entry)) => {
                proof {
                    items.lemma_seq_skip_skip(consumed);
                    consumed = consumed + 1;
                    assert(iterator.remaining() =~= items.skip(consumed));
                }
                if scope_text::equal_text(key.as_str(), path) {
                    // 所有同路径键属于实际唯一键；预期完整字段独立写在此处。
                    proof {
                        policy::tree_path_obeys_cmp();
                        let j = expected_index;
                        let k = consumed - 1;
                        let keys = all.map(|i: int, row: (policy::TreePath, policy::TreeEntry)| row.0);
                        vstd::std_specs::btree::axiom_increasing_seq_meaning(keys);
                        if j < k { assert(keys[j].cmp_spec(&keys[k]) is Less); }
                        if k < j { assert(keys[k].cmp_spec(&keys[j]) is Less); }
                        assert(j == k);
                    }
                    expect_status_text(entry.mode.as_str(), "100644");
                    expect_status_text(entry.oid.as_str(), "0000000000000000000000000000000000000001");
                    expect_status_text(entry.kind.as_str(), "blob");
                    found = true;
                }
            },
        }
    }
}

proof fn tree_fixture_complete_member(tree: Map<policy::TreePath, policy::TreeEntry>,
    rows: Seq<&str>, i: int, path: &str)
    requires 0 <= i < rows.len(), policy::git_tree_prefix_map(tree, rows, rows.len() as int),
        policy::git_tree_row_at(rows, i) == Ok::<policy::GitTreeRowBytes, policy::GitInventoryErrorView>((
            path.spec_bytes(), "100644".spec_bytes(),
            "0000000000000000000000000000000000000001".spec_bytes(), "blob".spec_bytes())),
    ensures exists|key: policy::TreePath| tree.contains_key(key) && key@ == path@
        && policy::tree_entry_fields(&tree[key]) == ("100644"@,
            "0000000000000000000000000000000000000001"@, "blob"@),
{
    let key = choose|key: policy::TreePath| tree.contains_key(key)
        && policy::git_tree_entry_matches(key, tree[key], (policy::git_tree_row_at(rows, i)->Ok_0));
    tree_fixture_entry_fields(key, tree[key], path);
}

proof fn tree_fixture_literal_rows(a: &str, b: &str)
    requires a@ == "100644 blob 0000000000000000000000000000000000000001\ta"@,
        b@ == "100644 blob 0000000000000000000000000000000000000001\ta//./b/"@,
    ensures policy::git_tree_row_spec(a.spec_bytes()) == Ok::<policy::GitTreeRowBytes, policy::GitInventoryErrorView>(("a".spec_bytes(),
            "100644".spec_bytes(), "0000000000000000000000000000000000000001".spec_bytes(), "blob".spec_bytes())),
        policy::git_tree_row_spec(b.spec_bytes()) == Ok::<policy::GitTreeRowBytes, policy::GitInventoryErrorView>(("a//./b/".spec_bytes(),
            "100644".spec_bytes(), "0000000000000000000000000000000000000001".spec_bytes(), "blob".spec_bytes())),
        "a".spec_bytes() != "a//./b/".spec_bytes(),
{

        policy::tree_path_obeys_cmp();
        reveal_strlit("100644 blob 0000000000000000000000000000000000000001\t");
        reveal_strlit("100644 blob 0000000000000000000000000000000000000001\ta");
        reveal_strlit("100644 blob 0000000000000000000000000000000000000001\ta//./b/");
        reveal_strlit("a"); reveal_strlit("a//./b/");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii(a) && vstd::string::is_ascii(b)
            && vstd::string::is_ascii("a") && vstd::string::is_ascii("a//./b/"));
        assert(a@ =~= "100644 blob 0000000000000000000000000000000000000001\t"@ + "a"@);
        assert(b@ =~= "100644 blob 0000000000000000000000000000000000000001\t"@ + "a//./b/"@);
        tree_fixture_row(a, "a"); tree_fixture_row(b, "a//./b/");
        assert(policy::paths::relative_path("a".spec_bytes()));
        assert(policy::paths::relative_path("a//./b/".spec_bytes()));
    assert("a".spec_bytes().len() != "a//./b/".spec_bytes().len());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn tree_parser_returns_complete_map_and_preserves_literal_paths() {
    let a = "100644 blob 0000000000000000000000000000000000000001\ta";
    let b = "100644 blob 0000000000000000000000000000000000000001\ta//./b/";
    proof { policy::tree_path_obeys_cmp(); tree_fixture_literal_rows(a, b); }
    let rows = [b, a];
    match policy::parse_git_tree_rows(&rows) {
        Ok(tree) => {
            expect_status_true(tree.len() == 2);
            proof {
                assert forall|i: int| #![trigger policy::git_tree_row_at(rows@, i)]
                    0 <= i < rows.len() implies exists|key: policy::TreePath|
                    tree@.contains_key(key) && key@ == (if i == 0 { "a//./b/"@ } else { "a"@ })
                        && policy::tree_entry_fields(&tree@[key]) == ("100644"@,
                            "0000000000000000000000000000000000000001"@, "blob"@) by {
                    tree_fixture_complete_member(tree@, rows@, i, if i == 0 { "a//./b/" } else { "a" });
                }
            }
            proof {
                assert(policy::git_tree_row_at(rows@, 0).is_ok());
                assert(policy::git_tree_row_at(rows@, 1).is_ok());
            }
            expect_fixture_tree_member(&tree, "a");
            expect_fixture_tree_member(&tree, "a//./b/");
        },
        Err(_) => { panic!(); },
    }
    match policy::parse_git_tree_rows(&[]) {
        Ok(tree) => expect_status_true(tree.len() == 0),
        Err(_) => { panic!(); },
    }
}

fn tree_path_keeps_full_content(text: &str) {
    let path = policy::TreePath::from_text(text);
    let copied = path.clone();
    let from_owned = policy::TreePath::from_owned(text.to_owned());
    expect_status_true(scope_text::equal_text(path.as_str(), text));
    expect_status_true(scope_text::equal_text(copied.as_str(), text));
    expect_status_true(scope_text::equal_text(from_owned.as_str(), text));
    expect_status_true(path.eq(&copied));
    expect_status_true(matches!(path.cmp(&from_owned), Ordering::Equal));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn tree_path_preserves_empty_unicode_controls_and_distinct_allocations() {
    tree_path_keeps_full_content("");
    tree_path_keeps_full_content("a");
    tree_path_keeps_full_content("目录/é\0\n");
    tree_path_keeps_full_content("e\u{301}");
    tree_path_keeps_full_content("../a//b/");
}

fn tree_path_has_expected_order(a: &str, b: &str)
    requires scope_text::byte_lt(a.spec_bytes(), b.spec_bytes()),
{
    let a = policy::TreePath::from_text(a);
    let b = policy::TreePath::from_text(b);
    proof {
        scope_text::byte_lt_strict(a.bytes(), b.bytes());
        scope_text::byte_lt_asymmetric(a.bytes(), b.bytes());
    }
    expect_status_true(matches!(a.cmp(&b), Ordering::Less));
    expect_status_true(matches!(b.cmp(&a), Ordering::Greater));
    expect_status_true(!a.eq(&b));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn tree_path_orders_case_nul_and_complete_prefixes() {
    proof {
        reveal_strlit(""); reveal_strlit("a"); reveal_strlit("a\0");
        reveal_strlit("a0"); reveal_strlit("aa"); reveal_strlit("A");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("") && vstd::string::is_ascii("a")
            && vstd::string::is_ascii("a\0") && vstd::string::is_ascii("a0")
            && vstd::string::is_ascii("aa") && vstd::string::is_ascii("A"));
        assert(scope_text::byte_prefix("".spec_bytes(), "a".spec_bytes(), 0));
        assert(scope_text::byte_prefix("a".spec_bytes(), "a\0".spec_bytes(), 1));
        assert(scope_text::byte_prefix("a\0".spec_bytes(), "a0".spec_bytes(), 1));
        assert(scope_text::byte_prefix("a0".spec_bytes(), "aa".spec_bytes(), 1));
        assert(scope_text::byte_prefix("A".spec_bytes(), "a".spec_bytes(), 0));
        assert(scope_text::byte_lt("".spec_bytes(), "a".spec_bytes()));
        assert(scope_text::byte_lt("a".spec_bytes(), "a\0".spec_bytes()));
        assert(scope_text::byte_lt("a\0".spec_bytes(), "a0".spec_bytes()));
        assert(scope_text::byte_lt("a0".spec_bytes(), "aa".spec_bytes()));
        assert(scope_text::byte_lt("A".spec_bytes(), "a".spec_bytes()));
    }
    tree_path_has_expected_order("", "a");
    tree_path_has_expected_order("a", "a\0");
    tree_path_has_expected_order("a\0", "a0");
    tree_path_has_expected_order("a0", "aa");
    tree_path_has_expected_order("A", "a");
}

fn unchanged_entries_have_no_delta(path: &str, mode: &str, oid: &str, kind: &str) {
    let absent = policy::delta_for_entry(path, None, None);
    assert(absent.is_none());
    expect_status_true(absent.is_none());
    let old = tree_entry(mode, oid, kind);
    let new = tree_entry(mode, oid, kind);
    let equal = old.eq(&new);
    assert(equal);
    expect_status_true(equal);
    let copied = old.clone();
    assert(copied.mode@ == mode@ && copied.oid@ == oid@ && copied.kind@ == kind@);
    expect_status_text(copied.mode.as_str(), mode);
    expect_status_text(copied.oid.as_str(), oid);
    expect_status_text(copied.kind.as_str(), kind);
    let unchanged = policy::delta_for_entry(path, Some(&old), Some(&new));
    assert(unchanged.is_none());
    expect_status_true(unchanged.is_none());
}

fn additions_and_deletions_preserve_fields(path: &str, mode: &str, oid: &str, kind: &str) {
    let entry = tree_entry(mode, oid, kind);
    let added = policy::delta_for_entry(path, None, Some(&entry));
    match added {
        None => { assert(false); panic!(); },
        Some(change) => {
            assert(change.kind@ == "A"@ && change.path@ == path@);
            expect_status_text(change.kind.as_str(), "A");
            expect_status_text(change.path.as_str(), path);
            assert(change.old_blob.is_none() && change.old_mode.is_none());
            expect_status_true(change.old_blob.is_none() && change.old_mode.is_none());
            assert(policy::optional_text(&change.new_blob) == Some(oid@));
            expect_some_text(&change.new_blob, oid);
            assert(policy::optional_text(&change.new_mode) == Some(mode@));
            expect_some_text(&change.new_mode, mode);
        },
    }
    let deleted = policy::delta_for_entry(path, Some(&entry), None);
    match deleted {
        None => { assert(false); panic!(); },
        Some(change) => {
            assert(change.kind@ == "D"@ && change.path@ == path@);
            expect_status_text(change.kind.as_str(), "D");
            expect_status_text(change.path.as_str(), path);
            assert(policy::optional_text(&change.old_blob) == Some(oid@));
            expect_some_text(&change.old_blob, oid);
            assert(policy::optional_text(&change.old_mode) == Some(mode@));
            expect_some_text(&change.old_mode, mode);
            assert(change.new_blob.is_none() && change.new_mode.is_none());
            expect_status_true(change.new_blob.is_none() && change.new_mode.is_none());
        },
    }
}

fn modified_entries_preserve_both_sides(path: &str, old: &policy::TreeEntry, new: &policy::TreeEntry)
    requires old.mode@ != new.mode@ || old.oid@ != new.oid@ || old.kind@ != new.kind@,
{
    let changed = policy::delta_for_entry(path, Some(old), Some(new));
    match changed {
        None => { assert(false); panic!(); },
        Some(change) => {
            assert(change.kind@ == "M"@ && change.path@ == path@);
            expect_status_text(change.kind.as_str(), "M");
            expect_status_text(change.path.as_str(), path);
            assert(policy::optional_text(&change.old_blob) == Some(old.oid@));
            expect_some_text(&change.old_blob, old.oid.as_str());
            assert(policy::optional_text(&change.new_blob) == Some(new.oid@));
            expect_some_text(&change.new_blob, new.oid.as_str());
            assert(policy::optional_text(&change.old_mode) == Some(old.mode@));
            expect_some_text(&change.old_mode, old.mode.as_str());
            assert(policy::optional_text(&change.new_mode) == Some(new.mode@));
            expect_some_text(&change.new_mode, new.mode.as_str());
        },
    }
}

fn each_tree_field_changes_identity(path: &str, left: &str, right: &str)
    requires left@ != right@,
{
    let old = tree_entry(left, left, left);
    let mode = tree_entry(right, left, left);
    let oid = tree_entry(left, right, left);
    let kind = tree_entry(left, left, right);
    let equal = old.eq(&mode); assert(!equal);
    expect_status_true(!equal);
    let equal = old.eq(&oid); assert(!equal);
    expect_status_true(!equal);
    let equal = old.eq(&kind); assert(!equal);
    expect_status_true(!equal);
    modified_entries_preserve_both_sides(path, &old, &mode);
    modified_entries_preserve_both_sides(path, &old, &oid);
    modified_entries_preserve_both_sides(path, &old, &kind);
    modified_entries_preserve_both_sides(path, &mode, &old);
    modified_entries_preserve_both_sides(path, &oid, &old);
    modified_entries_preserve_both_sides(path, &kind, &old);
    let all = tree_entry(right, right, right);
    modified_entries_preserve_both_sides(path, &old, &all);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn tree_delta_preserves_absence_empty_fields_and_arbitrary_text() {
    unchanged_entries_have_no_delta("", "", "", "");
    unchanged_entries_have_no_delta("目录/é\0", "100644", "object\0", "blob");
    additions_and_deletions_preserve_fields("", "", "", "");
    additions_and_deletions_preserve_fields("目录/é\0", "mode\0", "对象\0", "任意\0");
    proof {
        reveal_strlit(""); reveal_strlit("x"); reveal_strlit("x\0");
        reveal_strlit("é"); reveal_strlit("e\u{301}");
        assert(""@.len() == 0 && "x"@.len() == 1 && "x\0"@.len() == 2);
        assert("é"@.len() == 1 && "e\u{301}"@.len() == 2);
    }
    each_tree_field_changes_identity("", "", "x");
    each_tree_field_changes_identity("a/b", "x", "x\0");
    each_tree_field_changes_identity("目录/é\0", "é", "e\u{301}");
}

// 独立预期按完整文本登记 fixture，不依赖生产合并递归决定预期。
spec fn fixture_tree(tree: Map<policy::TreePath, policy::TreeEntry>,
    entries: Map<Seq<char>, policy::TreeEntryFields>) -> bool {
    (forall|key: policy::TreePath| tree.contains_key(key) ==>
        entries.contains_key(key@) && policy::tree_entry_fields(&tree[key]) == entries[key@])
    && (forall|path: Seq<char>| entries.contains_key(path) ==>
        exists|key: policy::TreePath| tree.contains_key(key) && key@ == path)
}

fn insert_tree_fixture(tree: &mut policy::Tree, path: &str, mode: &str, oid: &str, kind: &str)
    requires btree_map_inv(old(tree)),
    ensures btree_map_inv(final(tree)),
        forall|entries: Map<Seq<char>, policy::TreeEntryFields>|
        fixture_tree(old(tree)@, entries) && !entries.contains_key(path@)
            ==> #[trigger] fixture_tree(final(tree)@, entries.insert(path@, (mode@, oid@, kind@))),
{
    proof { policy::tree_path_obeys_cmp(); }
    let key = policy::TreePath::from_text(path);
    let ghost inserted = key;
    let _result = policy::insert_git_tree_entry(tree, key, mode, oid, kind);
    proof {
        assert forall|entries: Map<Seq<char>, policy::TreeEntryFields>|
            fixture_tree(old(tree)@, entries) && !entries.contains_key(path@)
                implies #[trigger] fixture_tree(tree@, entries.insert(path@, (mode@, oid@, kind@))) by {
            assert forall|stored: policy::TreePath| #[trigger] old(tree)@.contains_key(stored)
                implies stored@ != path@ by { assert(entries.contains_key(stored@)); }
            assert(_result.is_ok());
            let expected = entries.insert(path@, (mode@, oid@, kind@));
            assert forall|key: policy::TreePath| tree@.contains_key(key) implies
                expected.contains_key(key@) && policy::tree_entry_fields(&tree@[key]) == expected[key@] by {
                if key != inserted { assert(old(tree)@.contains_key(key)); }
            }
            assert forall|text: Seq<char>| expected.contains_key(text) implies
                exists|key: policy::TreePath| tree@.contains_key(key) && key@ == text by {
                if text == path@ {
                    assert(tree@.contains_key(inserted));
                } else {
                    let key = choose|key: policy::TreePath| old(tree)@.contains_key(key) && key@ == text;
                    assert(tree@.contains_key(key));
                }
            }
        }
    }
}

proof fn fixture_tree_projection(tree: Map<policy::TreePath, policy::TreeEntry>,
    entries: Map<Seq<char>, policy::TreeEntryFields>, path: Seq<char>)
    requires fixture_tree(tree, entries),
    ensures policy::map_entry_fields(tree, path)
        == if entries.contains_key(path) { Some(entries[path]) } else { None },
{
    if policy::map_has_path(tree, path) {
        let key = policy::map_path_key(tree, path);
        assert(tree.contains_key(key) && key@ == path);
    } else if entries.contains_key(path) {
        let key = choose|key: policy::TreePath| tree.contains_key(key) && key@ == path;
        assert(policy::map_has_path(tree, path));
    }
}

proof fn ordered_delta_head(changes: Seq<policy::DeltaFields>)
    requires changes.len() > 0, policy::delta_fields_ordered(changes),
    ensures policy::delta_at_path(changes, changes[0].0) == seq![changes[0]],
{
    let tail = changes.skip(1);
    let pred = policy::delta_path_predicate(changes[0].0);
    assert forall|i: int| 0 <= i < tail.len() implies !pred(#[trigger] tail[i]) by {
        scope_text::byte_lt_strict(vstd::utf8::encode_utf8(changes[0].0),
            vstd::utf8::encode_utf8(changes[i + 1].0));
    }
    tail.lemma_all_neg_filter_empty(pred);
    assert(changes == seq![changes[0]] + tail);
    tail.lemma_filter_prepend(changes[0], pred);
}

proof fn delta_projection_heads(actual: Seq<policy::DeltaFields>,
    expected: Seq<policy::DeltaFields>)
    requires actual.len() > 0,
        policy::delta_fields_ordered(actual), policy::delta_fields_ordered(expected),
        forall|path: Seq<char>| #[trigger] policy::delta_at_path(actual, path)
            == policy::delta_at_path(expected, path),
    ensures expected.len() > 0, actual[0] == expected[0],
{
    hide(scope_text::byte_lt);
    let path = actual[0].0;
    ordered_delta_head(actual);
    assert(policy::delta_at_path(expected, path) == seq![actual[0]]);
    assert(policy::delta_at_path(expected, path).contains(actual[0]));
    expected.lemma_filter_contains_rev(policy::delta_path_predicate(path), actual[0]);
    let i = expected.lemma_contains_to_index(actual[0]);
    ordered_delta_head(expected);
    assert(policy::delta_at_path(actual, expected[0].0) == seq![expected[0]]);
    assert(policy::delta_at_path(actual, expected[0].0).contains(expected[0]));
    actual.lemma_filter_contains_rev(policy::delta_path_predicate(expected[0].0), expected[0]);
    let j = actual.lemma_contains_to_index(expected[0]);
    if i > 0 {
        if j == 0 {
            scope_text::byte_lt_strict(vstd::utf8::encode_utf8(expected[0].0),
                vstd::utf8::encode_utf8(expected[i].0));
            assert(false);
        }
        assert(j > 0);
        scope_text::byte_lt_transitive(vstd::utf8::encode_utf8(actual[0].0),
            vstd::utf8::encode_utf8(expected[0].0), vstd::utf8::encode_utf8(actual[0].0));
        scope_text::byte_lt_strict(vstd::utf8::encode_utf8(actual[0].0),
            vstd::utf8::encode_utf8(actual[0].0));
        assert(false);
    }
    assert(actual[0] == expected[0]);
}

// 严格有序序列由全部逐路径投影唯一决定；首项与递归尾部各自证明。
proof fn delta_from_all_path_projections(actual: Seq<policy::DeltaFields>,
    expected: Seq<policy::DeltaFields>)
    requires policy::delta_fields_ordered(actual), policy::delta_fields_ordered(expected),
        forall|path: Seq<char>| #[trigger] policy::delta_at_path(actual, path)
            == policy::delta_at_path(expected, path),
    ensures actual == expected,
    decreases actual.len() + expected.len(),
{
    hide(scope_text::byte_lt);
    if actual.len() == 0 {
        if expected.len() > 0 {
            ordered_delta_head(expected);
            assert(policy::delta_at_path(actual, expected[0].0).len() == 0) by {
                reveal_with_fuel(Seq::filter, 1);
            }
        }
        assert(actual =~= expected);
        return;
    }
    delta_projection_heads(actual, expected);
    let a = actual.skip(1);
    let b = expected.skip(1);
    assert forall|path: Seq<char>| #[trigger] policy::delta_at_path(a, path)
        == policy::delta_at_path(b, path) by {
        let pred = policy::delta_path_predicate(path);
        a.lemma_filter_prepend(actual[0], pred);
        b.lemma_filter_prepend(expected[0], pred);
        let prefix = if pred(actual[0]) { seq![actual[0]] } else { seq![] };
        assert(actual == seq![actual[0]] + a);
        assert(expected == seq![expected[0]] + b);
        assert(policy::delta_at_path(actual, path) == policy::delta_at_path(expected, path));
        assert(prefix + a.filter(pred) == prefix + b.filter(pred));
        prefix.lemma_concat_injective(a.filter(pred), b.filter(pred));
    }
    assert(policy::delta_fields_ordered(a));
    assert(policy::delta_fields_ordered(b));
    delta_from_all_path_projections(a, b);
    assert(actual =~= seq![actual[0]] + a);
    assert(expected =~= seq![expected[0]] + b);
    assert(actual =~= expected);
}

proof fn full_delta_matches_fixture(changes: Seq<policy::Delta>,
    before: Map<policy::TreePath, policy::TreeEntry>, after: Map<policy::TreePath, policy::TreeEntry>,
    old_entries: Map<Seq<char>, policy::TreeEntryFields>, new_entries: Map<Seq<char>, policy::TreeEntryFields>,
    expected: Seq<policy::DeltaFields>)
    requires fixture_tree(before, old_entries), fixture_tree(after, new_entries),
        policy::delta_fields_ordered(policy::delta_records_view(changes)),
        policy::delta_fields_ordered(expected),
        forall|path: Seq<char>| #[trigger] policy::delta_at_path(policy::delta_records_view(changes), path)
            == policy::entry_delta_values(path, policy::map_entry_fields(before, path), policy::map_entry_fields(after, path)),
        forall|path: Seq<char>| #[trigger] policy::delta_at_path(expected, path)
            == policy::entry_delta_values(path,
                if old_entries.contains_key(path) { Some(old_entries[path]) } else { None },
                if new_entries.contains_key(path) { Some(new_entries[path]) } else { None }),
    ensures policy::delta_records_view(changes) == expected, changes.len() == expected.len(),
{
    assert forall|path: Seq<char>| #[trigger] policy::delta_at_path(policy::delta_records_view(changes), path)
        == policy::delta_at_path(expected, path) by {
        fixture_tree_projection(before, old_entries, path);
        fixture_tree_projection(after, new_entries, path);
    }
    delta_from_all_path_projections(policy::delta_records_view(changes), expected);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn full_tree_delta_of_empty_maps_is_empty() {
    let before = policy::Tree::new();
    let after = policy::Tree::new();
    let changes = policy::delta_for_trees(&before, &after);
    proof {
        reveal_with_fuel(Seq::filter, 1);
        full_delta_matches_fixture(changes@, before@, after@, Map::empty(), Map::empty(), seq![]);
    }
    expect_status_true(changes.len() == 0);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn full_tree_delta_joins_both_maps_once_and_keeps_sorted_complete_records() {
    proof {
        policy::tree_path_obeys_cmp();
        reveal_strlit("a"); reveal_strlit("b"); reveal_strlit("c"); reveal_strlit("d");
        reveal_strlit("blob"); reveal_strlit("tree");
        assert("a"@[0] != "b"@[0] && "a"@[0] != "d"@[0] && "b"@[0] != "d"@[0]);
        assert("b"@[0] != "c"@[0] && "c"@[0] != "d"@[0]);
        assert("blob"@[0] != "tree"@[0]);
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("a") && vstd::string::is_ascii("b") && vstd::string::is_ascii("c"));
        assert("a".spec_bytes()[0] == 97 && "b".spec_bytes()[0] == 98 && "c".spec_bytes()[0] == 99);
        assert("a".spec_bytes().len() == 1 && "b".spec_bytes().len() == 1 && "c".spec_bytes().len() == 1);
        assert(scope_text::byte_prefix("a".spec_bytes(), "b".spec_bytes(), 0));
        assert(scope_text::byte_prefix("a".spec_bytes(), "c".spec_bytes(), 0));
        assert(scope_text::byte_prefix("b".spec_bytes(), "c".spec_bytes(), 0));
        assert(scope_text::byte_lt("a".spec_bytes(), "b".spec_bytes()));
        assert(scope_text::byte_lt("a".spec_bytes(), "c".spec_bytes()));
        assert(scope_text::byte_lt("b".spec_bytes(), "c".spec_bytes()));
    }
    let mut before = policy::Tree::new();
    let mut after = policy::Tree::new();
    let ghost mut old_entries = Map::empty();
    let ghost mut new_entries = Map::empty();
    insert_tree_fixture(&mut before, "a", "old mode", "old blob", "blob");
    proof { old_entries = old_entries.insert("a"@, ("old mode"@, "old blob"@, "blob"@)); }
    insert_tree_fixture(&mut before, "b", "same mode", "same blob", "blob");
    proof { old_entries = old_entries.insert("b"@, ("same mode"@, "same blob"@, "blob"@)); }
    insert_tree_fixture(&mut before, "d", "same", "same", "same");
    proof { old_entries = old_entries.insert("d"@, ("same"@, "same"@, "same"@)); }
    insert_tree_fixture(&mut after, "b", "same mode", "same blob", "tree");
    proof { new_entries = new_entries.insert("b"@, ("same mode"@, "same blob"@, "tree"@)); }
    insert_tree_fixture(&mut after, "c", "new mode", "new blob", "blob");
    proof { new_entries = new_entries.insert("c"@, ("new mode"@, "new blob"@, "blob"@)); }
    insert_tree_fixture(&mut after, "d", "same", "same", "same");
    proof { new_entries = new_entries.insert("d"@, ("same"@, "same"@, "same"@)); }
    let changes = policy::delta_for_trees(&before, &after);
    proof {
        let expected = seq![
            ("a"@, "D"@, Some("old blob"@), None, Some("old mode"@), None),
            ("b"@, "M"@, Some("same blob"@), Some("same blob"@), Some("same mode"@), Some("same mode"@)),
            ("c"@, "A"@, None, Some("new blob"@), None, Some("new mode"@))];
        assert forall|path: Seq<char>| #[trigger] policy::delta_at_path(expected, path)
            == policy::entry_delta_values(path,
                if old_entries.contains_key(path) { Some(old_entries[path]) } else { None },
                if new_entries.contains_key(path) { Some(new_entries[path]) } else { None }) by {
            reveal_with_fuel(Seq::filter, 4);
            if path == "a"@ {} else if path == "b"@ {} else if path == "c"@ {}
            else if path == "d"@ {} else {}
        }
        full_delta_matches_fixture(changes@, before@, after@, old_entries, new_entries, expected);
    }
    expect_status_true(changes.len() == 3);
    let deleted = &changes[0];
    expect_status_text(deleted.path.as_str(), "a");
    expect_status_text(deleted.kind.as_str(), "D");
    expect_some_text(&deleted.old_blob, "old blob");
    expect_some_text(&deleted.old_mode, "old mode");
    expect_status_true(deleted.new_blob.is_none() && deleted.new_mode.is_none());
    let modified = &changes[1];
    expect_status_text(modified.path.as_str(), "b");
    expect_status_text(modified.kind.as_str(), "M");
    expect_some_text(&modified.old_blob, "same blob");
    expect_some_text(&modified.new_blob, "same blob");
    expect_some_text(&modified.old_mode, "same mode");
    expect_some_text(&modified.new_mode, "same mode");
    let added = &changes[2];
    expect_status_text(added.path.as_str(), "c");
    expect_status_text(added.kind.as_str(), "A");
    expect_status_true(added.old_blob.is_none() && added.old_mode.is_none());
    expect_some_text(&added.new_blob, "new blob");
    expect_some_text(&added.new_mode, "new mode");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn full_tree_delta_preserves_empty_unicode_nul_and_reverse_changes() {
    proof {
        policy::tree_path_obeys_cmp();
        reveal_strlit(""); reveal_strlit("é"); reveal_strlit("a\0");
        assert(""@.len() == 0 && "é"@.len() == 1 && "a\0"@.len() == 2);
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("") && vstd::string::is_ascii("a\0"));
        assert("é"@ =~= seq!['é']);
        assert('é' as u32 == 233u32);
        assert(vstd::utf8::encode_scalar(233u32) == seq![195u8, 169u8]) by (compute);
        reveal_with_fuel(vstd::utf8::encode_utf8, 2);
        assert(vstd::utf8::encode_utf8("é"@) == seq![195u8, 169u8]);
        assert("".spec_bytes().len() == 0 && "é".spec_bytes().len() == 2 && "a\0".spec_bytes().len() == 2);
        assert("a\0".spec_bytes()[0] == 97 && "é".spec_bytes()[0] == 195);
        assert(scope_text::byte_prefix("".spec_bytes(), "a\0".spec_bytes(), 0));
        assert(scope_text::byte_prefix("".spec_bytes(), "é".spec_bytes(), 0));
        assert(scope_text::byte_prefix("a\0".spec_bytes(), "é".spec_bytes(), 0));
        assert(scope_text::byte_lt("".spec_bytes(), "a\0".spec_bytes()));
        assert(scope_text::byte_lt("".spec_bytes(), "é".spec_bytes()));
        assert(scope_text::byte_lt("a\0".spec_bytes(), "é".spec_bytes()));
    }
    let before = policy::Tree::new();
    let mut after = policy::Tree::new();
    let ghost mut entries = Map::empty();
    insert_tree_fixture(&mut after, "é", "", "", "");
    proof { entries = entries.insert("é"@, (""@, ""@, ""@)); }
    insert_tree_fixture(&mut after, "", "", "", "");
    proof { entries = entries.insert(""@, (""@, ""@, ""@)); }
    insert_tree_fixture(&mut after, "a\0", "mode\0", "对象\0", "blob");
    proof { entries = entries.insert("a\0"@, ("mode\0"@, "对象\0"@, "blob"@)); }
    let changes = policy::delta_for_trees(&before, &after);
    proof {
        let expected = seq![
            (""@, "A"@, None, Some(""@), None, Some(""@)),
            ("a\0"@, "A"@, None, Some("对象\0"@), None, Some("mode\0"@)),
            ("é"@, "A"@, None, Some(""@), None, Some(""@))];
        assert forall|path: Seq<char>| #[trigger] policy::delta_at_path(expected, path)
            == policy::entry_delta_values(path, None,
                if entries.contains_key(path) { Some(entries[path]) } else { None }) by {
            reveal_with_fuel(Seq::filter, 4);
            if path == ""@ {} else if path == "a\0"@ {} else if path == "é"@ {} else {}
        }
        full_delta_matches_fixture(changes@, before@, after@, Map::empty(), entries, expected);
    }
    expect_status_true(changes.len() == 3);
    expect_status_text(changes[0].path.as_str(), "");
    expect_status_text(changes[1].path.as_str(), "a\0");
    expect_status_text(changes[2].path.as_str(), "é");
    expect_status_text(changes[0].kind.as_str(), "A");
    expect_status_text(changes[1].kind.as_str(), "A");
    expect_status_text(changes[2].kind.as_str(), "A");
    expect_some_text(&changes[0].new_blob, "");
    expect_some_text(&changes[1].new_blob, "对象\0");
    let reverse = policy::delta_for_trees(&after, &before);
    proof {
        let expected = seq![
            (""@, "D"@, Some(""@), None, Some(""@), None),
            ("a\0"@, "D"@, Some("对象\0"@), None, Some("mode\0"@), None),
            ("é"@, "D"@, Some(""@), None, Some(""@), None)];
        assert forall|path: Seq<char>| #[trigger] policy::delta_at_path(expected, path)
            == policy::entry_delta_values(path,
                if entries.contains_key(path) { Some(entries[path]) } else { None }, None) by {
            reveal_with_fuel(Seq::filter, 4);
            if path == ""@ {} else if path == "a\0"@ {} else if path == "é"@ {} else {}
        }
        full_delta_matches_fixture(reverse@, after@, before@, entries, Map::empty(), expected);
    }
    expect_status_true(reverse.len() == 3);
    expect_status_text(reverse[0].path.as_str(), "");
    expect_status_text(reverse[1].path.as_str(), "a\0");
    expect_status_text(reverse[2].path.as_str(), "é");
    expect_status_text(reverse[0].kind.as_str(), "D");
    expect_status_text(reverse[1].kind.as_str(), "D");
    expect_status_text(reverse[2].kind.as_str(), "D");
    expect_some_text(&reverse[1].old_blob, "对象\0");
    expect_status_true(reverse[1].new_blob.is_none() && reverse[1].new_mode.is_none());
}

fn complete_finding(level: &str, reference: &str) -> (out: policy::Finding)
    ensures out.level@ == level@, out.code@ == "fixture"@,
        out.message@ == "independent expectation"@,
        out.delta_refs.len() == 1, out.delta_refs@[0]@ == reference@,
        out.causes@ == Seq::<String>::empty(),
{
    policy::Finding { delta_refs: vec![reference.to_owned()], ..finding(level) }
}

proof fn response_fixture_texts()
    ensures
        "fixture"@.len() > 0, "independent expectation"@.len() > 0, ""@.len() == 0,
        "/a".spec_bytes().len() > 0, "/a".spec_bytes()[0] == 47, policy::record_reference("/a"@),
        "x".spec_bytes().len() > 0, "x".spec_bytes()[0] != 47,
        "info"@ != "warning"@, "info"@ != "error"@, "warning"@ != "error"@,
{
    reveal_strlit("fixture"); reveal_strlit("independent expectation"); reveal_strlit("");
    reveal_strlit("info"); reveal_strlit("warning"); reveal_strlit("error");
    assert("info"@[0] != "warning"@[0]);
    assert("info"@[0] != "error"@[0]);
    assert("warning"@[0] != "error"@[0]);
    reveal_strlit("/a"); reveal_strlit("x");
    assert(vstd::string::is_ascii("/a")); assert(vstd::string::is_ascii("x"));
    vstd::string::is_ascii_spec_bytes("/a"); vstd::string::is_ascii_spec_bytes("x");
}

fn expect_response_error(result: Result<(), String>, expected: &str)
    requires result.is_err(), result.unwrap_err()@ == expected@,
{
    assert(result.is_err());
    expect_status_true(result.is_err());
    match result {
        Err(message) => {
            assert(message@ == expected@);
            expect_status_text(message.as_str(), expected);
        },
        Ok(()) => { panic!(); },
    }
}

fn exact_header_accepts_empty_pass(protocol: &str, request: &str, judge: &str) {
    let findings: Vec<policy::Finding> = Vec::new();
    let accepted = policy::validate_response_fields(protocol, request, judge, &WireStatus::Pass, 0,
        protocol, request, judge, findings.as_slice(), None);
    assert(accepted.is_ok());
    expect_status_true(accepted.is_ok());
}

fn mismatched_header_precedes_bad_finding_and_status(a: &str, b: &str)
    requires a@ != b@,
{
    let invalid = vec![finding("error")];
    let protocol = policy::validate_response_fields(b, a, a, &WireStatus::Pass, 0,
        a, a, a, invalid.as_slice(), None);
    expect_response_error(protocol, "E_PROTOCOL: response identity/status/exit mismatch");
    let request = policy::validate_response_fields(a, b, a, &WireStatus::Pass, 0,
        a, a, a, invalid.as_slice(), None);
    expect_response_error(request, "E_PROTOCOL: response identity/status/exit mismatch");
    let judge = policy::validate_response_fields(a, a, b, &WireStatus::Pass, 0,
        a, a, a, invalid.as_slice(), None);
    expect_response_error(judge, "E_PROTOCOL: response identity/status/exit mismatch");
    let negative = policy::validate_response_fields(a, a, a, &WireStatus::Pass, i32::MIN,
        a, a, a, invalid.as_slice(), None);
    expect_response_error(negative, "E_PROTOCOL: response identity/status/exit mismatch");
    let large = policy::validate_response_fields(a, a, a, &WireStatus::Pass, i32::MAX,
        a, a, a, invalid.as_slice(), None);
    expect_response_error(large, "E_PROTOCOL: response identity/status/exit mismatch");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn response_preflight_keeps_exact_headers_and_error_priority() {
    exact_header_accepts_empty_pass("", "", "");
    exact_header_accepts_empty_pass("协议\0", "é", "e\u{301}");
    proof { reveal_strlit("a"); reveal_strlit("b"); assert("a"@[0] != "b"@[0]); }
    mismatched_header_precedes_bad_finding_and_status("a", "b");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn response_preflight_checks_actual_findings_before_status() {
    proof { response_fixture_texts(); }
    let good = complete_finding("info", "/a");
    let bad = policy::Finding { code: "".to_owned(), level: "warning".to_owned(), ..good.clone() };
    let first = vec![bad.clone(), good.clone()];
    let middle = vec![good.clone(), bad.clone(), good.clone()];
    let last = vec![good.clone(), good.clone(), bad];
    let a = policy::validate_response_fields("p", "r", "j", &WireStatus::Pass, 0,
        "p", "r", "j", first.as_slice(), None);
    assert(a.is_err());
    expect_status_true(a.is_err());
    expect_response_error(a, "E_PROTOCOL: invalid finding");
    let b = policy::validate_response_fields("p", "r", "j", &WireStatus::Pass, 0,
        "p", "r", "j", middle.as_slice(), None);
    expect_response_error(b, "E_PROTOCOL: invalid finding");
    let c = policy::validate_response_fields("p", "r", "j", &WireStatus::Pass, 0,
        "p", "r", "j", last.as_slice(), None);
    expect_response_error(c, "E_PROTOCOL: invalid finding");
    let empty_refs = vec![policy::Finding { delta_refs: Vec::new(), ..good }];
    let empty = policy::validate_response_fields("p", "r", "j", &WireStatus::Pass, 0,
        "p", "r", "j", empty_refs.as_slice(), None);
    expect_response_error(empty, "E_PROTOCOL: invalid finding");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn response_preflight_preserves_ordinary_and_initial_reference_scope() {
    proof { response_fixture_texts(); }
    let good = complete_finding("info", "/a");
    let relative = complete_finding("info", "x");
    let first = vec![relative.clone(), good.clone()];
    let middle = vec![good.clone(), relative.clone(), good.clone()];
    let last = vec![good.clone(), good, relative];
    let a = policy::validate_response_fields("p", "r", "j", &WireStatus::Pass, 0,
        "p", "r", "j", first.as_slice(), None);
    expect_response_error(a, "E_PROTOCOL: invalid finding");
    let b = policy::validate_response_fields("p", "r", "j", &WireStatus::Pass, 0,
        "p", "r", "j", middle.as_slice(), None);
    expect_response_error(b, "E_PROTOCOL: invalid finding");
    let c = policy::validate_response_fields("p", "r", "j", &WireStatus::Pass, 0,
        "p", "r", "j", last.as_slice(), None);
    expect_response_error(c, "E_PROTOCOL: invalid finding");
    let no_delta: Vec<policy::Delta> = Vec::new();
    let absent = policy::validate_response_fields("p", "r", "j", &WireStatus::Pass, 0,
        "p", "r", "j", first.as_slice(), Some(no_delta.as_slice()));
    expect_response_error(absent, "E_PROTOCOL: invalid finding");
    let delta = vec![policy::Delta { kind: "unexamined\0".to_owned(), path: "x".to_owned(),
        old_blob: Some("arbitrary\0".to_owned()), new_blob: None, old_mode: None, new_mode: None }];
    let slice = delta.as_slice();
    proof {
        assert(slice.len() == 1 && slice[0].path@ == "x"@);
        finding_reference_member_at(slice, 0, "x"@);
        assert(policy::reference_allowed("x"@, Some(slice)));
        assert forall|i: int| 0 <= i < first.len()
            implies policy::finding_fields(&(#[trigger] first@[i]))
                && policy::finding_references(&first@[i], Some(slice)) by {
            assert(first@[i].delta_refs.len() == 1);
            if i == 0 { assert(first@[i].delta_refs@[0]@ == "x"@); }
            else { assert(i == 1 && first@[i].delta_refs@[0]@ == "/a"@); }
        }
    }
    let allowed = policy::validate_response_fields("p", "r", "j", &WireStatus::Pass, 0,
        "p", "r", "j", first.as_slice(), Some(slice));
    assert(allowed.is_ok());
    expect_status_true(allowed.is_ok());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn response_preflight_keeps_status_agreement_after_valid_fields() {
    proof { response_fixture_texts(); }
    let info = vec![complete_finding("info", "/a")];
    let warning = vec![complete_finding("warning", "/a")];
    let error = vec![complete_finding("error", "/a")];
    let pass = policy::validate_response_fields("p", "r", "j", &WireStatus::Pass, 0,
        "p", "r", "j", info.as_slice(), None);
    let warn = policy::validate_response_fields("p", "r", "j", &WireStatus::Warn, 0,
        "p", "r", "j", warning.as_slice(), None);
    let fail = policy::validate_response_fields("p", "r", "j", &WireStatus::Fail, 1,
        "p", "r", "j", error.as_slice(), None);
    let failure = policy::validate_response_fields("p", "r", "j", &WireStatus::Error, 2,
        "p", "r", "j", error.as_slice(), None);
    assert(pass.is_ok() && warn.is_ok() && fail.is_ok() && failure.is_ok());
    expect_status_true(pass.is_ok() && warn.is_ok() && fail.is_ok() && failure.is_ok());
    let bad_pass = policy::validate_response_fields("p", "r", "j", &WireStatus::Pass, 0,
        "p", "r", "j", warning.as_slice(), None);
    expect_response_error(bad_pass, "E_PROTOCOL: finding/status disagreement");
    let bad_warn = policy::validate_response_fields("p", "r", "j", &WireStatus::Warn, 0,
        "p", "r", "j", info.as_slice(), None);
    expect_response_error(bad_warn, "E_PROTOCOL: finding/status disagreement");
    let bad_fail = policy::validate_response_fields("p", "r", "j", &WireStatus::Fail, 1,
        "p", "r", "j", warning.as_slice(), None);
    expect_response_error(bad_fail, "E_PROTOCOL: finding/status disagreement");
    let bad_error = policy::validate_response_fields("p", "r", "j", &WireStatus::Error, 2,
        "p", "r", "j", info.as_slice(), None);
    expect_response_error(bad_error, "E_PROTOCOL: finding/status disagreement");
}

fn exact_record_header_accepts_empty_pass(protocol: &str, request: &str, judge: &str) {
    let findings: Vec<policy::Finding> = Vec::new();
    let accepted = policy::validate_record_response(protocol, request, judge, &WireStatus::Pass, 0,
        protocol, request, judge, findings.as_slice());
    assert(accepted.is_ok());
    expect_status_true(accepted.is_ok());
}

fn record_header_errors_precede_status(a: &str, b: &str)
    requires a@ != b@,
{
    let findings = vec![complete_finding("warning", "/a")];
    let protocol = policy::validate_record_response(b, a, a, &WireStatus::Pass, 0,
        a, a, a, findings.as_slice());
    expect_response_error(protocol, "response identity/status/exit mismatch");
    let request = policy::validate_record_response(a, b, a, &WireStatus::Pass, 0,
        a, a, a, findings.as_slice());
    expect_response_error(request, "response identity/status/exit mismatch");
    let judge = policy::validate_record_response(a, a, b, &WireStatus::Pass, 0,
        a, a, a, findings.as_slice());
    expect_response_error(judge, "response identity/status/exit mismatch");
    let negative = policy::validate_record_response(a, a, a, &WireStatus::Pass, i32::MIN,
        a, a, a, findings.as_slice());
    expect_response_error(negative, "response identity/status/exit mismatch");
    let large = policy::validate_record_response(a, a, a, &WireStatus::Pass, i32::MAX,
        a, a, a, findings.as_slice());
    expect_response_error(large, "response identity/status/exit mismatch");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn retained_response_keeps_exact_headers_and_error_priority() {
    exact_record_header_accepts_empty_pass("", "", "");
    exact_record_header_accepts_empty_pass("协议\0", "é", "e\u{301}");
    proof { reveal_strlit("a"); reveal_strlit("b"); assert("a"@[0] != "b"@[0]); }
    record_header_errors_precede_status("a", "b");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn retained_response_keeps_four_success_states() {
    proof { response_fixture_texts(); }
    let info = vec![complete_finding("info", "/a")];
    let warning = vec![complete_finding("warning", "/a")];
    let error = vec![complete_finding("error", "/a")];
    let pass = policy::validate_record_response("p", "r", "j", &WireStatus::Pass, 0,
        "p", "r", "j", info.as_slice());
    let warn = policy::validate_record_response("p", "r", "j", &WireStatus::Warn, 0,
        "p", "r", "j", warning.as_slice());
    let fail = policy::validate_record_response("p", "r", "j", &WireStatus::Fail, 1,
        "p", "r", "j", error.as_slice());
    let failure = policy::validate_record_response("p", "r", "j", &WireStatus::Error, 2,
        "p", "r", "j", error.as_slice());
    assert(pass.is_ok() && warn.is_ok() && fail.is_ok() && failure.is_ok());
    expect_status_true(pass.is_ok() && warn.is_ok() && fail.is_ok() && failure.is_ok());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn retained_response_preserves_exact_status_errors() {
    proof { response_fixture_texts(); }
    let info = vec![complete_finding("info", "/a")];
    let warning = vec![complete_finding("warning", "/a")];
    let bad_pass = policy::validate_record_response("p", "r", "j", &WireStatus::Pass, 0,
        "p", "r", "j", warning.as_slice());
    expect_response_error(bad_pass, "response findings/status disagree");
    let bad_warn = policy::validate_record_response("p", "r", "j", &WireStatus::Warn, 0,
        "p", "r", "j", info.as_slice());
    expect_response_error(bad_warn, "response findings/status disagree");
    let bad_fail = policy::validate_record_response("p", "r", "j", &WireStatus::Fail, 1,
        "p", "r", "j", warning.as_slice());
    expect_response_error(bad_fail, "response findings/status disagree");
    let bad_error = policy::validate_record_response("p", "r", "j", &WireStatus::Error, 2,
        "p", "r", "j", info.as_slice());
    expect_response_error(bad_error, "response findings/status disagree");
}

fn expect_checkout_path(changes: &policy::CheckoutChanges, path: &str, wanted: bool)
    requires btree_map_inv(changes), wanted == policy::checkout_change_has_path(changes@, path@),
{
    let paths = policy::checkout_changed_paths(changes);
    let mut i: usize = 0;
    let mut found = false;
    while i < paths.len()
        invariant 0 <= i <= paths.len(),
            found == (exists|j: int| 0 <= j < i && (#[trigger] paths@[j])@ == path@),
        decreases paths.len() - i,
    {
        found = found || scope_text::equal_text(paths[i].as_str(), path);
        i += 1;
    }
    expect_status_true(found == wanted);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_changed_paths_preserve_full_order_and_exact_cardinality() {
    proof {
        reveal_strlit("a"); reveal_strlit("a\0"); reveal_strlit("A"); reveal_strlit("目录/é");
        assert("a"@.len() != "a\0"@.len()); assert("A"@[0] != "a"@[0]);
        assert("A"@[0] != "a\0"@[0]);
        assert("目录/é"@[0] != "a"@[0] && "目录/é"@[0] != "A"@[0]);
        assert("目录/é"@[0] != "a\0"@[0]);
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("A") && vstd::string::is_ascii("a")
            && vstd::string::is_ascii("a\0"));
        assert('目' as u32 == 30446u32);
        assert(vstd::utf8::encode_scalar(30446u32) == seq![231u8, 155u8, 174u8]) by (compute);
        reveal_with_fuel(vstd::utf8::encode_utf8, 2);
        assert("目录/é".spec_bytes()[0] == 231u8);
        assert(scope_text::byte_prefix("A".spec_bytes(), "a".spec_bytes(), 0));
        assert(scope_text::byte_prefix("a".spec_bytes(), "a\0".spec_bytes(), 1));
        assert(scope_text::byte_prefix("a\0".spec_bytes(), "目录/é".spec_bytes(), 0));
        assert(scope_text::byte_lt("A".spec_bytes(), "a".spec_bytes()));
        assert(scope_text::byte_lt("a".spec_bytes(), "a\0".spec_bytes()));
        assert(scope_text::byte_lt("a\0".spec_bytes(), "目录/é".spec_bytes()));
    }
    let mut changes = policy::CheckoutChanges::new();
    policy::record_checkout_change(&mut changes, "目录/é");
    policy::record_checkout_change(&mut changes, "a\0");
    policy::record_checkout_change(&mut changes, "a");
    policy::record_checkout_change(&mut changes, "A");
    let other = "a".to_owned();
    policy::record_checkout_change(&mut changes, other.as_str());
    let paths = policy::checkout_changed_paths(&changes);
    expect_status_true(paths.len() == 4);
    proof {
        assert(policy::checkout_change_has_path(changes@, "A"@));
        assert(policy::checkout_change_has_path(changes@, "a"@));
        assert(policy::checkout_change_has_path(changes@, "a\0"@));
        assert(policy::checkout_change_has_path(changes@, "目录/é"@));
        let a = choose|i: int| 0 <= i < paths.len() && (#[trigger] paths@[i])@ == "A"@;
        let b = choose|i: int| 0 <= i < paths.len() && (#[trigger] paths@[i])@ == "a"@;
        let c = choose|i: int| 0 <= i < paths.len() && (#[trigger] paths@[i])@ == "a\0"@;
        let d = choose|i: int| 0 <= i < paths.len() && (#[trigger] paths@[i])@ == "目录/é"@;
        scope_text::byte_lt_asymmetric("A".spec_bytes(), "a".spec_bytes());
        scope_text::byte_lt_asymmetric("a".spec_bytes(), "a\0".spec_bytes());
        scope_text::byte_lt_asymmetric("a\0".spec_bytes(), "目录/é".spec_bytes());
        assert(a < b && b < c && c < d);
        assert(a == 0 && b == 1 && c == 2 && d == 3);
    }
    expect_status_text(paths[0].as_str(), "A");
    expect_status_text(paths[1].as_str(), "a");
    expect_status_text(paths[2].as_str(), "a\0");
    expect_status_text(paths[3].as_str(), "目录/é");
}

fn expect_normalized_single_path(first: Vec<String>, second: Vec<String>, expected: &str)
    requires first@.len() + second@.len() > 0,
        forall|i: int| 0 <= i < first@.len() + second@.len()
            ==> (#[trigger] (first@ + second@)[i])@ == expected@,
{
    let ghost all = first@ + second@;
    let paths = policy::normalize_checkout_paths(first, second);
    proof {
        assert(policy::checkout_path_prefix(all, all.len() as int, expected@)) by {
            assert(all[0]@ == expected@);
        }
        assert(policy::checkout_path_prefix(paths@, paths.len() as int, expected@));
        assert(paths.len() > 0);
        assert forall|i: int| 0 <= i < paths.len() implies
            (#[trigger] paths@[i])@ == expected@ by {
            assert(policy::checkout_path_prefix(paths@, paths.len() as int, paths@[i]@));
            assert(policy::checkout_path_prefix(all, all.len() as int, paths@[i]@));
            let source = choose|j: int| 0 <= j < all.len() && (#[trigger] all[j])@ == paths@[i]@;
            assert(all[source]@ == expected@);
        }
        if paths.len() > 1 {
            assert(paths@[0]@ == expected@ && paths@[1]@ == expected@);
            assert(scope_text::byte_lt(vstd::utf8::encode_utf8(paths@[0]@),
                vstd::utf8::encode_utf8(paths@[1]@)));
            scope_text::byte_lt_asymmetric(expected.spec_bytes(), expected.spec_bytes());
            assert(scope_text::byte_lt(expected.spec_bytes(), expected.spec_bytes()));
        }
        assert(paths.len() == 1);
    }
    expect_status_true(paths.len() == 1);
    expect_status_text(paths[0].as_str(), expected);
}

fn expect_normalized_pair(left: &str, right: &str)
    requires scope_text::byte_lt(left.spec_bytes(), right.spec_bytes()),
{
    let first = vec![right.to_owned()];
    let second = vec![left.to_owned()];
    let ghost all = first@ + second@;
    let paths = policy::normalize_checkout_paths(first, second);
    proof {
        assert(all.len() == 2 && all[0]@ == right@ && all[1]@ == left@);
        assert(policy::checkout_path_prefix(all, 2, left@));
        assert(policy::checkout_path_prefix(all, 2, right@));
        assert(policy::checkout_path_prefix(paths@, paths.len() as int, left@));
        assert(policy::checkout_path_prefix(paths@, paths.len() as int, right@));
        let a = choose|i: int| 0 <= i < paths.len() && (#[trigger] paths@[i])@ == left@;
        let b = choose|i: int| 0 <= i < paths.len() && (#[trigger] paths@[i])@ == right@;
        scope_text::byte_lt_asymmetric(left.spec_bytes(), right.spec_bytes());
        assert(a < b);
        assert(paths.len() == 2 && a == 0 && b == 1);
    }
    expect_status_true(paths.len() == 2);
    expect_status_text(paths[0].as_str(), left);
    expect_status_text(paths[1].as_str(), right);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_path_normalization_keeps_empty_inventory_empty() {
    let first: Vec<String> = Vec::new();
    let second: Vec<String> = Vec::new();
    let paths = policy::normalize_checkout_paths(first, second);
    expect_status_true(paths.len() == 0);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_path_normalization_keeps_either_inventory_and_empty_paths() {
    expect_normalized_single_path(vec!["".to_owned()], Vec::new(), "");
    expect_normalized_single_path(Vec::new(), vec!["目录/é\n ".to_owned()], "目录/é\n ");
}

fn expect_cross_inventory_duplicates(path: &str) {
    expect_normalized_single_path(vec![path.to_owned(), path.to_owned()], vec![path.to_owned()], path);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_path_normalization_deduplicates_full_text_across_inventories() {
    expect_cross_inventory_duplicates("");
    expect_cross_inventory_duplicates("a\0");
    expect_cross_inventory_duplicates("目录/é\n ");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_path_normalization_preserves_exact_byte_order_and_prefixes() {
    proof {
        reveal_strlit(""); reveal_strlit("A"); reveal_strlit("a"); reveal_strlit("a\0");
        reveal_strlit("a\n"); reveal_strlit("a "); reveal_strlit("目录/é");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("") && vstd::string::is_ascii("A")
            && vstd::string::is_ascii("a") && vstd::string::is_ascii("a\0")
            && vstd::string::is_ascii("a\n") && vstd::string::is_ascii("a "));
        assert('目' as u32 == 30446u32);
        assert(vstd::utf8::encode_scalar(30446u32) == seq![231u8, 155u8, 174u8]) by (compute);
        reveal_with_fuel(vstd::utf8::encode_utf8, 2);
        assert("目录/é".spec_bytes()[0] == 231u8);
        assert(scope_text::byte_prefix("".spec_bytes(), "A".spec_bytes(), 0));
        assert(scope_text::byte_prefix("A".spec_bytes(), "a".spec_bytes(), 0));
        assert(scope_text::byte_prefix("a".spec_bytes(), "a\0".spec_bytes(), 1));
        assert(scope_text::byte_prefix("a\n".spec_bytes(), "a ".spec_bytes(), 1));
        assert(scope_text::byte_prefix("a\0".spec_bytes(), "目录/é".spec_bytes(), 0));
        assert(scope_text::byte_lt("".spec_bytes(), "A".spec_bytes()));
        assert(scope_text::byte_lt("A".spec_bytes(), "a".spec_bytes()));
        assert(scope_text::byte_lt("a".spec_bytes(), "a\0".spec_bytes()));
        assert(scope_text::byte_lt("a\n".spec_bytes(), "a ".spec_bytes()));
        assert(scope_text::byte_lt("a\0".spec_bytes(), "目录/é".spec_bytes()));
    }
    expect_normalized_pair("", "A");
    expect_normalized_pair("A", "a");
    expect_normalized_pair("a", "a\0");
    expect_normalized_pair("a\n", "a ");
    expect_normalized_pair("a\0", "目录/é");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_index_changes_empty_and_exact_stage_zero_are_empty() {
    let mut tree = policy::Tree::new();
    let out = policy::insert_git_tree_entry(&mut tree,
        policy::TreePath::from_text("a"), "mode", "oid", "kind");
    expect_tree_insert_ok(out);
    let empty = policy::checkout_index_changes(&tree, &[]);
    expect_checkout_path(&empty, "a", false);
    let row = policy::GitIndexRow { path: "a", mode: "mode", oid: "oid", stage: "0" };
    let rows = vec![row];
    let changes = policy::checkout_index_changes(&tree, rows.as_slice());
    expect_checkout_path(&changes, "a", false);
    expect_checkout_path(&changes, "", false);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_index_changes_keep_all_rows_and_deduplicate_full_paths() {
    proof {
        reveal_strlit("a"); reveal_strlit("b"); reveal_strlit("B");
        reveal_strlit("0"); reveal_strlit("1"); reveal_strlit("2");
        assert("a"@[0] != "b"@[0]); assert("B"@[0] != "b"@[0]);
    }
    let tree = policy::Tree::new();
    let text = "b".to_owned();
    let rows = vec![
        policy::GitIndexRow { path: "b", mode: "", oid: "", stage: "0" },
        policy::GitIndexRow { path: "a", mode: "", oid: "", stage: "1" },
        policy::GitIndexRow { path: text.as_str(), mode: "other", oid: "other", stage: "2" },
    ];
    let mut changes = policy::checkout_index_changes(&tree, rows.as_slice());
    expect_checkout_path(&changes, "a", true);
    expect_checkout_path(&changes, "b", true);
    expect_checkout_path(&changes, "B", false);
    policy::record_checkout_change(&mut changes, "a");
    policy::record_checkout_change(&mut changes, "B");
    expect_checkout_path(&changes, "B", true);
    expect_checkout_path(&changes, "b", true);
    expect_checkout_path(&changes, "a", true);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_index_changes_compare_complete_mode_oid_and_path_text() {
    proof {
        reveal_strlit("a"); reveal_strlit("a\0"); reveal_strlit("A");
        reveal_strlit("mode"); reveal_strlit("mode\0");
        reveal_strlit("oid"); reveal_strlit("oid\0");
        reveal_strlit("0"); reveal_strlit("3");
        assert("a"@.len() != "a\0"@.len()); assert("A"@[0] != "a"@[0]);
        assert("mode"@.len() != "mode\0"@.len()); assert("oid"@.len() != "oid\0"@.len());
        assert("0"@[0] != "3"@[0]);
    }
    let mut tree = policy::Tree::new();
    let out = policy::insert_git_tree_entry(&mut tree,
        policy::TreePath::from_text("a"), "mode", "oid", "ignored kind");
    expect_tree_insert_ok(out);
    let mode_rows = vec![policy::GitIndexRow { path: "a", mode: "mode\0", oid: "oid", stage: "0" }];
    let changes = policy::checkout_index_changes(&tree, mode_rows.as_slice());
    expect_checkout_path(&changes, "a", true);
    let oid_rows = vec![policy::GitIndexRow { path: "a", mode: "mode", oid: "oid\0", stage: "0" }];
    let changes = policy::checkout_index_changes(&tree, oid_rows.as_slice());
    expect_checkout_path(&changes, "a", true);
    let path_rows = vec![
        policy::GitIndexRow { path: "a\0", mode: "mode", oid: "oid", stage: "0" },
        policy::GitIndexRow { path: "A", mode: "mode", oid: "oid", stage: "3" },
    ];
    let changes = policy::checkout_index_changes(&tree, path_rows.as_slice());
    expect_checkout_path(&changes, "a\0", true);
    expect_checkout_path(&changes, "A", true);
    expect_checkout_path(&changes, "a", false);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_physical_plan_keeps_empty_tree_and_prior_changes() {
    let tree = policy::Tree::new();
    let stages = policy::GitIndexStages::new();
    let lookup = policy::snapshot_git_index_stages(&stages);
    let mut changed = policy::CheckoutChanges::new();
    policy::record_checkout_change(&mut changed, "keep");
    let targets = policy::checkout_physical_targets(&tree, &lookup, &mut changed);
    proof {
        assert(tree@.kv_pairs() =~= Set::empty());
        assert(policy::tree_rows_view(targets@).to_set() =~= Set::empty());
    }
    expect_status_true(targets.len() == 0);
    expect_checkout_path(&changed, "keep", true);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_physical_plan_marks_missing_stage_zero_without_a_file_probe() {
    proof {
        reveal_strlit("a"); reveal_strlit("1"); reveal_strlit("0");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("1") && vstd::string::is_ascii("0"));
        assert("1".spec_bytes()[0] != "0".spec_bytes()[0]);
    }
    let mut tree = policy::Tree::new();
    let key = policy::TreePath::from_text("a");
    let ghost expected_key = key;
    expect_tree_insert_ok(policy::insert_git_tree_entry(&mut tree,
        key, "mode", "oid", "kind"));
    let mut stages = policy::GitIndexStages::new();
    expect_status_true(policy::record_git_index_stage(&mut stages, "a", "1").is_ok());
    let lookup = policy::snapshot_git_index_stages(&stages);
    let mut changed = policy::CheckoutChanges::new();
    let targets = policy::checkout_physical_targets(&tree, &lookup, &mut changed);
    proof {
        broadcast use Set::lemma_map_contains;
        assert(tree@.contains_pair(expected_key, tree@[expected_key]));
        assert(tree@.kv_pairs() =~= set![(expected_key, tree@[expected_key])]);
        assert(!policy::checkout_stage_zero(lookup@, expected_key.bytes())) by {
            assert forall|key: policy::GitIndexStage| lookup@.to_set().contains(key)
                implies key.stage.spec_bytes() != "0".spec_bytes() by {
                assert(key.stage.spec_bytes() == "1".spec_bytes());
            }
        }
        assert(policy::tree_rows_view(targets@).to_set() =~= Set::empty());
        assert(tree@.kv_pairs().contains((expected_key, tree@[expected_key])));
    }
    expect_status_true(targets.len() == 0);
    expect_checkout_path(&changed, "a", true);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_physical_plan_preserves_probe_order_and_complete_entry_fields() {
    proof {
        reveal_strlit("a"); reveal_strlit("b"); reveal_strlit("0");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("a") && vstd::string::is_ascii("b"));
        assert("a".spec_bytes()[0] < "b".spec_bytes()[0]);
        assert(scope_text::byte_prefix("a".spec_bytes(), "b".spec_bytes(), 0));
        assert(scope_text::byte_lt("a".spec_bytes(), "b".spec_bytes()));
        assert("a"@[0] != "b"@[0]);
    }
    let mut tree = policy::Tree::new();
    let key_b = policy::TreePath::from_text("b");
    let ghost kb = key_b;
    expect_tree_insert_ok(policy::insert_git_tree_entry(&mut tree,
        key_b, "b-mode", "b-oid", "b-kind"));
    let key_a = policy::TreePath::from_text("a");
    let ghost ka = key_a;
    expect_tree_insert_ok(policy::insert_git_tree_entry(&mut tree,
        key_a, "a-mode", "a-oid", "a-kind"));
    let mut stages = policy::GitIndexStages::new();
    expect_status_true(policy::record_git_index_stage(&mut stages, "b", "0").is_ok());
    expect_status_true(policy::record_git_index_stage(&mut stages, "a", "0").is_ok());
    let lookup = policy::snapshot_git_index_stages(&stages);
    let mut changed = policy::CheckoutChanges::new();
    let targets = policy::checkout_physical_targets(&tree, &lookup, &mut changed);
    proof {
        let a = (ka, tree@[ka]);
        let b = (kb, tree@[kb]);
        broadcast use Set::lemma_map_contains;
        assert(tree@.contains_pair(a.0, a.1));
        assert(tree@.contains_pair(b.0, b.1));
        assert(tree@.dom() =~= set![ka, kb]);
        assert(tree@.kv_pairs() =~= set![a, b]);
        assert(stages@.contains_key(policy::GitIndexStage { path: "a", stage: "0" }));
        assert(stages@.contains_key(policy::GitIndexStage { path: "b", stage: "0" }));
        assert(lookup@.to_set().contains(policy::GitIndexStage { path: "a", stage: "0" }));
        assert(lookup@.to_set().contains(policy::GitIndexStage { path: "b", stage: "0" }));
        assert(policy::checkout_stage_zero(lookup@, ka.bytes()));
        assert(policy::checkout_stage_zero(lookup@, kb.bytes()));
        assert(policy::tree_rows_view(targets@).to_set() =~= set![a, b]);
        let expected = seq![a, b];
        assert(expected.no_duplicates());
        expected.unique_seq_to_set();
        assert(expected.to_set() =~= set![a, b]);
        assert(targets.len() == 2);
        let values = policy::tree_rows_view(targets@);
        assert(values.to_set().contains(values[0]));
        assert(values.to_set().contains(values[1]));
        if values[0] == b {
            assert(values[1] == a);
            assert(scope_text::byte_lt(kb.bytes(), ka.bytes()));
            scope_text::byte_lt_transitive(ka.bytes(), kb.bytes(), ka.bytes());
            scope_text::byte_lt_strict(ka.bytes(), ka.bytes());
        }
        assert(values[0] == a && values[1] == b);
    }
    expect_status_true(targets.len() == 2);
    expect_status_text(targets[0].0.as_str(), "a");
    expect_status_text(targets[0].1.mode.as_str(), "a-mode");
    expect_status_text(targets[0].1.oid.as_str(), "a-oid");
    expect_status_text(targets[0].1.kind.as_str(), "a-kind");
    expect_status_text(targets[1].0.as_str(), "b");
    expect_status_text(targets[1].1.mode.as_str(), "b-mode");
    expect_status_text(targets[1].1.oid.as_str(), "b-oid");
    expect_status_text(targets[1].1.kind.as_str(), "b-kind");
    expect_checkout_path(&changed, "a", false);
    expect_checkout_path(&changed, "b", false);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_physical_observations_preserve_prior_changes_and_exact_failed_paths() {
    broadcast use vstd::array::group_array_axioms;
    proof {
        reveal_strlit("keep"); reveal_strlit("a"); reveal_strlit("a\0");
        reveal_strlit("目录/é"); reveal_strlit("目录/e");
        assert("a"@.len() != "a\0"@.len());
        assert("目录/é"@[3] != "目录/e"@[3]);
        assert("keep"@[0] != "目录/é"@[0]);
        assert("keep"@.len() != "a"@.len() && "keep"@.len() != "a\0"@.len());
        assert("a\0"@.len() != "目录/é"@.len());
    }
    let duplicate = "a\0".to_owned();
    let observations = vec![
        policy::CheckoutPhysicalObservation { path: "a", matches: true },
        policy::CheckoutPhysicalObservation { path: "a\0", matches: false },
        policy::CheckoutPhysicalObservation { path: "目录/é", matches: false },
        policy::CheckoutPhysicalObservation { path: duplicate.as_str(), matches: false },
        policy::CheckoutPhysicalObservation { path: "a\0", matches: true },
    ];
    let mut changed = policy::CheckoutChanges::new();
    policy::record_checkout_change(&mut changed, "keep");
    policy::record_checkout_physical_observations(&mut changed, observations.as_slice());
    expect_checkout_path(&changed, "keep", true);
    expect_checkout_path(&changed, "a", false);
    expect_checkout_path(&changed, "a\0", true);
    expect_checkout_path(&changed, "目录/é", true);
    expect_checkout_path(&changed, "目录/e", false);
    let empty: Vec<policy::CheckoutPhysicalObservation> = Vec::new();
    policy::record_checkout_physical_observations(&mut changed, empty.as_slice());
    expect_checkout_path(&changed, "keep", true);
    expect_checkout_path(&changed, "a\0", true);
}

fn expect_index_stage_duplicate(out: Result<(), String>)
    requires match out {
        Err(message) => message@ == "duplicate Git index stage"@,
        Ok(()) => false,
    },
{
    match out {
        Err(message) => { expect_status_text(message.as_str(), "duplicate Git index stage"); },
        Ok(()) => { panic!(); },
    }
}

fn expect_index_stage_slot<'a>(stages: &policy::GitIndexStages<'a>, path: &'a str, stage: &'a str)
    requires btree_map_inv(stages), stages@.contains_key(policy::GitIndexStage { path, stage }),
{
    proof { policy::git_index_stage_obeys_cmp(); }
    expect_status_true(stages.contains_key(&policy::GitIndexStage { path, stage }));
}

fn expect_index_lookup(stages: &policy::GitIndexStages<'_>, path: &str, stage: &str, expected: bool)
    requires btree_map_inv(stages), expected == (exists|key: policy::GitIndexStage| (#[trigger] stages@.contains_key(key))
        && key.path.spec_bytes() == path.spec_bytes() && key.stage.spec_bytes() == stage.spec_bytes()),
{
    let lookup = policy::snapshot_git_index_stages(stages);
    let actual = lookup.contains(path, stage);
    expect_status_true(actual == expected);
    proof { policy::git_index_stage_obeys_cmp(); }
    expect_status_true(lookup.len() == stages.len());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn index_lookup_empty_rejects_every_text_key() {
    let stages = policy::GitIndexStages::new();
    expect_index_lookup(&stages, "", "", false);
    expect_index_lookup(&stages, "数据\0path", "0", false);
}

fn index_lookup_keeps_full_path_and_stage_text(path: &str) {
    let mut stages = policy::GitIndexStages::new();
    let out = policy::record_git_index_stage(&mut stages, path, "1");
    expect_status_true(out.is_ok());
    let out = policy::record_git_index_stage(&mut stages, path, "3");
    proof {
        reveal_strlit("0"); reveal_strlit("1"); reveal_strlit("2"); reveal_strlit("3");
        reveal_strlit("00"); reveal_strlit("1\0");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("0") && vstd::string::is_ascii("1")
            && vstd::string::is_ascii("2") && vstd::string::is_ascii("3")
            && vstd::string::is_ascii("00") && vstd::string::is_ascii("1\0"));
        assert("0".spec_bytes() == seq![48u8]);
        assert("1".spec_bytes() == seq![49u8]);
        assert("2".spec_bytes() == seq![50u8]);
        assert("3".spec_bytes() == seq![51u8]);
        assert("00".spec_bytes() == seq![48u8, 48u8]);
        assert("1\0".spec_bytes() == seq![49u8, 0u8]);
    }
    expect_status_true(out.is_ok());
    let copied = path.to_owned();
    let copied_path = copied.as_str();
    proof {
        assert(copied_path.spec_bytes() == path.spec_bytes());
        assert(stages@.contains_key(policy::GitIndexStage { path, stage: "1" }));
        assert(stages@.contains_key(policy::GitIndexStage { path, stage: "3" }));
        assert(exists|key: policy::GitIndexStage| (#[trigger] stages@.contains_key(key))
            && key.path.spec_bytes() == copied_path.spec_bytes() && key.stage.spec_bytes() == "1".spec_bytes());
        assert(exists|key: policy::GitIndexStage| (#[trigger] stages@.contains_key(key))
            && key.path.spec_bytes() == copied_path.spec_bytes() && key.stage.spec_bytes() == "3".spec_bytes());
        assert forall|key: policy::GitIndexStage| (#[trigger] stages@.contains_key(key))
            implies key == policy::GitIndexStage { path, stage: "1" }
                || key == policy::GitIndexStage { path, stage: "3" } by {};
        assert forall|key: policy::GitIndexStage| (#[trigger] stages@.contains_key(key))
            implies key.stage.spec_bytes() != "2".spec_bytes() by {
            assert(key == policy::GitIndexStage { path, stage: "1" }
                || key == policy::GitIndexStage { path, stage: "3" });
            assert(key.stage@ == "1"@ || key.stage@ == "3"@);
            assert(vstd::string::is_ascii(key.stage));
            vstd::string::is_ascii_spec_bytes(key.stage);
            assert(key.stage.spec_bytes()[0] == 49 || key.stage.spec_bytes()[0] == 51);
            assert("2".spec_bytes()[0] == 50);
        }
    }
    expect_index_lookup(&stages, copied_path, "1", true);
    expect_index_lookup(&stages, copied_path, "3", true);
    expect_index_lookup(&stages, copied_path, "0", false);
    expect_index_lookup(&stages, copied_path, "2", false);
    expect_index_lookup(&stages, copied_path, "00", false);
    expect_index_lookup(&stages, copied_path, "1\0", false);
    let out = policy::record_git_index_stage(&mut stages, path, "2");
    expect_status_true(out.is_ok());
    let out = policy::record_git_index_stage(&mut stages, path, "0");
    expect_status_true(out.is_ok());
    proof {
        assert(stages@.contains_key(policy::GitIndexStage { path, stage: "0" }));
        assert(stages@.contains_key(policy::GitIndexStage { path, stage: "1" }));
        assert(stages@.contains_key(policy::GitIndexStage { path, stage: "2" }));
        assert(stages@.contains_key(policy::GitIndexStage { path, stage: "3" }));
        assert(exists|key: policy::GitIndexStage| (#[trigger] stages@.contains_key(key))
            && key.path.spec_bytes() == copied_path.spec_bytes() && key.stage.spec_bytes() == "0".spec_bytes());
        assert(exists|key: policy::GitIndexStage| (#[trigger] stages@.contains_key(key))
            && key.path.spec_bytes() == copied_path.spec_bytes() && key.stage.spec_bytes() == "2".spec_bytes());
        assert(exists|key: policy::GitIndexStage| (#[trigger] stages@.contains_key(key))
            && key.path.spec_bytes() == copied_path.spec_bytes() && key.stage.spec_bytes() == "1".spec_bytes());
        assert(exists|key: policy::GitIndexStage| (#[trigger] stages@.contains_key(key))
            && key.path.spec_bytes() == copied_path.spec_bytes() && key.stage.spec_bytes() == "3".spec_bytes());
    }
    expect_index_lookup(&stages, copied_path, "0", true);
    expect_index_lookup(&stages, copied_path, "1", true);
    expect_index_lookup(&stages, copied_path, "2", true);
    expect_index_lookup(&stages, copied_path, "3", true);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn index_lookup_nonzero_stages_do_not_supply_stage_zero() {
    index_lookup_keeps_full_path_and_stage_text("");
    index_lookup_keeps_full_path_and_stage_text("a");
    index_lookup_keeps_full_path_and_stage_text("数据\0path");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn index_lookup_distinguishes_full_paths_and_owns_a_stable_snapshot() {
    let mut stages = policy::GitIndexStages::new();
    let out = policy::record_git_index_stage(&mut stages, "a\0", "0");
    expect_status_true(out.is_ok());
    proof {
        reveal_strlit("a"); reveal_strlit("a\0"); reveal_strlit("A\0");
        reveal_strlit("a\0tail"); reveal_strlit("0"); reveal_strlit("3");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("a") && vstd::string::is_ascii("a\0")
            && vstd::string::is_ascii("A\0") && vstd::string::is_ascii("a\0tail")
            && vstd::string::is_ascii("0") && vstd::string::is_ascii("3"));
        assert("a\0".spec_bytes()[0] != "A\0".spec_bytes()[0]);
    }
    expect_index_lookup(&stages, "a", "0", false);
    expect_index_lookup(&stages, "A\0", "0", false);
    expect_index_lookup(&stages, "a\0tail", "0", false);
    let lookup = policy::snapshot_git_index_stages(&stages);
    let copied = "a\0".to_owned();
    let copied_path = copied.as_str();
    proof {
        assert(copied_path.spec_bytes() == "a\0".spec_bytes());
        let key = policy::GitIndexStage { path: "a\0", stage: "0" };
        assert(lookup.view().to_set().contains(key));
        assert(lookup.contains_spec(copied_path, "0"));
    }
    expect_status_true(lookup.contains(copied_path, "0"));
    let out = policy::record_git_index_stage(&mut stages, "a", "3");
    expect_status_true(out.is_ok());
    expect_status_true(!lookup.contains("a", "3"));
    expect_status_true(lookup.len() == 1);
}

fn expect_duplicate_unchanged<'a>(stages: &mut policy::GitIndexStages<'a>,
    original: &'a str, copy: &'a str, stage: &'a str)
    requires btree_map_inv(old(stages)),
        old(stages)@.contains_key(policy::GitIndexStage { path: original, stage }),
        copy.spec_bytes() == original.spec_bytes(),
    ensures btree_map_inv(final(stages)), final(stages)@ == old(stages)@,
{
    assert(exists|key: policy::GitIndexStage| (#[trigger] stages@.contains_key(key))
        && key.path.spec_bytes() == copy.spec_bytes()
        && key.stage.spec_bytes() == stage.spec_bytes());
    let out = policy::record_git_index_stage(stages, copy, stage);
    expect_index_stage_duplicate(out);
}

// 独立列出五个预期键、数量、完整重复错误及失败后的原集合。
fn index_stage_insertion_keeps_all_paths_and_stages(a: &str, b: &str)
    requires a@ != b@,
{
    proof {
        policy::git_index_stage_obeys_cmp();
        vstd::utf8::encode_utf8_decode_utf8(a@);
        vstd::utf8::encode_utf8_decode_utf8(b@);
        reveal_strlit("0"); reveal_strlit("1"); reveal_strlit("2"); reveal_strlit("3");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("0") && vstd::string::is_ascii("1")
            && vstd::string::is_ascii("2") && vstd::string::is_ascii("3"));
        assert("0".spec_bytes()[0] == 48 && "1".spec_bytes()[0] == 49
            && "2".spec_bytes()[0] == 50 && "3".spec_bytes()[0] == 51);
    }
    let copied_a = a.to_owned();
    let copied_b = b.to_owned();
    let mut stages = policy::GitIndexStages::new();
    expect_status_true(stages.is_empty());
    let out = policy::record_git_index_stage(&mut stages, a, "0");
    expect_tree_insert_ok(out);
    let out = policy::record_git_index_stage(&mut stages, a, "1");
    expect_tree_insert_ok(out);
    let out = policy::record_git_index_stage(&mut stages, a, "2");
    expect_tree_insert_ok(out);
    let out = policy::record_git_index_stage(&mut stages, a, "3");
    expect_tree_insert_ok(out);
    let out = policy::record_git_index_stage(&mut stages, b, "0");
    expect_tree_insert_ok(out);
    expect_status_true(stages.len() == 5);
    expect_index_stage_slot(&stages, a, "0");
    expect_index_stage_slot(&stages, a, "1");
    expect_index_stage_slot(&stages, a, "2");
    expect_index_stage_slot(&stages, a, "3");
    expect_index_stage_slot(&stages, b, "0");

    let ghost before = stages@;
    expect_duplicate_unchanged(&mut stages, a, copied_a.as_str(), "0");
    assert(stages@ == before);
    expect_status_true(stages.len() == 5);
    expect_duplicate_unchanged(&mut stages, b, copied_b.as_str(), "0");
    assert(stages@ == before);
    expect_duplicate_unchanged(&mut stages, a, a, "3");
    assert(stages@ == before);
    expect_index_stage_slot(&stages, a, "0");
    expect_index_stage_slot(&stages, a, "1");
    expect_index_stage_slot(&stages, a, "2");
    expect_index_stage_slot(&stages, a, "3");
    expect_index_stage_slot(&stages, b, "0");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn index_stage_state_preserves_full_identity_and_duplicate_state() {
    proof {
        reveal_strlit(""); reveal_strlit("a"); reveal_strlit("a\0");
        reveal_strlit("目录/é"); reveal_strlit("目录/e\u{301}");
        assert(""@.len() != "a"@.len());
        assert("a"@.len() != "a\0"@.len());
        assert("目录/é"@.len() != "目录/e\u{301}"@.len());
    }
    index_stage_insertion_keeps_all_paths_and_stages("", "a");
    index_stage_insertion_keeps_all_paths_and_stages("a", "a\0");
    index_stage_insertion_keeps_all_paths_and_stages("目录/é", "目录/e\u{301}");
}

fn index_stage_path_order_precedes_stage(a: &str, b: &str)
    requires scope_text::byte_lt(a.spec_bytes(), b.spec_bytes()),
{
    proof {
        scope_text::byte_lt_strict(a.spec_bytes(), b.spec_bytes());
        scope_text::byte_lt_asymmetric(a.spec_bytes(), b.spec_bytes());
    }
    let left = policy::GitIndexStage { path: a, stage: "3" };
    let right = policy::GitIndexStage { path: b, stage: "0" };
    expect_status_true(matches!(left.cmp(&right), Ordering::Less));
    expect_status_true(matches!(right.cmp(&left), Ordering::Greater));
    expect_status_true(!left.eq(&right));
}

fn index_stage_orders_complete_stage_after_equal_path(path: &str, a: &str, b: &str)
    requires scope_text::byte_lt(a.spec_bytes(), b.spec_bytes()),
{
    proof {
        scope_text::byte_lt_strict(a.spec_bytes(), b.spec_bytes());
        scope_text::byte_lt_asymmetric(a.spec_bytes(), b.spec_bytes());
    }
    let left = policy::GitIndexStage { path, stage: a };
    let right = policy::GitIndexStage { path, stage: b };
    expect_status_true(matches!(left.cmp(&right), Ordering::Less));
    expect_status_true(matches!(right.cmp(&left), Ordering::Greater));
    expect_status_true(!left.eq(&right));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn index_stage_order_keeps_path_priority_and_full_stage_bytes() {
    proof {
        reveal_strlit(""); reveal_strlit("a"); reveal_strlit("a\0");
        reveal_strlit("a0"); reveal_strlit("0"); reveal_strlit("0\0"); reveal_strlit("1");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("") && vstd::string::is_ascii("a")
            && vstd::string::is_ascii("a\0") && vstd::string::is_ascii("a0")
            && vstd::string::is_ascii("0") && vstd::string::is_ascii("0\0")
            && vstd::string::is_ascii("1"));
        assert(scope_text::byte_prefix("".spec_bytes(), "a".spec_bytes(), 0));
        assert(scope_text::byte_prefix("a".spec_bytes(), "a\0".spec_bytes(), 1));
        assert(scope_text::byte_prefix("a\0".spec_bytes(), "a0".spec_bytes(), 1));
        assert(scope_text::byte_prefix("0".spec_bytes(), "0\0".spec_bytes(), 1));
        assert(scope_text::byte_prefix("0\0".spec_bytes(), "1".spec_bytes(), 0));
        assert(scope_text::byte_lt("".spec_bytes(), "a".spec_bytes()));
        assert(scope_text::byte_lt("a".spec_bytes(), "a\0".spec_bytes()));
        assert(scope_text::byte_lt("a\0".spec_bytes(), "a0".spec_bytes()));
        assert(scope_text::byte_lt("0".spec_bytes(), "0\0".spec_bytes()));
        assert(scope_text::byte_lt("0\0".spec_bytes(), "1".spec_bytes()));
    }
    index_stage_path_order_precedes_stage("", "a");
    index_stage_path_order_precedes_stage("a", "a\0");
    index_stage_path_order_precedes_stage("a\0", "a0");
    index_stage_orders_complete_stage_after_equal_path("目录/é", "0", "0\0");
    index_stage_orders_complete_stage_after_equal_path("目录/é", "0\0", "1");
}

fn expect_index_row_message(raw: &str, expected: &str)
    requires policy::git_index_row_spec(raw.spec_bytes()) ==
        Err::<policy::GitIndexRowBytes, policy::GitInventoryErrorView>(
            policy::GitInventoryErrorView::Message(expected@)),
{
    match policy::parse_git_index_row(raw) {
        Err(policy::GitInventoryError::Message(message)) => {
            expect_status_text(message.as_str(), expected);
        },
        _ => { panic!(); },
    }
}

// 显式固定分隔位置和字段，预期不由生产解析器生成。
proof fn index_fixture_row(raw: &str, path: &str, stage: &str)
    requires
        vstd::string::is_ascii(raw), vstd::string::is_ascii(path), vstd::string::is_ascii(stage),
        stage@.len() == 1, '0' <= stage@[0] <= '3',
        raw@ == "100644 0000000000000000000000000000000000000001 "@ + stage@ + "\t"@ + path@,
    ensures policy::git_index_row_spec(raw.spec_bytes()) ==
        if policy::paths::relative_path(path.spec_bytes()) {
            Ok((path.spec_bytes(), "100644".spec_bytes(),
                "0000000000000000000000000000000000000001".spec_bytes(), stage.spec_bytes()))
        } else { Err(policy::GitInventoryErrorView::InvalidPath(path.spec_bytes())) },
{
    reveal(policy::git_index_row_spec);
    reveal_strlit("100644 0000000000000000000000000000000000000001 ");
    reveal_strlit("100644"); reveal_strlit("\t");
    reveal_strlit("0000000000000000000000000000000000000001");
    broadcast use vstd::string::is_ascii_spec_bytes;
    let oid = "0000000000000000000000000000000000000001";
    let ghost meta = raw.spec_bytes().take(49);
    let ghost tail = meta.skip(7);
    assert(vstd::string::is_ascii(oid) && vstd::string::is_ascii("100644"));
    scope_text::ascii_separator_end_is(raw.spec_bytes(), 9, 49);
    assert(raw.spec_bytes().skip(50) =~= path.spec_bytes());
    scope_text::ascii_separator_end_is(meta, 32, 6);
    scope_text::ascii_separator_end_is(tail, 32, 40);
    scope_text::ascii_separator_end_is(stage.spec_bytes(), 32, 1);
    assert(meta.take(6) =~= "100644".spec_bytes());
    assert(tail.take(40) =~= oid.spec_bytes());
    assert(tail.skip(41) =~= stage.spec_bytes());
    assert(stage.spec_bytes().take(1) =~= stage.spec_bytes());
    reveal_with_fuel(scope_text::ascii_split_records, 4);
    assert(scope_text::ascii_split_records(meta, 32, true)
        =~= seq!["100644".spec_bytes(), oid.spec_bytes(), stage.spec_bytes()]);
    assert forall|i: int| 0 <= i < oid.spec_bytes().len()
        implies scope_text::oid_byte(#[trigger] oid.spec_bytes()[i]) by {
        assert(oid.spec_bytes()[i] == 48 || oid.spec_bytes()[i] == 49);
    }
    assert(oid.spec_bytes()[39] == 49);
    assert(scope_text::oid(oid.spec_bytes()));
}

// 完整库存预期由原输入和独立字段给出，不调用生产解析器构造预期。
fn expect_index_inventory_rows(raw: &[&str], expected: &[policy::GitIndexRow])
    requires
        raw.len() == expected.len(), policy::git_index_prefix_valid(raw@, raw.len() as int),
        forall|i: int| 0 <= i < raw.len() ==> policy::git_index_row_at(raw@, i)
            == Ok::<policy::GitIndexRowBytes, policy::GitInventoryErrorView>(expected@[i].bytes()),
{
    proof { policy::git_index_stage_obeys_cmp(); }
    match policy::parse_git_index_rows(raw) {
        Ok(inventory) => {
            expect_status_true(inventory.rows.len() == expected.len());
            expect_status_true(inventory.stages.len() == expected.len());
            let mut i = 0;
            while i < expected.len()
                invariant
                    0 <= i <= expected.len(), raw.len() == expected.len(),
                    policy::git_index_prefix_rows(inventory.rows@, raw@, raw.len() as int),
                    inventory.stages.valid(),
                    policy::git_index_lookup_inventory(inventory.stages.view(), inventory.rows@),
                    forall|j: int| 0 <= j < raw.len() ==> policy::git_index_row_at(raw@, j)
                        == Ok::<policy::GitIndexRowBytes, policy::GitInventoryErrorView>(expected@[j].bytes()),
                decreases expected.len() - i,
            {
                let actual = &inventory.rows[i];
                let wanted = &expected[i];
                proof {
                    assert(policy::git_index_row_at(raw@, i as int)
                        == Ok::<policy::GitIndexRowBytes, policy::GitInventoryErrorView>(actual.bytes()));
                    assert(actual.bytes() == wanted.bytes());
                }
                expect_status_true(scope_text::equal_bytes(actual.path.as_bytes(), wanted.path.as_bytes())
                    && scope_text::equal_bytes(actual.mode.as_bytes(), wanted.mode.as_bytes())
                    && scope_text::equal_bytes(actual.oid.as_bytes(), wanted.oid.as_bytes())
                    && scope_text::equal_bytes(actual.stage.as_bytes(), wanted.stage.as_bytes()));
                proof {
                    assert(inventory.stages.view().to_set().contains(
                        policy::GitIndexStage { path: actual.path, stage: actual.stage }));
                }
                expect_status_true(inventory.stages.contains(actual.path, actual.stage));
                i += 1;
            }
        },
        Err(error) => {
            proof {
                let i = choose|i: int| 0 <= i < raw.len() && policy::git_index_prefix_valid(raw@, i)
                    && policy::git_index_error_at(raw@, i, error.view());
                policy::git_index_error_blocks_prefix(raw@, i, error.view(), raw.len() as int);
            }
            panic!();
        },
    }
}

fn expect_index_inventory_error(raw: &[&str], first: usize, expected: policy::GitInventoryError)
    requires first < raw.len(), policy::git_index_prefix_valid(raw@, first as int),
        policy::git_index_error_at(raw@, first as int, expected.view()),
{
    match policy::parse_git_index_rows(raw) {
        Err(error) => {
            proof {
                let i = choose|i: int| 0 <= i < raw.len() && policy::git_index_prefix_valid(raw@, i)
                    && policy::git_index_error_at(raw@, i, error.view());
                policy::git_index_first_error_unique(raw@, first as int, expected.view(), i, error.view());
            }
            match (error, expected) {
                (policy::GitInventoryError::Message(actual), policy::GitInventoryError::Message(wanted)) => {
                    expect_status_text(actual.as_str(), wanted.as_str());
                },
                (policy::GitInventoryError::InvalidPath(actual), policy::GitInventoryError::InvalidPath(wanted)) => {
                    expect_status_true(scope_text::equal_bytes(actual.as_bytes(), wanted.as_bytes()));
                },
                _ => { panic!(); },
            }
        },
        Ok(_) => {
            proof { policy::git_index_error_blocks_prefix(raw@, first as int, expected.view(), raw.len() as int); }
            panic!();
        },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn index_inventory_keeps_empty_input() {
    let raw: Vec<&str> = Vec::new();
    let expected: Vec<policy::GitIndexRow> = Vec::new();
    expect_index_inventory_rows(raw.as_slice(), expected.as_slice());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn index_inventory_preserves_order_fields_and_all_four_stages() {
    let zero = "100644 0000000000000000000000000000000000000001 0\ta";
    let one = "100644 0000000000000000000000000000000000000001 1\ta";
    let two = "100644 0000000000000000000000000000000000000001 2\ta";
    let three = "100644 0000000000000000000000000000000000000001 3\ta";
    let tail = "100644 0000000000000000000000000000000000000001 0\ta\tpath";
    proof {
        reveal_strlit("100644 0000000000000000000000000000000000000001 0\ta");
        reveal_strlit("100644 0000000000000000000000000000000000000001 1\ta");
        reveal_strlit("100644 0000000000000000000000000000000000000001 2\ta");
        reveal_strlit("100644 0000000000000000000000000000000000000001 3\ta");
        reveal_strlit("100644 0000000000000000000000000000000000000001 0\ta\tpath");
        reveal_strlit("100644 0000000000000000000000000000000000000001 ");
        reveal_strlit("a"); reveal_strlit("a\tpath"); reveal_strlit("\t");
        reveal_strlit("0"); reveal_strlit("1"); reveal_strlit("2"); reveal_strlit("3");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii(zero) && vstd::string::is_ascii(one)
            && vstd::string::is_ascii(two) && vstd::string::is_ascii(three)
            && vstd::string::is_ascii(tail));
        vstd::string::is_ascii_spec_bytes("a"); vstd::string::is_ascii_spec_bytes("a\tpath");
        vstd::string::is_ascii_spec_bytes("0"); vstd::string::is_ascii_spec_bytes("1");
        vstd::string::is_ascii_spec_bytes("2"); vstd::string::is_ascii_spec_bytes("3");
        assert(zero@ =~= "100644 0000000000000000000000000000000000000001 "@ + "0"@ + "\t"@ + "a"@);
        assert(one@ =~= "100644 0000000000000000000000000000000000000001 "@ + "1"@ + "\t"@ + "a"@);
        assert(two@ =~= "100644 0000000000000000000000000000000000000001 "@ + "2"@ + "\t"@ + "a"@);
        assert(three@ =~= "100644 0000000000000000000000000000000000000001 "@ + "3"@ + "\t"@ + "a"@);
        assert(tail@ =~= "100644 0000000000000000000000000000000000000001 "@ + "0"@ + "\t"@ + "a\tpath"@);
        index_fixture_row(zero, "a", "0"); index_fixture_row(one, "a", "1");
        index_fixture_row(two, "a", "2"); index_fixture_row(three, "a", "3");
        index_fixture_row(tail, "a\tpath", "0");
        assert(policy::paths::relative_path("a".spec_bytes()));
        assert(policy::paths::relative_path("a\tpath".spec_bytes()));
        assert("a".spec_bytes().len() != "a\tpath".spec_bytes().len());
        assert("0".spec_bytes()[0] == 48 && "1".spec_bytes()[0] == 49
            && "2".spec_bytes()[0] == 50 && "3".spec_bytes()[0] == 51);
    }
    // 顺序刻意不按 stage 排序；原路径中的第二个 TAB 必须保留。
    let raw = vec![three, zero, tail, two, one];
    let oid = "0000000000000000000000000000000000000001";
    let expected = vec![
        policy::GitIndexRow { path: "a", mode: "100644", oid, stage: "3" },
        policy::GitIndexRow { path: "a", mode: "100644", oid, stage: "0" },
        policy::GitIndexRow { path: "a\tpath", mode: "100644", oid, stage: "0" },
        policy::GitIndexRow { path: "a", mode: "100644", oid, stage: "2" },
        policy::GitIndexRow { path: "a", mode: "100644", oid, stage: "1" }];
    proof {
        assert forall|i: int, j: int| 0 <= i < j < raw.len() implies
            !policy::git_index_same_stage((policy::git_index_row_at(raw@, i)->Ok_0),
                (policy::git_index_row_at(raw@, j)->Ok_0)) by {
            if i == 0 {} else if i == 1 {} else if i == 2 {} else { assert(i == 3); }
            if j == 1 {} else if j == 2 {} else if j == 3 {} else { assert(j == 4); }
        }
    }
    expect_index_inventory_rows(raw.as_slice(), expected.as_slice());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn index_inventory_duplicate_precedes_later_malformed_row() {
    let zero = "100644 0000000000000000000000000000000000000001 0\ta";
    let copy = zero.to_owned();
    let other_storage = copy.as_str();
    let raw = vec![zero, other_storage, ""];
    proof {
        reveal_strlit("100644 0000000000000000000000000000000000000001 0\ta");
        reveal_strlit("100644 0000000000000000000000000000000000000001 ");
        reveal_strlit("a"); reveal_strlit("0"); reveal_strlit("\t");
        vstd::string::is_ascii_spec_bytes(zero);
        assert(vstd::string::is_ascii(zero) && vstd::string::is_ascii("a") && vstd::string::is_ascii("0"));
        assert(zero@ =~= "100644 0000000000000000000000000000000000000001 "@ + "0"@ + "\t"@ + "a"@);
        index_fixture_row(zero, "a", "0");
        assert(policy::paths::relative_path("a".spec_bytes()));
        assert(other_storage.spec_bytes() == zero.spec_bytes());
        assert(policy::git_index_row_at(raw@, 1) == policy::git_index_row_at(raw@, 0));
        assert(policy::git_index_same_stage((policy::git_index_row_at(raw@, 0)->Ok_0),
            (policy::git_index_row_at(raw@, 1)->Ok_0)));
        assert(exists|j: int| 0 <= j < 1 && policy::git_index_same_stage(
            (policy::git_index_row_at(raw@, j)->Ok_0), (policy::git_index_row_at(raw@, 1)->Ok_0)));
    }
    expect_index_inventory_error(raw.as_slice(), 1,
        policy::GitInventoryError::Message("duplicate Git index stage".to_owned()));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn index_inventory_first_row_error_precedes_later_duplicate() {
    let zero = "100644 0000000000000000000000000000000000000001 0\ta";
    let raw = vec!["", zero, zero];
    proof {
        reveal(policy::git_index_row_spec); reveal_strlit("");
        vstd::string::is_ascii_spec_bytes("");
        scope_text::ascii_separator_end_is("".spec_bytes(), 9, 0);
    }
    expect_index_inventory_error(raw.as_slice(), 0,
        policy::GitInventoryError::Message("invalid Git index row".to_owned()));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn index_inventory_keeps_invalid_path_before_oid_and_later_rows() {
    let raw = vec!["m x 0\t/a\0suffix", "m x 0\ta", ""];
    proof {
        reveal_strlit("m x 0\t/a\0suffix"); reveal_strlit("m x 0\t"); reveal_strlit("/a\0suffix");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("m x 0\t/a\0suffix") && vstd::string::is_ascii("/a\0suffix"));
        assert("m x 0\t/a\0suffix"@ =~= "m x 0\t"@ + "/a\0suffix"@);
        invalid_oid_index_fixture("m x 0\t/a\0suffix", "/a\0suffix");
        assert(!policy::paths::relative_path("/a\0suffix".spec_bytes()));
    }
    expect_index_inventory_error(raw.as_slice(), 0, policy::GitInventoryError::InvalidPath("/a\0suffix"));
}

fn expect_index_row_fields(raw: &str, path: &str, mode: &str, oid: &str, stage: &str)
    requires policy::git_index_row_spec(raw.spec_bytes()) ==
        Ok::<policy::GitIndexRowBytes, policy::GitInventoryErrorView>(
            (path.spec_bytes(), mode.spec_bytes(), oid.spec_bytes(), stage.spec_bytes())),
{
    match policy::parse_git_index_row(raw) {
        Ok(row) => {
            let same = scope_text::equal_bytes(row.path.as_bytes(), path.as_bytes())
                && scope_text::equal_bytes(row.mode.as_bytes(), mode.as_bytes())
                && scope_text::equal_bytes(row.oid.as_bytes(), oid.as_bytes())
                && scope_text::equal_bytes(row.stage.as_bytes(), stage.as_bytes());
            expect_status_true(same);
        },
        Err(_) => { panic!(); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn index_parser_preserves_all_fields_and_stage_boundaries() {
    let zero = "100644 0000000000000000000000000000000000000001 0\ta\tpath";
    let three = "100644 0000000000000000000000000000000000000001 3\ta\tpath";
    proof {
        reveal_strlit("100644 0000000000000000000000000000000000000001 0\ta\tpath");
        reveal_strlit("100644 0000000000000000000000000000000000000001 3\ta\tpath");
        reveal_strlit("100644 0000000000000000000000000000000000000001 ");
        reveal_strlit("a\tpath"); reveal_strlit("0"); reveal_strlit("3"); reveal_strlit("\t");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii(zero) && vstd::string::is_ascii(three)
            && vstd::string::is_ascii("a\tpath") && vstd::string::is_ascii("0")
            && vstd::string::is_ascii("3"));
        assert(zero@ =~= "100644 0000000000000000000000000000000000000001 "@ + "0"@ + "\t"@ + "a\tpath"@);
        assert(three@ =~= "100644 0000000000000000000000000000000000000001 "@ + "3"@ + "\t"@ + "a\tpath"@);
        index_fixture_row(zero, "a\tpath", "0");
        index_fixture_row(three, "a\tpath", "3");
        assert(policy::paths::relative_path("a\tpath".spec_bytes()));
    }
    expect_index_row_fields(zero, "a\tpath", "100644", "0000000000000000000000000000000000000001", "0");
    expect_index_row_fields(three, "a\tpath", "100644", "0000000000000000000000000000000000000001", "3");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn index_parser_keeps_row_and_metadata_errors_before_path_and_oid() {
    proof {
        reveal(policy::git_index_row_spec);
        reveal_strlit(""); reveal_strlit("bad\t/"); reveal_strlit("bad");
        reveal_strlit("m x 4\t/"); reveal_strlit("m x 4"); reveal_strlit("x 4");
        reveal_strlit("m"); reveal_strlit("x"); reveal_strlit("4");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("") && vstd::string::is_ascii("bad\t/")
            && vstd::string::is_ascii("m x 4\t/"));
        assert(vstd::string::is_ascii("bad") && vstd::string::is_ascii("m x 4")
            && vstd::string::is_ascii("x 4") && vstd::string::is_ascii("4")
            && vstd::string::is_ascii("m") && vstd::string::is_ascii("x"));
        scope_text::ascii_separator_end_is("".spec_bytes(), 9, 0);
        scope_text::ascii_separator_end_is("bad\t/".spec_bytes(), 9, 3);
        scope_text::ascii_separator_end_is("bad".spec_bytes(), 32, 3);
        scope_text::ascii_separator_end_is("m x 4\t/".spec_bytes(), 9, 5);
        scope_text::ascii_separator_end_is("m x 4".spec_bytes(), 32, 1);
        scope_text::ascii_separator_end_is("x 4".spec_bytes(), 32, 1);
        scope_text::ascii_separator_end_is("4".spec_bytes(), 32, 1);
        assert("m x 4".spec_bytes().take(1) =~= "m".spec_bytes());
        assert("m x 4".spec_bytes().skip(2) =~= "x 4".spec_bytes());
        assert("x 4".spec_bytes().take(1) =~= "x".spec_bytes());
        assert("x 4".spec_bytes().skip(2) =~= "4".spec_bytes());
        assert("m x 4\t/".spec_bytes().take(5) =~= "m x 4".spec_bytes());
        assert("bad\t/".spec_bytes().take(3) =~= "bad".spec_bytes());
        reveal_with_fuel(scope_text::ascii_split_records, 4);
    }
    expect_index_row_message("", "invalid Git index row");
    expect_index_row_message("bad\t/", "invalid Git index metadata");
    expect_index_row_message("m x 4\t/", "invalid Git index metadata");
}

proof fn invalid_oid_index_fixture(raw: &str, path: &str)
    requires vstd::string::is_ascii(raw), vstd::string::is_ascii(path),
        raw@ == "m x 0\t"@ + path@,
    ensures policy::git_index_row_spec(raw.spec_bytes()) ==
        if policy::paths::relative_path(path.spec_bytes()) {
            Err::<policy::GitIndexRowBytes, policy::GitInventoryErrorView>(
                policy::GitInventoryErrorView::Message("expected full nonzero lowercase commit OID"@))
        } else { Err(policy::GitInventoryErrorView::InvalidPath(path.spec_bytes())) },
{
    reveal(policy::git_index_row_spec);
    reveal_strlit("m x 0\t"); reveal_strlit("m x 0"); reveal_strlit("x 0");
    reveal_strlit("m"); reveal_strlit("x"); reveal_strlit("0");
    broadcast use vstd::string::is_ascii_spec_bytes;
    assert(vstd::string::is_ascii("m x 0") && vstd::string::is_ascii("x 0")
        && vstd::string::is_ascii("m") && vstd::string::is_ascii("x")
        && vstd::string::is_ascii("0"));
    scope_text::ascii_separator_end_is(raw.spec_bytes(), 9, 5);
    scope_text::ascii_separator_end_is("m x 0".spec_bytes(), 32, 1);
    scope_text::ascii_separator_end_is("x 0".spec_bytes(), 32, 1);
    scope_text::ascii_separator_end_is("0".spec_bytes(), 32, 1);
    assert(raw.spec_bytes().take(5) =~= "m x 0".spec_bytes());
    assert(raw.spec_bytes().skip(6) =~= path.spec_bytes());
    assert("m x 0".spec_bytes().take(1) =~= "m".spec_bytes());
    assert("m x 0".spec_bytes().skip(2) =~= "x 0".spec_bytes());
    assert("x 0".spec_bytes().take(1) =~= "x".spec_bytes());
    assert("x 0".spec_bytes().skip(2) =~= "0".spec_bytes());
    reveal_with_fuel(scope_text::ascii_split_records, 4);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn index_parser_keeps_path_error_before_oid_and_preserves_exact_error() {
    proof {
        reveal_strlit("m x 0\t"); reveal_strlit("m x 0\t/"); reveal_strlit("m x 0\ta");
        reveal_strlit("/"); reveal_strlit("a");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("m x 0\t/") && vstd::string::is_ascii("m x 0\ta")
            && vstd::string::is_ascii("/") && vstd::string::is_ascii("a"));
        assert("m x 0\t/"@ =~= "m x 0\t"@ + "/"@);
        assert("m x 0\ta"@ =~= "m x 0\t"@ + "a"@);
        invalid_oid_index_fixture("m x 0\t/", "/");
        invalid_oid_index_fixture("m x 0\ta", "a");
        assert(!policy::paths::relative_path("/".spec_bytes()));
        assert(policy::paths::relative_path("a".spec_bytes()));
    }
    match policy::parse_git_index_row("m x 0\t/") {
        Err(policy::GitInventoryError::InvalidPath(path)) => {
            let same = scope_text::equal_bytes(path.as_bytes(), "/".as_bytes());
            expect_status_true(same);
        },
        _ => { panic!(); },
    }
    expect_index_row_message("m x 0\ta", "expected full nonzero lowercase commit OID");
}

fn index_entry_uses_complete_mode_oid_and_ignores_path_kind(a: &str, b: &str)
    requires a@ != b@,
{
    let row = policy::GitIndexRow { path: b, mode: a, oid: a, stage: "0" };
    let same = policy::TreeEntry { mode: a.to_owned(), oid: a.to_owned(), kind: b.to_owned() };
    expect_status_true(!policy::git_index_entry_changed(&row, Some(&same)));
    expect_status_true(policy::git_index_entry_changed(&row, None));
    let other_mode = policy::TreeEntry { mode: b.to_owned(), oid: a.to_owned(), kind: b.to_owned() };
    let other_oid = policy::TreeEntry { mode: a.to_owned(), oid: b.to_owned(), kind: b.to_owned() };
    expect_status_true(policy::git_index_entry_changed(&row, Some(&other_mode)));
    expect_status_true(policy::git_index_entry_changed(&row, Some(&other_oid)));
}

fn checkout_rejects_other_kind(kind: &str)
    requires kind@ != "blob"@,
{
    expect_status_true(!policy::checkout_entry_supported(kind, "100644"));
    expect_status_true(!policy::checkout_entry_supported(kind, "100755"));
    expect_status_true(!policy::checkout_entry_supported(kind, "120000"));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_support_preserves_complete_kind_and_mode() {
    proof {
        reveal_strlit(""); reveal_strlit("blob"); reveal_strlit("Blob");
        reveal_strlit("blob\0"); reveal_strlit("blob/目录");
        reveal_strlit("100644"); reveal_strlit("100755"); reveal_strlit("120000");
        reveal_strlit("100644\0"); reveal_strlit("0100644"); reveal_strlit("100755\n");
        reveal_strlit("120000/é"); reveal_strlit("160000");
        assert(""@.len() != "blob"@.len());
        assert("Blob"@[0] != "blob"@[0]);
        assert("blob\0"@.len() != "blob"@.len());
        assert("blob/目录"@.len() != "blob"@.len());
        assert("100644"@[1] != "120000"@[1]);
        assert("100755"@[1] != "120000"@[1]);
        assert("160000"@[1] != "100644"@[1]);
        assert("160000"@[1] != "100755"@[1]);
        assert("160000"@[1] != "120000"@[1]);
        assert(""@.len() != "100644"@.len());
        assert("100644\0"@.len() != "100644"@.len());
        assert("0100644"@.len() != "100644"@.len());
        assert("100755\n"@.len() != "100644"@.len());
        assert("120000/é"@.len() != "100644"@.len());
    }
    expect_status_true(policy::checkout_entry_supported("blob", "100644"));
    expect_status_true(policy::checkout_entry_supported("blob", "100755"));
    expect_status_true(policy::checkout_entry_supported("blob", "120000"));
    checkout_rejects_other_kind("");
    checkout_rejects_other_kind("Blob");
    checkout_rejects_other_kind("blob\0");
    checkout_rejects_other_kind("blob/目录");
    expect_status_true(!policy::checkout_entry_supported("blob", ""));
    expect_status_true(!policy::checkout_entry_supported("blob", "100644\0"));
    expect_status_true(!policy::checkout_entry_supported("blob", "0100644"));
    expect_status_true(!policy::checkout_entry_supported("blob", "100755\n"));
    expect_status_true(!policy::checkout_entry_supported("blob", "120000/é"));
    expect_status_true(!policy::checkout_entry_supported("blob", "160000"));
    expect_status_true(policy::checkout_symbolic_link("120000"));
    expect_status_true(!policy::checkout_symbolic_link("100644"));
    expect_status_true(!policy::checkout_symbolic_link("100755"));
    expect_status_true(!policy::checkout_symbolic_link("120000/é"));
    expect_status_true(!policy::checkout_symbolic_link(""));
}

fn checkout_non_file_never_matches(permissions: u32, mode: &str) {
    expect_status_true(!policy::checkout_regular_file_matches(false, permissions, mode));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_regular_permissions_keep_only_owner_execute_decision() {
    proof {
        reveal_strlit("100644"); reveal_strlit("100755");
        reveal_strlit("100755\0"); reveal_strlit("");
        assert("100644"@[3] != "100755"@[3]);
        assert("100755\0"@.len() != "100755"@.len());
        assert(""@.len() != "100755"@.len());
        assert((0u32 & 0o100) == 0) by(bit_vector);
        assert((0o644u32 & 0o100) == 0) by(bit_vector);
        assert((0o011u32 & 0o100) == 0) by(bit_vector);
        assert((0o100u32 & 0o100) != 0) by(bit_vector);
        assert((0o755u32 & 0o100) != 0) by(bit_vector);
        assert((u32::MAX & 0o100) != 0) by(bit_vector);
    }
    expect_status_true(policy::checkout_regular_file_matches(true, 0, "100644"));
    expect_status_true(policy::checkout_regular_file_matches(true, 0o644, "100644"));
    expect_status_true(policy::checkout_regular_file_matches(true, 0o011, "100644"));
    expect_status_true(!policy::checkout_regular_file_matches(true, 0o100, "100644"));
    expect_status_true(!policy::checkout_regular_file_matches(true, 0o755, "100644"));
    expect_status_true(!policy::checkout_regular_file_matches(true, 0, "100755"));
    expect_status_true(!policy::checkout_regular_file_matches(true, 0o644, "100755"));
    expect_status_true(policy::checkout_regular_file_matches(true, 0o100, "100755"));
    expect_status_true(policy::checkout_regular_file_matches(true, 0o755, "100755"));
    expect_status_true(policy::checkout_regular_file_matches(true, u32::MAX, "100755"));
    expect_status_true(!policy::checkout_regular_file_matches(true, u32::MAX, "100755\0"));
    expect_status_true(policy::checkout_regular_file_matches(true, 0, "100755\0"));
    expect_status_true(policy::checkout_regular_file_matches(true, 0, ""));
    checkout_non_file_never_matches(0, "100644");
    checkout_non_file_never_matches(0o100, "100755");
    checkout_non_file_never_matches(u32::MAX, "100755\0");
}

fn expect_checkout_metadata(out: Result<Option<String>, String>, expected: &str)
    requires out matches Ok(Some(value)) && value@ == expected@,
{
    match out {
        Ok(Some(value)) => expect_status_text(value.as_str(), expected),
        _ => { panic!(); },
    }
}

fn expect_checkout_observation_error<T>(out: Result<T, String>, expected: &str)
    requires out matches Err(error) && error@ == expected@,
{
    match out {
        Err(error) => expect_status_text(error.as_str(), expected),
        Ok(_) => { panic!(); },
    }
}

fn expect_checkout_parent(out: Result<bool, String>, expected: bool)
    requires out matches Ok(value) && value == expected,
{
    match out { Ok(value) => expect_status_true(value == expected), Err(_) => { panic!(); } }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_metadata_preserves_complete_success_even_when_classifier_says_missing() {
    let empty = policy::checkout_metadata_observation(
        Ok::<String, String>("".to_owned()), |_error: &String| true,
    );
    expect_checkout_metadata(empty, "");
    let full = policy::checkout_metadata_observation(
        Ok::<String, String>("é\0metadata\ntail".to_owned()), |_error: &String| false,
    );
    expect_checkout_metadata(full, "é\0metadata\ntail");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_metadata_only_collapses_the_observed_missing_error() {
    proof {
        reveal_strlit("missing"); reveal_strlit("missing\0detail"); reveal_strlit("é\npermission");
        assert("missing\0detail"@.len() != "missing"@.len());
        assert("é\npermission"@.len() != "missing"@.len());
    }
    let absent = policy::checkout_metadata_observation(
        Err::<String, String>("missing".to_owned()),
        |error: &String| -> (missing: bool)
            ensures missing == (error@ == "missing"@),
        { scope_text::equal_text(error.as_str(), "missing") },
    );
    match absent { Ok(None) => {}, _ => { panic!(); } }
    let suffix = policy::checkout_metadata_observation(
        Err::<String, String>("missing\0detail".to_owned()),
        |error: &String| -> (missing: bool)
            ensures missing == (error@ == "missing"@),
        { scope_text::equal_text(error.as_str(), "missing") },
    );
    expect_checkout_observation_error(suffix, "missing\0detail");
    let full = policy::checkout_metadata_observation(
        Err::<String, String>("é\npermission".to_owned()),
        |error: &String| -> (missing: bool)
            ensures missing == (error@ == "missing"@),
        { scope_text::equal_text(error.as_str(), "missing") },
    );
    expect_checkout_observation_error(full, "é\npermission");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_parent_success_preserves_the_actual_directory_observation() {
    expect_checkout_parent(policy::checkout_parent_observation(
        Ok::<bool, String>(true), |_error: &String| true,
    ), true);
    expect_checkout_parent(policy::checkout_parent_observation(
        Ok::<bool, String>(false), |_error: &String| true,
    ), false);
    expect_checkout_parent(policy::checkout_parent_observation(
        Ok::<bool, String>(true), |_error: &String| false,
    ), true);
    expect_checkout_parent(policy::checkout_parent_observation(
        Ok::<bool, String>(false), |_error: &String| false,
    ), false);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_parent_missing_stops_and_other_errors_preserve_the_complete_error() {
    proof {
        reveal_strlit("missing"); reveal_strlit("missing\0detail"); reveal_strlit("é\npermission");
        assert("missing\0detail"@.len() != "missing"@.len());
        assert("é\npermission"@.len() != "missing"@.len());
    }
    expect_checkout_parent(policy::checkout_parent_observation(
        Err::<bool, String>("missing".to_owned()),
        |error: &String| -> (missing: bool)
            ensures missing == (error@ == "missing"@),
        { scope_text::equal_text(error.as_str(), "missing") },
    ), false);
    let suffix = policy::checkout_parent_observation(
        Err::<bool, String>("missing\0detail".to_owned()),
        |error: &String| -> (missing: bool)
            ensures missing == (error@ == "missing"@),
        { scope_text::equal_text(error.as_str(), "missing") },
    );
    expect_checkout_observation_error(suffix, "missing\0detail");
    let full = policy::checkout_parent_observation(
        Err::<bool, String>("é\npermission".to_owned()),
        |error: &String| -> (missing: bool)
            ensures missing == (error@ == "missing"@),
        { scope_text::equal_text(error.as_str(), "missing") },
    );
    expect_checkout_observation_error(full, "é\npermission");
}

fn checkout_open_identity_cases(size: u64, other_size: u64, permissions: u32, other_permissions: u32)
    requires size != other_size, permissions != other_permissions,
{
    expect_status_true(policy::checkout_opened_file_matches(true, size, permissions, size, permissions));
    expect_status_true(!policy::checkout_opened_file_matches(false, size, permissions, size, permissions));
    expect_status_true(!policy::checkout_opened_file_matches(true, other_size, permissions, size, permissions));
    expect_status_true(!policy::checkout_opened_file_matches(true, size, other_permissions, size, permissions));
    expect_status_true(!policy::checkout_opened_file_matches(true, other_size, other_permissions, size, permissions));
    expect_status_true(!policy::checkout_opened_file_matches(false, other_size, permissions, size, permissions));
    expect_status_true(!policy::checkout_opened_file_matches(false, size, other_permissions, size, permissions));
    expect_status_true(!policy::checkout_opened_file_matches(false, other_size, other_permissions, size, permissions));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_open_identity_requires_full_permissions_and_size() {
    checkout_open_identity_cases(0, u64::MAX, 0, u32::MAX);
    checkout_open_identity_cases(u64::MAX, 0, u32::MAX, 0);
    checkout_open_identity_cases(7, 8, 0o644, 0o600);
    checkout_open_identity_cases(7, 8, 0o755, 0o754);
}

fn expect_checkout_sha1(out: Result<policy::CheckoutHashAlgorithm, String>)
    requires out matches Ok(policy::CheckoutHashAlgorithm::Sha1),
{
    match out { Ok(policy::CheckoutHashAlgorithm::Sha1) => {}, _ => { panic!(); } }
}

fn expect_checkout_sha256(out: Result<policy::CheckoutHashAlgorithm, String>)
    requires out matches Ok(policy::CheckoutHashAlgorithm::Sha256),
{
    match out { Ok(policy::CheckoutHashAlgorithm::Sha256) => {}, _ => { panic!(); } }
}

fn expect_checkout_algorithm_error(text: &str)
    requires !scope_text::oid(text.spec_bytes()),
{
    match policy::checkout_hash_algorithm(text) {
        Ok(_) => { panic!(); },
        Err(message) => expect_status_text(
            message.as_str(), "expected full nonzero lowercase commit OID",
        ),
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_sha1_requires_a_complete_valid_forty_byte_oid() {
    proof {
        reveal_strlit("0123456789abcdef0123456789abcdef01234567");
        reveal_strlit("0000000000000000000000000000000000000001");
        assert(vstd::string::is_ascii("0123456789abcdef0123456789abcdef01234567"));
        assert(vstd::string::is_ascii("0000000000000000000000000000000000000001"));
        vstd::string::is_ascii_spec_bytes("0123456789abcdef0123456789abcdef01234567");
        vstd::string::is_ascii_spec_bytes("0000000000000000000000000000000000000001");
        assert("0123456789abcdef0123456789abcdef01234567".spec_bytes()[1] == 49);
        assert("0000000000000000000000000000000000000001".spec_bytes()[39] == 49);
    }
    expect_checkout_sha1(policy::checkout_hash_algorithm("0123456789abcdef0123456789abcdef01234567"));
    expect_checkout_sha1(policy::checkout_hash_algorithm("0000000000000000000000000000000000000001"));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_sha256_requires_a_complete_valid_sixty_four_byte_oid() {
    proof {
        reveal_strlit("0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef");
        reveal_strlit("0000000000000000000000000000000000000000000000000000000000000001");
        assert(vstd::string::is_ascii("0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"));
        assert(vstd::string::is_ascii("0000000000000000000000000000000000000000000000000000000000000001"));
        vstd::string::is_ascii_spec_bytes("0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef");
        vstd::string::is_ascii_spec_bytes("0000000000000000000000000000000000000000000000000000000000000001");
        assert("0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef".spec_bytes()[1] == 49);
        assert("0000000000000000000000000000000000000000000000000000000000000001".spec_bytes()[63] == 49);
    }
    expect_checkout_sha256(policy::checkout_hash_algorithm(
        "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef",
    ));
    expect_checkout_sha256(policy::checkout_hash_algorithm(
        "0000000000000000000000000000000000000000000000000000000000000001",
    ));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_algorithm_rejects_zero_wrong_lengths_case_and_interior_control_bytes() {
    proof {
        reveal_strlit("");
        reveal_strlit("0000000000000000000000000000000000000000");
        reveal_strlit("0000000000000000000000000000000000000000000000000000000000000000");
        reveal_strlit("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa");
        reveal_strlit("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa");
        reveal_strlit("aaaaaaaaaaaaaaaaaaaAaaaaaaaaaaaaaaaaaaaa");
        reveal_strlit("aaaaaaaaaaaaaaaaaaa\0aaaaaaaaaaaaaaaaaaaa");
        reveal_strlit("aaaaaaaaaaaaaaaaaaa\naaaaaaaaaaaaaaaaaaaa");
        assert(vstd::string::is_ascii(""));
        assert(vstd::string::is_ascii("0000000000000000000000000000000000000000"));
        assert(vstd::string::is_ascii("0000000000000000000000000000000000000000000000000000000000000000"));
        assert(vstd::string::is_ascii("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"));
        assert(vstd::string::is_ascii("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"));
        assert(vstd::string::is_ascii("aaaaaaaaaaaaaaaaaaaAaaaaaaaaaaaaaaaaaaaa"));
        assert(vstd::string::is_ascii("aaaaaaaaaaaaaaaaaaa\0aaaaaaaaaaaaaaaaaaaa"));
        assert(vstd::string::is_ascii("aaaaaaaaaaaaaaaaaaa\naaaaaaaaaaaaaaaaaaaa"));
        vstd::string::is_ascii_spec_bytes("");
        vstd::string::is_ascii_spec_bytes("0000000000000000000000000000000000000000");
        vstd::string::is_ascii_spec_bytes("0000000000000000000000000000000000000000000000000000000000000000");
        vstd::string::is_ascii_spec_bytes("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa");
        vstd::string::is_ascii_spec_bytes("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa");
        vstd::string::is_ascii_spec_bytes("aaaaaaaaaaaaaaaaaaaAaaaaaaaaaaaaaaaaaaaa");
        vstd::string::is_ascii_spec_bytes("aaaaaaaaaaaaaaaaaaa\0aaaaaaaaaaaaaaaaaaaa");
        vstd::string::is_ascii_spec_bytes("aaaaaaaaaaaaaaaaaaa\naaaaaaaaaaaaaaaaaaaa");
        assert("aaaaaaaaaaaaaaaaaaaAaaaaaaaaaaaaaaaaaaaa".spec_bytes()[19] == 65);
        assert("aaaaaaaaaaaaaaaaaaa\0aaaaaaaaaaaaaaaaaaaa".spec_bytes()[19] == 0);
        assert("aaaaaaaaaaaaaaaaaaa\naaaaaaaaaaaaaaaaaaaa".spec_bytes()[19] == 10);
    }
    expect_checkout_algorithm_error("");
    expect_checkout_algorithm_error("0000000000000000000000000000000000000000");
    expect_checkout_algorithm_error("0000000000000000000000000000000000000000000000000000000000000000");
    expect_checkout_algorithm_error("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa");
    expect_checkout_algorithm_error("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa");
    expect_checkout_algorithm_error("aaaaaaaaaaaaaaaaaaaAaaaaaaaaaaaaaaaaaaaa");
    expect_checkout_algorithm_error("aaaaaaaaaaaaaaaaaaa\0aaaaaaaaaaaaaaaaaaaa");
    expect_checkout_algorithm_error("aaaaaaaaaaaaaaaaaaa\naaaaaaaaaaaaaaaaaaaa");
}

fn expect_checkout_hash_count(out: Result<u64, String>, expected: u64)
    requires out matches Ok(value) && value == expected,
{
    match out { Ok(value) => expect_status_true(value == expected), Err(_) => { panic!(); } }
}

fn blob_match_original_input(size: usize, bytes: &[u8])
    requires size == 4, bytes@ == seq![0u8, 255u8, 10u8, 13u8],
{
    expect_status_true(size == 4);
    expect_status_true(bytes.len() == 4);
    expect_status_true(bytes[0] == 0);
    expect_status_true(bytes[1] == 255);
    expect_status_true(bytes[2] == 10);
    expect_status_true(bytes[3] == 13);
}

fn blob_match_short_digest(size: usize, bytes: &[u8]) -> (out: String)
    requires size == 4, bytes@ == seq![0u8, 255u8, 10u8, 13u8],
    ensures out@ == "1111111111111111111111111111111111111111"@,
{
    blob_match_original_input(size, bytes);
    checkout_dispatch_short_oid().to_owned()
}

fn blob_match_long_digest(size: usize, bytes: &[u8]) -> (out: String)
    requires size == 4, bytes@ == seq![0u8, 255u8, 10u8, 13u8],
    ensures out@ == "1111111111111111111111111111111111111111111111111111111111111111"@,
{
    blob_match_original_input(size, bytes);
    checkout_dispatch_long_oid().to_owned()
}

fn blob_match_full_digest(size: usize, bytes: &[u8]) -> (out: String)
    requires size == 4, bytes@ == seq![0u8, 255u8, 10u8, 13u8],
    ensures out@ == "digest: é\0original\nend"@, out@[0] == 'd',
{
    blob_match_original_input(size, bytes);
    proof { reveal_strlit("digest: é\0original\nend"); }
    "digest: é\0original\nend".to_owned()
}

fn blob_match_empty_short(size: usize, bytes: &[u8]) -> (out: String)
    requires size == 0, bytes@.len() == 0,
    ensures out@ == "1111111111111111111111111111111111111111"@,
{
    expect_status_true(size == 0 && bytes.is_empty());
    checkout_dispatch_short_oid().to_owned()
}

fn blob_match_empty_long(size: usize, bytes: &[u8]) -> (out: String)
    requires size == 0, bytes@.len() == 0,
    ensures out@ == "1111111111111111111111111111111111111111111111111111111111111111"@,
{
    expect_status_true(size == 0 && bytes.is_empty());
    checkout_dispatch_long_oid().to_owned()
}

fn blob_match_never(_size: usize, _bytes: &[u8]) -> String
    requires false,
{ panic!(); }

#[cfg_attr(not(verus_keep_ghost), test)]
fn blob_match_rejects_every_wrong_length_before_hashing() {
    let bytes = [0u8, 255u8, 10u8, 13u8];
    expect_status_true(!policy::git_blob_matches(checkout_dispatch_short_oid(), 0, &bytes,
        blob_match_never, blob_match_never));
    expect_status_true(!policy::git_blob_matches(checkout_dispatch_long_oid(), 5, &bytes,
        blob_match_never, blob_match_never));
    expect_status_true(!policy::git_blob_matches(checkout_dispatch_long_oid(), usize::MAX, &bytes,
        blob_match_never, blob_match_never));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn blob_match_sha1_keeps_original_length_bytes_and_complete_digest() {
    let bytes = [0u8, 255u8, 10u8, 13u8];
    expect_status_true(policy::git_blob_matches(checkout_dispatch_short_oid(), 4, &bytes,
        blob_match_short_digest, blob_match_never));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn blob_match_sha256_keeps_original_length_bytes_and_complete_digest() {
    let bytes = [0u8, 255u8, 10u8, 13u8];
    expect_status_true(policy::git_blob_matches(checkout_dispatch_long_oid(), 4, &bytes,
        blob_match_never, blob_match_long_digest));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn blob_match_sha1_rejects_a_different_complete_digest() {
    let bytes = [0u8, 255u8, 10u8, 13u8];
    expect_status_true(!policy::git_blob_matches(checkout_dispatch_short_oid(), 4, &bytes,
        blob_match_full_digest, blob_match_never));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn blob_match_sha256_rejects_a_different_complete_digest() {
    let bytes = [0u8, 255u8, 10u8, 13u8];
    expect_status_true(!policy::git_blob_matches(checkout_dispatch_long_oid(), 4, &bytes,
        blob_match_never, blob_match_full_digest));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn blob_match_empty_sha1_still_hashes_the_original_empty_body() {
    expect_status_true(policy::git_blob_matches(checkout_dispatch_short_oid(), 0, &[],
        blob_match_empty_short, blob_match_never));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn blob_match_empty_sha256_still_hashes_the_original_empty_body() {
    expect_status_true(policy::git_blob_matches(checkout_dispatch_long_oid(), 0, &[],
        blob_match_never, blob_match_empty_long));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn blob_match_preserves_complete_unicode_nul_and_line_text() {
    let bytes = [0u8, 255u8, 10u8, 13u8];
    let exact = "digest: é\0original\nend";
    let different = "digest: é\0original\nEnd";
    proof {
        reveal_strlit("digest: é\0original\nend");
        reveal_strlit("digest: é\0original\nEnd");
        assert(exact@[19] == 'e');
        assert(different@[19] == 'E');
        assert(exact@ != different@);
    }
    expect_status_true(policy::git_blob_matches(exact, 4, &bytes,
        blob_match_full_digest, blob_match_full_digest));
    expect_status_true(!policy::git_blob_matches(different, 4, &bytes,
        blob_match_full_digest, blob_match_full_digest));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn blob_match_keeps_the_original_nonforty_byte_fallback() {
    let bytes = [0u8, 255u8, 10u8, 13u8];
    let oid = "1";
    proof {
        reveal_strlit("1");
        assert(vstd::string::is_ascii(oid));
        vstd::string::is_ascii_spec_bytes(oid);
    }
    expect_status_true(!policy::git_blob_matches(oid, 4, &bytes,
        blob_match_never, blob_match_full_digest));
}

fn checkout_dispatch_success(size: u64, source: u8) -> (out: Result<String, String>)
    ensures if size == u64::MAX && source == 77 {
        out matches Ok(text) && text@ == "digest: é\0full\nend"@
    } else { out matches Err(error) && error@ == "wrong success arguments"@ },
{
    if size == u64::MAX && source == 77 { Ok("digest: é\0full\nend".to_owned()) }
    else { Err("wrong success arguments".to_owned()) }
}

fn checkout_dispatch_error(size: u64, source: u8) -> (out: Result<String, String>)
    ensures if size == 0 && source == 255 {
        out matches Err(error) && error@ == "read: é\0original\nend"@
    } else { out matches Ok(text) && text@ == "wrong error arguments"@ },
{
    if size == 0 && source == 255 { Err("read: é\0original\nend".to_owned()) }
    else { Ok("wrong error arguments".to_owned()) }
}

fn checkout_dispatch_never(_size: u64, _source: u8) -> Result<String, String>
    requires false,
{ panic!(); }

fn checkout_dispatch_short_oid() -> (text: &'static str)
    ensures policy::identifiers::oid(text.spec_bytes()), text.spec_bytes().len() == 40,
        text@ == "1111111111111111111111111111111111111111"@, text@[0] == '1',
{
    let text = "1111111111111111111111111111111111111111";
    proof {
        reveal_strlit("1111111111111111111111111111111111111111");
        assert(vstd::string::is_ascii(text));
        vstd::string::is_ascii_spec_bytes(text);
        assert(text.spec_bytes()[0] == 49);
    }
    text
}

fn checkout_dispatch_long_oid() -> (text: &'static str)
    ensures policy::identifiers::oid(text.spec_bytes()), text.spec_bytes().len() == 64,
        text@ == "1111111111111111111111111111111111111111111111111111111111111111"@,
        text@[0] == '1',
{
    let text = "1111111111111111111111111111111111111111111111111111111111111111";
    proof {
        reveal_strlit("1111111111111111111111111111111111111111111111111111111111111111");
        assert(vstd::string::is_ascii(text));
        vstd::string::is_ascii_spec_bytes(text);
        assert(text.spec_bytes()[0] == 49);
    }
    text
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_dispatch_sha1_preserves_complete_source_size_and_digest() {
    let out = policy::checkout_object_hash(checkout_dispatch_short_oid(), u64::MAX, 77u8,
        checkout_dispatch_success, checkout_dispatch_never);
    match out {
        Ok(text) => expect_status_text(text.as_str(), "digest: é\0full\nend"),
        _ => { panic!(); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_dispatch_sha256_preserves_complete_source_size_and_digest() {
    let out = policy::checkout_object_hash(checkout_dispatch_long_oid(), u64::MAX, 77u8,
        checkout_dispatch_never, checkout_dispatch_success);
    match out {
        Ok(text) => expect_status_text(text.as_str(), "digest: é\0full\nend"),
        _ => { panic!(); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_dispatch_sha1_preserves_the_complete_hash_error() {
    let out = policy::checkout_object_hash(checkout_dispatch_short_oid(), 0, 255u8,
        checkout_dispatch_error, checkout_dispatch_never);
    expect_checkout_observation_error(out, "read: é\0original\nend");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_dispatch_sha256_preserves_the_complete_hash_error() {
    let out = policy::checkout_object_hash(checkout_dispatch_long_oid(), 0, 255u8,
        checkout_dispatch_never, checkout_dispatch_error);
    expect_checkout_observation_error(out, "read: é\0original\nend");
}

fn checkout_dispatch_invalid_without_hash(text: &str)
    requires !policy::identifiers::oid(text.spec_bytes()),
{
    let out = policy::checkout_object_hash(text, u64::MAX, 0u8,
        checkout_dispatch_never, checkout_dispatch_never);
    expect_checkout_observation_error(out, "expected full nonzero lowercase commit OID");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_dispatch_rejects_invalid_oids_before_either_hash() {
    proof {
        reveal_strlit(""); reveal_strlit("1");
        reveal_strlit("0000000000000000000000000000000000000000");
        assert(vstd::string::is_ascii(""));
        assert(vstd::string::is_ascii("1"));
        assert(vstd::string::is_ascii("0000000000000000000000000000000000000000"));
        vstd::string::is_ascii_spec_bytes("");
        vstd::string::is_ascii_spec_bytes("1");
        vstd::string::is_ascii_spec_bytes("0000000000000000000000000000000000000000");
    }
    checkout_dispatch_invalid_without_hash("");
    checkout_dispatch_invalid_without_hash("1");
    checkout_dispatch_invalid_without_hash("0000000000000000000000000000000000000000");
}

fn expect_checkout_hash_error(out: Result<u64, String>, expected: &str)
    requires out matches Err(message) && message@ == expected@,
{
    match out {
        Err(message) => expect_status_text(message.as_str(), expected),
        Ok(_) => { panic!(); },
    }
}

fn expect_checkout_hash_finished(out: Result<(), String>, expected: &str)
    requires out matches Err(message) && message@ == expected@,
{
    match out {
        Err(message) => expect_status_text(message.as_str(), expected),
        Ok(()) => { panic!(); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_hash_count_preserves_limits_and_error_priority() {
    expect_checkout_hash_count(policy::checkout_hash_advance(0, 0, 0), 0);
    expect_checkout_hash_count(policy::checkout_hash_advance(0, 8, 3), 3);
    expect_checkout_hash_count(policy::checkout_hash_advance(3, 8, 5), 8);
    expect_checkout_hash_count(policy::checkout_hash_advance(u64::MAX, u64::MAX, 0), u64::MAX);
    expect_checkout_hash_count(policy::checkout_hash_advance(u64::MAX - 1, u64::MAX, 1), u64::MAX);
    expect_checkout_hash_error(policy::checkout_hash_advance(0, 0, 1), "checkout file grew during observation");
    expect_checkout_hash_error(policy::checkout_hash_advance(8, 8, 1), "checkout file grew during observation");
    expect_checkout_hash_error(policy::checkout_hash_advance(9, 8, 0), "checkout file grew during observation");
    expect_checkout_hash_error(policy::checkout_hash_advance(u64::MAX - 1, u64::MAX - 1, 1),
        "checkout file grew during observation");
    expect_checkout_hash_error(policy::checkout_hash_advance(u64::MAX, u64::MAX, 1), "checkout file size overflow");
    expect_checkout_hash_error(policy::checkout_hash_advance(u64::MAX, 0, 1), "checkout file size overflow");
    expect_checkout_hash_error(policy::checkout_hash_advance(1, 0, u64::MAX), "checkout file size overflow");
    expect_checkout_hash_error(policy::checkout_hash_advance(u64::MAX, u64::MAX, u64::MAX),
        "checkout file size overflow");
    let out = policy::checkout_hash_complete(0, 0);
    expect_tree_insert_ok(out);
    let out = policy::checkout_hash_complete(u64::MAX, u64::MAX);
    expect_tree_insert_ok(out);
    expect_checkout_hash_finished(policy::checkout_hash_complete(0, 1), "checkout file shrank during observation");
    expect_checkout_hash_finished(policy::checkout_hash_complete(u64::MAX - 1, u64::MAX),
        "checkout file shrank during observation");
    expect_checkout_hash_finished(policy::checkout_hash_complete(u64::MAX, u64::MAX - 1),
        "checkout file shrank during observation");
}

// 小缓冲区保留未读取的尾字节；摘要 fixture 只有收到按顺序的单字节 0、255 才成功。
fn checkout_stream_fixture_view(buffer: &[u8; 4]) -> (bytes: &[u8])
    ensures bytes@ == buffer@,
{ buffer.as_slice() }

fn checkout_stream_fixture_read(state: u8, buffer: [u8; 4])
    -> (out: (u8, [u8; 4], Result<usize, String>))
    ensures out == if state == 0 { (1u8, [0u8, 11, 12, 13], Ok::<usize, String>(1)) }
        else if state == 1 { (2u8, [255u8, 21, 22, 23], Ok::<usize, String>(1)) }
        else { (state, buffer, Ok::<usize, String>(0)) },
{
    if state == 0 { (1, [0, 11, 12, 13], Ok(1)) }
    else if state == 1 { (2, [255, 21, 22, 23], Ok(1)) }
    else { (state, buffer, Ok(0)) }
}

fn checkout_stream_fixture_error(state: u8, buffer: [u8; 4])
    -> (out: (u8, [u8; 4], Result<usize, String>))
    ensures out.0 == state, out.1 == buffer,
        match out.2 { Err(error) => error@ == "read: é\0original\nend"@, Ok(_) => false },
{ (state, buffer, Err("read: é\0original\nend".to_owned())) }

fn checkout_stream_fixture_late_error(state: u8, buffer: [u8; 4])
    -> (out: (u8, [u8; 4], Result<usize, String>))
    ensures if state == 0 { out == (1u8, [0u8, 11, 12, 13], Ok::<usize, String>(1)) }
        else { out.0 == state && out.1 == buffer
            && match out.2 { Err(error) => error@ == "read: é\0original\nend"@, Ok(_) => false } },
{
    if state == 0 { (1, [0, 11, 12, 13], Ok(1)) }
    else { (state, buffer, Err("read: é\0original\nend".to_owned())) }
}

fn checkout_stream_fixture_eof(state: u8, buffer: [u8; 4])
    -> (out: (u8, [u8; 4], Result<usize, String>))
    ensures out == (state, buffer, Ok::<usize, String>(0)),
{ (state, buffer, Ok(0)) }

fn checkout_stream_fixture_update(digest: u8, bytes: &[u8]) -> (out: u8)
    ensures out == if digest == 0 && bytes@ == seq![0u8] { 1u8 }
        else if digest == 1 && bytes@ == seq![255u8] { 2u8 } else { 99u8 },
{
    if bytes.len() == 1 { assert(bytes@ =~= seq![bytes[0]]); }
    if bytes.len() == 1 && digest == 0 && bytes[0] == 0 { 1 }
    else if bytes.len() == 1 && digest == 1 && bytes[0] == 255 { 2 }
    else { 99 }
}

fn checkout_stream_fixture_finalize(digest: u8) -> (out: String)
    ensures out@ == if digest == 0 { "empty"@ }
        else if digest == 2 { "digest: \0ÿ"@ } else { "unexpected bytes or update order"@ },
{
    if digest == 0 { "empty".to_owned() }
    else if digest == 2 { "digest: \0ÿ".to_owned() }
    else { "unexpected bytes or update order".to_owned() }
}

fn expect_checkout_stream_success(out: Result<String, String>, expected: &str)
    requires match out { Ok(value) => value@ == expected@, Err(_) => false },
{
    match out {
        Ok(value) => expect_status_text(value.as_str(), expected),
        Err(_) => { panic!(); },
    }
}

fn expect_checkout_stream_failure(out: Result<String, String>, expected: &str)
    requires match out { Err(value) => value@ == expected@, Ok(_) => false },
{
    match out {
        Err(value) => expect_status_text(value.as_str(), expected),
        Ok(_) => { panic!(); },
    }
}

proof fn checkout_stream_prefix_at<S, B, D, R, V, U>(
    states: Seq<(S, B, D, u64)>, initial: (S, B, D, u64), size: u64,
    read: R, view: V, update: U, index: int,
)
    where R: Fn(S, B) -> (S, B, Result<usize, String>),
          V: Fn(&B) -> &[u8], U: Fn(D, &[u8]) -> D,
    requires policy::checkout_hash_stream_prefix(states, initial, size, read, view, update),
        0 <= index < states.len() - 1,
    ensures policy::checkout_hash_stream_step(states[index], states[index + 1], size, read, view, update),
{ }

proof fn checkout_stream_fixture_read_step(before: (u8, [u8; 4], u8, u64),
    after: (u8, [u8; 4], u8, u64), size: u64)
    requires before.0 < 2, before.2 == before.0, before.3 == before.0 as u64,
        policy::checkout_hash_stream_step(before, after, size,
            checkout_stream_fixture_read, checkout_stream_fixture_view, checkout_stream_fixture_update),
    ensures after.0 as int == before.0 as int + 1,
        after.2 == after.0, after.3 == after.0 as u64,
{
    reveal(policy::checkout_hash_stream_step);
    let (count, bytes, chunk) = choose|count: usize, bytes: &[u8], chunk: &[u8]|
        count > 0 && count <= bytes.len()
        && checkout_stream_fixture_read.ensures((before.0, before.1),
            (after.0, after.1, Ok::<usize, String>(count)))
        && checkout_stream_fixture_view.ensures((&after.1,), bytes)
        && chunk@ == bytes@.subrange(0, count as int)
        && policy::checkout_hash_advance_spec(before.3, size, count as u64)
            == Ok::<u64, Seq<char>>(after.3)
        && checkout_stream_fixture_update.ensures((before.2, chunk), after.2);
    assert(count == 1);
    if before.0 == 0 { assert(chunk@ =~= seq![0u8]); }
    else { assert(before.0 == 1); assert(chunk@ =~= seq![255u8]); }
}

proof fn checkout_stream_fixture_late_step(before: (u8, [u8; 4], u8, u64),
    after: (u8, [u8; 4], u8, u64), size: u64)
    requires policy::checkout_hash_stream_step(before, after, size,
        checkout_stream_fixture_late_error, checkout_stream_fixture_view, checkout_stream_fixture_update),
    ensures before.0 == 0, after.0 == 1, after.3 as int == before.3 as int + 1,
{ reveal(policy::checkout_hash_stream_step); }

proof fn checkout_stream_fixture_eof_cannot_advance(before: (u8, [u8; 4], u8, u64),
    after: (u8, [u8; 4], u8, u64), size: u64)
    requires policy::checkout_hash_stream_step(before, after, size,
        checkout_stream_fixture_eof, checkout_stream_fixture_view, checkout_stream_fixture_update),
    ensures false,
{ reveal(policy::checkout_hash_stream_step); }

proof fn checkout_stream_fixture_read_result(buffer: [u8; 4], size: u64, out: Result<String, String>)
    requires size <= 2,
        policy::checkout_hash_stream_result((0u8, buffer, 0u8, 0u64), size,
            checkout_stream_fixture_read, checkout_stream_fixture_view,
            checkout_stream_fixture_update, checkout_stream_fixture_finalize, out),
    ensures if size == 2 { match out { Ok(value) => value@ == "digest: \0ÿ"@, Err(_) => false } }
        else { match out { Err(value) => value@ == "checkout file grew during observation"@, Ok(_) => false } },
{
    let initial = (0u8, buffer, 0u8, 0u64);
    let (states, observation) = choose|states: Seq<(u8, [u8; 4], u8, u64)>,
        observation: (u8, [u8; 4], Result<usize, String>)|
        policy::checkout_hash_stream_prefix(states, initial, size,
            checkout_stream_fixture_read, checkout_stream_fixture_view, checkout_stream_fixture_update)
        && policy::checkout_hash_stream_terminal(states.last(), observation, size,
            checkout_stream_fixture_read, checkout_stream_fixture_finalize, out);
    assert(states.last().3 <= size);
    assert(1 <= states.len() <= 3);
    if states.len() >= 2 {
        checkout_stream_prefix_at(states, initial, size, checkout_stream_fixture_read,
            checkout_stream_fixture_view, checkout_stream_fixture_update, 0);
        checkout_stream_fixture_read_step(states[0], states[1], size);
    }
    if states.len() >= 3 {
        checkout_stream_prefix_at(states, initial, size, checkout_stream_fixture_read,
            checkout_stream_fixture_view, checkout_stream_fixture_update, 1);
        checkout_stream_fixture_read_step(states[1], states[2], size);
    }
    if states.len() == 1 { assert(states.last() == initial); }
    else if states.len() == 2 { assert(states.last() == states[1]); }
    else { assert(states.len() == 3 && states.last() == states[2]); }
}

proof fn checkout_stream_fixture_late_error_result(buffer: [u8; 4], size: u64, out: Result<String, String>)
    requires 1 <= size <= 2,
        policy::checkout_hash_stream_result((0u8, buffer, 0u8, 0u64), size,
            checkout_stream_fixture_late_error, checkout_stream_fixture_view,
            checkout_stream_fixture_update, checkout_stream_fixture_finalize, out),
    ensures match out { Err(value) => value@ == "read: é\0original\nend"@, Ok(_) => false },
{
    let initial = (0u8, buffer, 0u8, 0u64);
    let (states, observation) = choose|states: Seq<(u8, [u8; 4], u8, u64)>,
        observation: (u8, [u8; 4], Result<usize, String>)|
        policy::checkout_hash_stream_prefix(states, initial, size,
            checkout_stream_fixture_late_error, checkout_stream_fixture_view, checkout_stream_fixture_update)
        && policy::checkout_hash_stream_terminal(states.last(), observation, size,
            checkout_stream_fixture_late_error, checkout_stream_fixture_finalize, out);
    assert(states.last().3 <= size);
    assert(1 <= states.len() <= 3);
    if states.len() >= 2 {
        checkout_stream_prefix_at(states, initial, size, checkout_stream_fixture_late_error,
            checkout_stream_fixture_view, checkout_stream_fixture_update, 0);
        checkout_stream_fixture_late_step(states[0], states[1], size);
        assert(states[1].0 == 1 && states[1].3 == 1);
    }
    if states.len() == 3 {
        checkout_stream_prefix_at(states, initial, size, checkout_stream_fixture_late_error,
            checkout_stream_fixture_view, checkout_stream_fixture_update, 1);
        checkout_stream_fixture_late_step(states[1], states[2], size);
        assert(false);
    }
    if states.len() == 1 { assert(states.last() == initial); }
    else { assert(states.len() == 2 && states.last() == states[1]); }
}

proof fn checkout_stream_fixture_eof_result(buffer: [u8; 4], size: u64, out: Result<String, String>)
    requires size <= 1,
        policy::checkout_hash_stream_result((0u8, buffer, 0u8, 0u64), size,
            checkout_stream_fixture_eof, checkout_stream_fixture_view,
            checkout_stream_fixture_update, checkout_stream_fixture_finalize, out),
    ensures if size == 0 { match out { Ok(value) => value@ == "empty"@, Err(_) => false } }
        else { match out { Err(value) => value@ == "checkout file shrank during observation"@, Ok(_) => false } },
{
    let initial = (0u8, buffer, 0u8, 0u64);
    let (states, observation) = choose|states: Seq<(u8, [u8; 4], u8, u64)>,
        observation: (u8, [u8; 4], Result<usize, String>)|
        policy::checkout_hash_stream_prefix(states, initial, size,
            checkout_stream_fixture_eof, checkout_stream_fixture_view, checkout_stream_fixture_update)
        && policy::checkout_hash_stream_terminal(states.last(), observation, size,
            checkout_stream_fixture_eof, checkout_stream_fixture_finalize, out);
    if states.len() > 1 {
        checkout_stream_prefix_at(states, initial, size, checkout_stream_fixture_eof,
            checkout_stream_fixture_view, checkout_stream_fixture_update, 0);
        checkout_stream_fixture_eof_cannot_advance(states[0], states[1], size);
    }
    assert(states.len() == 1 && states.last() == initial);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_stream_preserves_chunk_bytes_and_update_order_until_eof() {
    let out_buffer = [77u8, 77, 77, 77];
    let ghost out_initial = out_buffer;
    let out = policy::checkout_hash_stream(2, 0u8, 0u8, out_buffer,
        checkout_stream_fixture_read, checkout_stream_fixture_view,
        checkout_stream_fixture_update, checkout_stream_fixture_finalize);
    proof { checkout_stream_fixture_read_result(out_initial, 2, out); }
    expect_checkout_stream_success(out, "digest: \0ÿ");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_stream_empty_eof_finalizes_the_initial_digest() {
    let out_buffer = [77u8, 77, 77, 77];
    let ghost out_initial = out_buffer;
    let out = policy::checkout_hash_stream(0, 0u8, 0u8, out_buffer,
        checkout_stream_fixture_eof, checkout_stream_fixture_view,
        checkout_stream_fixture_update, checkout_stream_fixture_finalize);
    proof { checkout_stream_fixture_eof_result(out_initial, 0, out); }
    expect_checkout_stream_success(out, "empty");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_stream_preserves_first_and_late_read_error_in_full() {
    let first_buffer = [77u8, 77, 77, 77];
    let ghost first_initial = first_buffer;
    let first = policy::checkout_hash_stream(0, 0u8, 0u8, first_buffer,
        checkout_stream_fixture_error, checkout_stream_fixture_view,
        checkout_stream_fixture_update, checkout_stream_fixture_finalize);
    expect_checkout_stream_failure(first, "read: é\0original\nend");
    let late_buffer = [77u8, 77, 77, 77];
    let ghost late_initial = late_buffer;
    let late = policy::checkout_hash_stream(2, 0u8, 0u8, late_buffer,
        checkout_stream_fixture_late_error, checkout_stream_fixture_view,
        checkout_stream_fixture_update, checkout_stream_fixture_finalize);
    proof { checkout_stream_fixture_late_error_result(late_initial, 2, late); }
    expect_checkout_stream_failure(late, "read: é\0original\nend");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_stream_reads_again_after_expected_length_and_preserves_error_priority() {
    let out_buffer = [77u8, 77, 77, 77];
    let ghost out_initial = out_buffer;
    let out = policy::checkout_hash_stream(1, 0u8, 0u8, out_buffer,
        checkout_stream_fixture_late_error, checkout_stream_fixture_view,
        checkout_stream_fixture_update, checkout_stream_fixture_finalize);
    proof { checkout_stream_fixture_late_error_result(out_initial, 1, out); }
    expect_checkout_stream_failure(out, "read: é\0original\nend");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_stream_rejects_growth_and_early_eof() {
    let grew_buffer = [77u8, 77, 77, 77];
    let ghost grew_initial = grew_buffer;
    let grew = policy::checkout_hash_stream(0, 0u8, 0u8, grew_buffer,
        checkout_stream_fixture_read, checkout_stream_fixture_view,
        checkout_stream_fixture_update, checkout_stream_fixture_finalize);
    proof { checkout_stream_fixture_read_result(grew_initial, 0, grew); }
    expect_checkout_stream_failure(grew, "checkout file grew during observation");
    let late_growth_buffer = [77u8, 77, 77, 77];
    let ghost late_growth_initial = late_growth_buffer;
    let late_growth = policy::checkout_hash_stream(1, 0u8, 0u8, late_growth_buffer,
        checkout_stream_fixture_read, checkout_stream_fixture_view,
        checkout_stream_fixture_update, checkout_stream_fixture_finalize);
    proof { checkout_stream_fixture_read_result(late_growth_initial, 1, late_growth); }
    expect_checkout_stream_failure(late_growth, "checkout file grew during observation");
    let shrank_buffer = [77u8, 77, 77, 77];
    let ghost shrank_initial = shrank_buffer;
    let shrank = policy::checkout_hash_stream(1, 0u8, 0u8, shrank_buffer,
        checkout_stream_fixture_eof, checkout_stream_fixture_view,
        checkout_stream_fixture_update, checkout_stream_fixture_finalize);
    proof { checkout_stream_fixture_eof_result(shrank_initial, 1, shrank); }
    expect_checkout_stream_failure(shrank, "checkout file shrank during observation");
}

struct CopyFixture {
    phase: u8,
    failure: u8,
}

spec fn copy_fixture_read_error(state: CopyFixture) -> bool {
    state.failure == 1 || (state.failure == 2 && state.phase == 3)
}

fn copy_fixture_read(mut state: CopyFixture, mut buffer: [u8; 4])
    -> (out: (CopyFixture, [u8; 4], Result<usize, String>))
    ensures out.0.failure == state.failure,
        if copy_fixture_read_error(state) {
            out.0.phase == state.phase && out.1 == buffer
                && match out.2 { Err(error) => error@ == "read: é\0original\nend"@, Ok(_) => false }
        } else if state.failure == 5 || (state.phase != 0 && state.phase != 3) {
            out.0.phase == state.phase && out.1 == buffer && out.2 == Ok::<usize, String>(0)
        } else {
            out.0.phase as int == state.phase as int + 1 && out.2 == Ok::<usize, String>(1)
                && out.1@[0] == if state.phase == 0 { 0u8 } else { 255u8 }
        },
{
    let result = if state.failure == 1 || (state.failure == 2 && state.phase == 3) {
        Err("read: é\0original\nend".to_owned())
    } else if state.failure == 5 || (state.phase != 0 && state.phase != 3) {
        Ok(0)
    } else {
        buffer[0] = if state.phase == 0 { 0 } else { 255 };
        state.phase = state.phase + 1;
        Ok(1)
    };
    (state, buffer, result)
}

fn copy_fixture_view(buffer: &[u8; 4]) -> (out: &[u8])
    ensures out@ == buffer@,
{ buffer.as_slice() }

spec fn copy_fixture_write_error(state: CopyFixture) -> bool {
    state.failure == 3 || (state.failure == 4 && state.phase == 4)
}

spec fn copy_fixture_chunk(state: CopyFixture, bytes: Seq<u8>) -> bool {
    bytes == seq![if state.phase == 1 { 0u8 } else { 255u8 }]
        && (state.phase == 1 || state.phase == 4)
}

fn copy_fixture_write(mut state: CopyFixture, bytes: &[u8])
    -> (out: (CopyFixture, Result<(), String>))
    ensures out.0.failure == state.failure,
        if copy_fixture_write_error(state) {
            out.0.phase == state.phase
                && match out.1 { Err(error) => error@ == "write: é\0original\nend"@, Ok(_) => false }
        } else if copy_fixture_chunk(state, bytes@) {
            out.0.phase as int == state.phase as int + 1 && out.1 == Ok::<(), String>(())
        } else {
            out.0.phase == state.phase
                && match out.1 { Err(error) => error@ == "unexpected write order or bytes"@, Ok(_) => false }
        },
{
    let result = if state.failure == 3 || (state.failure == 4 && state.phase == 4) {
        Err("write: é\0original\nend".to_owned())
    } else if (state.phase == 1 || state.phase == 4) && bytes.len() == 1
        && bytes[0] == if state.phase == 1 { 0u8 } else { 255u8 }
    {
        assert(bytes@ =~= seq![if state.phase == 1 { 0u8 } else { 255u8 }]);
        state.phase = state.phase + 1;
        Ok(())
    } else {
        Err("unexpected write order or bytes".to_owned())
    };
    (state, result)
}

fn copy_fixture_update(mut state: CopyFixture, bytes: &[u8]) -> (out: CopyFixture)
    ensures out.failure == state.failure,
        out.phase == if (state.phase == 2 || state.phase == 5)
            && bytes@ == seq![if state.phase == 2 { 0u8 } else { 255u8 }]
        { (state.phase + 1) as u8 } else { 250u8 },
{
    if (state.phase == 2 || state.phase == 5) && bytes.len() == 1
        && bytes[0] == if state.phase == 2 { 0u8 } else { 255u8 }
    {
        assert(bytes@ =~= seq![if state.phase == 2 { 0u8 } else { 255u8 }]);
        state.phase = state.phase + 1;
    } else { state.phase = 250; }
    state
}

fn copy_fixture_finalize(state: CopyFixture) -> (out: String)
    ensures out@ == if state.phase == 0 { "empty"@ }
        else if state.phase == 6 { "digest: \0ÿ"@ } else { "unexpected finalize order"@ },
{
    if state.phase == 0 { "empty".to_owned() }
    else if state.phase == 6 { "digest: \0ÿ".to_owned() }
    else { "unexpected finalize order".to_owned() }
}

proof fn copy_fixture_step(before: (CopyFixture, [u8; 4], u64),
    after: (CopyFixture, [u8; 4], u64))
    requires policy::copy_hash_stream_step(before, after, copy_fixture_read, copy_fixture_view,
        copy_fixture_write, copy_fixture_update),
    ensures before.0.phase == 0 || before.0.phase == 3,
        before.0.failure != 1 && before.0.failure != 3 && before.0.failure != 5,
        before.0.phase == 3 ==> before.0.failure != 2 && before.0.failure != 4,
        after.0.phase as int == before.0.phase as int + 3,
        after.0.failure == before.0.failure,
        after.2 as int == before.2 as int + 1,
{
    reveal(policy::copy_hash_stream_step);
    let (count, observed, bytes, chunk, written) = choose|count: usize, observed: CopyFixture,
        bytes: &[u8], chunk: &[u8], written: (CopyFixture, Result<(), String>)|
        count > 0 && count <= bytes.len()
        && copy_fixture_read.ensures((before.0, before.1),
            (observed, after.1, Ok::<usize, String>(count)))
        && copy_fixture_view.ensures((&after.1,), bytes)
        && chunk@ == bytes@.subrange(0, count as int)
        && copy_fixture_write.ensures((observed, chunk), written) && written.1.is_ok()
        && copy_fixture_update.ensures((written.0, chunk), after.0)
        && before.2 as int + count as int == after.2 as int;
    assert(count == 1);
    if before.0.phase == 0 { assert(chunk@ =~= seq![0u8]); }
    else { assert(before.0.phase == 3); assert(chunk@ =~= seq![255u8]); }
}

spec fn copy_fixture_expected(failure: u8, out: Result<(String, u64), String>) -> bool {
    if failure == 0 {
        match out { Ok((digest, length)) => digest@ == "digest: \0ÿ"@ && length == 2, Err(_) => false }
    } else if failure == 5 {
        match out { Ok((digest, length)) => digest@ == "empty"@ && length == 0, Err(_) => false }
    } else {
        match out { Err(error) => error@ == if failure == 1 || failure == 2 {
            "read: é\0original\nend"@ } else { "write: é\0original\nend"@ }, Ok(_) => false }
    }
}

proof fn copy_stream_prefix_at<S, B, R, V, W, U>(
    states: Seq<(S, B, u64)>, initial: (S, B, u64), read: R, view: V, write: W, update: U, index: int,
)
    where R: Fn(S, B) -> (S, B, Result<usize, String>), V: Fn(&B) -> &[u8],
          W: Fn(S, &[u8]) -> (S, Result<(), String>), U: Fn(S, &[u8]) -> S,
    requires policy::copy_hash_stream_prefix(states, initial, read, view, write, update),
        0 <= index < states.len() - 1,
    ensures policy::copy_hash_stream_step(states[index], states[index + 1], read, view, write, update),
{ }

proof fn copy_fixture_result(buffer: [u8; 4], failure: u8, out: Result<(String, u64), String>)
    requires failure <= 5,
        policy::copy_hash_stream_result((CopyFixture { phase: 0, failure }, buffer, 0u64),
            copy_fixture_read, copy_fixture_view, copy_fixture_write, copy_fixture_update,
            copy_fixture_finalize, out),
    ensures copy_fixture_expected(failure, out),
{
    let initial = (CopyFixture { phase: 0, failure }, buffer, 0u64);
    let (states, observation) = choose|states: Seq<(CopyFixture, [u8; 4], u64)>,
        observation: (CopyFixture, [u8; 4], Result<usize, String>)|
        policy::copy_hash_stream_prefix(states, initial, copy_fixture_read, copy_fixture_view,
            copy_fixture_write, copy_fixture_update)
        && policy::copy_hash_stream_terminal(states.last(), observation, copy_fixture_read, copy_fixture_view,
            copy_fixture_write, copy_fixture_update, copy_fixture_finalize, out);
    if states.len() >= 2 {
        copy_stream_prefix_at(states, initial, copy_fixture_read, copy_fixture_view,
            copy_fixture_write, copy_fixture_update, 0);
        copy_fixture_step(states[0], states[1]);
    }
    if states.len() >= 3 {
        copy_stream_prefix_at(states, initial, copy_fixture_read, copy_fixture_view,
            copy_fixture_write, copy_fixture_update, 1);
        copy_fixture_step(states[1], states[2]);
    }
    if states.len() >= 4 {
        copy_stream_prefix_at(states, initial, copy_fixture_read, copy_fixture_view,
            copy_fixture_write, copy_fixture_update, 2);
        copy_fixture_step(states[2], states[3]);
        assert(false);
    }
    assert(1 <= states.len() <= 3);
    if states.len() == 1 { assert(states.last() == initial); }
    else if states.len() == 2 { assert(states.last() == states[1]); }
    else { assert(states.last() == states[2]); }
    let last = states.last();
    assert(last.2 <= 2);
    assert(last.0.failure == failure);
    assert(last.0.phase == 0 || last.0.phase == 3 || last.0.phase == 6);
    match observation.2 {
        Err(_) => { assert(failure == 1 || failure == 2); },
        Ok(count) => if count > 0 {
            let (bytes, chunk, written) = choose|bytes: &[u8], chunk: &[u8],
                written: (CopyFixture, Result<(), String>)|
                count <= bytes.len() && copy_fixture_view.ensures((&observation.1,), bytes)
                && chunk@ == bytes@.subrange(0, count as int)
                && copy_fixture_write.ensures((observation.0, chunk), written)
                && match written.1 {
                    Err(error) => match out { Err(message) => message@ == error@, Ok(_) => false },
                    Ok(()) => exists|hashed: CopyFixture|
                        copy_fixture_update.ensures((written.0, chunk), hashed)
                        && match (policy::copy_hash_advance_spec(last.2, count), out) {
                            (Err(expected), Err(message)) => message@ == expected,
                            _ => false,
                        },
                };
            assert(count == 1);
            assert(last.0.phase == 0 || last.0.phase == 3);
            if last.0.phase == 0 { assert(chunk@ =~= seq![0u8]); }
            else { assert(chunk@ =~= seq![255u8]); }
            assert(copy_fixture_chunk(observation.0, chunk@));
            assert(written.1.is_err());
            assert(failure == 3 || failure == 4);
        } else {
            assert((failure == 5 && last.0.phase == 0) || (failure == 0 && last.0.phase == 6));
        },
    }
}

fn copy_fixture_case(failure: u8)
    requires failure <= 5,
{
    let buffer = [77u8; 4];
    let ghost initial_buffer = buffer;
    let out = policy::copy_hash_stream(CopyFixture { phase: 0, failure }, buffer,
        copy_fixture_read, copy_fixture_view, copy_fixture_write, copy_fixture_update, copy_fixture_finalize);
    proof { copy_fixture_result(initial_buffer, failure, out); }
    if failure == 0 || failure == 5 {
        match out {
            Ok((digest, length)) => {
                expect_status_text(digest.as_str(), if failure == 0 { "digest: \0ÿ" } else { "empty" });
                expect_status_true(length == if failure == 0 { 2u64 } else { 0u64 });
            },
            Err(_) => { panic!(); },
        }
    } else {
        expect_checkout_observation_error(out,
            if failure == 1 || failure == 2 { "read: é\0original\nend" } else { "write: é\0original\nend" });
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn copy_stream_keeps_original_binary_chunks_write_hash_order_and_length() { copy_fixture_case(0); }

#[cfg_attr(not(verus_keep_ghost), test)]
fn copy_stream_preserves_first_read_error_without_writing_or_finalizing() { copy_fixture_case(1); }

#[cfg_attr(not(verus_keep_ghost), test)]
fn copy_stream_preserves_late_read_error_after_the_successful_prefix() { copy_fixture_case(2); }

#[cfg_attr(not(verus_keep_ghost), test)]
fn copy_stream_preserves_first_write_error_before_hashing() { copy_fixture_case(3); }

#[cfg_attr(not(verus_keep_ghost), test)]
fn copy_stream_preserves_late_write_error_after_the_successful_prefix() { copy_fixture_case(4); }

#[cfg_attr(not(verus_keep_ghost), test)]
fn copy_stream_empty_eof_finalizes_without_writing() { copy_fixture_case(5); }

#[cfg_attr(not(verus_keep_ghost), test)]
fn copy_stream_counter_keeps_maximum_length_and_rejects_the_next_byte() {
    expect_checkout_hash_count(policy::copy_hash_advance(0, 0), 0);
    expect_checkout_hash_count(policy::copy_hash_advance(0, usize::MAX), usize::MAX as u64);
    expect_checkout_hash_count(policy::copy_hash_advance(u64::MAX, 0), u64::MAX);
    expect_checkout_hash_count(policy::copy_hash_advance(u64::MAX - 1, 1), u64::MAX);
    expect_checkout_observation_error(policy::copy_hash_advance(u64::MAX, 1), "input length overflow");
    expect_checkout_observation_error(policy::copy_hash_advance(u64::MAX - 1, 2), "input length overflow");
}

fn checkout_parent_fixture_next(source: u8) -> (out: (u8, Option<u8>))
    ensures out == if source == 0 { (0u8, None) }
        else { ((source - 1) as u8, Some(if source == 1 { 0u8 } else { 1u8 })) },
{
    if source == 0 { (0, None) }
    else { (source - 1, Some(if source == 1 { 0 } else { 1 })) }
}

fn checkout_parent_fixture_append(mut path: Vec<u8>, component: u8) -> (out: Vec<u8>)
    ensures out@ == path@ + seq![component],
{ path.push(component); path }

spec fn checkout_parent_fixture_metadata_result(mode: u8, path: Seq<u8>, out: Result<bool, String>) -> bool {
    if mode == 0 { out == Ok::<bool, String>(true) }
    else if mode == 1 || mode == 2 {
        if path == seq![77u8, 0, 255, 1] { out == Ok::<bool, String>(mode == 1) }
        else { match out { Err(error) => error@ == "io: éfn index_nonzero_stage_always_changesdenied\nend"@, Ok(_) => false } }
    } else if mode == 3 {
        match out { Err(error) => error@ == "missing:fn index_nonzero_stage_always_changesé"@, Ok(_) => false }
    } else {
        match out { Err(error) => error@ == "missing:fn index_nonzero_stage_always_changesé/suffix"@, Ok(_) => false }
    }
}

fn checkout_parent_fixture_metadata(mode: u8, path: Vec<u8>) -> (out: (Vec<u8>, Result<bool, String>))
    ensures out.0 == path, checkout_parent_fixture_metadata_result(mode, path@, out.1),
{
    let observation = if mode == 0 { Ok(true) }
        else if mode == 1 || mode == 2 {
            if scope_text::equal_bytes(path.as_slice(), &[77u8, 0, 255, 1]) { Ok(mode == 1) }
            else { Err("io: éfn index_nonzero_stage_always_changesdenied\nend".to_owned()) }
        } else if mode == 3 { Err("missing:fn index_nonzero_stage_always_changesé".to_owned()) }
        else { Err("missing:fn index_nonzero_stage_always_changesé/suffix".to_owned()) };
    (path, observation)
}

fn checkout_parent_fixture_missing(error: &String) -> (missing: bool)
    ensures missing == (error@ == "missing:fn index_nonzero_stage_always_changesé"@),
{ scope_text::equal_text(error.as_str(), "missing:fn index_nonzero_stage_always_changesé") }

spec fn checkout_parent_fixture_expected(count: u8, mode: u8, out: Result<Option<Vec<u8>>, String>) -> bool {
    if count == 0 { match out { Ok(Some(path)) => path@ == seq![77u8, 0, 255], _ => false } }
    else if count == 1 { match out { Ok(Some(path)) => path@ == seq![77u8, 0, 255, 0], _ => false } }
    else if mode == 0 || (count == 2 && mode == 1) {
        match out { Ok(Some(path)) => path@ == if count == 2 { seq![77u8, 0, 255, 1, 0] }
            else { seq![77u8, 0, 255, 1, 1, 0] }, _ => false }
    } else if mode == 2 || mode == 3 { out == Ok::<Option<Vec<u8>>, String>(None) }
    else if mode == 1 { match out { Err(error) => error@ == "io: éfn index_nonzero_stage_always_changesdenied\nend"@, _ => false } }
    else { match out { Err(error) => error@ == "missing:fn index_nonzero_stage_always_changesé/suffix"@, _ => false } }
}

proof fn checkout_parent_fixture_prefix_at<S, P, C, E, N, A, M>(
    states: Seq<(S, P, C)>, first: (S, P, C), next: N, append: A, metadata: M, index: int,
)
    where N: Fn(S) -> (S, Option<C>), A: Fn(P, C) -> P,
          M: Fn(P) -> (P, Result<bool, E>),
    requires policy::checkout_physical_prefix::<S, P, C, E, N, A, M>(states, first, next, append, metadata),
        0 <= index < states.len() - 1,
    ensures policy::checkout_physical_step::<S, P, C, E, N, A, M>(
        states[index], states[index + 1], next, append, metadata),
{ }

proof fn checkout_parent_fixture_step<M>(before: (u8, Vec<u8>, u8), after: (u8, Vec<u8>, u8), mode: u8, metadata: M)
    where M: Fn(Vec<u8>) -> (Vec<u8>, Result<bool, String>),
    requires before.2 == if before.0 == 0 { 0u8 } else { 1u8 },
        policy::checkout_physical_step::<u8, Vec<u8>, u8, String, _, _, M>(
            before, after, checkout_parent_fixture_next, checkout_parent_fixture_append, metadata),
        forall|path: Vec<u8>, observed: (Vec<u8>, Result<bool, String>)|
            #[trigger] metadata.ensures((path,), observed) ==>
                observed.0 == path && checkout_parent_fixture_metadata_result(mode, path@, observed.1),
    ensures before.0 > 0, after.0 as int == before.0 as int - 1,
        after.2 == if after.0 == 0 { 0u8 } else { 1u8 },
        after.1@ == before.1@ + seq![1u8],
        checkout_parent_fixture_metadata_result(mode, after.1@, Ok::<bool, String>(true)),
{ reveal(policy::checkout_physical_step); }

proof fn checkout_parent_fixture_result<M>(count: u8, mode: u8, root: Vec<u8>, metadata: M,
    out: Result<Option<Vec<u8>>, String>)
    where M: Fn(Vec<u8>) -> (Vec<u8>, Result<bool, String>),
    requires count <= 3, mode <= 4, root@ == seq![77u8, 0, 255],
        forall|path: Vec<u8>, observed: (Vec<u8>, Result<bool, String>)|
            #[trigger] metadata.ensures((path,), observed) ==>
                observed.0 == path && checkout_parent_fixture_metadata_result(mode, path@, observed.1),
        policy::checkout_physical_result(count, root, checkout_parent_fixture_next, checkout_parent_fixture_append,
            metadata, checkout_parent_fixture_missing, out),
    ensures checkout_parent_fixture_expected(count, mode, out),
{
    reveal_strlit("io: éfn index_nonzero_stage_always_changesdenied\nend");
    reveal_strlit("missing:fn index_nonzero_stage_always_changesé");
    reveal_strlit("missing:fn index_nonzero_stage_always_changesé/suffix");
    let first = choose|first: (u8, Option<u8>)|
        checkout_parent_fixture_next.ensures((count,), first)
        && match first.1 {
            None => out == Ok::<Option<Vec<u8>>, String>(Some(root)),
            Some(component) => exists|states: Seq<(u8, Vec<u8>, u8)>, built: Vec<u8>,
                following: (u8, Option<u8>), observed: Option<(Vec<u8>, Result<bool, String>)>|
                policy::checkout_physical_prefix::<u8, Vec<u8>, u8, String, _, _, M>(states,
                    (first.0, root, component), checkout_parent_fixture_next, checkout_parent_fixture_append, metadata)
                && policy::checkout_physical_terminal(states.last(), built, following, observed,
                    checkout_parent_fixture_next, checkout_parent_fixture_append, metadata, checkout_parent_fixture_missing, out),
        };
    if count == 0 { assert(first.1.is_none()); return; }
    let component = first.1->Some_0;
    let initial = (first.0, root, component);
    let (states, built, following, observed) = choose|states: Seq<(u8, Vec<u8>, u8)>, built: Vec<u8>,
        following: (u8, Option<u8>), observed: Option<(Vec<u8>, Result<bool, String>)>|
        policy::checkout_physical_prefix::<u8, Vec<u8>, u8, String, _, _, M>(states,
            initial, checkout_parent_fixture_next, checkout_parent_fixture_append, metadata)
        && policy::checkout_physical_terminal(states.last(), built, following, observed,
            checkout_parent_fixture_next, checkout_parent_fixture_append, metadata, checkout_parent_fixture_missing, out);
    if states.len() > 1 {
        checkout_parent_fixture_prefix_at(states, initial, checkout_parent_fixture_next, checkout_parent_fixture_append, metadata, 0);
        checkout_parent_fixture_step(states[0], states[1], mode, metadata);
        assert(states[1].0 as int == count as int - 2);
        assert(states[1].1@ == seq![77u8, 0, 255, 1]);
    }
    if states.len() > 2 {
        checkout_parent_fixture_prefix_at(states, initial, checkout_parent_fixture_next, checkout_parent_fixture_append, metadata, 1);
        checkout_parent_fixture_step(states[1], states[2], mode, metadata);
        assert(states[2].0 == 0 && count == 3);
        assert(states[2].1@ == seq![77u8, 0, 255, 1, 1]);
    }
    if states.len() > 3 {
        checkout_parent_fixture_prefix_at(states, initial, checkout_parent_fixture_next, checkout_parent_fixture_append, metadata, 2);
        checkout_parent_fixture_step(states[2], states[3], mode, metadata);
        assert(false);
    }
    assert(1 <= states.len() <= 3);
    if states.len() == 1 { assert(states.last() == initial); }
    else if states.len() == 2 { assert(states.last() == states[1]); }
    else { assert(states.last() == states[2]); }
    let last = states.last();
    assert(last.0 as int == count as int - states.len());
    assert(last.2 == if last.0 == 0 { 0u8 } else { 1u8 });
    assert(built@ == last.1@ + seq![last.2]);
    if states.len() == 1 {
        if last.0 == 0 { assert(built@ =~= seq![77u8, 0, 255, 0]); }
        else { assert(built@ =~= seq![77u8, 0, 255, 1]); }
    } else if states.len() == 2 {
        assert(mode == 0 || mode == 1);
        if last.0 == 0 { assert(built@ =~= seq![77u8, 0, 255, 1, 0]); }
        else { assert(built@ =~= seq![77u8, 0, 255, 1, 1]); }
    } else {
        assert(mode == 0);
        assert(built@ =~= seq![77u8, 0, 255, 1, 1, 0]);
    }
    assert(checkout_parent_fixture_next.ensures((last.0,), following));
    match following.1 {
        None => {
            assert(last.0 == 0);
            assert(checkout_parent_fixture_expected(count, mode, out));
        },
        Some(_) => {
            let observation = observed->Some_0;
            assert(metadata.ensures((built,), observation));
            assert(checkout_parent_fixture_metadata_result(mode, built@, observation.1));
            assert(observation.0 == built);
            match observation.1 {
                Ok(_) => { assert(checkout_parent_fixture_expected(count, mode, out)); },
                Err(error) => {
                    assert(checkout_parent_fixture_missing.ensures((&error,), true)
                        || checkout_parent_fixture_missing.ensures((&error,), false));
                    if mode == 3 {
                        assert(error@ == "missing:fn index_nonzero_stage_always_changesé"@);
                        assert(out == Ok::<Option<Vec<u8>>, String>(None));
                    } else {
                        if mode == 1 || mode == 2 {
                            assert(error@ == "io: éfn index_nonzero_stage_always_changesdenied\nend"@);
                            assert(error@.len() != "missing:fn index_nonzero_stage_always_changesé"@.len());
                        } else {
                            assert(mode == 4);
                            assert(error@ == "missing:fn index_nonzero_stage_always_changesé/suffix"@);
                            assert(error@.len() != "missing:fn index_nonzero_stage_always_changesé"@.len());
                        }
                        assert(error@ != "missing:fn index_nonzero_stage_always_changesé"@);
                        assert(out == Err::<Option<Vec<u8>>, String>(error));
                    }
                    assert(checkout_parent_fixture_expected(count, mode, out));
                },
            }
        },
    }
}

fn checkout_parent_fixture_run(count: u8, mode: u8) -> (out: Result<Option<Vec<u8>>, String>)
    requires count <= 3, mode <= 4,
    ensures checkout_parent_fixture_expected(count, mode, out),
{
    let root = vec![77u8, 0, 255];
    let ghost original_root = root;
    let metadata = |path: Vec<u8>| -> (observed: (Vec<u8>, Result<bool, String>))
        ensures observed.0 == path, checkout_parent_fixture_metadata_result(mode, path@, observed.1),
    { checkout_parent_fixture_metadata(mode, path) };
    assert(policy::checkout_components_finite::<u8, u8, _>(checkout_parent_fixture_next, |source: u8| source as nat));
    #[cfg(verus_keep_ghost)]
    let out = policy::checkout_physical_path(count, root, checkout_parent_fixture_next, checkout_parent_fixture_append,
        metadata, checkout_parent_fixture_missing, Ghost(|source: u8| source as nat));
    #[cfg(not(verus_keep_ghost))]
    let out = policy::checkout_physical_path(count, root, checkout_parent_fixture_next, checkout_parent_fixture_append,
        metadata, checkout_parent_fixture_missing);
    proof { checkout_parent_fixture_result(count, mode, original_root, metadata, out); }
    out
}

fn expect_checkout_parent_path(out: Result<Option<Vec<u8>>, String>, expected: &[u8])
    requires out matches Ok(Some(path)) && path@ == expected@,
{
    match out {
        Ok(Some(path)) => expect_status_true(scope_text::equal_bytes(path.as_slice(), expected)),
        _ => { panic!(); },
    }
}

fn expect_checkout_parent_absent(out: Result<Option<Vec<u8>>, String>)
    requires out == Ok::<Option<Vec<u8>>, String>(None),
{
    match out { Ok(None) => {}, _ => { panic!(); } }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_parents_empty_and_final_never_query_metadata() {
    let mut mode = 0u8;
    while mode < 5
        invariant mode <= 5,
        decreases 5 - mode,
    {
        expect_checkout_parent_path(checkout_parent_fixture_run(0, mode), &[77u8, 0, 255]);
        expect_checkout_parent_path(checkout_parent_fixture_run(1, mode), &[77u8, 0, 255, 0]);
        mode = mode + 1;
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_parents_append_and_query_in_component_order() {
    expect_checkout_parent_path(checkout_parent_fixture_run(2, 0), &[77u8, 0, 255, 1, 0]);
    expect_checkout_parent_path(checkout_parent_fixture_run(3, 0), &[77u8, 0, 255, 1, 1, 0]);
    expect_checkout_parent_path(checkout_parent_fixture_run(2, 1), &[77u8, 0, 255, 1, 0]);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_parents_stop_at_first_non_directory() {
    expect_checkout_parent_absent(checkout_parent_fixture_run(2, 2));
    expect_checkout_parent_absent(checkout_parent_fixture_run(3, 2));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_parents_stop_at_first_missing_component() {
    expect_checkout_parent_absent(checkout_parent_fixture_run(2, 3));
    expect_checkout_parent_absent(checkout_parent_fixture_run(3, 3));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn checkout_parents_preserve_full_initial_and_later_errors() {
    expect_checkout_observation_error(checkout_parent_fixture_run(2, 4), "missing:fn index_nonzero_stage_always_changesé/suffix");
    expect_checkout_observation_error(checkout_parent_fixture_run(3, 4), "missing:fn index_nonzero_stage_always_changesé/suffix");
    expect_checkout_observation_error(checkout_parent_fixture_run(3, 1), "io: éfn index_nonzero_stage_always_changesdenied\nend");
}

fn index_nonzero_stage_always_changes(stage: &str, text: &str)
    requires stage@ != "0"@,
{
    let row = policy::GitIndexRow { path: text, mode: text, oid: text, stage };
    let same = policy::TreeEntry { mode: text.to_owned(), oid: text.to_owned(), kind: text.to_owned() };
    expect_status_true(policy::git_index_entry_changed(&row, None));
    expect_status_true(policy::git_index_entry_changed(&row, Some(&same)));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn index_entry_matching_preserves_complete_identity_and_stage_decision() {
    proof {
        reveal_strlit(""); reveal_strlit("a"); reveal_strlit("a\0");
        reveal_strlit("é"); reveal_strlit("e\u{301}");
        reveal_strlit("0"); reveal_strlit("1"); reveal_strlit("2"); reveal_strlit("3");
        assert("a"@.len() != "a\0"@.len());
        assert("é"@.len() != "e\u{301}"@.len());
        assert("1"@[0] != "0"@[0]);
        assert("2"@[0] != "0"@[0]);
        assert("3"@[0] != "0"@[0]);
    }
    index_entry_uses_complete_mode_oid_and_ignores_path_kind("", "a");
    index_entry_uses_complete_mode_oid_and_ignores_path_kind("a", "a\0");
    index_entry_uses_complete_mode_oid_and_ignores_path_kind("é", "e\u{301}");
    index_nonzero_stage_always_changes("1", "");
    index_nonzero_stage_always_changes("2", "a\0");
    index_nonzero_stage_always_changes("3", "目录/é");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn index_admission_preserves_first_offending_record_and_reason() {
    let flags = vec![
        policy::IndexFlag { tag: "H".to_string(), path: "ok".to_string() },
        policy::IndexFlag { tag: "S".to_string(), path: "目录/首个".to_string() },
        policy::IndexFlag { tag: "s".to_string(), path: "later".to_string() },
    ];
    proof {
        reveal_strlit("H"); reveal_strlit("S"); reveal_strlit("s"); reveal_strlit("h");
        assert(vstd::utf8::encode_scalar(72) == seq![72u8]) by (compute);
        assert(vstd::utf8::encode_scalar(83) == seq![83u8]) by (compute);
        assert(vstd::utf8::encode_scalar(104) == seq![104u8]) by (compute);
        assert(vstd::utf8::encode_scalar(115) == seq![115u8]) by (compute);
        reveal_with_fuel(vstd::utf8::encode_utf8, 2);
        assert("H".spec_bytes() =~= seq![72u8]);
        assert("S".spec_bytes() =~= seq![83u8]);
        assert("h".spec_bytes() =~= seq![104u8]);
        assert("s".spec_bytes() =~= seq![115u8]);
        assert(flags@[0].tag@ == "H"@);
        assert(flags@[1].tag@ == "S"@);
        assert(policy::index_flag_admission(vstd::utf8::encode_utf8(flags@[0].tag@)).is_none());
        assert(policy::index_flag_admission(vstd::utf8::encode_utf8(flags@[1].tag@))
            == Some(policy::UnsupportedIndexFlag::SkipWorktree));
    }
    let result = policy::first_unsupported_index_flag(flags.as_slice());
    let (entry, reason) = result.unwrap();
    proof {
        let i = choose|i: int| 0 <= i < flags.len() && (#[trigger] flags@[i]) == *entry
            && policy::index_flag_admission(vstd::utf8::encode_utf8(entry.tag@)) == Some(reason)
            && (forall|j: int| 0 <= j < i ==> policy::index_flag_admission(
                vstd::utf8::encode_utf8((#[trigger] flags@[j]).tag@)).is_none());
        if i > 1 {
            assert(policy::index_flag_admission(vstd::utf8::encode_utf8(flags@[1].tag@)).is_none());
        }
        assert(i == 1);
    }
    expect_status_text(entry.path.as_str(), "目录/首个");
    expect_status_text(reason.message(), "skip-worktree");
    let both = policy::unsupported_index_flag("s").unwrap();
    expect_status_text(both.message(), "assume-unchanged and skip-worktree");
    let assume = policy::unsupported_index_flag("h").unwrap();
    expect_status_text(assume.message(), "assume-unchanged");
    expect_status_true(policy::unsupported_index_flag("H").is_none());
    expect_status_true(policy::first_unsupported_index_flag(&[]).is_none());
}

fn expect_index_flag_error(rows: &[policy::GitIndexFlagObservation], first: usize, expected: &str)
    requires policy::index_flag_observations_bound(rows@),
        first < rows.len(),
        forall|j: int| 0 <= j < first ==> policy::index_flag_row_spec(&rows@[j]).is_ok(),
        policy::index_flag_row_spec(&rows@[first as int]) == Err::<policy::IndexFlagBytes, Seq<char>>(expected@),
{
    match policy::parse_git_index_flag_rows(rows) {
        Err(message) => {
            proof {
                let found = choose|i: int| 0 <= i < rows.len()
                    && (forall|j: int| 0 <= j < i ==> policy::index_flag_row_spec(&rows@[j]).is_ok())
                    && policy::index_flag_row_spec(&rows@[i]) == Err::<policy::IndexFlagBytes, Seq<char>>(message@);
                if found < first { assert(policy::index_flag_row_spec(&rows@[found]).is_ok()); }
                if first < found { assert(policy::index_flag_row_spec(&rows@[first as int]).is_ok()); }
                assert(found == first);
            }
            expect_status_text(message.as_str(), expected);
        },
        Ok(_) => { panic!(); },
    }
}

fn expect_index_flag_fields(flag: &policy::IndexFlag, tag: &str, path: &str)
    requires policy::index_flag_bytes(flag) == (tag.spec_bytes(), path.spec_bytes()),
{
    proof {
        vstd::utf8::encode_utf8_decode_utf8(flag.tag@);
        vstd::utf8::encode_utf8_decode_utf8(flag.path@);
        vstd::utf8::encode_utf8_decode_utf8(tag@);
        vstd::utf8::encode_utf8_decode_utf8(path@);
    }
    expect_status_text(flag.tag.as_str(), tag);
    expect_status_text(flag.path.as_str(), path);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn index_flags_keep_order_duplicates_case_and_complete_unicode_paths() {
    let first = "H 目录/é\n ";
    let second = "h A";
    proof {
        reveal_strlit("H 目录/é\n "); reveal_strlit("目录/é\n ");
        reveal_strlit("h A"); reveal_strlit("A"); reveal_strlit("H"); reveal_strlit("h");
        assert(first@.drop_first().drop_first() =~= "目录/é\n "@);
        assert(second@.drop_first().drop_first() =~= "A"@);
        assert(vstd::utf8::encode_scalar(72) == seq![72u8]) by (compute);
        assert(vstd::utf8::encode_scalar(104) == seq![104u8]) by (compute);
        assert(vstd::utf8::encode_scalar(32) == seq![32u8]) by (compute);
        reveal_with_fuel(vstd::utf8::encode_utf8, 3);
        assert(first.spec_bytes() =~= seq![72u8, 32u8] + "目录/é\n ".spec_bytes());
        assert(second.spec_bytes() =~= seq![104u8, 32u8] + "A".spec_bytes());
        assert(first.spec_bytes().take(1) =~= "H".spec_bytes());
        assert(first.spec_bytes().skip(2) =~= "目录/é\n ".spec_bytes());
        assert(second.spec_bytes().take(1) =~= "h".spec_bytes());
        assert(second.spec_bytes().skip(2) =~= "A".spec_bytes());
    }
    let rows = vec![
        policy::GitIndexFlagObservation { raw: first.as_bytes(), text: Some(first) },
        policy::GitIndexFlagObservation { raw: second.as_bytes(), text: Some(second) },
        policy::GitIndexFlagObservation { raw: first.as_bytes(), text: Some(first) },
    ];
    match policy::parse_git_index_flag_rows(rows.as_slice()) {
        Ok(flags) => {
            expect_status_true(flags.len() == 3);
            expect_index_flag_fields(&flags[0], "H", "目录/é\n ");
            expect_index_flag_fields(&flags[1], "h", "A");
            expect_index_flag_fields(&flags[2], "H", "目录/é\n ");
            let copy = flags[0].clone();
            expect_status_true(copy.eq(&flags[0]));
            expect_status_true(!copy.eq(&flags[1]));
        },
        Err(_) => { panic!(); },
    }
}

fn expect_invalid_index_flag_header(text: &str)
    requires !policy::index_flag_header(text.spec_bytes()),
{
    let rows = vec![policy::GitIndexFlagObservation { raw: text.as_bytes(), text: Some(text) }];
    expect_index_flag_error(rows.as_slice(), 0, "invalid Git index flag record");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn index_flag_header_rejects_short_nonletters_and_wrong_separator() {
    proof {
        reveal_strlit(""); reveal_strlit("H"); reveal_strlit("H ");
        reveal_strlit("@ a"); reveal_strlit("[ a"); reveal_strlit("` a");
        reveal_strlit("{ a"); reveal_strlit("0 a"); reveal_strlit("é a"); reveal_strlit("H\ta");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("") && vstd::string::is_ascii("H")
            && vstd::string::is_ascii("H ") && vstd::string::is_ascii("@ a")
            && vstd::string::is_ascii("[ a") && vstd::string::is_ascii("` a")
            && vstd::string::is_ascii("{ a") && vstd::string::is_ascii("0 a")
            && vstd::string::is_ascii("H\ta"));
        reveal_with_fuel(vstd::utf8::encode_utf8, 2);
        assert(vstd::utf8::encode_scalar(233) == seq![195u8, 169u8]) by (compute);
    }
    expect_invalid_index_flag_header("");
    expect_invalid_index_flag_header("H");
    expect_invalid_index_flag_header("H ");
    expect_invalid_index_flag_header("@ a");
    expect_invalid_index_flag_header("[ a");
    expect_invalid_index_flag_header("` a");
    expect_invalid_index_flag_header("{ a");
    expect_invalid_index_flag_header("0 a");
    expect_invalid_index_flag_header("é a");
    expect_invalid_index_flag_header("H\ta");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn index_flag_format_and_utf8_errors_select_the_first_record() {
    let invalid_bytes = vec![72u8, 32u8, 255u8];
    let malformed_bytes = vec![255u8, 32u8, 120u8];
    let valid = "Z path";
    proof {
        reveal_strlit("Z path");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii(valid));
    }
    let rows = vec![
        policy::GitIndexFlagObservation { raw: valid.as_bytes(), text: Some(valid) },
        policy::GitIndexFlagObservation { raw: invalid_bytes.as_slice(), text: None },
        policy::GitIndexFlagObservation { raw: malformed_bytes.as_slice(), text: None },
    ];
    proof {
        assert(policy::index_flag_row_spec(&rows@[0]).is_ok());
        assert(policy::index_flag_row_spec(&rows@[1]) ==
            Err::<policy::IndexFlagBytes, Seq<char>>("E_INPUT_UNSUPPORTED: non UTF-8 Git output"@));
    }
    expect_index_flag_error(rows.as_slice(), 1, "E_INPUT_UNSUPPORTED: non UTF-8 Git output");
    let reversed = vec![
        policy::GitIndexFlagObservation { raw: malformed_bytes.as_slice(), text: None },
        policy::GitIndexFlagObservation { raw: invalid_bytes.as_slice(), text: None },
    ];
    expect_index_flag_error(reversed.as_slice(), 0, "invalid Git index flag record");
}

fn expect_single_index_flag(text: &str, tag: &str, path: &str)
    requires policy::index_flag_header(text.spec_bytes()),
        text.spec_bytes().take(1) == tag.spec_bytes(),
        text.spec_bytes().skip(2) == path.spec_bytes(),
{
    let row = policy::GitIndexFlagObservation { raw: text.as_bytes(), text: Some(text) };
    match policy::parse_git_index_flag_row(&row) {
        Ok(flag) => { expect_index_flag_fields(&flag, tag, path); },
        Err(_) => { panic!(); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn index_flag_ascii_letter_endpoints_are_all_accepted() {
    proof {
        reveal_strlit("A a"); reveal_strlit("Z z"); reveal_strlit("a a"); reveal_strlit("z z");
        reveal_strlit("A"); reveal_strlit("Z"); reveal_strlit("a"); reveal_strlit("z");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("A a") && vstd::string::is_ascii("Z z")
            && vstd::string::is_ascii("a a") && vstd::string::is_ascii("z z")
            && vstd::string::is_ascii("A") && vstd::string::is_ascii("Z")
            && vstd::string::is_ascii("a") && vstd::string::is_ascii("z"));
        assert("A a".spec_bytes().take(1) =~= "A".spec_bytes());
        assert("A a".spec_bytes().skip(2) =~= "a".spec_bytes());
        assert("Z z".spec_bytes().take(1) =~= "Z".spec_bytes());
        assert("Z z".spec_bytes().skip(2) =~= "z".spec_bytes());
        assert("a a".spec_bytes().take(1) =~= "a".spec_bytes());
        assert("a a".spec_bytes().skip(2) =~= "a".spec_bytes());
        assert("z z".spec_bytes().take(1) =~= "z".spec_bytes());
        assert("z z".spec_bytes().skip(2) =~= "z".spec_bytes());
    }
    expect_single_index_flag("A a", "A", "a");
    expect_single_index_flag("Z z", "Z", "z");
    expect_single_index_flag("a a", "a", "a");
    expect_single_index_flag("z z", "z", "z");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn index_flag_framing_ignores_empty_records_and_keeps_unterminated_tail() {
    proof {
        reveal_strlit("\0H a\0\0h b\0H a"); reveal_strlit("H a"); reveal_strlit("h b");
        reveal_strlit("\0\0"); reveal_strlit("");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("\0H a\0\0h b\0H a")
            && vstd::string::is_ascii("H a") && vstd::string::is_ascii("h b")
            && vstd::string::is_ascii("\0\0") && vstd::string::is_ascii(""));
        let raw = "\0H a\0\0h b\0H a".spec_bytes();
        scope_text::ascii_separator_end_is(raw, 0, 0);
        scope_text::ascii_separator_end_is(raw.skip(1), 0, 3);
        scope_text::ascii_separator_end_is(raw.skip(5), 0, 0);
        scope_text::ascii_separator_end_is(raw.skip(6), 0, 3);
        scope_text::ascii_separator_end_is(raw.skip(10), 0, 3);
        assert(raw.skip(1).skip(4) =~= raw.skip(5));
        assert(raw.skip(5).skip(1) =~= raw.skip(6));
        assert(raw.skip(6).skip(4) =~= raw.skip(10));
        assert(raw.skip(1).take(3) =~= "H a".spec_bytes());
        assert(raw.skip(6).take(3) =~= "h b".spec_bytes());
        assert(raw.skip(10).take(3) =~= "H a".spec_bytes());
        scope_text::ascii_separator_end_is("\0\0".spec_bytes(), 0, 0);
        scope_text::ascii_separator_end_is("\0\0".spec_bytes().skip(1), 0, 0);
        scope_text::ascii_separator_end_is("".spec_bytes(), 0, 0);
        reveal_with_fuel(scope_text::ascii_split_records, 6);
        assert(scope_text::ascii_split_records(raw, 0, false)
            =~= seq!["H a".spec_bytes(), "h b".spec_bytes(), "H a".spec_bytes()]);
    }
    let records = policy::git_nul_records("\0H a\0\0h b\0H a".as_bytes());
    expect_status_true(records.len() == 3);
    expect_status_true(scope_text::equal_bytes(records[0], "H a".as_bytes()));
    expect_status_true(scope_text::equal_bytes(records[1], "h b".as_bytes()));
    expect_status_true(scope_text::equal_bytes(records[2], "H a".as_bytes()));
    expect_status_true(policy::git_nul_records("\0\0".as_bytes()).len() == 0);
    expect_status_true(policy::git_nul_records("".as_bytes()).len() == 0);
    let rows: Vec<policy::GitIndexFlagObservation> = Vec::new();
    match policy::parse_git_index_flag_rows(rows.as_slice()) {
        Ok(flags) => { expect_status_true(flags.len() == 0); },
        Err(_) => { panic!(); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn git_path_records_filter_only_empty_items_and_keep_original_bytes() {
    proof {
        reveal_strlit("\0z\0\0a\n \0z"); reveal_strlit("z"); reveal_strlit("a\n ");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("\0z\0\0a\n \0z")
            && vstd::string::is_ascii("z") && vstd::string::is_ascii("a\n "));
        let raw = "\0z\0\0a\n \0z".spec_bytes();
        scope_text::ascii_separator_end_is(raw, 0, 0);
        scope_text::ascii_separator_end_is(raw.skip(1), 0, 1);
        scope_text::ascii_separator_end_is(raw.skip(3), 0, 0);
        scope_text::ascii_separator_end_is(raw.skip(4), 0, 3);
        scope_text::ascii_separator_end_is(raw.skip(8), 0, 1);
        assert(raw.skip(1).skip(2) =~= raw.skip(3));
        assert(raw.skip(3).skip(1) =~= raw.skip(4));
        assert(raw.skip(4).skip(4) =~= raw.skip(8));
        assert(raw.skip(1).take(1) =~= "z".spec_bytes());
        assert(raw.skip(4).take(3) =~= "a\n ".spec_bytes());
        assert(raw.skip(8).take(1) =~= "z".spec_bytes());
        reveal_with_fuel(scope_text::ascii_split_records, 6);
        assert(scope_text::ascii_split_records(raw, 0, false)
            =~= seq!["z".spec_bytes(), "a\n ".spec_bytes(), "z".spec_bytes()]);
    }
    let records = policy::git_nul_records("\0z\0\0a\n \0z".as_bytes());
    expect_status_true(records.len() == 3);
    expect_status_true(scope_text::equal_bytes(records[0], "z".as_bytes()));
    expect_status_true(scope_text::equal_bytes(records[1], "a\n ".as_bytes()));
    expect_status_true(scope_text::equal_bytes(records[2], "z".as_bytes()));
    let raw = vec![255u8, 0u8, 254u8];
    proof {
        assert(raw@.take(1) =~= seq![255u8]);
        assert(raw@.skip(2) =~= seq![254u8]);
        assert(raw@.skip(2).take(1) =~= seq![254u8]);
        scope_text::ascii_separator_end_is(raw@, 0, 1);
        scope_text::ascii_separator_end_is(raw@.skip(2), 0, 1);
        reveal_with_fuel(scope_text::ascii_split_records, 3);
        assert(scope_text::ascii_split_records(raw@, 0, false) =~= seq![seq![255u8], seq![254u8]]);
    }
    let records = policy::git_nul_records(raw.as_slice());
    expect_status_true(records.len() == 2);
    expect_status_true(records[0].len() == 1 && records[0][0] == 255);
    expect_status_true(records[1].len() == 1 && records[1][0] == 254);
}

fn expect_complete_git_text(text: &str) {
    match policy::git_output_text(Some(text.to_owned())) {
        Ok(actual) => { expect_status_text(actual.as_str(), text); },
        Err(_) => { panic!(); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn git_output_text_keeps_empty_and_complete_decoded_output() {
    expect_complete_git_text("");
    expect_complete_git_text(" a\0目录/é\n ");
    match policy::git_output_text(None) {
        Ok(_) => { panic!(); },
        Err(message) => {
            expect_status_text(message.as_str(), "E_INPUT_UNSUPPORTED: non UTF-8 Git output");
        },
    }
}

fn expect_git_text_row_sequence(first: &str, second: &str) {
    let rows = vec![Some(first.to_owned()), Some(second.to_owned()), Some(first.to_owned())];
    match policy::parse_git_text_rows(rows) {
        Ok(paths) => {
            expect_status_true(paths.len() == 3);
            expect_status_text(paths[0].as_str(), first);
            expect_status_text(paths[1].as_str(), second);
            expect_status_text(paths[2].as_str(), first);
        },
        Err(_) => { panic!(); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn git_text_rows_keep_complete_order_duplicates_and_empty_text() {
    let rows: Vec<Option<String>> = Vec::new();
    match policy::parse_git_text_rows(rows) {
        Ok(paths) => { expect_status_true(paths.len() == 0); },
        Err(_) => { panic!(); },
    }
    expect_git_text_row_sequence("z", "a");
    expect_git_text_row_sequence("", "目录/é\0\n ");
}

fn expect_git_text_row_failure(rows: Vec<Option<String>>)
    requires exists|i: int| 0 <= i < rows.len() && (#[trigger] rows@[i]).is_none(),
{
    match policy::parse_git_text_rows(rows) {
        Ok(_) => { panic!(); },
        Err(message) => {
            expect_status_text(message.as_str(), "E_INPUT_UNSUPPORTED: non UTF-8 Git output");
        },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn git_text_rows_reject_missing_decodes_at_every_boundary() {
    expect_git_text_row_failure(vec![None]);
    expect_git_text_row_failure(vec![None, Some("later".to_owned()), None]);
    expect_git_text_row_failure(vec![Some("first".to_owned()), None, Some("later".to_owned())]);
    expect_git_text_row_failure(vec![Some("first".to_owned()), Some("second".to_owned()), None]);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_inventory_keeps_entry_order_and_repeated_paths() {
    proof {
        registry_fixture_paths();
    }
    let rows = [Some("z"), Some("a//./"), Some("z"), Some("目录/é")];
    match policy::collect_registry_paths("", &rows) {
        Ok(paths) => {
            expect_status_true(paths.len() == 5);
            expect_status_text(paths[0].as_str(), "");
            expect_status_text(paths[1].as_str(), "z");
            expect_status_text(paths[2].as_str(), "a//./");
            expect_status_text(paths[3].as_str(), "z");
            expect_status_text(paths[4].as_str(), "目录/é");
        },
        Err(_) => { panic!(); },
    }
    let rows = [Some("a"); 4];
    match policy::collect_registry_paths("../entry\0", &rows) {
        Ok(paths) => {
            expect_status_true(paths.len() == 5);
            expect_status_text(paths[0].as_str(), "../entry\0");
        },
        Err(_) => { panic!(); },
    }
}

proof fn registry_fixture_paths()
    ensures policy::paths::relative_path("a".spec_bytes()),
        policy::paths::relative_path("z".spec_bytes()),
        policy::paths::relative_path("a//./".spec_bytes()),
        policy::paths::relative_path("目录/é".spec_bytes()),
{
    reveal_strlit("a"); reveal_strlit("z"); reveal_strlit("a//./");
    broadcast use vstd::string::is_ascii_spec_bytes;
    assert(vstd::string::is_ascii("a") && vstd::string::is_ascii("z")
        && vstd::string::is_ascii("a//./"));
    reveal_strlit("目录/é");
    assert("目录/é"@ =~= seq!['目', '录', '/', 'é']);
    assert('目' as u32 == 30446 && '录' as u32 == 24405
        && 'é' as u32 == 233 && '/' as u32 == 47);
    assert(vstd::utf8::encode_scalar(30446) == seq![231u8, 155, 174]) by (compute);
    assert(vstd::utf8::encode_scalar(24405) == seq![229u8, 189, 149]) by (compute);
    assert(vstd::utf8::encode_scalar(233) == seq![195u8, 169]) by (compute);
    assert(vstd::utf8::encode_scalar(47) == seq![47u8]) by (compute);
    reveal_with_fuel(vstd::utf8::encode_utf8, 5);
    assert("目录/é".spec_bytes() =~= seq![231u8, 155, 174, 229, 189, 149, 47, 195, 169]);
}

proof fn registry_error_is_first(error: &policy::RegistryPathError, rows: Seq<Option<&str>>, first: int)
    requires rows.len() == 4, 0 <= first < 4,
        !policy::registry_path_valid(rows[first]),
        forall|j: int| 0 <= j < first ==> policy::registry_path_valid(rows[j]),
        exists|i: int| 0 <= i < 4
            && (forall|j: int| 0 <= j < i ==> policy::registry_path_valid(rows[j]))
            && policy::registry_error_at(error, i, rows[i]),
    ensures policy::registry_error_at(error, first, rows[first]),
{
    let found = choose|i: int| 0 <= i < 4
        && (forall|j: int| 0 <= j < i ==> policy::registry_path_valid(rows[j]))
        && policy::registry_error_at(error, i, rows[i]);
    assert(!policy::registry_path_valid(rows[found]));
    if found < first { assert(policy::registry_path_valid(rows[found])); }
    if first < found { assert(policy::registry_path_valid(rows[first])); }
    assert(found == first);
}

fn expect_missing_registry(rows: [Option<&str>; 4], first: usize, expected: &str)
    requires first < 4, rows@[first as int].is_none(),
        forall|j: int| 0 <= j < first ==> policy::registry_path_valid(rows@[j]),
        policy::registry_missing_message(first as int) == expected@,
{
    match policy::collect_registry_paths("entry", &rows) {
        Err(error) => {
            proof { registry_error_is_first(&error, rows@, first as int); }
            match error {
                policy::RegistryPathError::Missing { message } => {
                    expect_status_text(message, expected);
                },
                _ => { panic!(); },
            }
        },
        Ok(_) => { panic!(); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_inventory_reports_first_missing_field_in_fixed_order() {
    proof { registry_fixture_paths(); }
    expect_missing_registry([None, Some("../bad"), None, None], 0, "missing registry path judges");
    expect_missing_registry([Some("a"), None, Some("/bad"), None], 1, "missing registry path projects");
    expect_missing_registry([Some("a"), Some("a"), None, Some("")], 2, "missing registry path filemap");
    expect_missing_registry([Some("a"), Some("a"), Some("a"), None], 3, "missing registry path workflow");
}

fn expect_invalid_registry(path: &str)
    requires !policy::paths::relative_path(path.spec_bytes()),
{
    proof { registry_fixture_paths(); }
    let rows = [Some("a"), Some(path), None, Some("../later")];
    match policy::collect_registry_paths("entry", &rows) {
        Err(error) => {
            proof { registry_error_is_first(&error, rows@, 1); }
            match error {
                policy::RegistryPathError::Invalid { path: actual } => {
                    expect_status_text(actual, path);
                },
                _ => { panic!(); },
            }
        },
        _ => { panic!(); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_inventory_rejects_invalid_path_before_later_missing_field() {
    proof {
        reveal_strlit(""); reveal_strlit("/a"); reveal_strlit("./a"); reveal_strlit("a/../b");
        reveal_strlit("a\0b"); reveal_strlit("a\nb"); reveal_strlit("a\rb"); reveal_strlit("a\\b");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("") && vstd::string::is_ascii("/a")
            && vstd::string::is_ascii("./a") && vstd::string::is_ascii("a/../b")
            && vstd::string::is_ascii("a\0b") && vstd::string::is_ascii("a\nb")
            && vstd::string::is_ascii("a\rb") && vstd::string::is_ascii("a\\b"));
        assert(policy::paths::parent_component_at("a/../b".spec_bytes(), 2));
        assert("a/../b".spec_bytes()[2] == 46);
        assert("a\0b".spec_bytes()[1] == 0);
        assert("a\nb".spec_bytes()[1] == 10);
        assert("a\rb".spec_bytes()[1] == 13);
        assert("a\\b".spec_bytes()[1] == 92);
    }
    expect_invalid_registry("");
    expect_invalid_registry("/a");
    expect_invalid_registry("./a");
    expect_invalid_registry("a/../b");
    expect_invalid_registry("a\0b");
    expect_invalid_registry("a\nb");
    expect_invalid_registry("a\rb");
    expect_invalid_registry("a\\b");
}

fn expect_relative_admission(path: &str, valid: bool)
    requires valid == policy::paths::relative_path(path.spec_bytes()),
{
    match policy::admit_relative_path(path) {
        Ok(()) => { expect_status_true(valid); },
        Err(actual) => {
            expect_status_true(!valid);
            expect_status_text(actual, path);
        },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn relative_path_results_and_registry_renderer_keep_complete_text() {
    proof {
        registry_fixture_paths();
        reveal_strlit(""); reveal_strlit("./a"); reveal_strlit("a/../b");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii("") && vstd::string::is_ascii("./a")
            && vstd::string::is_ascii("a/../b"));
        assert(policy::paths::parent_component_at("a/../b".spec_bytes(), 2));
        assert("a/../b".spec_bytes()[2] == 46);
    }
    expect_relative_admission("a//./", true);
    expect_relative_admission("目录/é", true);
    expect_relative_admission("", false);
    expect_relative_admission("./a", false);
    expect_relative_admission("a/../b", false);
    let invalid = policy::RegistryPathError::Invalid { path: "../目录\0\n" };
    let message = invalid.render(|path: &str| -> (out: String)
        ensures out@ == path@,
    { path.to_owned() });
    expect_status_text(message.as_str(), "../目录\0\n");
    let missing = policy::RegistryPathError::Missing { message: "missing registry path filemap" };
    let message = missing.render(|path: &str| -> (out: String)
        ensures out@ == path@,
    { path.to_owned() });
    expect_status_text(message.as_str(), "missing registry path filemap");
}

spec fn registry_decode_model(bytes: Seq<u8>) -> Result<u64, Seq<char>> {
    if bytes.len() == 0 { Err("空输入\0\n"@) }
    else if bytes[0] == 255 { Err("解码失败：é\0\n"@) }
    else { Ok(bytes[0] as u64) }
}

fn decode_registry_fixture(bytes: &[u8]) -> (out: Result<u64, String>)
    ensures policy::registry_decoded_view(out) == registry_decode_model(bytes@),
{
    if bytes.len() == 0 { Err("空输入\0\n".to_owned()) }
    else if bytes[0] == 255 { Err("解码失败：é\0\n".to_owned()) }
    else { Ok(bytes[0] as u64) }
}

fn never_decode_registry(bytes: &[u8]) -> (out: Result<u64, String>)
    requires false,
    ensures false,
{
    panic!();
}

// 同一被测函数；只有 Verus 调用携带不会进入普通 Rust 的证明模型。
fn registry_fixture_batch<P>(
    expected: &[String], originals: Vec<(String, Vec<u8>)>,
    bytes: std::collections::BTreeMap<String, Vec<u8>>,
    values: std::collections::BTreeMap<String, u64>, decode: P,
) -> (out: Result<(std::collections::BTreeMap<String, Vec<u8>>,
    std::collections::BTreeMap<String, u64>), String>)
    where P: Fn(&[u8]) -> Result<u64, String>,
    requires vstd::laws_cmp::obeys_cmp::<String>(),
        btree_map_inv(&bytes), btree_map_inv(&values),
        forall|i: int, raw: &[u8]| 0 <= i < originals.len()
            && policy::registry_batch_prefix(expected@, originals@, |raw: Seq<u8>| registry_decode_model(raw), i)
            && expected@[i]@ == originals@[i].0@ && raw@ == originals@[i].1@
            ==> decode.requires((raw,)),
        forall|raw: &[u8], result: Result<u64, String>|
            decode.requires((raw,)) && decode.ensures((raw,), result)
            ==> policy::registry_decoded_view(result) == registry_decode_model(raw@),
    ensures out matches Ok((bs, vs)) ==> btree_map_inv(&bs) && btree_map_inv(&vs),
        policy::registry_batch_view(out) == policy::registry_batch_spec(
        expected@, originals@, bytes@, values@, |raw: Seq<u8>| registry_decode_model(raw)),
{
    #[cfg(verus_keep_ghost)]
    let out = policy::registry_parse_batch(expected, originals, bytes, values, decode,
        Ghost(|raw: Seq<u8>| registry_decode_model(raw)));
    #[cfg(not(verus_keep_ghost))]
    let out = policy::registry_parse_batch(expected, originals, bytes, values, decode);
    out
}

fn expect_registry_batch_error(
    actual: Result<(std::collections::BTreeMap<String, Vec<u8>>,
        std::collections::BTreeMap<String, u64>), String>, expected: &str,
)
    requires actual matches Err(message) && message@ == expected@,
{
    match actual {
        Err(message) => { expect_status_text(message.as_str(), expected); },
        Ok(_) => { panic!(); },
    }
}

fn expect_registry_pair(
    bytes: &std::collections::BTreeMap<String, Vec<u8>>,
    values: &std::collections::BTreeMap<String, u64>,
    key: &String, original: &[u8], value: u64,
)
    requires vstd::laws_cmp::obeys_cmp::<String>(),
        btree_map_inv(bytes), btree_map_inv(values),
        bytes@.contains_key(*key), bytes@[*key]@ == original@,
        values@.contains_key(*key), values@[*key] == value,
{
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    match bytes.get(key) {
        Some(actual) => { expect_status_true(scope_text::equal_bytes(actual.as_slice(), original)); },
        None => { panic!(); },
    }
    match values.get(key) {
        Some(actual) => { expect_status_true(*actual == value); },
        None => { panic!(); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_parse_batch_empty_preserves_both_existing_maps()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    let key = "已有/é\0\n".to_owned();
    let mut bytes = std::collections::BTreeMap::new();
    let mut values = std::collections::BTreeMap::new();
    bytes.insert(key.clone(), vec![0u8, 255, 10]);
    values.insert(key.clone(), u64::MAX);
    let result = registry_fixture_batch(&[], Vec::new(), bytes, values,
        never_decode_registry);
    match result {
        Ok((bytes, values)) => {
            expect_status_true(bytes.len() == 1 && values.len() == 1);
            expect_registry_pair(&bytes, &values, &key, &[0u8, 255, 10], u64::MAX);
        },
        Err(_) => { panic!(); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_parse_batch_missing_rows_rejects_before_decoding()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    let expected = vec!["a".to_owned()];
    let result = registry_fixture_batch(&expected, Vec::new(),
        std::collections::BTreeMap::new(), std::collections::BTreeMap::new(),
        never_decode_registry);
    expect_registry_batch_error(result, "registry acquisition count mismatch");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_parse_batch_extra_rows_rejects_before_path_or_decode()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    let originals = vec![("unexpected".to_owned(), Vec::new())];
    let result = registry_fixture_batch(&[], originals,
        std::collections::BTreeMap::new(), std::collections::BTreeMap::new(),
        never_decode_registry);
    expect_registry_batch_error(result, "registry acquisition count mismatch");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_parse_batch_wrong_path_rejects_before_current_decode()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    proof {
        reveal_strlit("a"); reveal_strlit("a\0");
        assert("a"@.len() != "a\0"@.len());
    }
    let expected = vec!["a".to_owned()];
    let originals = vec![("a\0".to_owned(), Vec::new())];
    let result = registry_fixture_batch(&expected, originals,
        std::collections::BTreeMap::new(), std::collections::BTreeMap::new(),
        never_decode_registry);
    expect_registry_batch_error(result, "registry acquisition path mismatch");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_parse_batch_preserves_complete_empty_decode_error()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    let key = "".to_owned();
    let expected = vec![key.clone()];
    let originals = vec![(key, Vec::new())];
    let result = registry_fixture_batch(&expected, originals,
        std::collections::BTreeMap::new(), std::collections::BTreeMap::new(),
        decode_registry_fixture);
    expect_registry_batch_error(result, "空输入\0\n");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_parse_batch_decode_error_precedes_later_wrong_path()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    let key = "first".to_owned();
    let expected = vec![key.clone(), "later".to_owned()];
    let originals = vec![(key, vec![255u8, 0, 10]), ("wrong".to_owned(), Vec::new())];
    let result = registry_fixture_batch(&expected, originals,
        std::collections::BTreeMap::new(), std::collections::BTreeMap::new(),
        decode_registry_fixture);
    expect_registry_batch_error(result, "解码失败：é\0\n");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_parse_batch_path_error_after_success_precedes_decode_error()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    proof {
        reveal_strlit("a"); reveal_strlit("A");
        assert("a"@[0] != "A"@[0]);
        reveal_with_fuel(policy::registry_batch_fold, 3);
    }
    let first = "first".to_owned();
    let expected = vec![first.clone(), "a".to_owned()];
    let originals = vec![(first, vec![1u8]), ("A".to_owned(), vec![255u8])];
    let result = registry_fixture_batch(&expected, originals,
        std::collections::BTreeMap::new(), std::collections::BTreeMap::new(),
        decode_registry_fixture);
    expect_registry_batch_error(result, "registry acquisition path mismatch");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_parse_batch_success_preserves_full_bytes_and_unrelated_entries()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    proof {
        reveal_strlit("entry"); reveal_strlit("../目录/é\0\n");
        assert("entry"@.len() != "../目录/é\0\n"@.len());
        reveal_with_fuel(policy::registry_batch_fold, 3);
    }
    let old = "entry".to_owned();
    let key = "../目录/é\0\n".to_owned();
    let mut bytes = std::collections::BTreeMap::new();
    let mut values = std::collections::BTreeMap::new();
    bytes.insert(old.clone(), vec![9u8]);
    values.insert(old.clone(), u64::MAX);
    let expected = vec![key.clone()];
    let originals = vec![(key.clone(), vec![0u8, 255, 10, 13, 254])];
    let result = registry_fixture_batch(&expected, originals, bytes, values,
        decode_registry_fixture);
    match result {
        Ok((bytes, values)) => {
            expect_status_true(bytes.len() == 2 && values.len() == 2);
            expect_registry_pair(&bytes, &values, &old, &[9u8], u64::MAX);
            expect_registry_pair(&bytes, &values, &key, &[0u8, 255, 10, 13, 254], 0);
        },
        Err(_) => { panic!(); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_parse_batch_duplicate_keys_replace_both_maps_in_order()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    proof { reveal_with_fuel(policy::registry_batch_fold, 4); }
    let key = "same".to_owned();
    let mut bytes = std::collections::BTreeMap::new();
    let mut values = std::collections::BTreeMap::new();
    bytes.insert(key.clone(), vec![3u8]);
    values.insert(key.clone(), 3);
    let expected = vec![key.clone(), key.clone()];
    let originals = vec![(key.clone(), vec![4u8, 0]), (key.clone(), vec![254u8, 255, 0])];
    let result = registry_fixture_batch(&expected, originals, bytes, values,
        decode_registry_fixture);
    match result {
        Ok((bytes, values)) => {
            expect_status_true(bytes.len() == 1 && values.len() == 1);
            expect_registry_pair(&bytes, &values, &key, &[254u8, 255, 0], 254);
        },
        Err(_) => { panic!(); },
    }
}

spec fn registry_sequence_original(out: Result<Vec<u8>, String>) -> Result<Seq<u8>, Seq<char>> {
    match out { Ok(raw) => Ok(raw@), Err(error) => Err(error@) }
}

spec fn registry_sequence_read_model(state: u8, path: Seq<char>) -> Result<Seq<u8>, Seq<char>> {
    if state == 255 { Err("unexpected extra read"@) }
    else if path == "read-error"@ { Err("读取失败：é\0\n"@) }
    else if path == "empty"@ { Ok(Seq::empty()) }
    else if path == "decode-error"@ { Ok(seq![255u8, 0, 10]) }
    else if state == 0 { Ok(seq![1u8, 0, 255]) }
    else { Ok(seq![2u8, 255, 0]) }
}

fn registry_sequence_read(state: u8, path: &str) -> (out: (u8, Result<Vec<u8>, String>))
    ensures out.0 as int == if state == 255 { 255 } else { state as int + 1 },
        registry_sequence_original(out.1) == registry_sequence_read_model(state, path@),
{
    if state == 255 { return (state, Err("unexpected extra read".to_owned())); }
    let next = state + 1;
    if scope_text::equal_text(path, "read-error") { (next, Err("读取失败：é\0\n".to_owned())) }
    else if scope_text::equal_text(path, "empty") { (next, Ok(Vec::new())) }
    else if scope_text::equal_text(path, "decode-error") { (next, Ok(vec![255u8, 0, 10])) }
    else if state == 0 { (next, Ok(vec![1u8, 0, 255])) }
    else { (next, Ok(vec![2u8, 255, 0])) }
}

spec fn registry_sequence_bytes(bytes: Map<String, Vec<u8>>) -> Map<String, Seq<u8>> {
    Map::new(bytes.dom(), |key: String| bytes[key]@)
}

spec fn registry_sequence_view(out: (u8, Result<(std::collections::BTreeMap<String, Vec<u8>>,
    std::collections::BTreeMap<String, u64>), String>))
    -> (u8, Result<(Map<String, Seq<u8>>, Map<String, u64>), Seq<char>>)
{
    (out.0, match out.1 {
        Ok((bytes, values)) => Ok((registry_sequence_bytes(bytes@), values@)),
        Err(error) => Err(error@),
    })
}

// 独立读取器和解析器的参考结果；具体用例另外断言完整错误、读取次数和两个 map。
spec fn registry_sequence_expected(paths: Seq<String>, at: int,
    bytes: Map<String, Seq<u8>>, values: Map<String, u64>)
    -> (u8, Result<(Map<String, Seq<u8>>, Map<String, u64>), Seq<char>>)
    recommends 0 <= at <= paths.len() <= 3,
    decreases paths.len() - at,
{
    if at >= paths.len() { (at as u8, Ok((bytes, values))) }
    else {
        match registry_sequence_read_model(at as u8, paths[at]@) {
            Err(error) => ((at + 1) as u8, Err(error)),
            Ok(raw) => match registry_decode_model(raw) {
                Err(error) => ((at + 1) as u8, Err(error)),
                Ok(value) => registry_sequence_expected(paths, at + 1,
                    bytes.insert(policy::registry_stored_key(bytes.dom(), paths[at]), raw),
                    values.insert(policy::registry_stored_key(values.dom(), paths[at]), value)),
            },
        }
    }
}

proof fn registry_sequence_bytes_insert(bytes: Map<String, Vec<u8>>, key: String, raw: Vec<u8>)
    ensures registry_sequence_bytes(bytes.insert(key, raw))
        == registry_sequence_bytes(bytes).insert(key, raw@),
{
    assert(registry_sequence_bytes(bytes.insert(key, raw))
        =~= registry_sequence_bytes(bytes).insert(key, raw@));
}

proof fn registry_sequence_bytes_facts(bytes: Map<String, Vec<u8>>)
    ensures registry_sequence_bytes(bytes).dom() == bytes.dom(),
        forall|key: String| #[trigger] bytes.contains_key(key)
            ==> registry_sequence_bytes(bytes)[key] == bytes[key]@,
{
    assert(registry_sequence_bytes(bytes).dom() =~= bytes.dom());
}

proof fn registry_sequence_fixture_step(paths: Seq<String>,
    before: (u8, Map<String, Vec<u8>>, Map<String, u64>),
    after: (u8, Map<String, Vec<u8>>, Map<String, u64>))
    requires before.0 < paths.len() <= 3,
        policy::registry_read_sequence_step(before, after, paths[before.0 as int],
            registry_sequence_read, decode_registry_fixture),
    ensures after.0 as int == before.0 as int + 1,
        registry_sequence_expected(paths, before.0 as int, registry_sequence_bytes(before.1), before.2)
            == registry_sequence_expected(paths, after.0 as int, registry_sequence_bytes(after.1), after.2),
{
    reveal(policy::registry_read_sequence_step);
    let (path, raw, input, value) = choose|path: &str, raw: Vec<u8>, input: &[u8], value: u64|
        path@ == paths[before.0 as int]@ && input@ == raw@
        && registry_sequence_read.ensures((before.0, path), (after.0, Ok::<Vec<u8>, String>(raw)))
        && decode_registry_fixture.ensures((input,), Ok::<u64, String>(value))
        && after.1 == before.1.insert(policy::registry_stored_key(before.1.dom(), paths[before.0 as int]), raw)
        && after.2 == before.2.insert(policy::registry_stored_key(before.2.dom(), paths[before.0 as int]), value);
    registry_sequence_bytes_facts(before.1);
    registry_sequence_bytes_insert(before.1, policy::registry_stored_key(before.1.dom(), paths[before.0 as int]), raw);
    reveal_with_fuel(registry_sequence_expected, 1);
}

proof fn registry_sequence_fixture_prefix(paths: Seq<String>,
    states: Seq<(u8, Map<String, Vec<u8>>, Map<String, u64>)>,
    initial: (u8, Map<String, Vec<u8>>, Map<String, u64>), at: int)
    requires initial.0 == 0, paths.len() <= 3, 0 <= at < states.len(),
        policy::registry_read_sequence_prefix(states, initial, paths,
            registry_sequence_read, decode_registry_fixture),
    ensures states[at].0 as int == at,
        registry_sequence_expected(paths, 0, registry_sequence_bytes(initial.1), initial.2)
            == registry_sequence_expected(paths, at, registry_sequence_bytes(states[at].1), states[at].2),
    decreases at,
{
    if at > 0 {
        registry_sequence_fixture_prefix(paths, states, initial, at - 1);
        assert(policy::registry_read_sequence_step(states[at - 1], states[at], paths[at - 1],
            registry_sequence_read, decode_registry_fixture));
        registry_sequence_fixture_step(paths, states[at - 1], states[at]);
    }
}

proof fn registry_sequence_fixture_result(paths: Seq<String>,
    bytes: Map<String, Vec<u8>>, values: Map<String, u64>,
    out: (u8, Result<(std::collections::BTreeMap<String, Vec<u8>>,
        std::collections::BTreeMap<String, u64>), String>))
    requires paths.len() <= 3,
        policy::registry_read_sequence_result((0u8, bytes, values), paths,
            registry_sequence_read, decode_registry_fixture, out),
    ensures registry_sequence_view(out)
        == registry_sequence_expected(paths, 0, registry_sequence_bytes(bytes), values),
{
    let initial = (0u8, bytes, values);
    let states = choose|states: Seq<(u8, Map<String, Vec<u8>>, Map<String, u64>)>|
        policy::registry_read_sequence_prefix(states, initial, paths,
            registry_sequence_read, decode_registry_fixture)
        && policy::registry_read_sequence_terminal(states.last(), states.len() - 1, paths,
            registry_sequence_read, decode_registry_fixture, out);
    registry_sequence_fixture_prefix(paths, states, initial, states.len() - 1);
    let at = states.len() - 1;
    let before = states.last();
    reveal(policy::registry_read_sequence_terminal);
    reveal_with_fuel(registry_sequence_expected, 1);
    match out.1 {
        Ok(_) => {},
        Err(error) => {
            let (path, observation) = choose|path: &str, observation: (u8, Result<Vec<u8>, String>)|
                path@ == paths[at]@
                && registry_sequence_read.ensures((before.0, path), observation)
                && out.0 == observation.0
                && match observation.1 {
                    Err(original) => error@ == original@,
                    Ok(raw) => exists|input: &[u8]| input@ == raw@
                        && decode_registry_fixture.ensures((input,), Err::<u64, String>(error)),
                };
            match observation.1 {
                Err(_) => {},
                Ok(raw) => {
                    let input = choose|input: &[u8]| input@ == raw@
                        && decode_registry_fixture.ensures((input,), Err::<u64, String>(error));
                },
            }
        },
    }
}

proof fn registry_sequence_fixture_texts()
    ensures "read-error"@.len() == 10, "empty"@.len() == 5, "decode-error"@.len() == 12,
        "first"@.len() == 5, "first"@ != "empty"@,
        "later"@.len() == 5, "later"@ != "empty"@, "same"@.len() == 4,
        "旧/é"@.len() == 3, "../目录/é\0\n"@.len() == 9,
{
    reveal_strlit("read-error"); reveal_strlit("empty"); reveal_strlit("decode-error");
    reveal_strlit("first"); reveal_strlit("later"); reveal_strlit("same");
    reveal_strlit("旧/é"); reveal_strlit("../目录/é\0\n");
    assert("first"@[0] != "empty"@[0]);
    assert("later"@[0] != "empty"@[0]);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_read_sequence_empty_keeps_initial_maps_and_reader()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    let key = "旧/é".to_owned();
    let mut bytes = std::collections::BTreeMap::new();
    let mut values = std::collections::BTreeMap::new();
    bytes.insert(key.clone(), vec![255u8, 0, 10]);
    values.insert(key.clone(), u64::MAX);
    let ghost initial = (bytes@, values@);
    let out = policy::registry_read_sequence(Vec::new(), 0u8, bytes, values,
        registry_sequence_read, decode_registry_fixture);
    proof { registry_sequence_fixture_result(Seq::empty(), initial.0, initial.1, out); }
    expect_status_true(out.0 == 0);
    match out.1 {
        Ok((bytes, values)) => {
            expect_status_true(bytes.len() == 1 && values.len() == 1);
            expect_registry_pair(&bytes, &values, &key, &[255u8, 0, 10], u64::MAX);
        },
        Err(_) => { panic!(); },
    }
}

fn expect_registry_sequence_fixture_error(paths: Vec<String>, count: u8, expected: &str)
    requires vstd::laws_cmp::obeys_cmp::<String>(), paths.len() <= 3,
        registry_sequence_expected(paths@, 0, Map::empty(), Map::empty())
            == (count, Err::<(Map<String, Seq<u8>>, Map<String, u64>), Seq<char>>(expected@)),
{
    let ghost requested = paths@;
    let out = policy::registry_read_sequence(paths, 0u8,
        std::collections::BTreeMap::new(), std::collections::BTreeMap::new(),
        registry_sequence_read, decode_registry_fixture);
    proof {
        assert(registry_sequence_bytes(Map::<String, Vec<u8>>::empty())
            =~= Map::<String, Seq<u8>>::empty());
        registry_sequence_fixture_result(requested, Map::empty(), Map::empty(), out);
    }
    expect_status_true(out.0 == count);
    expect_registry_batch_error(out.1, expected);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_read_sequence_first_read_error_stops_before_parse_or_later_read()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    proof { registry_sequence_fixture_texts(); reveal_with_fuel(registry_sequence_expected, 4); }
    expect_registry_sequence_fixture_error(vec!["read-error".to_owned(), "decode-error".to_owned()],
        1, "读取失败：é\0\n");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_read_sequence_empty_decode_error_stops_before_later_read()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    proof { registry_sequence_fixture_texts(); reveal_with_fuel(registry_sequence_expected, 4); }
    expect_registry_sequence_fixture_error(vec!["empty".to_owned(), "read-error".to_owned()],
        1, "空输入\0\n");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_read_sequence_decode_error_wins_over_later_read_error()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    proof { registry_sequence_fixture_texts(); reveal_with_fuel(registry_sequence_expected, 4); }
    expect_registry_sequence_fixture_error(vec!["decode-error".to_owned(), "read-error".to_owned()],
        1, "解码失败：é\0\n");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_read_sequence_read_error_after_success_discards_partial_maps()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    proof { registry_sequence_fixture_texts(); reveal_with_fuel(registry_sequence_expected, 4); }
    expect_registry_sequence_fixture_error(vec!["first".to_owned(), "read-error".to_owned(), "later".to_owned()],
        2, "读取失败：é\0\n");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_read_sequence_decode_error_after_success_discards_partial_maps()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    proof { registry_sequence_fixture_texts(); reveal_with_fuel(registry_sequence_expected, 4); }
    expect_registry_sequence_fixture_error(vec!["first".to_owned(), "decode-error".to_owned(), "later".to_owned()],
        2, "解码失败：é\0\n");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_read_sequence_preserves_original_bytes_and_unrelated_entries()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    proof { registry_sequence_fixture_texts(); reveal_with_fuel(registry_sequence_expected, 4); }
    let old = "旧/é".to_owned();
    let key = "../目录/é\0\n".to_owned();
    let mut bytes = std::collections::BTreeMap::new();
    let mut values = std::collections::BTreeMap::new();
    bytes.insert(old.clone(), vec![9u8]);
    values.insert(old.clone(), u64::MAX);
    let paths = vec![key.clone()];
    let ghost initial = (paths@, bytes@, values@);
    let out = policy::registry_read_sequence(paths, 0u8, bytes, values,
        registry_sequence_read, decode_registry_fixture);
    proof { registry_sequence_fixture_result(initial.0, initial.1, initial.2, out); }
    expect_status_true(out.0 == 1);
    match out.1 {
        Ok((bytes, values)) => {
            proof {
                registry_sequence_bytes_facts(initial.1);
                registry_sequence_bytes_facts(bytes@);
                assert(registry_sequence_bytes(bytes@)[old] == seq![9u8]);
                assert(bytes@[old]@ =~= seq![9u8]);
            }
            expect_status_true(bytes.len() == 2 && values.len() == 2);
            let old_original = [9u8];
            proof {
                assert(registry_sequence_bytes(bytes@)[old] == seq![9u8]);
                assert(bytes@[old]@ =~= old_original@);
            }
            expect_registry_pair(&bytes, &values, &old, &old_original, u64::MAX);
            let original = [1u8, 0, 255];
            proof {
                assert(registry_sequence_bytes(bytes@)[key] == seq![1u8, 0, 255]);
                assert(bytes@[key]@ =~= original@);
            }
            expect_registry_pair(&bytes, &values, &key, &original, 1);
        },
        Err(_) => { panic!(); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_read_sequence_duplicate_keys_replace_both_maps_in_order()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    proof { registry_sequence_fixture_texts(); reveal_with_fuel(registry_sequence_expected, 4); }
    let key = "same".to_owned();
    let paths = vec![key.clone(), key.clone()];
    let ghost requested = paths@;
    let out = policy::registry_read_sequence(paths, 0u8,
        std::collections::BTreeMap::new(), std::collections::BTreeMap::new(),
        registry_sequence_read, decode_registry_fixture);
    proof {
        assert(registry_sequence_bytes(Map::<String, Vec<u8>>::empty())
            =~= Map::<String, Seq<u8>>::empty());
        registry_sequence_fixture_result(requested, Map::empty(), Map::empty(), out);
    }
    expect_status_true(out.0 == 2);
    match out.1 {
        Ok((bytes, values)) => {
            proof { registry_sequence_bytes_facts(bytes@); }
            expect_status_true(bytes.len() == 1 && values.len() == 1);
            let original = [2u8, 255, 0];
            proof {
                assert(registry_sequence_bytes(bytes@)[key] == seq![2u8, 255, 0]);
                assert(bytes@[key]@ =~= original@);
            }
            expect_registry_pair(&bytes, &values, &key, &original, 2);
        },
        Err(_) => { panic!(); },
    }
}

fn expect_single_registry_blob(path: &str, bytes: Vec<u8>, expected: Vec<u8>)
    requires bytes@ == expected@,
{
    let rows = vec![(path.to_owned(), bytes)];
    match policy::single_registry_blob(path, rows) {
        Ok(actual) => {
            expect_status_true(scope_text::equal_bytes(actual.as_slice(), expected.as_slice()));
        },
        Err(_) => { panic!(); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_single_acquisition_keeps_full_path_and_original_bytes() {
    expect_single_registry_blob("", Vec::new(), Vec::new());
    expect_single_registry_blob("目录/é\0\n", vec![255u8, 0, 10, 13, 254], vec![255u8, 0, 10, 13, 254]);
    expect_single_registry_blob("../entry", vec![0u8], vec![0u8]);
}

fn expect_registry_blob_rejected(expected: &str, rows: Vec<(String, Vec<u8>)>)
    requires rows.len() != 1 || rows@[0].0@ != expected@,
{
    match policy::single_registry_blob(expected, rows) {
        Ok(_) => { panic!(); },
        Err(message) => { expect_status_text(message.as_str(), "registry acquisition path mismatch"); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_single_acquisition_rejects_missing_extra_and_wrong_paths() {
    proof {
        reveal_strlit("a"); reveal_strlit("a/"); reveal_strlit("A"); reveal_strlit("a\0");
        assert("a"@.len() != "a/"@.len() && "a"@.len() != "a\0"@.len());
        assert("a"@[0] != "A"@[0]);
    }
    expect_registry_blob_rejected("a", Vec::new());
    expect_registry_blob_rejected("a", vec![("a".to_owned(), vec![1u8]), ("a".to_owned(), vec![2u8])]);
    expect_registry_blob_rejected("a", vec![("a/".to_owned(), vec![1u8])]);
    expect_registry_blob_rejected("a", vec![("A".to_owned(), vec![1u8])]);
    expect_registry_blob_rejected("a", vec![("a\0".to_owned(), vec![1u8])]);
}

fn expect_registry_count(expected: usize, observed: usize, accepted: bool)
    requires accepted == (expected == observed),
{
    match policy::registry_acquisition_count(expected, observed) {
        Ok(()) => { expect_status_true(accepted); },
        Err(message) => {
            expect_status_true(!accepted);
            expect_status_text(message.as_str(), "registry acquisition count mismatch");
        },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_batch_count_accepts_empty_exact_and_integer_boundary_only() {
    expect_registry_count(0, 0, true);
    expect_registry_count(1, 1, true);
    expect_registry_count(5, 5, true);
    expect_registry_count(usize::MAX, usize::MAX, true);
    expect_registry_count(0, 1, false);
    expect_registry_count(1, 0, false);
    expect_registry_count(5, 4, false);
    expect_registry_count(5, 6, false);
    expect_registry_count(usize::MAX, usize::MAX - 1, false);
}

fn expect_registry_same_path(path: &str) {
    match policy::registry_acquisition_path(path, path) {
        Ok(()) => {},
        Err(_) => { panic!(); },
    }
}

fn expect_registry_wrong_path(expected: &str, observed: &str)
    requires expected@ != observed@,
{
    match policy::registry_acquisition_path(expected, observed) {
        Ok(()) => { panic!(); },
        Err(message) => { expect_status_text(message.as_str(), "registry acquisition path mismatch"); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_batch_path_keeps_full_text_without_normalization_or_path_admission() {
    proof {
        reveal_strlit("a"); reveal_strlit("a/"); reveal_strlit("A");
        reveal_strlit("a//b"); reveal_strlit("a/b"); reveal_strlit("a\0");
        reveal_strlit("é"); reveal_strlit("e\u{301}");
        assert("a"@.len() != "a/"@.len() && "a"@.len() != "a\0"@.len());
        assert("a"@[0] != "A"@[0]);
        assert("a//b"@.len() != "a/b"@.len());
        assert("é"@.len() != "e\u{301}"@.len());
    }
    expect_registry_same_path("");
    expect_registry_same_path("目录/é\0\n");
    expect_registry_same_path("../entry");
    expect_registry_wrong_path("a", "a/");
    expect_registry_wrong_path("a", "A");
    expect_registry_wrong_path("a//b", "a/b");
    expect_registry_wrong_path("a", "a\0");
    expect_registry_wrong_path("é", "e\u{301}");
}

fn expect_pending_paths(paths: Vec<String>, entry: &str, effective: &str, expected: Vec<String>)
    requires
        policy::registry_pending_prefix(paths@.map_values(|p: String| p@), paths@.len() as int,
            entry@, effective@) == expected@.map_values(|p: String| p@),
{
    let actual = policy::pending_registry_paths(paths, entry, effective);
    let ghost actual_text = actual@.map_values(|p: String| p@);
    let ghost expected_text = expected@.map_values(|p: String| p@);
    assert(actual_text.len() == actual.len() && expected_text.len() == expected.len());
    expect_status_true(actual.len() == expected.len());
    let mut i = 0usize;
    while i < expected.len()
        invariant
            i <= expected.len(), actual.len() == expected.len(),
            actual_text == expected_text,
            actual_text == actual@.map_values(|p: String| p@),
            expected_text == expected@.map_values(|p: String| p@),
        decreases expected.len() - i,
    {
        assert(actual_text[i as int] == actual@[i as int]@);
        assert(expected_text[i as int] == expected@[i as int]@);
        expect_status_text(actual[i].as_str(), expected[i].as_str());
        i += 1;
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_pending_keeps_first_unread_path_in_request_order() {
    let paths = vec!["entry".to_owned(), "z".to_owned(), "effective".to_owned(),
        "a".to_owned(), "z".to_owned()];
    let expected = vec!["z".to_owned(), "a".to_owned()];
    assert(policy::registry_pending_prefix(paths@.map_values(|p: String| p@), paths@.len() as int,
        "entry"@, "effective"@) == expected@.map_values(|p: String| p@)) by {
        reveal_with_fuel(policy::registry_pending_prefix, 6);
        reveal_strlit("entry"); reveal_strlit("effective"); reveal_strlit("z"); reveal_strlit("a");
        let input = paths@.map_values(|p: String| p@);
        assert(input.len() == 5);
        assert(input =~= seq!["entry"@, "z"@, "effective"@, "a"@, "z"@]);
        let a = policy::registry_pending_prefix(input, 1, "entry"@, "effective"@);
        let b = policy::registry_pending_prefix(input, 2, "entry"@, "effective"@);
        let c = policy::registry_pending_prefix(input, 3, "entry"@, "effective"@);
        let d = policy::registry_pending_prefix(input, 4, "entry"@, "effective"@);
        assert("z"@.len() == 1 && "entry"@.len() == 5 && "effective"@.len() == 9);
        assert("a"@.len() == 1 && "a"@[0] != "z"@[0]);
        assert(a =~= seq![]);
        assert(a.len() == 0 && !a.contains("z"@));
        assert(b =~= seq!["z"@]);
        assert(c =~= seq!["z"@]);
        assert(c.len() == 1 && c[0] == "z"@);
        assert(!c.contains("a"@));
        assert(d =~= seq!["z"@, "a"@]);
        assert(d.len() == 2 && d[0] == "z"@);
        assert(d.contains("z"@));
        assert(expected@.map_values(|p: String| p@) =~= d);
    }
    expect_pending_paths(paths, "entry", "effective", expected);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_pending_handles_empty_input_shared_entry_and_exact_path_text() {
    let paths = vec!["".to_owned(), "目录/é\0".to_owned(), "目录/é".to_owned()];
    let expected = vec!["目录/é\0".to_owned(), "目录/é".to_owned()];
    assert(policy::registry_pending_prefix(paths@.map_values(|p: String| p@), paths@.len() as int,
        ""@, ""@) == expected@.map_values(|p: String| p@)) by {
        reveal_with_fuel(policy::registry_pending_prefix, 4);
        reveal_strlit(""); reveal_strlit("目录/é\0"); reveal_strlit("目录/é");
        let input = paths@.map_values(|p: String| p@);
        assert(input.len() == 3);
        assert(input =~= seq![""@, "目录/é\0"@, "目录/é"@]);
        let a = policy::registry_pending_prefix(input, 1, ""@, ""@);
        let b = policy::registry_pending_prefix(input, 2, ""@, ""@);
        assert(""@.len() == 0 && "目录/é\0"@.len() == 5 && "目录/é"@.len() == 4);
        assert(a =~= seq![]);
        assert(a.len() == 0 && !a.contains("目录/é\0"@));
        assert(b =~= seq!["目录/é\0"@]);
        assert(b.len() == 1 && b[0] == "目录/é\0"@);
        assert(!b.contains("目录/é"@));
        assert(expected@.map_values(|p: String| p@) =~= seq!["目录/é\0"@, "目录/é"@]);
        assert(policy::registry_pending_prefix(input, 3, ""@, ""@) =~= seq!["目录/é\0"@, "目录/é"@]);
    }
    let empty: Vec<String> = Vec::new();
    assert(empty@.map_values(|p: String| p@) =~= seq![]);
    expect_pending_paths(empty, "entry", "effective", Vec::new());
    expect_pending_paths(paths, "", "", expected);
}

// 独立边界预期：未选中的 IO 替身不可调用，普通执行时调用即失败。

fn entry_match_no_locate() -> Result<Option<u8>, String> requires false, { panic!(); }
fn entry_match_no_metadata(_path: &u8) -> Result<policy::CheckoutEntryMetadata, (bool, u8)> requires false, { panic!(); }
fn entry_match_no_format(_error: u8) -> String requires false, { panic!(); }
fn entry_match_no_link(_path: u8) -> Result<u32, String> requires false, { panic!(); }
fn entry_match_no_link_hash(_target: u32) -> Result<String, String> requires false, { panic!(); }
fn entry_match_no_open(_path: u8) -> Result<u16, String> requires false, { panic!(); }
fn entry_match_no_opened(_file: &u16) -> Result<policy::CheckoutEntryMetadata, String> requires false, { panic!(); }
fn entry_match_no_file_hash(_size: u64, _file: u16) -> Result<String, String> requires false, { panic!(); }
fn entry_match_no_changed() -> String requires false, { panic!(); }

fn entry_match_locate_none() -> (out: Result<Option<u8>, String>) ensures out == Ok::<Option<u8>, String>(None),
{ Ok(None) }

fn entry_match_locate_error() -> (out: Result<Option<u8>, String>)
    ensures out matches Err(error) && error@ == "path: é\0original\nend"@,
{ Err("path: é\0original\nend".to_owned()) }

fn entry_match_locate_seven() -> (out: Result<Option<u8>, String>) ensures out == Ok::<Option<u8>, String>(Some(7)),
{ Ok(Some(7)) }

fn entry_match_metadata_missing(path: &u8) -> (out: Result<policy::CheckoutEntryMetadata, (bool, u8)>)
    requires *path == 7,
    ensures out == Err::<policy::CheckoutEntryMetadata, (bool, u8)>((true, 42)),
{ Err((true, 42)) }

fn entry_match_metadata_error(path: &u8) -> (out: Result<policy::CheckoutEntryMetadata, (bool, u8)>)
    requires *path == 7,
    ensures out == Err::<policy::CheckoutEntryMetadata, (bool, u8)>((false, 42)),
{ Err((false, 42)) }

fn entry_match_format_metadata(error: u8) -> (out: String)
    requires error == 42,
    ensures out@ == "checkout file é\0name: original\nend"@,
{ "checkout file é\0name: original\nend".to_owned() }

fn entry_match_metadata_regular(path: &u8) -> (out: Result<policy::CheckoutEntryMetadata, (bool, u8)>)
    requires *path == 7,
    ensures out matches Ok(fields) && !fields.symbolic && fields.regular
        && fields.size == u64::MAX && fields.permissions == 0o644,
{ Ok(policy::CheckoutEntryMetadata { symbolic: false, regular: true, size: u64::MAX, permissions: 0o644 }) }

fn entry_match_open_regular(path: u8) -> (out: Result<u16, String>)
    requires path == 7,
    ensures out == Ok::<u16, String>(513),
{ Ok(513) }

fn entry_match_opened_regular(file: &u16) -> (out: Result<policy::CheckoutEntryMetadata, String>)
    requires *file == 513,
    ensures out matches Ok(fields) && !fields.symbolic && fields.regular
        && fields.size == u64::MAX && fields.permissions == 0o644,
{ Ok(policy::CheckoutEntryMetadata { symbolic: false, regular: true, size: u64::MAX, permissions: 0o644 }) }

fn entry_match_hash_regular(size: u64, file: u16) -> (out: Result<String, String>)
    requires size == u64::MAX, file == 513,
    ensures out matches Ok(text) && text@ == "digest: é\0full\nend"@,
{ Ok("digest: é\0full\nend".to_owned()) }

#[cfg_attr(not(verus_keep_ghost), test)]
fn entry_match_unsupported_entry_performs_no_observation() {
    proof {
        reveal_strlit("tree"); reveal_strlit("blob");
        assert("tree"@[0] == 't'); assert("blob"@[0] == 'b');
        assert("tree"@ != "blob"@);
        reveal(policy::checkout_entry_matches_callable);
    }
    let out = policy::checkout_entry_matches("tree", "100644", "digest", policy::CheckoutEntryIo {
        locate: entry_match_no_locate, metadata: entry_match_no_metadata, format_metadata_error: entry_match_no_format,
        read_link: entry_match_no_link, hash_link: entry_match_no_link_hash, open: entry_match_no_open,
        opened_metadata: entry_match_no_opened, hash_file: entry_match_no_file_hash, changed_error: entry_match_no_changed,
    });
    expect_checkout_parent(out, false);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn entry_match_missing_physical_path_stops_before_metadata() {
    let out = policy::checkout_entry_matches("blob", "100644", "digest", policy::CheckoutEntryIo {
        locate: entry_match_locate_none, metadata: entry_match_no_metadata, format_metadata_error: entry_match_no_format,
        read_link: entry_match_no_link, hash_link: entry_match_no_link_hash, open: entry_match_no_open,
        opened_metadata: entry_match_no_opened, hash_file: entry_match_no_file_hash, changed_error: entry_match_no_changed,
    });
    expect_checkout_parent(out, false);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn entry_match_physical_error_preserves_complete_text_and_stops() {
    let out = policy::checkout_entry_matches("blob", "120000", "digest", policy::CheckoutEntryIo {
        locate: entry_match_locate_error, metadata: entry_match_no_metadata, format_metadata_error: entry_match_no_format,
        read_link: entry_match_no_link, hash_link: entry_match_no_link_hash, open: entry_match_no_open,
        opened_metadata: entry_match_no_opened, hash_file: entry_match_no_file_hash, changed_error: entry_match_no_changed,
    });
    expect_checkout_observation_error(out, "path: é\0original\nend");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn entry_match_absent_metadata_does_not_format_or_continue() {
    let out = policy::checkout_entry_matches("blob", "100644", "digest", policy::CheckoutEntryIo {
        locate: entry_match_locate_seven, metadata: entry_match_metadata_missing, format_metadata_error: entry_match_no_format,
        read_link: entry_match_no_link, hash_link: entry_match_no_link_hash, open: entry_match_no_open,
        opened_metadata: entry_match_no_opened, hash_file: entry_match_no_file_hash, changed_error: entry_match_no_changed,
    });
    expect_checkout_parent(out, false);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn entry_match_metadata_error_formats_original_error_and_stops() {
    let out = policy::checkout_entry_matches("blob", "100644", "digest", policy::CheckoutEntryIo {
        locate: entry_match_locate_seven, metadata: entry_match_metadata_error, format_metadata_error: entry_match_format_metadata,
        read_link: entry_match_no_link, hash_link: entry_match_no_link_hash, open: entry_match_no_open,
        opened_metadata: entry_match_no_opened, hash_file: entry_match_no_file_hash, changed_error: entry_match_no_changed,
    });
    expect_checkout_observation_error(out, "checkout file é\0name: original\nend");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn entry_match_symbolic_mode_rejects_regular_metadata_before_read_link() {
    let out = policy::checkout_entry_matches("blob", "120000", "digest", policy::CheckoutEntryIo {
        locate: entry_match_locate_seven, metadata: entry_match_metadata_regular, format_metadata_error: entry_match_no_format,
        read_link: entry_match_no_link, hash_link: entry_match_no_link_hash, open: entry_match_no_open,
        opened_metadata: entry_match_no_opened, hash_file: entry_match_no_file_hash, changed_error: entry_match_no_changed,
    });
    expect_checkout_parent(out, false);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn entry_match_regular_mode_rejects_wrong_execute_bit_before_open() {
    proof { assert(0o644u32 & 0o100u32 == 0) by(bit_vector); }
    let out = policy::checkout_entry_matches("blob", "100755", "digest", policy::CheckoutEntryIo {
        locate: entry_match_locate_seven, metadata: entry_match_metadata_regular, format_metadata_error: entry_match_no_format,
        read_link: entry_match_no_link, hash_link: entry_match_no_link_hash, open: entry_match_no_open,
        opened_metadata: entry_match_no_opened, hash_file: entry_match_no_file_hash, changed_error: entry_match_no_changed,
    });
    expect_checkout_parent(out, false);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn entry_match_regular_match_preserves_path_file_size_and_complete_digest() {
    proof { entry_match_regular_mode_facts(); }
    let out = policy::checkout_entry_matches("blob", "100644", "digest: é\0full\nend", policy::CheckoutEntryIo {
        locate: entry_match_locate_seven, metadata: entry_match_metadata_regular, format_metadata_error: entry_match_no_format,
        read_link: entry_match_no_link, hash_link: entry_match_no_link_hash, open: entry_match_open_regular,
        opened_metadata: entry_match_opened_regular, hash_file: entry_match_hash_regular, changed_error: entry_match_no_changed,
    });
    proof {
        reveal(policy::checkout_entry_matches_result); reveal(policy::checkout_entry_observed_result); reveal(policy::checkout_entry_opened_result); reveal(policy::checkout_digest_result);
    }
    expect_checkout_parent(out, true);
}

proof fn entry_match_regular_mode_facts()
    ensures "100644"@ != "120000"@, "100644"@ != "100755"@,
        0o644u32 & 0o100u32 == 0,
{
    reveal_strlit("100644"); reveal_strlit("100755"); reveal_strlit("120000");
    assert("100644"@[1] == '0' && "120000"@[1] == '2');
    assert("100644"@[3] == '6' && "100755"@[3] == '7');
    assert(0o644u32 & 0o100u32 == 0) by(bit_vector);
}

fn entry_match_metadata_symbolic(path: &u8) -> (out: Result<policy::CheckoutEntryMetadata, (bool, u8)>)
    requires *path == 7,
    ensures out matches Ok(fields) && fields.symbolic && !fields.regular
        && fields.size == 0 && fields.permissions == 0,
{ Ok(policy::CheckoutEntryMetadata { symbolic: true, regular: false, size: 0, permissions: 0 }) }

fn entry_match_read_target(path: u8) -> (out: Result<u32, String>)
    requires path == 7,
    ensures out == Ok::<u32, String>(u32::MAX),
{ Ok(u32::MAX) }

fn entry_match_read_error(path: u8) -> (out: Result<u32, String>)
    requires path == 7,
    ensures out matches Err(error) && error@ == "read link: é\0original\nend"@,
{ Err("read link: é\0original\nend".to_owned()) }

fn entry_match_hash_target(target: u32) -> (out: Result<String, String>)
    requires target == u32::MAX,
    ensures out matches Ok(text) && text@ == "digest: é\0full\nend"@,
{ Ok("digest: é\0full\nend".to_owned()) }

fn entry_match_hash_target_error(target: u32) -> (out: Result<String, String>)
    requires target == u32::MAX,
    ensures out matches Err(error) && error@ == "link hash: é\0original\nend"@,
{ Err("link hash: é\0original\nend".to_owned()) }

fn entry_match_open_error(path: u8) -> (out: Result<u16, String>)
    requires path == 7,
    ensures out matches Err(error) && error@ == "checkout file é\0name: open\nend"@,
{ Err("checkout file é\0name: open\nend".to_owned()) }

fn entry_match_opened_error(file: &u16) -> (out: Result<policy::CheckoutEntryMetadata, String>)
    requires *file == 513,
    ensures out matches Err(error) && error@ == "opened metadata: é\0original\nend"@,
{ Err("opened metadata: é\0original\nend".to_owned()) }

fn entry_match_changed_type(file: &u16) -> (out: Result<policy::CheckoutEntryMetadata, String>)
    requires *file == 513,
    ensures out matches Ok(fields) && !fields.regular
        && fields.size == u64::MAX && fields.permissions == 0o644,
{ Ok(policy::CheckoutEntryMetadata { symbolic: true, regular: false, size: u64::MAX, permissions: 0o644 }) }

fn entry_match_changed_size(file: &u16) -> (out: Result<policy::CheckoutEntryMetadata, String>)
    requires *file == 513,
    ensures out matches Ok(fields) && fields.regular
        && fields.size == 0 && fields.permissions == 0o644,
{ Ok(policy::CheckoutEntryMetadata { symbolic: false, regular: true, size: 0, permissions: 0o644 }) }

fn entry_match_changed_permissions(file: &u16) -> (out: Result<policy::CheckoutEntryMetadata, String>)
    requires *file == 513,
    ensures out matches Ok(fields) && fields.regular
        && fields.size == u64::MAX && fields.permissions == 0o600,
{ Ok(policy::CheckoutEntryMetadata { symbolic: false, regular: true, size: u64::MAX, permissions: 0o600 }) }

fn entry_match_changed_message() -> (out: String)
    ensures out@ == "checkout file identity changed while opening: é\0name\nend"@,
{ "checkout file identity changed while opening: é\0name\nend".to_owned() }

fn entry_match_hash_file_error(size: u64, file: u16) -> (out: Result<String, String>)
    requires size == u64::MAX, file == 513,
    ensures out matches Err(error) && error@ == "file hash: é\0original\nend"@,
{ Err("file hash: é\0original\nend".to_owned()) }

#[cfg_attr(not(verus_keep_ghost), test)]
fn entry_match_symbolic_success_preserves_target_and_complete_digest() {
    let out = policy::checkout_entry_matches("blob", "120000", "digest: é\0full\nend", policy::CheckoutEntryIo {
        locate: entry_match_locate_seven, metadata: entry_match_metadata_symbolic, format_metadata_error: entry_match_no_format,
        read_link: entry_match_read_target, hash_link: entry_match_hash_target, open: entry_match_no_open,
        opened_metadata: entry_match_no_opened, hash_file: entry_match_no_file_hash, changed_error: entry_match_no_changed,
    });
    proof { reveal(policy::checkout_entry_matches_result); reveal(policy::checkout_entry_observed_result); reveal(policy::checkout_digest_result); }
    expect_checkout_parent(out, true);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn entry_match_symbolic_read_error_stops_before_hash_and_open() {
    let out = policy::checkout_entry_matches("blob", "120000", "digest", policy::CheckoutEntryIo {
        locate: entry_match_locate_seven, metadata: entry_match_metadata_symbolic, format_metadata_error: entry_match_no_format,
        read_link: entry_match_read_error, hash_link: entry_match_no_link_hash, open: entry_match_no_open,
        opened_metadata: entry_match_no_opened, hash_file: entry_match_no_file_hash, changed_error: entry_match_no_changed,
    });
    expect_checkout_observation_error(out, "read link: é\0original\nend");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn entry_match_symbolic_hash_error_preserves_complete_text() {
    let out = policy::checkout_entry_matches("blob", "120000", "digest", policy::CheckoutEntryIo {
        locate: entry_match_locate_seven, metadata: entry_match_metadata_symbolic, format_metadata_error: entry_match_no_format,
        read_link: entry_match_read_target, hash_link: entry_match_hash_target_error, open: entry_match_no_open,
        opened_metadata: entry_match_no_opened, hash_file: entry_match_no_file_hash, changed_error: entry_match_no_changed,
    });
    proof { reveal(policy::checkout_entry_matches_result); reveal(policy::checkout_entry_observed_result); reveal(policy::checkout_digest_result); }
    expect_checkout_observation_error(out, "link hash: é\0original\nend");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn entry_match_regular_open_error_stops_before_opened_metadata() {
    proof { entry_match_regular_mode_facts(); }
    let out = policy::checkout_entry_matches("blob", "100644", "digest", policy::CheckoutEntryIo {
        locate: entry_match_locate_seven, metadata: entry_match_metadata_regular, format_metadata_error: entry_match_no_format,
        read_link: entry_match_no_link, hash_link: entry_match_no_link_hash, open: entry_match_open_error,
        opened_metadata: entry_match_no_opened, hash_file: entry_match_no_file_hash, changed_error: entry_match_no_changed,
    });
    proof { reveal(policy::checkout_entry_matches_result); reveal(policy::checkout_entry_observed_result); reveal(policy::checkout_entry_opened_result); }
    expect_checkout_observation_error(out, "checkout file é\0name: open\nend");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn entry_match_regular_opened_metadata_error_stops_before_hash() {
    proof { entry_match_regular_mode_facts(); }
    let out = policy::checkout_entry_matches("blob", "100644", "digest", policy::CheckoutEntryIo {
        locate: entry_match_locate_seven, metadata: entry_match_metadata_regular, format_metadata_error: entry_match_no_format,
        read_link: entry_match_no_link, hash_link: entry_match_no_link_hash, open: entry_match_open_regular,
        opened_metadata: entry_match_opened_error, hash_file: entry_match_no_file_hash, changed_error: entry_match_no_changed,
    });
    proof { reveal(policy::checkout_entry_matches_result); reveal(policy::checkout_entry_observed_result); reveal(policy::checkout_entry_opened_result); }
    expect_checkout_observation_error(out, "opened metadata: é\0original\nend");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn entry_match_regular_changed_type_stops_before_hash() {
    proof { entry_match_regular_mode_facts(); }
    let out = policy::checkout_entry_matches("blob", "100644", "digest", policy::CheckoutEntryIo {
        locate: entry_match_locate_seven, metadata: entry_match_metadata_regular, format_metadata_error: entry_match_no_format,
        read_link: entry_match_no_link, hash_link: entry_match_no_link_hash, open: entry_match_open_regular,
        opened_metadata: entry_match_changed_type, hash_file: entry_match_no_file_hash, changed_error: entry_match_changed_message,
    });
    proof { reveal(policy::checkout_entry_matches_result); reveal(policy::checkout_entry_observed_result); reveal(policy::checkout_entry_opened_result); }
    expect_checkout_observation_error(out, "checkout file identity changed while opening: é\0name\nend");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn entry_match_regular_changed_size_stops_before_hash() {
    proof { entry_match_regular_mode_facts(); }
    let out = policy::checkout_entry_matches("blob", "100644", "digest", policy::CheckoutEntryIo {
        locate: entry_match_locate_seven, metadata: entry_match_metadata_regular, format_metadata_error: entry_match_no_format,
        read_link: entry_match_no_link, hash_link: entry_match_no_link_hash, open: entry_match_open_regular,
        opened_metadata: entry_match_changed_size, hash_file: entry_match_no_file_hash, changed_error: entry_match_changed_message,
    });
    proof { reveal(policy::checkout_entry_matches_result); reveal(policy::checkout_entry_observed_result); reveal(policy::checkout_entry_opened_result); }
    expect_checkout_observation_error(out, "checkout file identity changed while opening: é\0name\nend");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn entry_match_regular_changed_permissions_stops_before_hash() {
    proof { entry_match_regular_mode_facts(); }
    let out = policy::checkout_entry_matches("blob", "100644", "digest", policy::CheckoutEntryIo {
        locate: entry_match_locate_seven, metadata: entry_match_metadata_regular, format_metadata_error: entry_match_no_format,
        read_link: entry_match_no_link, hash_link: entry_match_no_link_hash, open: entry_match_open_regular,
        opened_metadata: entry_match_changed_permissions, hash_file: entry_match_no_file_hash, changed_error: entry_match_changed_message,
    });
    proof { reveal(policy::checkout_entry_matches_result); reveal(policy::checkout_entry_observed_result); reveal(policy::checkout_entry_opened_result); }
    expect_checkout_observation_error(out, "checkout file identity changed while opening: é\0name\nend");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn entry_match_regular_hash_error_preserves_complete_text() {
    proof { entry_match_regular_mode_facts(); }
    let out = policy::checkout_entry_matches("blob", "100644", "digest", policy::CheckoutEntryIo {
        locate: entry_match_locate_seven, metadata: entry_match_metadata_regular, format_metadata_error: entry_match_no_format,
        read_link: entry_match_no_link, hash_link: entry_match_no_link_hash, open: entry_match_open_regular,
        opened_metadata: entry_match_opened_regular, hash_file: entry_match_hash_file_error, changed_error: entry_match_no_changed,
    });
    proof { reveal(policy::checkout_entry_matches_result); reveal(policy::checkout_entry_observed_result); reveal(policy::checkout_entry_opened_result); reveal(policy::checkout_digest_result); }
    expect_checkout_observation_error(out, "file hash: é\0original\nend");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn entry_match_digest_prefix_never_matches_full_oid() {
    proof {
        entry_match_regular_mode_facts();
        reveal_strlit("digest: é\0full\nend"); reveal_strlit("digest: é\0full\nend-suffix");
        assert("digest: é\0full\nend"@.len() < "digest: é\0full\nend-suffix"@.len());
        assert("digest: é\0full\nend"@ != "digest: é\0full\nend-suffix"@);
    }
    let out = policy::checkout_entry_matches("blob", "100644", "digest: é\0full\nend-suffix", policy::CheckoutEntryIo {
        locate: entry_match_locate_seven, metadata: entry_match_metadata_regular, format_metadata_error: entry_match_no_format,
        read_link: entry_match_no_link, hash_link: entry_match_no_link_hash, open: entry_match_open_regular,
        opened_metadata: entry_match_opened_regular, hash_file: entry_match_hash_regular, changed_error: entry_match_no_changed,
    });
    proof { reveal(policy::checkout_entry_matches_result); reveal(policy::checkout_entry_observed_result); reveal(policy::checkout_entry_opened_result); reveal(policy::checkout_digest_result); }
    expect_checkout_parent(out, false);
}



#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_snapshot_initial_same_path_keeps_entry_document()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    let entry = ".chrono-harness/入口é\0\n.json".to_owned();
    let same_text = ".chrono-harness/入口é\0\n.json".to_owned();
    let snapshot = policy::registry_snapshot_initial(
        entry.clone(), vec![0u8, 255, 10], 11u64,
        same_text, vec![99u8], 22u64, None,
    );
    expect_status_text(snapshot.entry_path.as_str(), entry.as_str());
    expect_status_text(snapshot.effective_path.as_str(), entry.as_str());
    expect_status_true(snapshot.bytes.len() == 1 && snapshot.values.len() == 1);
    expect_registry_pair(&snapshot.bytes, &snapshot.values, &entry, &[0u8, 255, 10], 11u64);
    expect_status_true(snapshot.selection.is_none());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_snapshot_initial_distinct_paths_keep_both_complete_documents()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    let entry = ".chrono-harness/入口\0\n".to_owned();
    let effective = ".chrono-harness/目标é\0\n".to_owned();
    proof {
        reveal_strlit(".chrono-harness/入口\0\n");
        reveal_strlit(".chrono-harness/目标é\0\n");
        assert(entry@.len() != effective@.len());
        assert(entry != effective);
    }
    let snapshot = policy::registry_snapshot_initial(
        entry.clone(), vec![0u8, 255, 10], u64::MAX,
        effective.clone(), vec![17u8, 0, 254], 0u64, Some(71u64),
    );
    expect_status_text(snapshot.entry_path.as_str(), entry.as_str());
    expect_status_text(snapshot.effective_path.as_str(), effective.as_str());
    expect_status_true(snapshot.bytes.len() == 2 && snapshot.values.len() == 2);
    expect_registry_pair(&snapshot.bytes, &snapshot.values, &entry, &[0u8, 255, 10], u64::MAX);
    expect_registry_pair(&snapshot.bytes, &snapshot.values, &effective, &[17u8, 0, 254], 0u64);
    match snapshot.selection {
        Some(value) => { expect_status_true(value == 71u64); },
        None => { panic!(); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_snapshot_initial_empty_identity_preserves_entry_and_selection()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    let entry = "".to_owned();
    let original = Vec::new();
    let expected: &[u8] = &[];
    proof { assert(original@ =~= expected@); }
    let snapshot = policy::registry_snapshot_initial(
        entry.clone(), original, 0u64,
        "".to_owned(), vec![255u8], u64::MAX, Some(u64::MAX),
    );
    expect_status_text(snapshot.entry_path.as_str(), "");
    expect_status_text(snapshot.effective_path.as_str(), "");
    expect_status_true(snapshot.bytes.len() == 1 && snapshot.values.len() == 1);
    expect_registry_pair(&snapshot.bytes, &snapshot.values, &entry, expected, 0u64);
    match snapshot.selection {
        Some(value) => { expect_status_true(value == u64::MAX); },
        None => { panic!(); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_snapshot_initial_paths_remain_literal_and_case_sensitive()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    let entry = "../A/é\0\n".to_owned();
    let effective = "../a/é\0\n".to_owned();
    let original = Vec::new();
    let effective_bytes = Vec::new();
    let expected: &[u8] = &[];
    proof {
        reveal_strlit("../A/é\0\n");
        reveal_strlit("../a/é\0\n");
        assert(entry@[3] == 'A' && effective@[3] == 'a');
        assert(entry != effective);
        assert(original@ =~= expected@);
        assert(effective_bytes@ =~= expected@);
    }
    let snapshot = policy::registry_snapshot_initial(
        entry.clone(), original, 13u64,
        effective.clone(), effective_bytes, 17u64, None,
    );
    expect_status_text(snapshot.entry_path.as_str(), "../A/é\0\n");
    expect_status_text(snapshot.effective_path.as_str(), "../a/é\0\n");
    expect_status_true(snapshot.bytes.len() == 2 && snapshot.values.len() == 2);
    expect_registry_pair(&snapshot.bytes, &snapshot.values, &entry, expected, 13u64);
    expect_registry_pair(&snapshot.bytes, &snapshot.values, &effective, expected, 17u64);
    expect_status_true(snapshot.selection.is_none());
}

struct EvidenceProbe {
    trace: Vec<u8>,
    correct: bool,
}

spec fn evidence_probe_step(after: EvidenceProbe, before: EvidenceProbe, stage: u8, valid: bool) -> bool {
    after.trace@ == before.trace@.push(stage) && after.correct == (before.correct && valid)
}

fn evidence_probe_record(mut state: EvidenceProbe, stage: u8, valid: bool) -> (out: EvidenceProbe)
    ensures evidence_probe_step(out, state, stage, valid),
{
    state.trace.push(stage);
    state.correct = state.correct && valid;
    state
}

fn evidence_probe_resolve(state: EvidenceProbe, path: &str, failure: u8)
    -> (out: (EvidenceProbe, Result<String, String>))
    ensures evidence_probe_step(out.0, state, 1, path@ == ".chrono-harness/state/a"@),
        match out.1 {
            Err(error) => failure == 1 && error@ == "resolve 原错误\0\n"@,
            Ok(actual) => failure != 1 && actual@ == path@,
        },
{
    let valid = scope_text::equal_text(path, ".chrono-harness/state/a");
    let after = evidence_probe_record(state, 1, valid);
    if failure == 1 { (after, Err("resolve 原错误\0\n".to_owned())) }
    else { (after, Ok(path.to_owned())) }
}

fn evidence_probe_file(state: EvidenceProbe, path: &String, failure: u8)
    -> (out: (EvidenceProbe, bool))
    ensures evidence_probe_step(out.0, state, 2, path@ == ".chrono-harness/state/a"@),
        out.1 == (failure != 2),
{
    let valid = scope_text::equal_text(path.as_str(), ".chrono-harness/state/a");
    (evidence_probe_record(state, 2, valid), failure != 2)
}

fn evidence_probe_read(state: EvidenceProbe, path: &String, failure: u8)
    -> (out: (EvidenceProbe, Result<Vec<u8>, String>))
    ensures evidence_probe_step(out.0, state, 3, path@ == ".chrono-harness/state/a"@),
        match out.1 {
            Err(error) => failure == 3 && error@ == "read 原错误\0\n"@,
            Ok(bytes) => failure != 3 && bytes@ == seq![0u8, 255, 10, 0],
        },
{
    let valid = scope_text::equal_text(path.as_str(), ".chrono-harness/state/a");
    let after = evidence_probe_record(state, 3, valid);
    if failure == 3 { (after, Err("read 原错误\0\n".to_owned())) }
    else { (after, Ok(vec![0u8, 255, 10, 0])) }
}

fn evidence_probe_hash(state: EvidenceProbe, raw: &[u8], failure: u8)
    -> (out: (EvidenceProbe, String))
    ensures evidence_probe_step(out.0, state, 4, raw@ == seq![0u8, 255, 10, 0]),
        out.1@ == if failure == 4 {
            "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"@
        } else { "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"@ },
{
    let valid = scope_text::equal_bytes(raw, &[0u8, 255, 10, 0]);
    let after = evidence_probe_record(state, 4, valid);
    let digest = if failure == 4 {
        "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb".to_owned()
    } else { "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".to_owned() };
    (after, digest)
}

fn evidence_probe_entry() -> (out: policy::Evidence)
    ensures out.path@ == ".chrono-harness/state/a"@, out.kind@ == "fixture"@,
        out.sha256@ == "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"@,
        policy::evidence_record_identity(&out),
{
    proof {
        reveal_strlit(".chrono-harness/state/a");
        reveal_strlit(".chrono-harness/state/");
        reveal_strlit("fixture");
        reveal_strlit("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii(".chrono-harness/state/a"));
        assert(vstd::string::is_ascii(".chrono-harness/state/"));
        assert(vstd::string::is_ascii("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"));
        assert forall|i: int| 0 <= i < 64 implies scope_text::oid_byte(
            #[trigger] "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".spec_bytes()[i]) by {
            assert("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".spec_bytes()[i] == 97);
        }
        assert(".chrono-harness/state/a".spec_bytes().take(22)
            =~= ".chrono-harness/state/".spec_bytes());
        assert(scope_text::digest_format(
            "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".spec_bytes()));
        assert(policy::evidence_identity_bytes(".chrono-harness/state/a".spec_bytes(), "fixture"@,
            "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".spec_bytes()));
    }
    policy::Evidence {
        path: ".chrono-harness/state/a".to_owned(), kind: "fixture".to_owned(),
        sha256: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".to_owned(),
    }
}

fn evidence_probe_case(failure: u8)
    requires failure <= 4,
{
    let entry = evidence_probe_entry();
    let state = EvidenceProbe { trace: Vec::new(), correct: true };
    let resolve = |s: EvidenceProbe, p: &str| -> (out: (EvidenceProbe, Result<String, String>))
        ensures evidence_probe_step(out.0, s, 1, p@ == ".chrono-harness/state/a"@),
            match out.1 {
                Err(error) => failure == 1 && error@ == "resolve 原错误\0\n"@,
                Ok(actual) => failure != 1 && actual@ == p@,
            },
        { evidence_probe_resolve(s, p, failure) };
    let is_file = |s: EvidenceProbe, p: &String| -> (out: (EvidenceProbe, bool))
        ensures evidence_probe_step(out.0, s, 2, p@ == ".chrono-harness/state/a"@),
            out.1 == (failure != 2),
        { evidence_probe_file(s, p, failure) };
    let read = |s: EvidenceProbe, p: &String| -> (out: (EvidenceProbe, Result<Vec<u8>, String>))
        ensures evidence_probe_step(out.0, s, 3, p@ == ".chrono-harness/state/a"@),
            match out.1 {
                Err(error) => failure == 3 && error@ == "read 原错误\0\n"@,
                Ok(bytes) => failure != 3 && bytes@ == seq![0u8, 255, 10, 0],
            },
        { evidence_probe_read(s, p, failure) };
    let hash = |s: EvidenceProbe, b: &[u8]| -> (out: (EvidenceProbe, String))
        ensures evidence_probe_step(out.0, s, 4, b@ == seq![0u8, 255, 10, 0]),
            out.1@ == if failure == 4 {
                "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"@
            } else { "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"@ },
        { evidence_probe_hash(s, b, failure) };
    let ghost before = state;
    let (after, result) = policy::check_evidence_entry(state, &entry, resolve, is_file, read, hash);
    proof {
        reveal(policy::evidence_entry_result);
        reveal(policy::evidence_file_result);
        reveal(policy::evidence_read_result);
        reveal(policy::evidence_hash_result);
        reveal_strlit("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa");
        reveal_strlit("bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb");
        assert("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"@[0]
            != "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"@[0]);
        let (argument, resolved_state, resolved) = choose|argument: &str, next: EvidenceProbe,
            observed: Result<String, String>|
            argument@ == entry.path@ && resolve.ensures((before, argument), (next, observed))
                && match observed {
                    Err(error) => (after, result) == (next, Err::<(), String>(error)),
                    Ok(path) => policy::evidence_file_result(next, &path, entry.sha256@,
                        is_file, read, hash, (after, result)),
                };
        assert(resolved_state.trace@ == seq![1u8] && resolved_state.correct);
        if failure != 1 {
            let path = resolved->Ok_0;
            let (file_state, regular) = choose|next: EvidenceProbe, regular: bool|
                is_file.ensures((resolved_state, &path), (next, regular))
                    && if regular { policy::evidence_read_result(next, &path, entry.sha256@,
                        read, hash, (after, result)) }
                    else { after == next && match result {
                        Ok(()) => false,
                        Err(error) => error@ == "E_PROTOCOL: missing/tampered evidence"@,
                    } };
            assert(file_state.trace@ == seq![1u8, 2] && file_state.correct);
            if failure != 2 {
                let (read_state, bytes) = choose|next: EvidenceProbe, bytes: Result<Vec<u8>, String>|
                    read.ensures((file_state, &path), (next, bytes))
                        && match bytes {
                            Err(error) => (after, result) == (next, Err::<(), String>(error)),
                            Ok(raw) => policy::evidence_hash_result(next, raw, entry.sha256@,
                                hash, (after, result)),
                        };
                assert(read_state.trace@ == seq![1u8, 2, 3] && read_state.correct);
                if failure != 3 {
                    let raw = bytes->Ok_0;
                    let (argument, hashed_state, digest) = choose|argument: &[u8], next: EvidenceProbe,
                        digest: String| argument@ == raw@
                        && hash.ensures((read_state, argument), (next, digest))
                        && after == next && match result {
                            Ok(()) => digest@ == entry.sha256@,
                            Err(error) => digest@ != entry.sha256@
                                && error@ == "E_PROTOCOL: missing/tampered evidence"@,
                        };
                    assert(hashed_state.trace@ == seq![1u8, 2, 3, 4] && hashed_state.correct);
                }
            }
        }
        assert(after.trace@ == if failure == 1 { seq![1u8] }
            else if failure == 2 { seq![1u8, 2] }
            else if failure == 3 { seq![1u8, 2, 3] }
            else { seq![1u8, 2, 3, 4] });
    }
    let expected = if failure == 1 { vec![1u8] }
        else if failure == 2 { vec![1u8, 2] }
        else if failure == 3 { vec![1u8, 2, 3] }
        else { vec![1u8, 2, 3, 4] };
    assert(after.trace@ == expected@);
    expect_status_true(scope_text::equal_bytes(after.trace.as_slice(), expected.as_slice()));
    expect_status_true(after.correct);
    match result {
        Ok(()) => expect_status_true(failure == 0),
        Err(error) => {
            expect_status_true(failure != 0);
            let expected = if failure == 1 { "resolve 原错误\0\n" }
                else if failure == 3 { "read 原错误\0\n" }
                else { "E_PROTOCOL: missing/tampered evidence" };
            expect_status_text(error.as_str(), expected);
        },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn evidence_entry_keeps_the_first_error_complete_arguments_and_binary_bytes() {
    evidence_probe_case(0);
    evidence_probe_case(1);
    evidence_probe_case(2);
    evidence_probe_case(3);
    evidence_probe_case(4);
}

spec fn evidence_order_tag(path: Seq<char>) -> u8 {
    if path == ".chrono-harness/state/a"@ { 1 } else { 2 }
}

spec fn evidence_order_resolution(before: Vec<u8>, path: &str, stop: bool,
    out: (Vec<u8>, Result<String, String>)) -> bool
{
    out.0@ == before@.push(evidence_order_tag(path@)) && match out.1 {
        Err(error) => stop && before.len() > 0 && error@ == "第二项原错误\0\n"@,
        Ok(actual) => (!stop || before.len() == 0) && actual@ == path@,
    }
}

fn evidence_order_resolve(mut state: Vec<u8>, path: &str, stop: bool)
    -> (out: (Vec<u8>, Result<String, String>))
    ensures evidence_order_resolution(state, path, stop, out),
{
    let fail = stop && state.len() > 0;
    let tag = if scope_text::equal_text(path, ".chrono-harness/state/a") { 1u8 } else { 2u8 };
    state.push(tag);
    if fail { (state, Err("第二项原错误\0\n".to_owned())) }
    else { (state, Ok(path.to_owned())) }
}

fn evidence_order_file(state: Vec<u8>, _path: &String) -> (out: (Vec<u8>, bool))
    ensures out == (state, true),
{ (state, true) }

fn evidence_order_read(state: Vec<u8>, _path: &String)
    -> (out: (Vec<u8>, Result<Vec<u8>, String>))
    ensures out.0 == state, out.1 is Ok,
{ (state, Ok(Vec::new())) }

fn evidence_order_hash(state: Vec<u8>, _bytes: &[u8]) -> (out: (Vec<u8>, String))
    ensures out.0 == state,
        out.1@ == "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"@,
{ (state, "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa".to_owned()) }

// 从实际回调观察推出独立结果表，不用生产序列构造预期。
proof fn evidence_order_entry_expected<R>(before: Vec<u8>, entry: &policy::Evidence,
    resolve: R, stop: bool, out: (Vec<u8>, Result<(), String>))
    where R: Fn(Vec<u8>, &str) -> (Vec<u8>, Result<String, String>),
    requires
        entry.sha256@ == "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"@,
        forall|s: Vec<u8>, p: &str, observed: (Vec<u8>, Result<String, String>)|
            #[trigger] resolve.ensures((s, p), observed)
                ==> evidence_order_resolution(s, p, stop, observed),
        policy::evidence_entry_result(before, entry, resolve, evidence_order_file,
            evidence_order_read, evidence_order_hash, out),
    ensures out.0@ == if policy::evidence_record_identity(entry) {
            before@.push(evidence_order_tag(entry.path@))
        } else { before@ },
        match out.1 {
            Ok(()) => policy::evidence_record_identity(entry) && (!stop || before.len() == 0),
            Err(error) => if policy::evidence_record_identity(entry) {
                stop && before.len() > 0 && error@ == "第二项原错误\0\n"@
            } else { error@ == "E_PROTOCOL: invalid evidence identity"@ },
        },
{
    if policy::evidence_record_identity(entry) {
        let (argument, resolved_state, resolved) = choose|argument: &str, next: Vec<u8>,
            observed: Result<String, String>| argument@ == entry.path@
            && resolve.ensures((before, argument), (next, observed))
            && match observed {
                Err(error) => out == (next, Err::<(), String>(error)),
                Ok(path) => policy::evidence_file_result(next, &path, entry.sha256@,
                    evidence_order_file, evidence_order_read, evidence_order_hash, out),
            };
        assert(evidence_order_resolution(before, argument, stop, (resolved_state, resolved)));
        if resolved is Ok {
            let path = resolved->Ok_0;
            let (file_state, regular) = choose|next: Vec<u8>, regular: bool|
                evidence_order_file.ensures((resolved_state, &path), (next, regular))
                && if regular { policy::evidence_read_result(next, &path, entry.sha256@,
                    evidence_order_read, evidence_order_hash, out) }
                else { out.0 == next && match out.1 {
                    Ok(()) => false,
                    Err(error) => error@ == "E_PROTOCOL: missing/tampered evidence"@,
                } };
            assert(file_state == resolved_state && regular);
            let (read_state, bytes) = choose|next: Vec<u8>, bytes: Result<Vec<u8>, String>|
                evidence_order_read.ensures((file_state, &path), (next, bytes))
                && match bytes {
                    Err(error) => out == (next, Err::<(), String>(error)),
                    Ok(raw) => policy::evidence_hash_result(next, raw, entry.sha256@,
                        evidence_order_hash, out),
                };
            assert(read_state == file_state && bytes is Ok);
            let raw = bytes->Ok_0;
            let (argument, hash_state, digest) = choose|argument: &[u8], next: Vec<u8>, digest: String|
                argument@ == raw@ && evidence_order_hash.ensures((read_state, argument), (next, digest))
                && out.0 == next && match out.1 {
                    Ok(()) => digest@ == entry.sha256@,
                    Err(error) => digest@ != entry.sha256@
                        && error@ == "E_PROTOCOL: missing/tampered evidence"@,
                };
            assert(hash_state == read_state && digest@ == entry.sha256@);
        }
    }
}

fn evidence_probe_second(invalid: bool) -> (out: policy::Evidence)
    ensures out.path@ == ".chrono-harness/state/b"@,
        out.sha256@ == "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"@,
        policy::evidence_record_identity(&out) == !invalid,
{
    let mut entry = evidence_probe_entry();
    entry.path = ".chrono-harness/state/b".to_owned();
    if invalid { entry.kind = "".to_owned(); }
    proof {
        reveal_strlit(".chrono-harness/state/b"); reveal_strlit(".chrono-harness/state/");
        reveal_strlit("");
        broadcast use vstd::string::is_ascii_spec_bytes;
        assert(vstd::string::is_ascii(".chrono-harness/state/b"));
        assert(vstd::string::is_ascii(".chrono-harness/state/"));
        assert(".chrono-harness/state/b".spec_bytes().take(22)
            =~= ".chrono-harness/state/".spec_bytes());
    }
    entry
}

fn evidence_sequence_case(stop: bool, invalid: bool) {
    let entries = vec![evidence_probe_entry(), evidence_probe_second(invalid), evidence_probe_entry()];
    let state = Vec::<u8>::new();
    let ghost before = state;
    let resolve = |s: Vec<u8>, p: &str| -> (out: (Vec<u8>, Result<String, String>))
        ensures evidence_order_resolution(s, p, stop, out),
        { evidence_order_resolve(s, p, stop) };
    let (after, result) = policy::check_evidence_sequence(state, entries.as_slice(), resolve,
        evidence_order_file, evidence_order_read, evidence_order_hash);
    proof {
        reveal(policy::evidence_prefix);
        reveal_strlit(".chrono-harness/state/a");
        reveal_strlit(".chrono-harness/state/b");
        assert(".chrono-harness/state/a"@[22] != ".chrono-harness/state/b"@[22]);
        let states = choose|states: Seq<Vec<u8>>|
            policy::evidence_prefix(states, before, entries@, resolve, evidence_order_file,
                evidence_order_read, evidence_order_hash)
            && match result {
                Ok(()) => states.len() == entries.len() + 1 && after == states.last(),
                Err(_) => states.len() <= entries.len()
                    && policy::evidence_entry_result(states.last(), &entries@[states.len() - 1],
                        resolve, evidence_order_file, evidence_order_read, evidence_order_hash,
                        (after, result)),
            };
        if states.len() > 1 {
            policy::evidence_prefix_at(states, before, entries@, resolve, evidence_order_file,
                evidence_order_read, evidence_order_hash, 0);
            assert(policy::evidence_entry_result(states[0], &entries@[0], resolve,
                evidence_order_file, evidence_order_read, evidence_order_hash,
                (states[1], Ok::<(), String>(()))) );
            evidence_order_entry_expected(states[0], &entries@[0], resolve, stop,
                (states[1], Ok::<(), String>(()))) ;
            assert(states[1]@ == seq![1u8]);
        }
        if states.len() > 2 {
            policy::evidence_prefix_at(states, before, entries@, resolve, evidence_order_file,
                evidence_order_read, evidence_order_hash, 1);
            assert(policy::evidence_entry_result(states[1], &entries@[1], resolve,
                evidence_order_file, evidence_order_read, evidence_order_hash,
                (states[2], Ok::<(), String>(()))) );
            evidence_order_entry_expected(states[1], &entries@[1], resolve, stop,
                (states[2], Ok::<(), String>(()))) ;
            assert(!invalid && !stop && states[2]@ == seq![1u8, 2]);
        }
        if states.len() > 3 {
            policy::evidence_prefix_at(states, before, entries@, resolve, evidence_order_file,
                evidence_order_read, evidence_order_hash, 2);
            assert(policy::evidence_entry_result(states[2], &entries@[2], resolve,
                evidence_order_file, evidence_order_read, evidence_order_hash,
                (states[3], Ok::<(), String>(()))) );
            evidence_order_entry_expected(states[2], &entries@[2], resolve, stop,
                (states[3], Ok::<(), String>(()))) ;
            assert(states[3]@ == seq![1u8, 2, 1]);
        }
        if result is Err {
            let at = states.len() - 1;
            evidence_order_entry_expected(states.last(), &entries@[at], resolve, stop, (after, result));
            assert(at == 1);
            assert(states.last() == states[1]);
        }
        assert(if invalid { after@ == seq![1u8] }
            else if stop { after@ == seq![1u8, 2] }
            else { after@ == seq![1u8, 2, 1] });
    }
    let expected = if invalid { vec![1u8] }
        else if stop { vec![1u8, 2] } else { vec![1u8, 2, 1] };
    assert(after@ == expected@);
    expect_status_true(scope_text::equal_bytes(after.as_slice(), expected.as_slice()));
    match result {
        Ok(()) => expect_status_true(!stop && !invalid),
        Err(error) => {
            let expected = if invalid { "E_PROTOCOL: invalid evidence identity" }
                else { "第二项原错误\0\n" };
            expect_status_text(error.as_str(), expected);
        },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn evidence_sequence_preserves_order_duplicates_successful_prefix_and_first_failure() {
    evidence_sequence_case(false, false);
    evidence_sequence_case(true, false);
    evidence_sequence_case(false, true);
    evidence_sequence_case(true, true);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn evidence_header_error_and_empty_sequence_preserve_the_original_state() {
    let entries = vec![evidence_probe_second(true)];
    let resolve = |s: Vec<u8>, p: &str| -> (out: (Vec<u8>, Result<String, String>))
        ensures evidence_order_resolution(s, p, true, out),
        { evidence_order_resolve(s, p, true) };
    let (state, result) = policy::validate_response_evidence(
        Err("header 原错误\0\n".to_owned()), Vec::<u8>::new(), entries.as_slice(),
        &resolve, evidence_order_file, evidence_order_read, evidence_order_hash);
    expect_status_true(state.is_empty());
    match result {
        Err(error) => expect_status_text(error.as_str(), "header 原错误\0\n"),
        Ok(()) => { panic!(); },
    }
    let empty = Vec::<policy::Evidence>::new();
    let (state, result) = policy::validate_response_evidence(Ok(()), Vec::<u8>::new(), empty.as_slice(),
        resolve, evidence_order_file, evidence_order_read, evidence_order_hash);
    expect_status_true(state.is_empty());
    expect_status_true(result.is_ok());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn evidence_clone_keeps_every_field_without_identity_filtering() {
    let entry = policy::Evidence { path: "目录\0/a".to_owned(), sha256: "".to_owned(),
        kind: "原种类\0\n".to_owned() };
    let copied = entry.clone();
    expect_status_text(copied.path.as_str(), "目录\0/a");
    expect_status_text(copied.sha256.as_str(), "");
    expect_status_text(copied.kind.as_str(), "原种类\0\n");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_document_reads_use_the_selected_source_and_cache() {
    use policy::{FindingOwner, FindingSources, resolve_finding};
    proof {
        reveal_strlit("base"); reveal_strlit("candidate"); reveal_strlit("config"); reveal_strlit("filemap");
        assert("base"@.len() != "candidate"@.len());
        assert("filemap"@.len() != "config"@.len());
    }
    let sources = || -> (s:FindingSources<'static>)
        ensures s.base == Some("b"), s.candidate == Some("c"), s.base_config == Some("before"),
            s.candidate_config == Some("after"), s.initial_config == Some("first"),
            !s.registries, s.digest,
    {
        FindingSources { base:Some("b"), candidate:Some("c"), base_config:Some("before"),
            candidate_config:Some("after"), initial_config:Some("first"), registries:false, digest:true }
    };
    let member = |_:&str| -> (ok:bool) ensures !ok, { false };
    let resolve = |seen:bool, id:&str, config:&str, role:&str|
        -> (out:(bool,Result<Option<String>,String>))
        ensures out.0 == (!seen && id@ == "b"@ && config@ == "before"@ && role@ == "filemap"@),
            out.1 matches Ok(Some(path)) && path@ == "map"@,
    {
        (!seen && scope_text::equal_text(id,"b") && scope_text::equal_text(config,"before")
            && scope_text::equal_text(role,"filemap"), Ok(Some("map".to_owned())))
    };
    let lookup = |seen:bool,id:&str,path:String,p:&str| -> (out:Result<bool,String>)
        ensures out == Ok::<bool,String>(p@ == "/a~1b"@ && (
            (seen && id@ == "b"@ && path@ == "map"@)
            || (!seen && id@ == "c"@ && path@ == "first"@))),
    {
        Ok(scope_text::equal_text(p,"/a~1b") && (
            (seen && scope_text::equal_text(id,"b") && scope_text::equal_text(path.as_str(),"map"))
            || (!seen && scope_text::equal_text(id,"c") && scope_text::equal_text(path.as_str(),"first"))))
    };
    let base = FindingOwner::Document { endpoint:"base", role:"filemap", pointer:"/a~1b" };
    expect_status_true(resolve_finding(base,false,sources(),false,member,resolve,lookup).is_ok());
    let config = FindingOwner::Document { endpoint:"candidate", role:"config", pointer:"/a~1b" };
    expect_status_true(resolve_finding(config,true,sources(),false,member,resolve,lookup).is_ok());
    let absent = FindingOwner::Document { endpoint:"candidate", role:"config", pointer:"/a~1b" };
    proof { reveal_strlit("after"); reveal_strlit("first"); assert("after"@[0] != "first"@[0]); }
    match resolve_finding(absent,false,sources(),false,member,resolve,lookup) {
        Err(e) => expect_status_text(e.as_str(),"record absent from fixed registry"),
        Ok(()) => { panic!(); },
    }
    let fail = |s:bool,_:&str,_:&str,_:&str| -> (out:(bool,Result<Option<String>,String>))
        ensures out.1 matches Err(e) && e@ == "first read"@,
    { (s,Err("first read".to_owned())) };
    let doc = FindingOwner::Document { endpoint:"candidate", role:"filemap", pointer:"" };
    match resolve_finding(doc,false,sources(),false,member,fail,lookup) {
        Err(e) => expect_status_text(e.as_str(),"first read"),
        Ok(()) => { panic!(); },
    }
    expect_status_true(resolve_finding(FindingOwner::RegistryIdentity,false,sources(),false,member,resolve,lookup).is_ok());
    expect_status_true(resolve_finding(FindingOwner::Request("/x"),false,sources(),false,member,resolve,lookup).is_err());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn finding_namespaces_choose_the_recorded_owner() {
    use policy::{finding_owner,FindingOwner::*};
    proof {
        reveal_strlit("config"); reveal_strlit("filemap"); reveal_strlit("judges"); reveal_strlit("workflow");
        reveal_strlit("projects"); reveal_strlit("candidate"); reveal_strlit("request"); reveal_strlit("registries");
        reveal_strlit("base"); reveal_strlit("digest"); reveal_strlit(""); reveal_strlit("bogus");
        reveal_strlit("/base/filemap/0"); reveal_strlit("/filemap/0"); reveal_strlit("/0"); reveal_strlit("impact");
        reveal_strlit("/candidate/filemap/0"); reveal_strlit("/digest"); reveal_strlit("/missing"); reveal_strlit("/request/0");
    }
    proof {
        assert(""@.len() == 0);
        assert("/digest"@.len() == 7 && "/candidate/filemap/0"@.len() > 0);
        assert("/missing"@.len() == 8);
        assert("/base/filemap/0"@.len() > 0 && "/filemap/0"@.len() > 0);
        assert("impact"@[0] == 'i');
        assert("bogus"@[0] == 'b');
        assert("registries"@[0] == 'r');
        assert("request"@[0] == 'r');
        assert("config"@[0] == 'c');
        assert("filemap"@[0] == 'f');
        assert("projects"@[0] == 'p');
        assert("judges"@[0] == 'j');
        assert("workflow"@[0] == 'w');
        assert("digest"@[0] == 'd');
        assert("candidate"@[0] == 'c');
        assert("base"@[0] == 'b');
        assert("base"@[1] == 'a');
        assert("bogus"@[1] == 'o');
        assert("registries"@[2] == 'g');
        assert("request"@[2] == 'q');
        assert("candidate"@[1] == 'a');
        assert("config"@[1] == 'o');
    }
    let empty = ("","");
    expect_status_true(matches!(finding_owner("/request/0",("request","/0"),empty,empty,true,false),
        Request(p) if scope_text::equal_text(p,"/0")));
    expect_status_true(matches!(finding_owner("/missing",("impact","/missing"),empty,empty,false,true),Request(_)));
    expect_status_true(matches!(finding_owner("/missing",("bogus",""),empty,empty,false,false),Unknown));
    expect_status_true(matches!(finding_owner("",("registries",""),empty,empty,true,false),RegistryIdentity));
    expect_status_true(matches!(finding_owner("/digest",("registries","/digest"),("digest",""),empty,false,true),Request(_)));
    expect_status_true(matches!(finding_owner("",("filemap","/0"),empty,empty,false,false),
        Document {endpoint,role,pointer} if scope_text::equal_text(endpoint,"candidate")
            && scope_text::equal_text(role,"filemap") && scope_text::equal_text(pointer,"/0")));
    expect_status_true(matches!(finding_owner("",("registries","/filemap/0"),("filemap","/0"),empty,true,false),
        Document {endpoint,role,pointer} if scope_text::equal_text(endpoint,"candidate")
            && scope_text::equal_text(role,"filemap") && scope_text::equal_text(pointer,"/0")));
    expect_status_true(matches!(finding_owner("",("registries","/candidate/filemap/0"),("candidate","/filemap/0"),("filemap","/0"),true,false),
        Document {endpoint,role,pointer} if scope_text::equal_text(endpoint,"candidate")
            && scope_text::equal_text(role,"filemap") && scope_text::equal_text(pointer,"/0")));
    expect_status_true(matches!(finding_owner("",("registries","/base/filemap/0"),("base","/filemap/0"),("filemap","/0"),false,false),
        Document {endpoint,role,pointer} if scope_text::equal_text(endpoint,"base")
            && scope_text::equal_text(role,"filemap") && scope_text::equal_text(pointer,"/0")));
    expect_status_true(matches!(finding_owner("",("registries","/base/filemap/0"),("base","/filemap/0"),("filemap","/0"),true,false),Unknown));
    expect_status_true(matches!(finding_owner("",("registries","/missing"),("bogus",""),empty,false,true),Unknown));
}

}

verus! {
// Ranks are assigned by the byte ordering of all distinct binding and predecessor IDs.
#[cfg_attr(not(verus_keep_ghost), test)]
fn judge_declarations_reject_the_first_error_before_checking_references() {
    use policy::judge_schedule::{Declaration, Error, schedule};
    let modes = vec!["evaluate".to_string()];
    proof { reveal_strlit("inventory"); reveal_strlit("evaluate"); reveal_strlit("every-delta"); reveal_strlit("other"); }
    let bad = vec!["inventory".to_string()];
    let rows = vec![
        Declaration { id: 0, empty: false, selector: "every-delta", modes: &modes, after: vec![8, 8] },
        Declaration { id: 0, empty: true, selector: "bad", modes: &bad, after: vec![] },
    ];
    let result = schedule(&rows, "every-delta", "evaluate");
    expect_status_true(matches!(result, Err(Error::DuplicatePredecessor)));
    let missing = vec![
        Declaration { id: 1, empty: false, selector: "every-delta", modes: &modes, after: vec![3, 2] },
    ];
    expect_status_true(matches!(schedule(&missing, "every-delta", "evaluate"), Err(Error::Missing(0, 0))));
    let multiple = vec![
        Declaration { id: 0, empty: false, selector: "every-delta", modes: &modes, after: vec![2] },
        Declaration { id: 1, empty: false, selector: "every-delta", modes: &modes, after: vec![0, 4, 5] },
        Declaration { id: 2, empty: false, selector: "every-delta", modes: &modes, after: vec![3] },
    ];
    expect_status_true(matches!(schedule(&multiple, "every-delta", "evaluate"), Err(Error::Missing(1, 1))));
    proof {
        assert("evaluate"@[0] != "inventory"@[0]);
        assert("every-delta"@[0] != "other"@[0]);
        assert(!policy::judge_schedule::admitted(missing@, 1, "every-delta", "inventory"));
        assert(!policy::judge_schedule::admitted(missing@, 1, "other", "evaluate"));
    }
    expect_status_true(matches!(schedule(&missing, "every-delta", "inventory"), Err(Error::Transport)));
    expect_status_true(matches!(schedule(&missing, "other", "evaluate"), Err(Error::Transport)));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn judge_order_reconsiders_newly_ready_ids_after_every_step() {
    use policy::judge_schedule::{Declaration, Error, schedule};
    let modes = vec!["evaluate".to_string()];
    let rows = vec![
        Declaration { id: 2, empty: false, selector: "all", modes: &modes, after: vec![] },
        Declaration { id: 0, empty: false, selector: "all", modes: &modes, after: vec![1] },
        Declaration { id: 1, empty: false, selector: "all", modes: &modes, after: vec![] },
    ];
    match schedule(&rows, "all", "evaluate") {
        Ok(order) => {
            expect_status_true(order.len() == 3);
            expect_status_true(order[0] == 2 && order[1] == 1 && order[2] == 0);
        },
        Err(_) => expect_status_true(false),
    }
    let blocked = vec![
        Declaration { id: 1, empty: false, selector: "all", modes: &modes, after: vec![0] },
        Declaration { id: 0, empty: false, selector: "all", modes: &modes, after: vec![1] },
        Declaration { id: 2, empty: false, selector: "all", modes: &modes, after: vec![] },
    ];
    expect_status_true(matches!(schedule(&blocked, "all", "evaluate"), Err(Error::Cycle)));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn ready_choice_uses_id_order_and_releases_dependents() {
    use policy::judge_schedule::{Declaration, next_ready};
    let modes = vec!["evaluate".to_string()];
    let rows = vec![
        Declaration { id: 2, empty: false, selector: "all", modes: &modes, after: vec![] },
        Declaration { id: 0, empty: false, selector: "all", modes: &modes, after: vec![1] },
        Declaration { id: 1, empty: false, selector: "all", modes: &modes, after: vec![] },
    ];
    let mut pending = std::collections::BTreeMap::new();
    pending.insert(2usize, 0usize);
    pending.insert(0usize, 1usize);
    pending.insert(1usize, 2usize);
    proof {
        assert(policy::judge_schedule::ready(rows@, pending@, 1));
        assert(rows@[1].after@[0] == 1);
        assert(pending@.contains_key(rows@[pending@[0] as int].after@[0]));
        assert(!policy::judge_schedule::ready(rows@, pending@, 0));
    }
    expect_status_true(matches!(next_ready(&rows, &pending), Some(1)));
    pending.remove(&1usize);
    assert(policy::judge_schedule::ready(rows@, pending@, 0));
    expect_status_true(matches!(next_ready(&rows, &pending), Some(0)));
    let cycle = vec![
        Declaration { id: 0, empty: false, selector: "all", modes: &modes, after: vec![2] },
        Declaration { id: 2, empty: false, selector: "all", modes: &modes, after: vec![0] },
    ];
    pending.insert(0usize, 0usize);
    pending.insert(2usize, 1usize);
    proof {
        assert(pending@.contains_key(cycle@[pending@[0] as int].after@[0]));
        assert(pending@.contains_key(cycle@[pending@[2] as int].after@[0]));
        assert(!policy::judge_schedule::ready(cycle@, pending@, 0));
        assert(!policy::judge_schedule::ready(cycle@, pending@, 2));
    }
    expect_status_true(next_ready(&cycle, &pending).is_none());
}
#[cfg_attr(not(verus_keep_ghost), test)]
fn judge_walk_emits_a_ready_binding_and_rejects_a_self_cycle() {
    use policy::judge_schedule::{Declaration, Error, walk};
    let modes: Vec<String> = Vec::new();
    let rows = vec![Declaration { id: 5, empty: false, selector: "", modes: &modes, after: vec![] }];
    let mut pending = std::collections::BTreeMap::new();
    pending.insert(5usize, 0usize);
    proof {
        let initial = pending@;
        assert(policy::judge_schedule::ready(rows@, initial, 5));
        assert(!policy::judge_schedule::stalled(rows@, initial)) by {
            assert forall|prefix: Seq<usize>, left: Map<usize, usize>|
                policy::judge_schedule::walked(rows@, initial, prefix, left)
                && prefix.len() + left.len() == initial.len() && left.len() > 0
                implies policy::judge_schedule::ready(rows@, left, 5) by {
                    assert(prefix.len() == 0);
                    assert(left == initial);
                }
        }
    }
    match walk(&rows, pending) {
        Ok(order) => { expect_status_true(order.len() == 1 && order[0] == 0); },
        Err(_) => expect_status_true(false),
    }
    let blocked = vec![Declaration { id: 5, empty: false, selector: "", modes: &modes, after: vec![5] }];
    let mut remaining = std::collections::BTreeMap::new();
    remaining.insert(5usize, 0usize);
    match walk(&blocked, remaining) {
        Ok(order) => {
            proof {
                assert(order.len() == 1);
                assert(order@[0] == 0);
                assert(blocked@[0].after@[0] == 5);
                assert(remaining@.contains_key(blocked@[0].after@[0]));
                assert(!policy::judge_schedule::ready(blocked@, remaining@, 5));
            }
            expect_status_true(false);
        },
        Err(e) => expect_status_true(matches!(e, Error::Cycle)),
    }
}


}

#[cfg(not(verus_keep_ghost))]
#[test]
fn filemap_siblings_use_same_directory_and_case_sensitive_git_order() {
    use chrono_harness::facts::{filemap_sibling_paths, parse_tree};
    let tree = |names: &[&str], mode: &str| {
        let mut bytes = Vec::new();
        for name in names {
            bytes.extend(format!("{mode} blob {}\t{name}\0", "1".repeat(40)).as_bytes());
        }
        parse_tree(&bytes).unwrap()
    };
    let root = "maps/FILEMAP.json";
    let files = tree(
        &[
            root,
            "maps/filemap.z.json",
            "maps/filemap..json",
            "maps/filemap.A.json",
            "maps/nested/filemap.b.json",
            "filemap.c.json",
            "maps/Filemap.a.json",
            "maps/filemap.a.JSON",
            "maps/filemap.json",
        ],
        "100644",
    );
    assert_eq!(
        filemap_sibling_paths(root, &files).unwrap(),
        [
            "maps/filemap..json",
            "maps/filemap.A.json",
            "maps/filemap.z.json"
        ]
    );
    assert_eq!(
        filemap_sibling_paths("filemap.c.json", &files).unwrap(),
        Vec::<String>::new()
    );
    assert_eq!(
        filemap_sibling_paths("FILEMAP.json", &files).unwrap(),
        ["filemap.c.json"]
    );
    assert!(
        filemap_sibling_paths(root, &tree(&["maps/filemap.link.json"], "120000"))
            .unwrap_err()
            .contains("maps/filemap.link.json")
    );
}

#[cfg(all(unix, not(verus_keep_ghost)))]
#[test]
fn lease_creation_checks_the_expected_binding_before_reopening_the_path() {
    use chrono_harness::ownership::{Lease, identity};
    let root = tempfile::tempdir().unwrap();
    let path = root.path().join("lease");
    let parked = root.path().join("parked");
    let result = Lease::acquire_observed(&path, Some("other"), true, true, None, || {
        std::fs::rename(&path, &parked).unwrap();
    });
    assert_eq!(
        result.err().unwrap(),
        "ownership lease identity changed; preserve work"
    );
    let original = identity(&parked).unwrap();
    let held = Lease::acquire_observed(&parked, None, true, false, None, || {
        panic!("reopened an existing lease")
    })
    .unwrap()
    .unwrap();
    assert_eq!(held.id(), original);
    assert!(!held.newly_created());
    assert!(Lease::acquire(&parked, Some(&original), true, false, None).is_err());
}

#[cfg(all(unix, not(verus_keep_ghost)))]
#[test]
fn lease_copy_keeps_the_original_lock_but_rejects_replacement() {
    use chrono_harness::ownership::Lease;
    use std::time::Duration;
    let root = tempfile::tempdir().unwrap();
    let path = root.path().join("lease");
    let parked = root.path().join("parked");
    let held = Lease::acquire(&path, None, true, false, Some(Duration::ZERO))
        .unwrap()
        .unwrap();
    assert!(held.newly_created());
    let copy = held.capability().unwrap();
    let competing = |wait| Lease::acquire(&path, Some(held.id()), false, true, wait);
    assert!(competing(None).unwrap().is_none());
    assert_eq!(
        competing(Some(Duration::ZERO)).err().unwrap(),
        format!(
            "automatic cleanup admission remains busy at {}; kernel ownership was not expired",
            path.display()
        )
    );
    std::fs::rename(&path, &parked).unwrap();
    std::fs::write(&path, []).unwrap();
    assert_eq!(
        held.capability().unwrap_err(),
        "held ownership lease identity changed"
    );
    drop(held);
    let exclusive = || Lease::acquire(&parked, None, false, true, None).unwrap();
    assert!(exclusive().is_none());
    drop(copy);
    assert!(exclusive().is_some());
}

#[cfg(all(unix, not(verus_keep_ghost)))]
#[test]
fn directory_lease_distinguishes_busy_from_timeout_and_replaced_path() {
    use chrono_harness::ownership::DirectoryLease;
    use std::time::Duration;
    let root = tempfile::tempdir().unwrap();
    let path = root.path().join("object");
    std::fs::create_dir(&path).unwrap();
    let held = DirectoryLease::acquire_local(&path, false, Some(Duration::ZERO))
        .unwrap()
        .unwrap();
    assert!(
        DirectoryLease::acquire(&path, false, None)
            .unwrap()
            .is_some()
    );
    assert!(
        DirectoryLease::acquire(&path, true, None)
            .unwrap()
            .is_none()
    );
    assert_eq!(
        DirectoryLease::acquire(&path, true, Some(Duration::ZERO))
            .err()
            .unwrap(),
        format!(
            "addressed directory remains busy at {}; ownership was not expired",
            path.display()
        )
    );
    std::fs::rename(&path, root.path().join("parked")).unwrap();
    std::fs::create_dir(&path).unwrap();
    assert_eq!(
        held.stable().unwrap_err(),
        "held metadata directory identity changed"
    );
}

#[cfg(all(unix, not(verus_keep_ghost)))]
#[test]
fn unused_creation_callback_holds_its_reader_through_exclusive_admission() {
    use chrono_harness::ownership::Lease;
    let root = tempfile::tempdir().unwrap();
    let path = root.path().join("lease");
    let reader = Lease::acquire(&path, None, true, false, None)
        .unwrap()
        .unwrap();
    let shared = Lease::acquire(&path, Some(reader.id()), false, false, None)
        .unwrap()
        .unwrap();
    drop(shared);
    let competing = Lease::acquire_observed(&path, None, true, true, None, move || drop(reader));
    assert!(competing.unwrap().is_none());
    assert!(
        Lease::acquire(&path, None, false, true, None)
            .unwrap()
            .is_some()
    );
}
