//! 参数原文保全、首错和两种位置的独立预期，同时执行 Verus 与 Rust。
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
#[path = "support/diagnostics_mock.rs"]
mod diagnostics_mock;
#[cfg(verus_keep_ghost)]
#[path = "../../runner/src/verified_cli.rs"]
mod policy;
#[cfg(verus_keep_ghost)]
#[path = "runtime_logging.rs"]
mod runtime_logging;
#[cfg(not(verus_keep_ghost))]
use chrono_harness::verified_cli as policy;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

verus! {

broadcast use {vstd::string::axiom_str_literal_len, vstd::string::axiom_str_literal_get_char};

fn expect_true(value: bool)
    requires value,
{
    if !value { panic!(); }
}

#[cfg(verus_keep_ghost)]
fn locale_selection_does_not_require_lower_priority_reads() {
    proof { reveal_strlit("C"); reveal_strlit("zh-CN"); }
    let first = |key: &'static str| -> (out: Option<String>)
        requires key == "LC_ALL",
        ensures out is Some && out->Some_0@ == "C"@,
        { Some("C".to_owned()) };
    let _ = policy::localized_message("english", "chinese", first);

    let second = |key: &'static str| -> (out: Option<String>)
        requires key == "LC_ALL" || key == "LC_MESSAGES",
        ensures if key == "LC_ALL" { out is None }
            else { out is Some && out->Some_0@ == "zh-CN"@ },
        {
            if policy::identifiers::equal_text(key, "LC_ALL") { None } else { Some("zh-CN".to_owned()) }
        };
    let _ = policy::localized_message("english", "chinese", second);
}

#[cfg(verus_keep_ghost)]
fn projection_failure_keeps_the_code_and_uses_the_same_report() {
    use policy::short_console::{complete_projection, fallback_text};

    let skip = |_: u8, _: &'static str, error: String| -> String
        requires false,
        { error };
    let projected = complete_projection(2, "report", Ok("console".to_owned()), skip);
    expect_true(projected.0 == 2);
    expect_true(projected.1.as_str() == "console");

    let render = |code: u8, report: &'static str, error: String| -> (out: String)
        requires code == 19, report == "report", error@ == "bad"@,
        ensures out@ == "fallback"@,
        { "fallback".to_owned() };
    let projected = complete_projection(19, "report", Err("bad".to_owned()), render);
    expect_true(projected.0 == 19);
    expect_true(projected.1.as_str() == "fallback");

    let retained = fallback_text("prefix ".to_owned(), "bad", Some("sealed"), Some("latest"));
    assert(retained@.skip(retained@.len() - ("sealed"@ + "\n"@).len()) =~= "sealed"@ + "\n"@);
    let report_path = fallback_text("prefix ".to_owned(), "bad", None, Some("latest"));
    assert(report_path@.skip(report_path@.len() - ("latest"@ + "\n"@).len()) =~= "latest"@ + "\n"@);
    let unavailable = fallback_text("prefix ".to_owned(), "bad", None, None);
    let ghost suffix = "Original report locator unavailable in serialized result.\n"@;
    assert(unavailable@.skip(unavailable@.len() - suffix.len()) =~= suffix);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn callsites_are_published_once_per_subscriber() {
    let mut seen = std::collections::HashSet::new();
    let emit = |n: u8| -> (out: u8) requires n < 10, ensures out == n + 1, { n + 1 };
    let never = |_n: u8| -> u8 requires false, { panic!() };
    let first = policy::publish_new_callsite(&mut seen, 7, 0, emit);
    expect_true(first == 1);
    let repeat = policy::publish_new_callsite(&mut seen, 7, first, never);
    expect_true(repeat == 1);
    let other = policy::publish_new_callsite(&mut seen, 9, repeat, emit);
    expect_true(other == 2);
    let duplicate = policy::publish_new_callsite(&mut seen, 9, other, never);
    expect_true(duplicate == 2);
    let mut fresh = std::collections::HashSet::new();
    expect_true(policy::publish_new_callsite(&mut fresh, 7, duplicate, emit) == 3);
}

fn expect_text(actual: &str, expected: &str)
    requires actual@ == expected@,
{
    expect_true(actual.to_owned() == expected.to_owned());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn complete_valid_arguments_keep_empty_unicode_replacement_and_duplicates() {
    let input = [Some("tool"), Some(""), Some("目录/é/�"), Some("same"), Some("same")];
    let output = policy::decoded_arguments(&input);
    match output {
        Ok(texts) => {
            expect_true(texts.len() == 5);
            expect_text(texts[0], "tool");
            expect_text(texts[1], "");
            expect_text(texts[2], "目录/é/�");
            expect_text(texts[3], "same");
            expect_text(texts[4], "same");
        },
        Err(_) => panic!(),
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn empty_input_and_empty_program_name_remain_valid_text() {
    match policy::decoded_arguments(&[]) {
        Ok(texts) => expect_true(texts.len() == 0),
        Err(_) => panic!(),
    }
    match policy::decoded_arguments(&[Some("")]) {
        Ok(texts) => {
            expect_true(texts.len() == 1);
            expect_text(texts[0], "");
        },
        Err(_) => panic!(),
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn invalid_program_name_has_no_user_argument_index() {
    match policy::decoded_arguments(&[None, Some("--help"), None]) {
        Err(error) => {
            expect_true(error.argv_index == 0);
            expect_true(error.argument_index.is_none());
        },
        Ok(_) => panic!(),
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn first_invalid_user_argument_wins_over_later_failures() {
    match policy::decoded_arguments(&[Some("tool"), Some("check"), None, Some(""), None]) {
        Err(error) => {
            expect_true(error.argv_index == 2);
            expect_true(error.argument_index == Some(1));
        },
        Ok(_) => panic!(),
    }
    match policy::decoded_arguments(&[Some("tool"), Some(""), Some("�"), None]) {
        Err(error) => {
            expect_true(error.argv_index == 3);
            expect_true(error.argument_index == Some(2));
        },
        Ok(_) => panic!(),
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn judge_arguments_require_the_complete_exact_protocol_or_version() {
    proof {
        reveal_strlit("--version"); reveal_strlit("--protocol"); reveal_strlit("chrono-judge/v1");
        reveal_strlit("--Version"); reveal_strlit("--version\0");
        reveal_strlit("chrono-judge/v1\n"); reveal_strlit("chrono-judge/v1\0");
        reveal_strlit("chrono-judge/v10"); reveal_strlit("Chrono-judge/v1"); reveal_strlit("目录/é");
        assert("--version"@.len() == 9); assert("--protocol"@.len() == 10);
        assert("--version\0"@.len() == 10); assert("chrono-judge/v1"@.len() == 15);
        assert("chrono-judge/v1\n"@.len() == 16); assert("chrono-judge/v1\0"@.len() == 16);
        assert("chrono-judge/v10"@.len() == 16); assert("目录/é"@.len() == 4);
        assert("Chrono-judge/v1"@[0] != "chrono-judge/v1"@[0]);
        assert("--version"@ != "--protocol"@);
        assert("--Version"@[2] != "--version"@[2]);
        assert("--Version"@ != "--version"@);
    }
    expect_true(matches!(policy::judge_mode(&["--version"]), policy::JudgeMode::Version));
    expect_true(matches!(policy::judge_mode(&["--protocol", "chrono-judge/v1"]), policy::JudgeMode::Protocol));
    expect_true(matches!(policy::judge_mode(&[]), policy::JudgeMode::Usage));
    expect_true(matches!(policy::judge_mode(&["--version", "extra"]), policy::JudgeMode::Usage));
    expect_true(matches!(policy::judge_mode(&["--Version"]), policy::JudgeMode::Usage));
    expect_true(matches!(policy::judge_mode(&["--version\0"]), policy::JudgeMode::Usage));
    expect_true(matches!(policy::judge_mode(&["--protocol"]), policy::JudgeMode::Usage));
    expect_true(matches!(policy::judge_mode(&["--protocol", "chrono-judge/v1", ""]), policy::JudgeMode::Usage));
    expect_true(matches!(policy::judge_mode(&["--protocol", "chrono-judge/v1\n"]), policy::JudgeMode::Usage));
    expect_true(matches!(policy::judge_mode(&["--protocol", "chrono-judge/v1\0"]), policy::JudgeMode::Usage));
    expect_true(matches!(policy::judge_mode(&["--protocol", "chrono-judge/v10"]), policy::JudgeMode::Usage));
    expect_true(matches!(policy::judge_mode(&["--protocol", "Chrono-judge/v1"]), policy::JudgeMode::Usage));
    expect_true(matches!(policy::judge_mode(&["--protocol", "目录/é"]), policy::JudgeMode::Usage));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn judge_read_bound_is_inclusive_and_a_native_read_error_always_rejects() {
    expect_true(policy::MAX_JUDGE_REQUEST_BYTES == 67108864);
    expect_true(policy::JUDGE_READ_LIMIT == 67108865);
    expect_true(policy::judge_request_admissible(true, 0));
    expect_true(policy::judge_request_admissible(true, 67108863));
    expect_true(policy::judge_request_admissible(true, 67108864));
    expect_true(!policy::judge_request_admissible(true, 67108865));
    expect_true(!policy::judge_request_admissible(true, usize::MAX));
    expect_true(!policy::judge_request_admissible(false, 0));
    expect_true(!policy::judge_request_admissible(false, 67108864));
    expect_true(!policy::judge_request_admissible(false, usize::MAX));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn judge_owned_arguments_keep_the_original_count_and_complete_text() {
    proof {
        reveal_strlit("--version"); reveal_strlit("--protocol");
        assert("--version"@.len() == 9); assert("--protocol"@.len() == 10);
    }
    expect_true(matches!(policy::judge_owned_mode(&[]), policy::JudgeMode::Usage));
    expect_true(matches!(policy::judge_owned_mode(&["--version".to_owned()]), policy::JudgeMode::Version));
    expect_true(matches!(policy::judge_owned_mode(&["--protocol".to_owned(), "chrono-judge/v1".to_owned()]), policy::JudgeMode::Protocol));
    expect_true(matches!(policy::judge_owned_mode(&["--version".to_owned(), "".to_owned()]), policy::JudgeMode::Usage));
    expect_true(matches!(policy::judge_owned_mode(&["--protocol".to_owned(), "chrono-judge/v1".to_owned(), "目录\0\né".to_owned()]), policy::JudgeMode::Usage));
}

struct Probe {
    stop: u8,
    exit: u8,
    trace: Vec<u8>,
    published: Vec<u8>,
}

spec fn step(before: Probe, after: Probe, tag: u8) -> bool {
    after.stop == before.stop && after.exit == before.exit
        && after.trace@ == before.trace@.push(tag)
}

spec fn payload(bytes: Seq<u8>) -> bool { bytes == seq![0u8, 255, 10, 195, 169] }

spec fn probe_result(stop: u8, exit: u8, out: (Probe, policy::JudgeOutcome<String>)) -> bool {
    out.0.stop == stop && out.0.exit == exit
        && out.0.trace@ == seq![1u8, 2, 3, 4, 5].subrange(0,
            if stop == 1 { 1 } else if stop == 2 { 2 } else if stop == 3 { 4 } else { 5 })
        && (if stop == 1 || stop == 2 || stop == 3 { out.0.published@.len() == 0 }
            else { payload(out.0.published@) })
        && match out.1 {
            policy::JudgeOutcome::ReadBound => stop == 1,
            policy::JudgeOutcome::Codec(error) =>
                (stop == 2 && error@ == "解码\0\né"@)
                || (stop == 3 && error@ == "编码\0\né"@),
            policy::JudgeOutcome::OutputFailed => stop == 4,
            policy::JudgeOutcome::Delivered(code) => stop != 1 && stop != 2 && stop != 3 && stop != 4 && code == exit,
            _ => false,
        }
}

fn run_probe(args: &[&str], stop: u8, exit: u8) -> (out: (Probe, policy::JudgeOutcome<String>))
    ensures match policy::judge_mode_spec(args@) {
        policy::JudgeMode::Protocol => probe_result(stop, exit, out),
        policy::JudgeMode::Version => out.0.trace@.len() == 0 && out.0.published@.len() == 0
            && out.1 == policy::JudgeOutcome::<String>::Version,
        policy::JudgeMode::Usage => out.0.trace@.len() == 0 && out.0.published@.len() == 0
            && out.1 == policy::JudgeOutcome::<String>::Usage,
    },
{
    let initial = Probe { stop, exit, trace: Vec::new(), published: Vec::new() };
    let ghost before = initial;
    let read = |mut state: Probe| -> (out: (Probe, Result<Vec<u8>, u8>))
        ensures step(state, out.0, 1), out.0.published@ == state.published@,
            match out.1 { Err(error) => state.stop == 1 && error == 71,
                Ok(bytes) => state.stop != 1 && payload(bytes@) },
    {
        state.trace.push(1);
        let result = if state.stop == 1 { Err(71) } else { Ok(vec![0, 255, 10, 195, 169]) };
        (state, result)
    };
    let decode = |mut state: Probe, bytes: Vec<u8>| -> (out: (Probe, Result<Vec<u8>, String>))
        ensures step(state, out.0, 2), out.0.published@ == state.published@,
            match out.1 { Err(error) => state.stop == 2 && error@ == "解码\0\né"@,
                Ok(request) => state.stop != 2 && request == bytes },
    {
        state.trace.push(2);
        let result = if state.stop == 2 { Err("解码\0\né".to_owned()) } else { Ok(bytes) };
        (state, result)
    };
    let judge = |mut state: Probe, request: Vec<u8>| -> (out: (Probe, Vec<u8>, u8))
        ensures step(state, out.0, 3), out.0.published@ == state.published@,
            out.1 == request, out.2 == state.exit,
    {
        state.trace.push(3);
        let exit = state.exit;
        (state, request, exit)
    };
    let encode = |mut state: Probe, response: Vec<u8>| -> (out: (Probe, Result<Vec<u8>, String>))
        ensures step(state, out.0, 4), out.0.published@ == state.published@,
            match out.1 { Err(error) => state.stop == 3 && error@ == "编码\0\né"@,
                Ok(bytes) => state.stop != 3 && bytes == response },
    {
        state.trace.push(4);
        let result = if state.stop == 3 { Err("编码\0\né".to_owned()) } else { Ok(response) };
        (state, result)
    };
    let publish = |mut state: Probe, bytes: Vec<u8>| -> (out: (Probe, Result<(), u8>))
        ensures step(state, out.0, 5), out.0.published == bytes,
            match out.1 { Err(error) => state.stop == 4 && error == 72,
                Ok(_) => state.stop != 4 },
    {
        state.trace.push(5);
        state.published = bytes;
        let result = if state.stop == 4 { Err(72) } else { Ok(()) };
        (state, result)
    };
    let out = policy::run_judge_entry(initial, policy::judge_mode(args), read, decode, judge, encode, publish);
    proof {
        if policy::judge_mode_spec(args@) == policy::JudgeMode::Protocol {
            let (s1, input) = choose|s1: Probe, input: Result<Vec<u8>, u8>|
                read.ensures((before,), (s1, input)) && match input {
                    Err(_) => out == (s1, policy::JudgeOutcome::<String>::ReadBound),
                    Ok(bytes) => if bytes.len() > 67108864 { out == (s1, policy::JudgeOutcome::<String>::ReadBound) }
                        else { policy::judge_decode_result(s1, bytes, decode, judge, encode, publish, out) },
                };
            assert(step(before, s1, 1));
            if let Ok(bytes) = input {
                assert(payload(bytes@));
                let (s2, decoded) = choose|s2: Probe, decoded: Result<Vec<u8>, String>|
                    decode.ensures((s1, bytes), (s2, decoded)) && match decoded {
                        Err(error) => out == (s2, policy::JudgeOutcome::Codec(error)),
                        Ok(request) => policy::judge_evaluation_result(s2, request, judge, encode, publish, out),
                    };
                assert(step(s1, s2, 2));
                if let Ok(request) = decoded {
                    let (s3, response, code) = choose|s3: Probe, response: Vec<u8>, code: u8|
                        judge.ensures((s2, request), (s3, response, code))
                        && policy::judge_encode_result(s3, response, code, encode, publish, out);
                    assert(step(s2, s3, 3));
                    let (s4, encoded) = choose|s4: Probe, encoded: Result<Vec<u8>, String>|
                        encode.ensures((s3, response), (s4, encoded)) && match encoded {
                            Err(error) => out == (s4, policy::JudgeOutcome::Codec(error)),
                            Ok(bytes) => policy::judge_publish_result(s4, bytes, code, publish, out),
                        };
                    assert(step(s3, s4, 4));
                    if let Ok(bytes) = encoded {
                        let (s5, result) = choose|s5: Probe, result: Result<(), u8>|
                            publish.ensures((s4, bytes), (s5, result)) && out.0 == s5
                            && out.1 == match result { Err(_) => policy::JudgeOutcome::<String>::OutputFailed,
                                Ok(_) => policy::JudgeOutcome::<String>::Delivered(code) };
                        assert(step(s4, s5, 5));
                        assert(payload(out.0.published@));
                    }
                }
            }
            assert(out.0.trace@ =~= seq![1u8, 2, 3, 4, 5].subrange(0,
                if stop == 1 { 1 } else if stop == 2 { 2 } else if stop == 3 { 4 } else { 5 }));
        }
    }
    out
}

fn expect_prefix(trace: &[u8], length: usize)
    requires length <= 5, trace@ == seq![1u8, 2, 3, 4, 5].subrange(0, length as int),
{
    expect_true(trace.len() == length);
    let mut i = 0;
    while i < length
        invariant i <= length, length <= 5,
            trace@ == seq![1u8, 2, 3, 4, 5].subrange(0, length as int),
        decreases length - i,
    {
        expect_true(trace[i] == (i + 1) as u8);
        i += 1;
    }
}

fn expect_payload(bytes: &[u8])
    requires payload(bytes@),
{
    expect_true(bytes.len() == 5);
    expect_true(bytes[0] == 0);
    expect_true(bytes[1] == 255);
    expect_true(bytes[2] == 10);
    expect_true(bytes[3] == 195);
    expect_true(bytes[4] == 169);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn judge_pipeline_stops_at_the_first_failure_and_keeps_complete_errors() {
    let (state, outcome) = run_probe(&["--protocol", "chrono-judge/v1"], 1, 0);
    expect_prefix(&state.trace, 1);
    expect_true(state.published.len() == 0);
    expect_true(matches!(outcome, policy::JudgeOutcome::ReadBound));
    let (state, outcome) = run_probe(&["--protocol", "chrono-judge/v1"], 2, 1);
    expect_prefix(&state.trace, 2);
    expect_true(state.published.len() == 0);
    match outcome { policy::JudgeOutcome::Codec(error) => expect_text(&error, "解码\0\né"), _ => panic!() }
    let (state, outcome) = run_probe(&["--protocol", "chrono-judge/v1"], 3, 2);
    expect_prefix(&state.trace, 4);
    expect_true(state.published.len() == 0);
    match outcome { policy::JudgeOutcome::Codec(error) => expect_text(&error, "编码\0\né"), _ => panic!() }
    let (state, outcome) = run_probe(&["--protocol", "chrono-judge/v1"], 4, 0);
    expect_prefix(&state.trace, 5);
    expect_payload(&state.published);
    expect_true(matches!(outcome, policy::JudgeOutcome::OutputFailed));
}

fn delivered_case(exit: u8) {
    let (state, outcome) = run_probe(&["--protocol", "chrono-judge/v1"], 0, exit);
    expect_prefix(&state.trace, 5);
    expect_payload(&state.published);
    match outcome { policy::JudgeOutcome::Delivered(code) => expect_true(code == exit), _ => panic!() }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn judge_success_keeps_the_original_domain_exit_and_output_bytes() {
    delivered_case(0);
    delivered_case(1);
    delivered_case(2);
    delivered_case(255);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn judge_version_and_usage_do_not_read_decode_or_evaluate() {
    let (state, outcome) = run_probe(&["--version"], 1, 255);
    expect_true(state.trace.len() == 0);
    expect_true(state.published.len() == 0);
    expect_true(matches!(outcome, policy::JudgeOutcome::Version));
    let (state, outcome) = run_probe(&[], 4, 255);
    expect_true(state.trace.len() == 0);
    expect_true(state.published.len() == 0);
    expect_true(matches!(outcome, policy::JudgeOutcome::Usage));
}

fn finish_probe(outcome: policy::JudgeOutcome<String>) -> (out: (Vec<u8>, String, u8))
    ensures match outcome {
        policy::JudgeOutcome::Version => out.0@ == seq![7u8] && out.1@ == ""@ && out.2 == 0,
        policy::JudgeOutcome::Usage => out.0@ == seq![8u8] && out.1@ == ""@ && out.2 == 2,
        policy::JudgeOutcome::ReadBound => out.0@ == seq![9u8] && out.1@ == ""@ && out.2 == 2,
        policy::JudgeOutcome::Codec(error) => out.0@ == seq![10u8] && out.1 == error && out.2 == 2,
        policy::JudgeOutcome::OutputFailed => out.0@.len() == 0 && out.1@ == ""@ && out.2 == 2,
        policy::JudgeOutcome::Delivered(exit) => out.0@.len() == 0 && out.1@ == ""@ && out.2 == exit,
    },
{
    let version = |mut state: (Vec<u8>, String)| -> (out: (Vec<u8>, String))
        ensures out.0@ == state.0@.push(7), out.1 == state.1,
    { state.0.push(7); state };
    let usage = |mut state: (Vec<u8>, String)| -> (out: (Vec<u8>, String))
        ensures out.0@ == state.0@.push(8), out.1 == state.1,
    { state.0.push(8); state };
    let bound = |mut state: (Vec<u8>, String)| -> (out: (Vec<u8>, String))
        ensures out.0@ == state.0@.push(9), out.1 == state.1,
    { state.0.push(9); state };
    let codec = |mut state: (Vec<u8>, String), error: String| -> (out: (Vec<u8>, String))
        ensures out.0@ == state.0@.push(10), out.1 == error,
    { state.0.push(10); (state.0, error) };
    let ((trace, error), exit) = policy::finish_judge_entry(
        (Vec::new(), "".to_owned()), outcome, version, usage, bound, codec,
    );
    (trace, error, exit)
}

fn expect_emission(trace: &[u8], tag: u8)
    requires trace@ == seq![tag],
{
    expect_true(trace.len() == 1);
    expect_true(trace[0] == tag);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn judge_finish_emits_only_the_selected_diagnostic_and_keeps_exit_codes() {
    proof { reveal_strlit(""); }
    let (trace, error, exit) = finish_probe(policy::JudgeOutcome::Version);
    expect_emission(&trace, 7); expect_text(&error, ""); expect_true(exit == 0);
    let (trace, error, exit) = finish_probe(policy::JudgeOutcome::Usage);
    expect_emission(&trace, 8); expect_text(&error, ""); expect_true(exit == 2);
    let (trace, error, exit) = finish_probe(policy::JudgeOutcome::ReadBound);
    expect_emission(&trace, 9); expect_text(&error, ""); expect_true(exit == 2);
    let (trace, error, exit) = finish_probe(policy::JudgeOutcome::Codec("完整错误\0\né".to_owned()));
    expect_emission(&trace, 10); expect_text(&error, "完整错误\0\né"); expect_true(exit == 2);
    let (trace, error, exit) = finish_probe(policy::JudgeOutcome::OutputFailed);
    expect_true(trace.len() == 0); expect_text(&error, ""); expect_true(exit == 2);
    let (trace, error, exit) = finish_probe(policy::JudgeOutcome::Delivered(1));
    expect_true(trace.len() == 0); expect_text(&error, ""); expect_true(exit == 1);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn only_matching_log_errors_claim_the_first_observed_writer() {
    use std::collections::VecDeque;
    let mut writers = VecDeque::new();
    writers.push_back(17u8);
    writers.push_back(23u8);
    let other = |x: &u8| -> (value: bool) ensures value == (*x == 23) { *x == 23 };
    let first = |x: &u8| -> (value: bool) ensures value == (*x == 17) { *x == 17 };
    expect_true(policy::take_matching_front(&mut writers, other).is_none());
    match policy::take_matching_front(&mut writers, first) {
        Some(x) => expect_true(x == 17),
        None => panic!(),
    }
    match policy::take_matching_front(&mut writers, other) {
        Some(x) => expect_true(x == 23),
        None => panic!(),
    }
    expect_true(policy::take_matching_front(&mut writers, other).is_none());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn writer_records_require_the_exact_code_native_number_and_message() {
    proof {
        reveal_strlit("E_LOG_IO"); reveal_strlit("E_LOG_I0");
        reveal_strlit("写入\0\né"); reveal_strlit("写入\0\nE");
        assert("E_LOG_IO"@[7] == 'O');
        assert("E_LOG_I0"@[7] == '0');
        assert("写入\0\né"@[4] == 'é');
        assert("写入\0\nE"@[4] == 'E');
    }
    let unused = || -> (s: String) requires false { panic!() };
    expect_true(!policy::writer_record_matches("E_LOG_IO", None, None, unused));
    expect_true(!policy::writer_record_matches("E_LOG_IO", Some((None, "any")), Some(9), unused));
    expect_true(!policy::writer_record_matches("E_LOG_I0", Some((None, "any")), None, unused));
    let original = || -> (s: String) ensures s@ == "写入\0\né"@ { "写入\0\né".to_owned() };
    expect_true(!policy::writer_record_matches("E_LOG_I0", Some((None, "写入\0\né")), None, original));
    expect_true(!policy::writer_record_matches("E_LOG_IO", Some((Some(-1), "写入\0\né")), None, original));
    expect_true(!policy::writer_record_matches("E_LOG_IO", Some((None, "写入\0\né")), Some(9), original));
    expect_true(!policy::writer_record_matches("E_LOG_IO", Some((Some(8), "写入\0\né")), Some(9), original));
    expect_true(!policy::writer_record_matches("E_LOG_IO", Some((Some(9), "写入\0\nE")), Some(9), original));
    expect_true(policy::writer_record_matches("E_LOG_IO", Some((Some(-1), "写入\0\né")), Some(-1), original));
    expect_true(policy::writer_record_matches("E_LOG_IO", Some((None, "写入\0\né")), None, original));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn errors_expose_the_observed_writer_then_the_recorded_source() {
    let wire = || -> (source: Option<u32>) ensures source == Some(15u32) { Some(15u32) };
    let empty = || -> (source: Option<u32>) ensures source.is_none() { None };
    let unused = || -> (s: Option<u32>) requires false { panic!() };
    match policy::received_source(Some(29u32), unused) {
        Some(x) => expect_true(x == 29),
        None => panic!(),
    }
    match policy::received_source(None, wire) {
        Some(x) => expect_true(x == 15),
        None => panic!(),
    }
    expect_true(policy::received_source(None, empty).is_none());
}

#[cfg(verus_keep_ghost)]
fn short_writes_preserve_the_last_accepted_byte() {
    use policy::publication::*;
    let mut n:usize = 0;
    let mut last = None;
    let bytes = [97u8,10,98];
    let first = written_prefix(&mut n,&mut last,&bytes,Ok::<usize,u8>(2));
    assert(first is Ok && n == 2 && last == Some(10u8));
    let zero = written_prefix(&mut n,&mut last,&bytes,Ok::<usize,u8>(0));
    let bad = written_prefix(&mut n,&mut last,&bytes,Err::<usize,u8>(8));
    assert(zero is Ok && bad == Err::<usize,u8>(8) && n == 2 && last == Some(10u8));
    let errno = || -> (e:u8) ensures e == 9 { 9 };
    let failed = native_result(-1,errno);
    let empty = native_result(0,errno);
    assert(failed == Err::<usize,u8>(9) && empty == Ok::<usize,u8>(0));
    let limit = native_count(usize::MAX);
    assert(limit == isize::MAX);
}

#[cfg(verus_keep_ghost)]
fn framing_retries_only_the_missing_separator() {
    use policy::publication::framed_write;
    let mut pending = true;
    let fail = |s:u8| -> (r:(u8,Result<(),u8>)) ensures r == (s,Err::<(),u8>(5))
        { (s,Err(5)) };
    let ok = |_:u8| -> (r:(u8,Result<(),u8>)) ensures r == (7u8,Ok::<(),u8>(()))
        { (7,Ok(())) };
    let event = |s:u8| -> (r:Result<usize,u8>) ensures r == Err::<usize,u8>(s) { Err(s) };
    let lost = framed_write(&mut pending,1u8,fail,event);
    assert(lost == Err::<usize,u8>(5) && pending);
    let retried = framed_write(&mut pending,2u8,ok,event);
    assert(retried == Err::<usize,u8>(7) && !pending);
    let next = framed_write(&mut pending,3u8,fail,event);
    assert(next == Err::<usize,u8>(3) && !pending);
}

#[cfg(verus_keep_ghost)]
fn diagnostic_failures_do_not_replace_the_business_error() {
    use policy::publication::*;
    let first = || -> (o:Option<u8>) ensures o == Some(1u8) { Some(1) };
    let second = || -> (o:Option<u8>) ensures o == Some(2u8) { Some(2) };
    let join = |a:u8,b:u8| -> (r:u8) ensures r == if a == 1 && b == 2 { 12u8 } else { 0u8 }
        { if a == 1 && b == 2 { 12 } else { 0 } };
    let attempt = attempt_channels(first,second,join);
    assert(attempt == Err::<(),u8>(12));
    let empty = |_:&u8,_:bool| -> (d:std::collections::VecDeque<u8>) ensures d@.len() == 0
        { std::collections::VecDeque::new() };
    let failed = finish_output(7,attempt,Some(10u8),empty,join);
    let ok = finish_output(7,Ok::<(),u8>(()),None,empty,join);
    assert(failed == Err::<u8,u8>(12) && ok == Ok::<u8,u8>(7));
}

#[cfg(verus_keep_ghost)]
fn diagnostic_context_uses_only_the_first_complete_flag() {
    use policy::diagnostic_session::*;
    let flag = |v: &u8, key: &'static str| -> (yes: bool)
        requires key@ == "--host-root"@,
        ensures yes == (*v == 1),
        { *v == 1 };
    let args = [7u8, 1, 9, 1, 8];
    let root = root_argument(&args, flag);
    assert(!flag.ensures((&args@[1],"--host-root"),false));
    assert(root == Some(&9u8));
    let orphan = root_argument(&[7u8, 1], flag);
    assert(orphan.is_none());
    let pair = [1u8, 1, 9];
    let adjacent = root_argument(&pair, flag);
    assert(!flag.ensures((&pair@[0],"--host-root"),false));
    assert(adjacent == Some(&1u8));
    let path = |v: &u8| -> (p: u8) ensures p == *v, { *v };
    let unused = || -> Result<u8,u8> requires false, { panic!() };
    let decode = |v: &u8| -> (text: Option<&str>)
        requires *v == 7, ensures text == Some("run"), { Some("run") };
    let context = resolve_context(&args,root,path,unused,decode);
    assert(context is Ok && context->Ok_0.0 == 9 && context->Ok_0.1@ == "run"@);
    let current = || -> (p:Result<u8,u8>) ensures p == Ok::<u8,u8>(3), { Ok(3) };
    let bad = |_: &u8| -> (text:Option<&str>) ensures text == None, { None };
    let fallback = resolve_context(&[7u8],None,path,current,bad);
    assert(fallback is Ok && fallback->Ok_0.0 == 3 && fallback->Ok_0.1@ == ""@);
    let empty = resolve_context(&[],None,path,current,bad);
    assert(empty is Ok && empty->Ok_0.0 == 3 && empty->Ok_0.1@ == ""@);
}

#[cfg(verus_keep_ghost)]
fn diagnostic_context_stops_on_lookup_failure_and_preserves_the_payload() {
    use policy::diagnostic_session::*;
    let no_path = |_: &u8| -> u8 requires false, { panic!() };
    let current = || -> (r: Result<u8,u8>) ensures r == Err::<u8,u8>(17), { Err(17) };
    let name = |_: &u8| -> Option<&str> requires false, { panic!() };
    let broken = resolve_context(&[7u8],None,no_path,current,name);
    let skip = |_:u8,_:&str,_:String,_:u8| -> Result<u8,u8> requires false, { panic!() };
    let failed = with_context(broken,"runner",0u8,skip);
    assert(failed == Err::<u8,u8>(17));
    let event = |root:u8,producer:&str,op:String,data:(usize,u8)| -> (out: Result<u8,u8>)
        requires root == 9 && producer@ == "runner"@ && op@ == "run"@ && data == (6usize,255u8),
        ensures out == Err::<u8,u8>(37),
        { Err(37) };
    let submitted = with_context(Ok((9u8,"run".to_owned())),"runner",(6usize,255u8),event);
    assert(submitted == Err::<u8,u8>(37));
}

#[cfg(verus_keep_ghost)]
fn diagnostics_mock_uses_only_the_selected_terminal_status() {
    use diagnostics_mock::scripted_exit;
    let code = scripted_exit(true, Some(37), 0);
    assert(code == Some(2u8));
    let code = scripted_exit(true, Some(256), 0);
    assert(code == Some(2u8));
    let code = scripted_exit(false, Some(37), 0);
    assert(code == Some(37u8));
    let code = scripted_exit(false, Some(255), 1);
    assert(code == Some(255u8));
    let code = scripted_exit(false, Some(256), 1);
    assert(code.is_none());
    let code = scripted_exit(false, None, 17);
    assert(code == Some(17u8));
}
#[cfg(verus_keep_ghost)]
fn cli_requires_ready_and_sends_the_initial_record_first() {
    use policy::diagnostic_session::*;
    let no_send = |_:u8, _:u8| -> Result<u8,u8> requires false, { panic!() };
    let no_error = || -> u8 requires false, { panic!() };
    let invalid = || -> (e:u8) ensures e == 17, { 17 };
    let broken = begin_cli(Err(15u8),9u8,Some(8u8),no_send,no_error);
    assert(broken == Err::<u8,u8>(15));
    let extra = begin_cli(Ok(Some((2usize,true))),9u8,Some(8u8),no_send,invalid);
    let refused = begin_cli(Ok(Some((1usize,false))),9u8,None,no_send,invalid);
    let scalar = begin_cli(Ok(None),9u8,None,no_send,invalid);
    assert(extra == Err::<u8,u8>(17) && refused == extra && scalar == extra);
    let ready = Ok::<Option<(usize,bool)>,u8>(Some((1usize,true)));
    let plain = begin_cli(ready,9u8,None,no_send,no_error);
    assert(plain == Ok::<u8,u8>(9));
    let fail = |writer:u8, event:u8| -> (out:Result<u8,u8>)
        requires writer == 9 && event == 8, ensures out == Err::<u8,u8>(33),
        { Err(33) };
    let first = begin_cli(ready,9u8,Some(8u8),fail,no_error);
    assert(first == Err::<u8,u8>(33));
}

#[cfg(verus_keep_ghost)]
fn cli_keeps_the_first_write_error_and_the_original_exit_frame() {
    use policy::diagnostic_session::*;
    let fail = || -> (out:Result<(),u8>) ensures out == Err::<(),u8>(12), { Err(12) };
    let never = || -> Result<(),u8> requires false, { panic!() };
    let last = |_:u8| -> Result<(),u8> requires false, { panic!() };
    let first = send_cli(Ok(()),fail);
    assert(first == Err::<(),u8>(12));
    let again = send_cli(first,never);
    let broken = end_cli(again,1,last);
    assert(broken == Err::<u8,u8>(12));
    let good = || -> (out:Result<(),u8>) ensures out == Ok::<(),u8>(()), { Ok(()) };
    let clean = send_cli(Ok(()),good);
    assert(clean is Ok);
    let finish = |code:u8| -> (out: Result<(),u8>)
        requires code == 255, ensures out == Ok::<(),u8>(()), { Ok(()) };
    let passed = end_cli(clean,255,finish);
    assert(passed == Ok::<u8,u8>(255));
    let write = |code:u8| -> (out:Result<(),u8>)
        requires code == 0, ensures out == Err::<(),u8>(11), { Err(11) };
    let failed = end_cli(Ok(()),0,write);
    assert(!write.ensures((0u8,),Ok::<(),u8>(())));
    assert(failed == Err::<u8,u8>(11));
}

#[cfg(verus_keep_ghost)]
fn trace_sessions_reject_out_of_phase_frames_and_keep_transport_errors() {
    use policy::diagnostic_session::*;
    let invalid = || -> (e:u8) ensures e == 42, { 42 };
    let never = || -> u8 requires false, { panic!() };
    let start = start_trace(Ok(Reply::<u8>::Ready),never);
    let early = start_trace(Ok(Reply::Finished(7u8)),never);
    let wrong = start_trace(Ok(Reply::<u8>::Accepted),invalid);
    let failed = start_trace(Err::<Reply<u8>,u8>(5),never);
    assert(start == Ok::<Option<u8>,u8>(None));
    assert(early == Ok::<Option<u8>,u8>(Some(7u8)));
    assert(wrong == Err::<Option<u8>,u8>(42) && failed == Err::<Option<u8>,u8>(5));
    let event = confirm_trace(Ok(Reply::<u8>::Accepted),never);
    let duplicate = confirm_trace(Ok(Reply::<u8>::Ready),invalid);
    let premature = confirm_trace(Ok(Reply::Finished(7u8)),invalid);
    let read = confirm_trace(Err::<Reply<u8>,u8>(14),never);
    assert(event is Ok && duplicate == Err::<(),u8>(42) && premature == duplicate);
    assert(read == Err::<(),u8>(14));
    let end = finish_trace(Ok(Reply::Finished(9u8)),never);
    let late = finish_trace(Ok(Reply::<u8>::Accepted),invalid);
    let eof = finish_trace(Err::<Reply<u8>,u8>(21),never);
    assert(end == Ok::<u8,u8>(9) && late == Err::<u8,u8>(42) && eof == Err::<u8,u8>(21));
}

#[cfg(verus_keep_ghost)]
fn trace_writes_and_flushes_acknowledge_the_actual_result() {
    use policy::diagnostic_session::*;
    let write = |sink:u8, bytes:String| -> (out:Result<(),u8>)
        requires sink == 2 && bytes@ == "é\n"@, ensures out == Err::<(),u8>(5),
        { Err(5) };
    let flush = |sink:u8| -> (out:Result<(),u8>)
        requires sink == 3, ensures out == Ok::<(),u8>(()), { Ok(()) };
    let ack = |result:Result<(),u8>| -> (out:Result<(),u8>)
        ensures out == match result { Ok(()) => Ok::<(),u8>(()), Err(_) => Err::<(),u8>(91) },
        { match result { Ok(()) => Ok(()), Err(_) => Err(91) } };
    let write_error = trace_step(Reply::<u8>::Write("é\n".to_owned()),2u8,write,flush,ack);
    let flushed = trace_step(Reply::<u8>::Flush,3u8,write,flush,ack);
    let received = trace_step(Reply::Finished(77u8),0u8,write,flush,ack);
    assert(write_error == Err::<Option<Reply<u8>>,u8>(91));
    assert(flushed == Ok::<Option<Reply<u8>>,u8>(None));
    assert(received == Ok::<Option<Reply<u8>>,u8>(Some(Reply::Finished(77u8))));
}

#[cfg(verus_keep_ghost)]
fn native_errors_remain_in_observation_order_even_without_a_matching_record() {
    use policy::diagnostic_session::*;
    let describe = |e:&u8| -> (out:u8) requires *e == 5, ensures out == 19, { 19 };
    let remember = |e:u8| requires e == 5, {};
    let empty = writer_confirmation(Ok(()),describe,remember);
    let failed = writer_confirmation(Err(5u8),describe,remember);
    assert(empty is None && failed == Some(19u8));
    let mut originals = std::collections::VecDeque::new();
    retain_writer(&mut originals,5u8);
    retain_writer(&mut originals,31u8);
    assert(originals@ == seq![5u8,31u8]);
    let wrap = |e:u8| -> (code:u8) ensures code == e, {e};
    let mut errors = trace_errors(Err::<Vec<u8>,u8>(42),wrap);
    append_writer_errors(&mut errors,&mut originals,wrap);
    assert(originals@.len() == 0 && errors@ == seq![42u8,5u8,31u8]);
    let unused = |_:u8| -> u8 requires false, { panic!() };
    let mut unchanged = trace_errors(Ok(errors),unused);
    append_writer_errors(&mut unchanged,&mut originals,wrap);
    assert(unchanged@ == seq![42u8,5u8,31u8]);
}

#[cfg(verus_keep_ghost)]
fn trace_exit_conflict_follows_the_original_errors() {
    use policy::diagnostic_session::trace_outcome;
    let never = || -> u8 requires false, { panic!() };
    let conflict = || -> (e:u8) ensures e == 52, { 52 };
    let disconnected = trace_outcome(Err::<Vec<u8>,u8>(19), None, never);
    assert(disconnected == Err::<Vec<u8>,u8>(19));
    let clean = trace_outcome(Ok::<_,u8>(Vec::new()), Some(0), never);
    assert(clean is Ok && clean->Ok_0@.len() == 0);
    let missing = trace_outcome(Ok::<_,u8>(Vec::new()), None, conflict);
    assert(missing is Ok && missing->Ok_0@ == seq![52u8]);
    let mut original = Vec::new();
    original.push(9u8);
    original.push(31u8);
    let matching = trace_outcome(Ok::<_,u8>(original), Some(2), never);
    assert(matching is Ok && matching->Ok_0@ == seq![9u8,31u8]);
    let wrong = trace_outcome(matching, Some(0), conflict);
    assert(wrong is Ok && wrong->Ok_0@ == seq![9u8,31u8,52u8]);
}

#[cfg(verus_keep_ghost)]
fn cli_reconciles_the_owner_and_business_outcomes_after_waiting() {
    use policy::diagnostic_session::*;
    let never = |_:u8| -> u8 requires false, { panic!() };
    let conflict = |code:u8| -> (e:u8) requires code == 0, ensures e == 88, { 88 };
    let reported = cli_outcome(Err(41u8),Some(2i32),never);
    let owner = cli_outcome(Ok(0u8),Some(2i32),never);
    let original = cli_outcome(Err(41u8),None,never);
    let exact = cli_outcome(Ok(255u8),Some(255i32),never);
    let wrong = cli_outcome(Ok(0u8),Some(37i32),conflict);
    let missing = cli_outcome(Ok(0u8),None,conflict);
    assert(reported == Ok::<u8,u8>(2) && owner == reported);
    assert(original == Err::<u8,u8>(41) && exact == Ok::<u8,u8>(255));
    assert(wrong == Err::<u8,u8>(88) && missing == wrong);
}

#[cfg(verus_keep_ghost)]
fn diagnostics_distinguish_eof_read_failure_and_policy_errors() {
    use policy::diagnostic_session::*;
    let eof = || -> (e:u8) ensures e == 6 { 6 };
    let decode = || -> (out:Result<u8,u8>) ensures out == Ok::<u8,u8>(9) { Ok(9) };
    let absent = reply_line(Ok(0),eof,decode);
    let broken = reply_line(Err(1u8),eof,decode);
    let present = reply_line(Ok(1),eof,decode);
    assert(absent == Err::<u8,u8>(6) && broken == Err::<u8,u8>(1) && present == Ok::<u8,u8>(9));
    let work = || -> (n:u8) ensures n == 5 { 5 };
    let logged = |_| -> (n:u8) ensures n == 2 { 2 };
    let bypass = logged_exit(Err(true),work,logged);
    let denied = logged_exit(Err(false),work,logged);
    let enabled = logged_exit(Ok(()),work,logged);
    assert(bypass == 5 && denied == 2 && enabled == 2);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn both_output_failures_keep_stdout_primary_and_stderr_secondary() {
    let unused = |a: u16, b: u16| -> (joined: u16) requires false { panic!() };
    expect_true(policy::channel_failures(None::<u16>, None, unused).is_ok());
    match policy::channel_failures(Some(17u16), None, unused) {
        Err(x) => expect_true(x == 17),
        Ok(()) => panic!(),
    }
    match policy::channel_failures(None, Some(43u16), unused) {
        Err(x) => expect_true(x == 43),
        Ok(()) => panic!(),
    }
    let combine = |a: u16, b: u16| -> (joined: u16)
        requires a == 17 && b == 43,
        ensures joined == a * 100 + b,
    { a * 100 + b };
    match policy::channel_failures(Some(17u16), Some(43u16), combine) {
        Err(x) => expect_true(x == 1743),
        Ok(()) => panic!(),
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn diagnostics_append_a_separator_only_after_a_non_newline_byte() {
    expect_true(!policy::needs_separator(None));
    expect_true(!policy::needs_separator(Some(10u8)));
    expect_true(policy::needs_separator(Some(13u8)));
    expect_true(policy::needs_separator(Some(0u8)));
    expect_true(policy::needs_separator(Some(255u8)));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn completed_projection_uses_the_exact_published_locator_if_present() {
    let prior = "old/报告\0";
    let actual = "new/记录\n路径";
    match policy::original_locator(Some(actual), Some(prior)) {
        Some(path) => expect_text(path, actual),
        None => panic!(),
    }
    match policy::original_locator(None, Some(prior)) {
        Some(path) => expect_text(path, prior),
        None => panic!(),
    }
    match policy::original_locator(Some(""), Some(prior)) {
        Some(path) => expect_text(path, ""),
        None => panic!(),
    }
    expect_true(policy::original_locator(None, None).is_none());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn the_short_console_preserves_failed_error_and_blocked_operation_rows() {
    proof {
        reveal_strlit("failed"); reveal_strlit("blocked"); reveal_strlit("passed");
        reveal_strlit("error"); assert("error"@.len() == 5);
        reveal_strlit("fail"); reveal_strlit("blocked "); reveal_strlit("");
        assert("passed"@[0] == 'p'); assert("failed"@[0] == 'f');
        assert("blocked"@[0] == 'b'); assert("fail"@.len() == 4);
        assert("blocked "@.len() == 8);
        assert(""@.len() == 0); assert("failed"@.len() == 6); assert("blocked"@.len() == 7);
    }
    expect_true(policy::display_operation("failed"));
    expect_true(policy::display_operation("error"));
    expect_true(policy::display_operation("blocked"));
    expect_true(!policy::display_operation("passed"));
    expect_true(!policy::display_operation("fail"));
    expect_true(!policy::display_operation("blocked "));
    expect_true(!policy::display_operation(""));
}

#[cfg(verus_keep_ghost)]
fn missing_and_embedded_failures_have_distinct_projection_rules() {
    use policy::short_console::{diagnosis, recover_tests};
    let message = "E_VERUS_RESULT: proof errors reported";
    expect_text(diagnosis(Some(message)), message);
    expect_text(diagnosis(None), "see original");
    let fields = vec!["other".to_string(), "tests".to_string()];
    expect_true(recover_tests(1, false, &fields));
    expect_true(!recover_tests(0, false, &fields));
    expect_true(!recover_tests(1, true, &fields));
    expect_true(!recover_tests(2, false, &Vec::new()));
}

}
