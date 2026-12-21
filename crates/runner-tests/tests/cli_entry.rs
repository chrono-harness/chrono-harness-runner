#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
#[path = "../../runner/src/main.rs"]
mod binary;
use binary::cli_entry::*;
use vstd::{prelude::*, vpanic as panic};

verus! {
fn routes_are_exact_and_compiler_options_are_local() {
    let absent = classify(None);
    let wrong = classify(Some("compiler-output-v10"));
    let compiler_mode = classify(Some("compiler-output-v1"));
    let ordinary_tool = classify(Some("observed-tool-v1"));
    assert(absent == Mode::Ordinary && wrong == Mode::Ordinary);
    assert(compiler_mode == Mode::Service(Service::CompilerOutput));
    assert(ordinary_tool == Mode::Service(Service::ObservedTool));
    let pack = compiler(compiler_mode, Some("pack-cargo-roots"));
    let select = compiler(compiler_mode, Some("select-cargo-bin"));
    let other = compiler(ordinary_tool, Some("pack-cargo-roots"));
    let missing = compiler(compiler_mode, None);
    assert(pack is Pack && select is Select && other is Service && missing is Service);
}

fn arity_tracks_the_consumers_argument_slice() {
    let inherited = classify(Some("inherited-descriptors-v1"));
    let record = classify(Some("record-command-v1"));
    let facts = classify(Some("git-facts-v1"));
    let a = valid_arity(inherited, 2);
    let b = valid_arity(inherited, 3);
    let c = valid_arity(record, 1);
    let d = valid_arity(record, 2);
    let e = valid_arity(facts, 0);
    let f = valid_arity(facts, 1);
    assert(a && !b && c && !d && e && !f);
}

fn cargo_keeps_paths_and_rejects_missing_or_undecodable_fields() {
    let bad = pack_roots(None);
    let empty = pack_roots(Some(Vec::new()));
    let roots = vec!["bin.rs".to_string(), "lib.rs".to_string()];
    let ghost original = roots;
    let kept = pack_roots(Some(roots));
    assert(bad == Err::<Vec<String>,u8>(1) && empty == Err::<Vec<String>,u8>(2));
    assert(kept == Ok::<Vec<String>,u8>(original));
    let one = cargo_bin(&[Some("manifest")]);
    let both = cargo_bin(&[Some("manifest"), Some("source")]);
    let missing = cargo_bin(&[]);
    let invalid = cargo_bin(&[None, Some("source")]);
    let partial = cargo_bin(&[Some("manifest"), None]);
    let excess = cargo_bin(&[Some("manifest"), Some("source"), Some("extra")]);
    assert(one == Some(("manifest", None::<&str>)));
    assert(both == Some(("manifest", Some("source"))));
    assert(missing is None && invalid is None && partial is None && excess is None);
}

fn prepare_checks_count_before_encoding_and_preserves_order() {
    let short = prepare(&[None]);
    let bad = prepare(&[Some("program"), None]);
    let pair = prepare(&[Some("program"), Some("operation")]);
    assert(short == Err::<[&str;2],&str>("E_USAGE: prepare-command-v1 PROGRAM OPERATION"));
    assert(bad == Err::<[&str;2],&str>("E_USAGE: non UTF-8 command"));
    assert(pair is Ok && pair->Ok_0[0] == "program" && pair->Ok_0[1] == "operation");
}

fn judge_only_consumes_recognized_flags_and_usage_uses_the_kind() {
    let inherited = judge_flag(Some("--inherited"));
    let admission = judge_flag(Some("--admission-result"));
    let unknown = judge_flag(Some("--inherited-extra"));
    let missing = judge_flag(None);
    assert(inherited == ("inherited", 1usize) && admission == ("admission-result", 1usize));
    assert(unknown == ("registered", 0usize) && missing == ("registered", 0usize));
    let usage = native_usage(Some("python-case"));
    let generic = native_usage(None);
    assert(usage@ == "python-case SOURCE CONSUMER CLASS.METHOD"@);
    assert(generic@ == "KIND SOURCE CONSUMER"@);
}

fn judge_and_pipeline_keep_their_own_suffix() {
    let args = vec!["mode".to_string(), "name".to_string(), "version".to_string(),
        "produce".to_string(), "build".to_string(), "evaluate".to_string(),
        "--inherited".to_string(), "--protocol".to_string()];
    let short = judge(args.split_at(5).0);
    let exact = judge(args.split_at(6).0);
    let incomplete = pipeline(args.split_at(6).0);
    let single = judge(&args);
    let both = pipeline(&args);
    assert(short is None && incomplete is None);
    assert(exact is Some && exact.unwrap().native == "registered" && exact.unwrap().rest.len() == 0);
    assert(single is Some && single.unwrap().native == "inherited");
    assert(single.unwrap().rest.len() == 1 && single.unwrap().rest@[0]@ == "--protocol"@);
    assert(both is Some && both.unwrap().evaluator[0]@ == "evaluate"@);
    assert(both.unwrap().evaluator[1]@ == "--inherited"@ && both.unwrap().rest.len() == 1);
}

fn status_and_decoding_skip_inapplicable_callbacks() {
    let ok = command_exit(Ok::<(),u8>(()), |_:u8| requires false, { panic!(); });
    let fail = command_exit(Err(8u8), |e:u8| requires e == 8, {});
    assert(ok == 0 && fail == 2);
    let good = decoded(Ok(7u8),
        |v:u8| -> (s:u8) ensures s == v, { v },
        |_:u8| -> u8 requires false, { panic!(); });
    let bad = decoded(Err(9u8),
        |_:u8| -> u8 requires false, { panic!(); },
        |p:u8| -> (s:u8) requires p == 9, ensures s == 2, { 2 });
    assert(good == 7 && bad == 2);
}

fn publication_preserves_child_exit_and_maps_write_errors() {
    let kept = publish(false, || requires false, { panic!(); },
        || -> (r:Result<u8,u8>) ensures r == Ok::<u8,u8>(17), { Ok(17) });
    let failed = publish(true, || {},
        || -> (r:Result<u8,u8>) ensures r == Err::<u8,u8>(7), { Err(7) });
    assert(kept == 17 && failed == 2);
}
}
