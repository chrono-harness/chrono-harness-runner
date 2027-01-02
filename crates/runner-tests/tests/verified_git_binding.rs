//! scoped 观察与显式预期的独立成功／拒绝边界。
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
#[path = "../../runner/src/verified_git_binding.rs"]
mod policy;
#[cfg(not(verus_keep_ghost))]
use chrono_harness::verified_git_binding as policy;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

#[cfg(not(verus_keep_ghost))]
use chrono_harness::verified_identifiers::equal_text as text_matches;
#[cfg(verus_keep_ghost)]
use policy::identifiers::equal_text as text_matches;
#[cfg(not(verus_keep_ghost))]
#[test]
fn input_file_rejects_a_leaf_link_even_if_its_target_is_missing() {
    use chrono_harness::input_file::observe_file;
    use std::{fs, os::unix::fs::symlink};
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let link = root.join("leaf");
    let target = root.join("target");
    symlink(&target, &link).unwrap();
    let expected = Err(format!("E_INPUT_PATH: symlink input: {}", link.display()));
    assert_eq!(observe_file(&link), expected);
    fs::write(target, b"bytes").unwrap();
    assert_eq!(observe_file(&link), expected);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn input_file_preserves_a_failed_identity_instead_of_reporting_absence() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    assert_eq!(
        chrono_harness::input_file::observe_file(&root),
        Err(format!("not a regular input file: {}", root.display()))
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn input_file_observes_only_the_final_absence_and_rejects_the_first_link() {
    use chrono_harness::input_file::observe_file;
    use std::{fs, os::unix::fs::symlink};
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    assert_eq!(observe_file(&root.join("absent/file")), Ok(None));
    let path = root.join("absent/../file");
    assert_eq!(
        observe_file(&path),
        Err(format!(
            "E_INPUT_PATH: non-normal input path: {}",
            path.display()
        ))
    );
    let link = root.join("alias");
    symlink(&root, &link).unwrap();
    assert_eq!(
        observe_file(&link.join("../file")),
        Err(format!("E_INPUT_PATH: symlink input: {}", link.display()))
    );
    let file = root.join("file");
    fs::write(&file, b"abc").unwrap();
    assert_eq!(
        observe_file(&file),
        Ok(Some((
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad".into(),
            3
        )))
    );
    let unreadable = file.join("child");
    let error = fs::symlink_metadata(&unreadable).unwrap_err();
    assert_eq!(
        observe_file(&unreadable),
        Err(format!("E_INPUT_PATH: {}: {error}", unreadable.display()))
    );
}

verus! {
#[cfg(verus_keep_ghost)]
fn component_checks_only_valid_parts_and_keeps_the_first_fault() {
    use policy::input_file::component;
    let never = || -> Result<bool,(bool,u8)> requires false, { panic!(); };
    let invalid = component(false, never);
    let missing = component(true, || -> (v:Result<bool,(bool,u8)>)
        ensures v == Err::<bool,_>((true,15u8)), { Err((true,15)) });
    let failed = component(true, || -> (v:Result<bool,(bool,u8)>)
        ensures v == Err::<bool,_>((false,37u8)), { Err((false,37)) });
    let link = component(true, || -> (v:Result<bool,(bool,u8)>)
        ensures v == Ok::<bool,(bool,u8)>(true), { Ok(true) });
    let ordinary = component(true, || -> (v:Result<bool,(bool,u8)>)
        ensures v == Ok::<bool,(bool,u8)>(false), { Ok(false) });
    assert(invalid == Err::<bool,Option<u8>>(None));
    assert(missing == Ok::<bool,Option<u8>>(false) && ordinary == missing);
    assert(failed == Err::<bool,_>(Some(37u8)));
    assert(link == Ok::<bool,Option<u8>>(true));
}

#[cfg(verus_keep_ghost)]
fn observation_stops_before_unused_reads_and_preserves_identity_errors() {
    use policy::input_file::finish_observation;
    let no_probe = || -> Result<(),(bool,u8)> requires false, { panic!(); };
    let no_read = || -> Result<u8,u8> requires false, { panic!(); };
    let denied = finish_observation(Err::<(),u8>(17),no_probe,no_read);
    let missing = finish_observation(Ok(()), || -> (v:Result<(),(bool,u8)>)
        ensures v == Err::<(),_>((true,22u8)), { Err((true,22)) }, no_read);
    let failed = finish_observation(Ok(()), || -> (v:Result<(),(bool,u8)>)
        ensures v == Err::<(),_>((false,23u8)), { Err((false,23)) }, no_read);
    let exists = || -> (v:Result<(),(bool,u8)>) ensures v is Ok, { Ok(()) };
    let bad = finish_observation(Ok(()),exists, || -> (v:Result<u8,u8>)
        ensures v == Err::<u8,u8>(37), { Err(37) });
    let good = finish_observation(Ok(()),exists, || -> (v:Result<u8,u8>)
        ensures v == Ok::<u8,u8>(41), { Ok(41) });
    assert(denied == Err::<Option<u8>,u8>(17));
    assert(missing == Ok::<Option<u8>,u8>(None));
    assert(failed == Err::<Option<u8>,u8>(23));
    assert(bad == Err::<Option<u8>,u8>(37));
    assert(good == Ok::<Option<u8>,u8>(Some(41u8)));
}


#[cfg_attr(not(verus_keep_ghost), test)]
fn input_file_prefix_and_terminal_failures_are_distinct() {
    use policy::input_file::{admit_prefix, needs_identity, PrefixError};
    let missing = admit_prefix(Some(Err((true, 3u8))));
    expect_true(matches!(missing, Ok(())));
    let absent = needs_identity(Err((true, 3u8)));
    expect_true(matches!(absent, Ok(false)));
    let present = needs_identity::<u8>(Ok(()));
    expect_true(matches!(present, Ok(true)));
    let link = admit_prefix::<u8>(Some(Ok(true)));
    expect_true(matches!(link, Err(PrefixError::Link)));
    let invalid = admit_prefix::<u8>(None);
    expect_true(matches!(invalid, Err(PrefixError::Invalid)));
    let denied = admit_prefix(Some(Err((false, 29u8))));
    expect_true(matches!(denied, Err(PrefixError::Io(29))));
    let failed = needs_identity(Err((false, 31u8)));
    expect_true(matches!(failed, Err(31)));
}

struct FileObserver {
    trace: Vec<(u8,Result<u8,u8>)>,
}

impl policy::GuardObserver<u8,u8,u8> for FileObserver {
    closed spec fn observations(&self) -> Seq<(u8,Result<u8,u8>)> { self.trace@ }
    fn observe(&mut self, id:u8) -> (out: Result<u8,u8>) {
        let out = if id==0 { Err(42) } else { Ok(id) };
        self.trace.push((id,out));
        out
    }
}

#[cfg_attr(not(verus_keep_ghost),test)]
fn absent_guard_keeps_existing_observations() {
    let mut observer = FileObserver { trace: Vec::new() };
    observer.trace.push((3,Ok(3)));
    let result=policy::observe_declared_guard(None,&mut observer);
    expect_true(matches!(result,Ok(None)));
    expect_true(observer.trace.len()==1);
    expect_true(observer.trace[0].0==3);
}

fn every_supplied_guard_keeps_the_actual_read<E,D,R,O:policy::GuardObserver<D,R,E>>(id:D,observer:&mut O) {
    let ghost previous = observer.observations();
    let result=policy::observe_declared_guard(Some(id),observer);
    assert(observer.observations().len()==previous.len()+1);
    assert(observer.observations().take(previous.len() as int) =~= previous);
    assert(observer.observations().last().0==id);
    match result {
        Ok(Some(bytes)) => assert(observer.observations().last().1==Ok::<R,E>(bytes)),
        Err(original) => assert(observer.observations().last().1==Err::<R,E>(original)),
        Ok(None) => assert(false),
    }
}

fn expect_true(value: bool)
    requires value,
{ if !value { panic!(); } }

#[cfg_attr(not(verus_keep_ghost), test)]
fn registry_git_receipt_requires_the_bound_command_and_complete_success() {
    use policy::{BoundGitCommand, RecordedGitCommand};
    let direct = BoundGitCommand {
        executable: "git", sha256: "digest", cwd: "root", stdin_sha256: Some("empty"),
    };
    let mut record = RecordedGitCommand {
        executable: Some("git"), sha256: Some("digest"), cwd: Some("root"),
        stdin_sha256: Some("empty"), successful_exit: true,
        failure_is_null: true, stdout_complete: true,
    };
    proof {
        reveal_strlit("git"); reveal_strlit("digest"); reveal_strlit("root");
        reveal_strlit("empty"); reveal_strlit("x");
        assert("git"@.len() != "x"@.len());
        assert("root"@.len() != "x"@.len());
        assert("empty"@.len() != "x"@.len());
    }
    expect_true(direct.accepts(true, &record));
    expect_true(!direct.accepts(false, &record));
    record.executable = Some("x");
    expect_true(!direct.accepts(true, &record));
    record.executable = Some("git");
    record.sha256 = None;
    expect_true(!direct.accepts(true, &record));
    record.sha256 = Some("digest");
    record.cwd = Some("x");
    expect_true(!direct.accepts(true, &record));
    record.cwd = Some("root");
    record.successful_exit = false;
    expect_true(!direct.accepts(true, &record));
    record.successful_exit = true;
    record.failure_is_null = false;
    expect_true(!direct.accepts(true, &record));
    record.failure_is_null = true;
    record.stdout_complete = false;
    expect_true(!direct.accepts(true, &record));
    record.stdout_complete = true;
    record.stdin_sha256 = Some("x");
    expect_true(!direct.accepts(true, &record));
    let batch = BoundGitCommand {
        executable: "git", sha256: "digest", cwd: "root", stdin_sha256: None,
    };
    expect_true(batch.accepts(true, &record));
    record.stdin_sha256 = None;
    expect_true(!direct.accepts(true, &record));
    expect_true(batch.accepts(true, &record));
    record.stdin_sha256 = Some("empty");
    expect_true(direct.accepts(true, &record));
}

#[cfg(verus_keep_ghost)]
fn registry_selection_preserves_all_matches_in_original_order<T: policy::finding_registry::ProcessField>(
    rows: &[T], tool: &str, digest: &str, root: &str, empty: &str, args: &[&str],
)
    requires
        policy::identifiers::digest_format(digest.spec_bytes()),
        args.len() == 1, rows.len() == 4,
        ({
            let cmd = policy::BoundGitCommand {
                executable: tool, sha256: digest, cwd: root, stdin_sha256: Some(empty),
            };
            &&& policy::finding_registry::eligible(&rows[1],&cmd,args)
            &&& policy::finding_registry::eligible(&rows[3],&cmd,args)
            &&& !rows[0].fields().1
            &&& !rows[2].fields().0.failure_is_null
        }),
{
    let result = policy::finding_registry::registry_processes(
        Some(tool),Some(digest),Some(root),Some(rows),args,empty,
    );
    proof {
        let cmd = policy::BoundGitCommand {
            executable: tool, sha256: digest, cwd: root, stdin_sha256: Some(empty),
        };
        assert(result is Ok);
        let ids = result.unwrap()@;
        assert(policy::finding_registry::selection(rows,&cmd,args,4,ids));
        assert(ids.contains(1usize) && ids.contains(3usize));
        let a = choose|i:int| 0 <= i < ids.len() && ids[i] == 1usize;
        let b = choose|i:int| 0 <= i < ids.len() && ids[i] == 3usize;
        assert forall|j:int| 0 <= j < ids.len() implies (ids[j] == 1 || ids[j] == 3) by {
            assert(policy::finding_registry::eligible(&rows[ids[j] as int],&cmd,args));
        }
        assert(a < b);
        assert(ids[0] == 1 && ids[1] == 3);
        if ids.len() > 2 { assert(3 < ids[2]); }
        assert(ids =~= seq![1usize,3usize]);
    }
}

#[cfg(verus_keep_ghost)]
fn only_the_exact_batch_command_defers_input_binding<T: policy::finding_registry::ProcessField>(
    rows: &[T], tool: &str, digest: &str, root: &str, empty: &str, args: &[&str],
)
    requires policy::identifiers::digest_format(digest.spec_bytes()),
        args.len() == 2, args[0]@ == "cat-file"@, args[1]@ == "--batch"@,
        rows.len() == 1,
        policy::finding_registry::eligible(&rows[0],&policy::BoundGitCommand {
            executable: tool, sha256: digest, cwd: root, stdin_sha256: None,
        },args),
{
    let result = policy::finding_registry::registry_processes(
        Some(tool),Some(digest),Some(root),Some(rows),args,empty,
    );
    assert(result is Ok);
    let ghost ids = result.unwrap()@;
    assert(ids.contains(0usize));
    assert(ids.len() > 0);
    proof {
        if ids.len() > 1 { assert(ids[0] < ids[1]); }
    }
    assert(ids =~= seq![0usize]);
}

#[cfg(verus_keep_ghost)]
fn direct_original_precedes_batches_and_keeps_the_first_object(
    object:&str, data:&[u8], valid:bool,
) {
    use policy::finding_registry::{select_original,direct_blob,tree_original,blob_entry};
    proof {
        reveal_strlit("tree"); reveal_strlit("blob");
        assert("tree"@ != "blob"@);
    }
    let ids = [3usize,7usize];
    let show = |s:u8,i:usize,id:&str| -> (r:Result<usize,String>)
        ensures s == 2 && id == object && i == 3 ==> r == Ok::<usize,String>(3usize),
    { Ok(i) };
    let batch = |s:u8,id:&str| -> (r:Result<usize,String>)
        ensures s == 2 && id == object ==> (r matches Err(e) && e@ == "batch"@),
    { Err("batch".to_string()) };
    let direct = select_original(2u8,object,&ids,show,batch);
    assert(direct == Ok::<usize,String>(3usize));
    let fallback = select_original(2u8,object,&[],show,batch);
    assert(fallback matches Err(e) && e@ == "batch"@);

    let compare = |id:&str,b:&[u8]| -> (ok:bool) ensures id == object && b == data ==> ok == valid,
    { valid };
    let found = direct_blob(object,Ok(data),compare);
    if valid { assert(found == Ok::<&[u8],String>(data)); }
    else { assert(found matches Err(e) && e@ == "registry blob differs from fixed Git tree"@); }
    let bad = direct_blob(object,Err("stream".to_string()),compare);
    assert(bad matches Err(e) && e@ == "stream"@);

    let parse = |s:u8,i:usize| -> (r:Result<usize,String>)
        ensures i == 3 && s == 2 ==> r == Ok::<usize,String>(3usize), { Ok(i) };
    let tree = tree_original(2u8,Ok(vec![3usize,7usize]),parse);
    assert(tree == Ok::<usize,String>(3usize));
    let missing = tree_original(2u8,Ok(Vec::new()),parse);
    assert(missing matches Err(e) && e@ == "fixed Git tree original unavailable"@);
    let error = tree_original(2u8,Err("source".to_string()),parse);
    assert(error matches Err(e) && e@ == "source"@);
    let file = blob_entry(Some(("blob",object)));
    let dir = blob_entry(Some(("tree",object)));
    let absent = blob_entry(None);
    assert(file == Ok::<&str,String>(object));
    assert(dir matches Err(e) && e@ == "registry file is not a blob"@);
    assert(absent matches Err(e) && e@ == "registry file absent from fixed Git tree"@);
}

#[cfg(verus_keep_ghost)]
fn no_batch_after_a_hit_or_error<'a,O: policy::GuardObserver<(usize,&'a str),Option<u8>,String>>(
    reader:&mut O, object:&'a str, digest:&str,
) {
    use policy::finding_registry::{batch_input, first_batch};
    let read = |s:u8,i:usize,id:&str,hash:&str| -> (r:Result<Option<u8>,String>)
        ensures s == 1 && i == 8 && id == object && hash == digest ==> r == Ok::<Option<u8>,String>(Some(42u8)),
    { Ok(Some(42u8)) };
    let no_input = batch_input(1u8,8,object,None,read);
    assert(no_input matches Err(e) && e@ == "Git batch input unavailable"@);
    let original = batch_input(1u8,8,object,Some(digest),read);
    assert(original == Ok::<Option<u8>,String>(Some(42u8)));

    let ghost start = reader.observations();
    let empty = first_batch(reader,&[],object);
    assert(empty matches Err(e) && e@ == "fixed registry blob original unavailable"@);
    assert(reader.observations() =~= start);
    let result = first_batch(reader,&[8usize,11usize],object);
    proof {
        let log = reader.observations();
        let n = start.len() as int;
        assert(log.len() == n+1 || log.len() == n+2);
        if log.len() == n+2 {
            assert(log.drop_last()[n] == log[n]);
        }
        assert(log[n].0 == (8usize,object));
        if log.len() == n+2 {
            assert(log[n].1 == Ok::<Option<u8>,String>(None));
            assert(log[n+1].0 == (11usize,object));
        }
        match log.last().1 {
            Ok(Some(v)) => assert(result == Ok::<u8,String>(v)),
            Err(e) => assert(result == Err::<u8,String>(e)),
            Ok(None) => {
                assert(log.len() == n+2);
                assert(result matches Err(e) && e@ == "fixed registry blob original unavailable"@);
            },
        }
    }
}

#[cfg(verus_keep_ghost)]
fn cached_stream_preserves_state_and_only_publishes_validated_bytes(
    cached:bool, fails:bool, bytes:Vec<u8>,
) {
    use policy::finding_registry::{checked_output,fill_cache};
    let read = |state:u8,index:&usize| -> (r:(u8,Result<u8,String>))
        ensures state == 1 && *index == 9 ==> r.0 == 2 && if fails {
            r.1 matches Err(e) && e@ == "read"@
        } else { r.1 == Ok::<u8,String>(8u8) },
    { (2,if fails { Err("read".to_string()) } else { Ok(8) }) };
    let save = |state:u8,index:usize,value:u8| -> (r:u8)
        ensures state == 2 && index == 9 && value == 8 ==> r == 3, { 3 };
    let (s,out) = fill_cache(1u8,9usize,cached,read,save);
    if cached { assert(s == 1 && out is Ok); }
    else if fails { assert(s == 2 && (out matches Err(e) && e@ == "read"@)); }
    else { assert(s == 3 && out is Ok); }

    let verify = |p:&Vec<u8>| -> (r:Result<(),String>)
        ensures if fails { r matches Err(e) && e@ == "receipt"@ } else { r is Ok },
    { if fails { Err("receipt".to_string()) } else { Ok(()) } };
    let take = |p:Vec<u8>| -> (v:Vec<u8>) ensures v == p, { p };
    let bad = checked_output(Err("decode".to_string()),verify,take);
    assert(bad matches Err(e) && e@ == "decode"@);
    let result = checked_output(Ok(bytes),verify,take);
    if fails { assert(result matches Err(e) && e@ == "receipt"@); }
    else { assert(result == Ok::<Vec<u8>,String>(bytes)); }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn local_preparation_checks_the_origin_before_reading_registered_files() {
    proof {
        reveal_strlit("local"); reveal_strlit("ci"); reveal_strlit("Local");
        assert("local"@[0] != "ci"@[0]);
        assert("local"@[0] != "Local"@[0]);
    }
    let unread = || -> (out: Result<(),String>) requires false { panic!(); };
    let ok = || -> (out: Result<(),String>) ensures out == Ok::<(),String>(()) { Ok(()) };
    let fail = || -> (out: Result<(),String>)
        ensures out is Err && out->Err_0@ == "read failed"@
    { Err("read failed".to_owned()) };
    expect_true(policy::validate_local_preparation("local", false, false, ok).is_ok());
    match policy::validate_local_preparation("local", false, false, fail) {
        Err(error) => {
            expect_true(text_matches(error.as_str(), "read failed"));
        },
        Ok(_) => { panic!(); },
    }
    expect_true(policy::validate_local_preparation("ci", false, false, unread).is_err());
    expect_true(policy::validate_local_preparation("ci", true, false, unread).is_err());
    expect_true(policy::validate_local_preparation("ci", false, true, unread).is_err());
    expect_true(policy::validate_local_preparation("ci", true, true, unread).is_err());
    expect_true(policy::validate_local_preparation("Local", false, false, unread).is_err());
    expect_true(policy::validate_local_preparation("local", true, false, unread).is_err());
    expect_true(policy::validate_local_preparation("local", false, true, unread).is_err());
    expect_true(policy::validate_local_preparation("local", true, true, unread).is_err());
}

#[cfg(verus_keep_ghost)]
fn invocation_dispatch_keeps_the_selected_arguments_and_writer(
    mode: u8, reject: bool, write_fails: bool,
) {
    use policy::invocation_query::{Query, dispatch_query};

    let decoded = match mode {
        0 => Err(11u8),
        1 => Ok(Query::ScopedRequest { request: 21u8, config: 22u8, admit_entry: false }),
        2 => Ok(Query::LocalPreparation { request: 31u8 }),
        3 => Ok(Query::Template {
            root: 41u8, entry: 42u8, argv: Vec::new(), binding: 43u8,
        }),
        4 => Ok(Query::Request { request: 51u8, config: 52u8 }),
        _ => Ok(Query::Participation { config: 61u8 }),
    };
    let scoped = |request: u8, config: u8, admit: bool| -> (out: Result<(), u8>)
        requires mode == 1, request == 21, config == 22, !admit,
        ensures out == if reject { Err(17) } else { Ok(()) },
    { if reject { Err(17) } else { Ok(()) } };
    let local = |request: u8| -> (out: Result<(), u8>)
        requires mode == 2, request == 31,
        ensures out == if reject { Err(17) } else { Ok(()) },
    { if reject { Err(17) } else { Ok(()) } };
    let template = |root: u8, entry: u8, argv: Vec<String>, binding: u8| -> (out: Result<(), u8>)
        requires mode == 3, root == 41, entry == 42, argv@.len() == 0, binding == 43,
        ensures out == if reject { Err(17) } else { Ok(()) },
    { if reject { Err(17) } else { Ok(()) } };
    let wire = |request: u8, config: u8| -> (out: Result<(), u8>)
        requires mode == 4, request == 51, config == 52,
        ensures out == if reject { Err(17) } else { Ok(()) },
    { if reject { Err(17) } else { Ok(()) } };
    let declare = |config: u8| -> (out: Result<Option<u8>, u8>)
        requires mode >= 5, config == 61,
        ensures out == if reject { Err(19) } else { Ok(if mode == 5 { Some(62) } else { None }) },
    { if reject { Err(19) } else { Ok(if mode == 5 { Some(62) } else { None }) } };
    let serialize = |writer: u8, action: Option<u8>| -> (out: Result<(), u8>)
        requires mode >= 5, !reject, writer == 7,
            action == if mode == 5 { Some(62) } else { None },
        ensures out == if write_fails { Err(23) } else { Ok(()) },
    { if write_fails { Err(23) } else { Ok(()) } };
    let publish = |writer: u8, text: &'static str| -> (out: Result<(), u8>)
        requires 1 <= mode <= 4, !reject, writer == 7, text@ == "null"@,
        ensures out == if write_fails { Err(29) } else { Ok(()) },
    { if write_fails { Err(29) } else { Ok(()) } };

    let out = dispatch_query(decoded, 7u8, scoped, local, template, wire, declare, serialize, publish);
    assert(out == if mode == 0 { Err(11) }
        else if reject { Err(if mode >= 5 { 19 } else { 17 }) }
        else if write_fails { Err(if mode >= 5 { 23 } else { 29 }) }
        else { Ok(()) });
}

#[cfg(verus_keep_ghost)]
fn scoped_invocation_keeps_the_first_error_and_the_same_request() {
    use policy::invocation_query::admit_scoped_request;

    let request = (7u8, 11u8);
    let argv = 23u8;
    let config = 41u8;
    let unread = |_: &(u8, u8), _: &u8| -> Result<(), u8> requires false, { panic!(); };
    let resolve = |seen: &(u8, u8), args: &u8| -> (out: Result<(), u8>)
        requires *seen == request, *args == argv,
        ensures out == Ok::<(), u8>(()),
    { Ok(()) };
    let bad_entry = |seen: &(u8, u8), args: &u8| -> (out: Result<(), u8>)
        requires *seen == request, *args == argv,
        ensures out == Err::<(), u8>(17),
    { Err(17) };
    let bad_preparation = |seen: &(u8, u8), cfg: &u8| -> (out: Result<(), u8>)
        requires *seen == request, *cfg == config,
        ensures out == Err::<(), u8>(29),
    { Err(29) };
    let validate = |seen: &(u8, u8), cfg: &u8| -> (out: Result<(), u8>)
        requires *seen == request, *cfg == config,
        ensures out == Ok::<(), u8>(()),
    { Ok(()) };

    let disabled = admit_scoped_request(false, true, &request, &argv, &config, unread, unread);
    assert(disabled == Ok::<(), u8>(()));
    let non_short = admit_scoped_request(true, false, &request, &argv, &config, resolve, unread);
    assert(non_short == Ok::<(), u8>(()));
    let first = admit_scoped_request(true, true, &request, &argv, &config, bad_entry, unread);
    assert(first == Err::<(), u8>(17));
    let second = admit_scoped_request(true, true, &request, &argv, &config, resolve, bad_preparation);
    assert(second == Err::<(), u8>(29));
    let accepted = admit_scoped_request(true, true, &request, &argv, &config, resolve, validate);
    assert(accepted == Ok::<(), u8>(()));
}

#[cfg(verus_keep_ghost)]
fn scoped_argv_selects_the_base_source_before_the_original_scope() {
    use policy::invocation_query::scoped_request_argv;

    let config = 7u8;
    let scope = 11u8;
    let unread = |_: &u8| -> Result<Vec<String>, String> requires false, { panic!(); };
    let no_suffix = |_: &u8, _: Option<i64>| -> Vec<String> requires false, { panic!(); };
    let bad_prefix = |seen: &u8| -> (out: Result<Vec<String>, String>)
        requires *seen == config,
        ensures out is Err && out->Err_0@ == "invalid prefix"@,
    { Err("invalid prefix".to_owned()) };
    let prefix = |seen: &u8| -> (out: Result<Vec<String>, String>)
        requires *seen == config,
        ensures out is Ok && out->Ok_0.len() == 1 && out->Ok_0@[0]@ == "runner"@,
    { Ok(vec!["runner".to_owned()]) };
    let suffix = |seen: &u8, version: Option<i64>| -> (out: Vec<String>)
        requires *seen == scope && version == Some(5i64),
        ensures out.len() == 1 && out@[0]@ == "--collect"@,
    { vec!["--collect".to_owned()] };

    let non_short = scoped_request_argv(
        None, Some(4), &config, Some(&scope), unread, unread, no_suffix,
    );
    assert(non_short is Err
        && non_short->Err_0@ == "initial scoped invocation requires short configuration"@);
    let declaration_error = scoped_request_argv(
        None, Some(5), &config, Some(&scope), bad_prefix, unread, no_suffix,
    );
    assert(declaration_error is Err && declaration_error->Err_0@ == "invalid prefix"@);
    let decode_error = scoped_request_argv(
        Some("base"), Some(5), &config, Some(&scope), unread, bad_prefix, no_suffix,
    );
    assert(decode_error is Err && decode_error->Err_0@ == "invalid prefix"@);

    let argv = scoped_request_argv(
        Some("base"), Some(5), &config, Some(&scope), unread, prefix, suffix,
    );
    assert(argv is Ok && argv->Ok_0.len() == 2
        && argv->Ok_0@[0]@ == "runner"@ && argv->Ok_0@[1]@ == "--collect"@);
    let plain = scoped_request_argv(
        None, Some(5), &config, None, prefix, unread, no_suffix,
    );
    assert(plain is Ok && plain->Ok_0.len() == 1 && plain->Ok_0@[0]@ == "runner"@);
}

#[cfg(verus_keep_ghost)]
fn scoped_query_orders_prefix_entry_and_preparation(version: Option<i64>, admit: bool, prefix_fails: bool) {
    use policy::invocation_query::{admit_scoped_invocation, resolve_bound_entry};

    let unread = |_: &u8| -> Result<Vec<String>, String> requires false, { panic!(); };
    let prefix = |seen: &u8| -> (out: Result<Vec<String>, String>)
        requires *seen == 7,
        ensures if prefix_fails { out is Err && out->Err_0@ == "prefix"@ }
            else { out is Ok && out->Ok_0.len() == 0 },
    { if prefix_fails { Err("prefix".to_owned()) } else { Ok(Vec::new()) } };
    let suffix = |seen: &u8, selected: Option<i64>| -> (out: Vec<String>)
        requires *seen == 9, selected == version, !prefix_fails,
        ensures out.len() == 1 && out@[0]@ == "argument"@,
    { vec!["argument".to_owned()] };
    let entry = |seen: &u8, argv: &Vec<String>| -> (out: Result<(), String>)
        requires *seen == 3, argv.len() == 1, argv@[0]@ == "argument"@, admit, !prefix_fails,
        ensures out == Ok::<(), String>(()),
    {
        resolve_bound_entry(seen, &11u8, argv.as_slice(), Some("base"), "candidate",
            |root: &u8, entry: &u8, args: &[String], endpoints: Option<(&str, &str)>|
                -> (out: Result<(), String>)
                requires *root == 3, *entry == 11, args@.len() == 1, args@[0]@ == "argument"@,
                    endpoints == Some(("base", "candidate")),
                ensures out == Ok::<(), String>(()),
            { Ok(()) })
    };
    let prepare = |seen: &u8, config: &u8| -> (out: Result<(), String>)
        requires *seen == 3, *config == 7, !prefix_fails, admit, version == Some(5i64),
        ensures out is Err && out->Err_0@ == "preparation"@,
    { Err("preparation".to_owned()) };
    let out = admit_scoped_invocation(
        &3u8, &7u8, Some("base"), Some(&9u8), version, admit, unread, prefix, suffix, entry, prepare,
    );
    assert(if prefix_fails { out is Err && out->Err_0@ == "prefix"@ }
        else if admit && version == Some(5i64) { out is Err && out->Err_0@ == "preparation"@ }
        else { out == Ok::<(), String>(()) });
}

#[cfg(verus_keep_ghost)]
fn wire_invocation_stops_at_the_seal_or_template_error() {
    use policy::invocation_query::admit_wire_request;

    let request = 7u8;
    let config = 11u8;
    let no_decode = |_: &u8| -> Result<(Vec<String>, Option<i64>), u8>
        requires false, { panic!(); };
    let no_suffix = |_: &u8, _: Option<i64>| -> Vec<String>
        requires false, { panic!(); };
    let no_entry = |_: &u8, _: &Vec<String>| -> Result<(), u8>
        requires false, { panic!(); };
    let no_preparation = |_: &u8, _: &u8| -> Result<(), u8>
        requires false, { panic!(); };
    let bad_seal = |seen: &u8| -> (out: Result<(), u8>)
        requires *seen == request, ensures out == Err::<(), u8>(17),
    { Err(17) };
    let sealed = |seen: &u8| -> (out: Result<(), u8>)
        requires *seen == request, ensures out == Ok::<(), u8>(()),
    { Ok(()) };
    let bad_template = |seen: &u8| -> (out: Result<(Vec<String>, Option<i64>), u8>)
        requires *seen == config, ensures out is Err && out->Err_0 == 23u8,
    { Err(23) };

    let no_seal = admit_wire_request(
        &request, &config, Some(&request), bad_seal, no_decode, no_suffix, no_entry, no_preparation,
    );
    assert(no_seal == Err::<(), u8>(17));
    let no_template = admit_wire_request(
        &request, &config, Some(&request), sealed, bad_template, no_suffix, no_entry, no_preparation,
    );
    assert(no_template == Err::<(), u8>(23));
}

#[cfg(verus_keep_ghost)]
fn wire_invocation_preserves_template_scope_and_the_first_observation() {
    use policy::invocation_query::admit_wire_request;

    let request = 7u8;
    let scope = 11u8;
    let config = 13u8;
    let sealed = |seen: &u8| -> (out: Result<(), u8>)
        requires *seen == request, ensures out == Ok::<(), u8>(()),
    { Ok(()) };
    let short = |seen: &u8| -> (out: Result<(Vec<String>, Option<i64>), u8>)
        requires *seen == config,
        ensures out is Ok && out->Ok_0.0.len() == 1
            && out->Ok_0.0@[0]@ == "runner"@ && out->Ok_0.1 == Some(5i64),
    {
        let mut argv = Vec::new();
        argv.push("runner".to_string());
        Ok((argv, Some(5)))
    };
    let suffix = |seen: &u8, version: Option<i64>| -> (args: Vec<String>)
        requires *seen == scope && version == Some(5i64),
        ensures args.len() == 1 && args@[0]@ == "--collect"@,
    {
        let mut args = Vec::new();
        args.push("--collect".to_string());
        args
    };
    let bad_entry = |seen: &u8, args: &Vec<String>| -> (out: Result<(), u8>)
        requires *seen == request && args.len() == 2
            && args@[0]@ == "runner"@ && args@[1]@ == "--collect"@,
        ensures out == Err::<(), u8>(29),
    { Err(29) };
    let entry = |seen: &u8, args: &Vec<String>| -> (out: Result<(), u8>)
        requires *seen == request && args.len() == 2
            && args@[0]@ == "runner"@ && args@[1]@ == "--collect"@,
        ensures out == Ok::<(), u8>(()),
    { Ok(()) };
    let no_preparation = |_: &u8, _: &u8| -> Result<(), u8>
        requires false, { panic!(); };
    let bad_preparation = |seen: &u8, cfg: &u8| -> (out: Result<(), u8>)
        requires *seen == request && *cfg == config,
        ensures out == Err::<(), u8>(31),
    { Err(31) };

    let rejected_entry = admit_wire_request(
        &request, &config, Some(&scope), sealed, short, suffix, bad_entry, no_preparation,
    );
    assert(rejected_entry == Err::<(), u8>(29));
    let rejected_preparation = admit_wire_request(
        &request, &config, Some(&scope), sealed, short, suffix, entry, bad_preparation,
    );
    assert(rejected_preparation == Err::<(), u8>(31));

    let no_version = |seen: &u8| -> (out: Result<(Vec<String>, Option<i64>), u8>)
        requires *seen == config,
        ensures out is Ok && out->Ok_0.0.len() == 1
            && out->Ok_0.0@[0]@ == "runner"@ && out->Ok_0.1 is None,
    {
        let mut argv = Vec::new();
        argv.push("runner".to_string());
        Ok((argv, None))
    };
    let no_suffix = |_: &u8, _: Option<i64>| -> Vec<String>
        requires false, { panic!(); };
    let plain_entry = |seen: &u8, args: &Vec<String>| -> (out: Result<(), u8>)
        requires *seen == request && args.len() == 1 && args@[0]@ == "runner"@,
        ensures out == Ok::<(), u8>(()),
    { Ok(()) };
    let accepted = admit_wire_request(
        &request, &config, None, sealed, no_version, no_suffix, plain_entry, no_preparation,
    );
    assert(accepted == Ok::<(), u8>(()));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn request_header_selector_and_profile_precedence() {
    proof { reveal_strlit("local"); reveal_strlit("ci"); reveal_strlit("other");
        reveal_strlit("request"); reveal_strlit("wrong"); reveal_strlit("a"); reveal_strlit("b");
        assert("local"@[0] != "other"@[0] && "ci"@[0] != "other"@[0]);
        assert("request"@[0] != "wrong"@[0] && "a"@[0] != "b"@[0]);
    }
    expect_true(policy::request_header("request","local",true,"request"));
    expect_true(policy::request_header("request","ci",true,"request"));
    expect_true(!policy::request_header("request","other",true,"request"));
    expect_true(!policy::request_header("wrong","local",true,"request"));
    expect_true(!policy::request_header("request","local",false,"request"));
    expect_true(matches!(policy::select_request_profile("a",Some("b"),true,false),Err(_)));
    expect_true(matches!(policy::select_request_profile("a",Some("b"),true,true),Ok(_)));
    expect_true(matches!(policy::select_request_profile("a",None,true,false),Ok(_)));
    expect_true(policy::selected_request_identity("a","a","b","b"));
    expect_true(!policy::selected_request_identity("a","b","b","b"));
    expect_true(!policy::selected_request_identity("a","a","a","b"));
    expect_selector_binding_result(policy::request_profiles("a","a",None,None),Ok(()));
    expect_selector_binding_result(policy::request_profiles("a","a",Some("b"),Some("b")),Ok(()));
    expect_selector_binding_result(policy::request_profiles("a","b",None,Some("b")),
        Err("check input profile disagrees with binding"));
    expect_selector_binding_result(policy::request_profiles("a","a",None,Some("b")),
        Err("initial profile disagrees with binding"));
}

fn expect_selector_binding_result(actual: Result<(), &str>, expected: Result<(), &str>)
    requires actual == expected,
{
    match (actual, expected) {
        (Ok(()), Ok(())) => (),
        (Err(actual), Err(expected)) => {
            expect_true(policy::matches_expected(actual, Some(expected)));
        },
        _ => { panic!(); },
    }
}

#[cfg(verus_keep_ghost)]
fn captured_source_controls_the_route<'a>(path:&'a str, platform:&'a str, local:&'a str, chosen:&'a str) {
    use policy::unit::{CapturedRoute,captured_route};
    use policy::GitConfigSchema::*;
    let lookup = |p:&'a str,v:bool| -> (out: Result<&'a str,String>)
        ensures if v && p@ == platform@ { out == Ok::<_,String>(chosen) }
            else { out matches Err(e) && e@ == "wrong platform"@ },
    {
        if v && text_matches(p,platform) { Ok(chosen) } else { Err("wrong platform".to_string()) }
    };
    let source = Some(Some(platform));
    let a = captured_route(path,None,Some(None),local,lookup);
    assert(a matches Err(e) && e@ == "missing configuration entry"@);
    let b = captured_route(path,Some(Unsupported),Some(None),local,lookup);
    assert(b matches Err(e) && e@ == "unsupported Git config selector schema"@);
    let c = captured_route(path,Some(Direct),source,local,lookup);
    assert(c matches Err(e) && e@ == "direct registry has no platform selection"@);
    let ordinary = captured_route(path,Some(Direct),None,local,lookup);
    assert(ordinary matches Ok(CapturedRoute::Direct));
    let d = captured_route(path,Some(V1),None,local,lookup);
    assert(d matches Ok(CapturedRoute::Resolve(None)));
    let e = captured_route(path,Some(V1),source,local,lookup);
    assert(e matches Ok(CapturedRoute::Resolve(Some(t))) && t.path == path && t.platform == Some(platform));
    let f = captured_route(path,Some(V2),Some(None),local,lookup);
    assert(f matches Err(e) && e@ == "source registry platform missing"@);
    let g = captured_route(path,Some(V2),source,local,lookup);
    assert(g matches Err(e) && e@ == "wrong platform"@);
    let h = captured_route(path,Some(V3),source,local,lookup);
    assert(h matches Ok(CapturedRoute::Resolve(Some(t))) && t.path == chosen && t.platform == Some(platform));
}

#[cfg(verus_keep_ghost)]
fn captured_identity_uses_the_actual_selected_value<'a>(
    path:&'a str, platform:&'a str, effective:String, supplied:Option<&u8>, seen:Option<u8>, failed:bool,
) {
    use policy::unit::{CapturedRoute,RegistryTarget,reconstruct_identity};
    let target = Some(RegistryTarget { path, platform:Some(platform) });
    let resolve = |input:Option<RegistryTarget<'a>>| -> (out: Result<(String,Option<u8>),String>)
        ensures if failed || !(input matches Some(t) && t.path@ == path@
                && (t.platform matches Some(p) && p@ == platform@)) {
                out matches Err(e) && e@ == "no policy"@
            }
            else { out == Ok::<_,String>((effective,seen)) },
    {
        let valid = match input {
            Some(t) => text_matches(t.path,path) && match t.platform {
                Some(p) => text_matches(p,platform),
                None => false,
            },
            None => false,
        };
        if failed || !valid { Err("no policy".to_string()) } else { Ok((effective,seen)) }
    };
    let same = |x:&u8,y:&u8| -> (ok:bool) ensures ok == (*x == *y), { *x == *y };
    let id = reconstruct_identity(path,Ok(CapturedRoute::Resolve(target)),supplied,resolve,same);
    proof {
        if failed {
            assert(id matches Err(e) && e@ == "no policy"@);
        } else if supplied matches Some(x) && seen != Some(*x) {
            assert(id matches Err(e) && e@ == "captured registry differs from supplied source selection"@);
        } else {
            assert(id matches Ok(value) && value.entry_path@ == path@ && value.effective_path == effective
                && value.selection == seen);
        }
    }
}

#[cfg(verus_keep_ghost)]
fn unit_fields_report_the_first_absence(p: Option<&str>, d: Option<&str>, c: Option<&str>, g: Option<&str>) {
    let fields = policy::unit::unit_binding(p,d,c,g);
    if p.is_none() {
        assert(fields matches Err(e) && e@ == "unit selector platform missing"@);
    } else if d.is_none() {
        assert(fields matches Err(e) && e@ == "unit Git digest missing"@);
    } else if c.is_none() {
        assert(fields matches Err(e) && e@ == "unit configuration path missing"@);
    } else if g.is_none() {
        assert(fields matches Err(e) && e@ == "unit Git program missing"@);
    } else {
        assert(fields matches Ok(x) && Some(x.platform) == p && Some(x.digest) == d
            && Some(x.selected) == c && Some(x.program) == g);
    }
}

#[cfg(verus_keep_ghost)]
fn unit_uses_the_original_platform_and_keeps_a_declared_null_distinct(
    platform: &str, config: &str, declared: Option<&str>, origin: Option<&str>,
    entry: &str, registry: Option<Option<&str>>,
) {
    let s = policy::unit::UnitSelector {
        schema: policy::GitConfigSchema::V1, entry, digest: "entry-sha",
        observed_schema: Some("chrono-git-config-selection/v1"),
        observed_entry: origin, observed_digest: Some("entry-sha"),
        platform_path: declared, platform_program: None,
    };
    let u = policy::unit::UnitBinding { platform, digest: "git-sha", selected: config, program: "git" };
    let result = policy::unit::resolve_unit_target(u, s, registry,
        |_: &str, _: bool| -> (out: Result<Option<(&str,Option<&str>)>,String>)
            ensures out matches Err(e) && e@ == "unexpected"@,
        { Err("unexpected".to_string()) });
    proof {
        if !(origin matches Some(x) && x@ == entry@) {
            assert(result matches Err(e) && e@ == "unit Git binding differs from the fixed candidate selector"@);
        } else if registry.is_some() || !(declared matches Some(y) && y@ == config@) {
            assert(result matches Err(e) && e@ == "unit configuration path differs from its candidate platform"@);
        } else {
            assert(result matches Ok(t) && t.path == config && t.platform == Some(platform));
        }
    }
}

#[cfg(verus_keep_ghost)]
fn unit_uses_the_producer_digest_then_delivers_the_registry_path<'a>(
    platform: &'a str, config: &'a str, declared: &'a str, observed: Option<Option<&'a str>>,
    digest: &'a str, program: &'a str, host: Option<&'a str>, failed: bool, found: bool,
) {
    let s = policy::unit::UnitSelector {
        schema: policy::GitConfigSchema::V3, entry: "selector", digest: "entry-sha",
        observed_schema: Some("chrono-git-config-selection/v1"),
        observed_entry: Some("selector"), observed_digest: Some("entry-sha"),
        platform_path: None, platform_program: host,
    };
    let u = policy::unit::UnitBinding { platform, digest, selected: config, program };
    let read = |sha: &'a str, v3: bool| -> (out: Result<Option<(&'a str,Option<&'a str>)>,String>)
        ensures if !v3 || sha@ != digest@ || failed { out matches Err(e) && e@ == "row error"@ }
        else if found { out == Ok::<_,String>(Some((config,Some(declared)))) }
        else { out == Ok::<_,String>(None) },
    {
        if !v3 || !text_matches(sha, digest) || failed { Err("row error".to_string()) }
        else if found { Ok(Some((config,Some(declared)))) } else { Ok(None) }
    };
    let result = policy::unit::resolve_unit_target(u, s, observed, read);
    proof {
        if !(host matches Some(h) && h@ == program@) {
            assert(result matches Err(e) && e@ == "unit Git binding differs from the fixed candidate selector"@);
        } else if failed {
            assert(result matches Err(e) && e@ == "row error"@);
        } else if !found {
            assert(result matches Err(e) && e@ == "unit Git digest is not registered"@);
        } else if observed matches Some(Some(path)) && path@ == declared@ {
            assert(result matches Ok(t) && t.path == observed.unwrap().unwrap() && t.platform == Some(platform));
        } else {
            assert(result matches Err(e) && e@ == "unit Git digest or configuration path differs from its candidate row"@);
        }
    }
}

pub struct RegistryPathsFixture<'a>(pub Vec<Option<&'a str>>);

proof fn selector_fixture_path_facts()
    ensures
        policy::paths::relative_path(".chrono-harness/a".spec_bytes()),
        policy::paths::relative_path(".chrono-harness/b".spec_bytes()),
        policy::paths::relative_path(".chrono-harness/A".spec_bytes()),
        policy::text_has_prefix(".chrono-harness/a", ".chrono-harness/"),
        policy::text_has_prefix(".chrono-harness/b", ".chrono-harness/"),
        policy::text_has_prefix(".chrono-harness/A", ".chrono-harness/"),
        ".chrono-harness/a"@ != ".chrono-harness/A"@,
        policy::paths::relative_path("other/policy".spec_bytes()),
        !policy::text_has_prefix("other/policy", ".chrono-harness/"),
        !policy::paths::relative_path(".chrono-harness/../a".spec_bytes()),
        !policy::paths::relative_path(".chrono-harness/目录é\0\n尾部".spec_bytes()),
{
    broadcast use vstd::string::is_ascii_spec_bytes;
    reveal_strlit(".chrono-harness/"); reveal_strlit(".chrono-harness/a");
    reveal_strlit(".chrono-harness/b"); reveal_strlit(".chrono-harness/A");
    reveal_strlit("other/policy"); reveal_strlit(".chrono-harness/../a");
    assert(vstd::string::is_ascii(".chrono-harness/")
        && vstd::string::is_ascii(".chrono-harness/a")
        && vstd::string::is_ascii(".chrono-harness/b")
        && vstd::string::is_ascii(".chrono-harness/A")
        && vstd::string::is_ascii("other/policy")
        && vstd::string::is_ascii(".chrono-harness/../a"));
    assert(".chrono-harness/a".spec_bytes().take(16) =~= ".chrono-harness/".spec_bytes());
    assert(".chrono-harness/b".spec_bytes().take(16) =~= ".chrono-harness/".spec_bytes());
    assert(".chrono-harness/A".spec_bytes().take(16) =~= ".chrono-harness/".spec_bytes());
    assert(".chrono-harness/a"@[16] != ".chrono-harness/A"@[16]);
    assert(policy::paths::parent_component_at(".chrono-harness/../a".spec_bytes(), 16));
    reveal_strlit(".chrono-harness/目录é\0\n尾部");
    assert(".chrono-harness/目录é\0\n尾部"@ =~=
        seq!['.', 'c', 'h', 'r', 'o', 'n', 'o', '-', 'h', 'a', 'r', 'n', 'e', 's', 's', '/',
            '目', '录', 'é', '\0', '\n', '尾', '部']);
    assert('目' as u32 == 30446 && '录' as u32 == 24405 && 'é' as u32 == 233);
    assert(vstd::utf8::encode_scalar(30446) == seq![231u8, 155, 174]) by (compute);
    assert(vstd::utf8::encode_scalar(24405) == seq![229u8, 189, 149]) by (compute);
    assert(vstd::utf8::encode_scalar(233) == seq![195u8, 169]) by (compute);
    assert(vstd::utf8::encode_scalar(0) == seq![0u8]) by (compute);
    reveal_with_fuel(vstd::utf8::encode_utf8, 21);
    assert(".chrono-harness/目录é\0\n尾部".spec_bytes().len() > 24);
    assert(".chrono-harness/目录é\0\n尾部".spec_bytes()[24] == 0);
}

impl<'a> policy::SelectorRegistryRows<'a> for RegistryPathsFixture<'a> {
    open spec fn registry_paths(&self) -> Seq<Option<&'a str>> { self.0@ }
    fn len(&self) -> usize { self.0.len() }
    fn registry_path(&self, index: usize) -> Option<&'a str> { self.0[index] }
}

fn expect_selector_path_success(actual: Result<(), policy::SelectorPathError>)
    requires actual is Ok,
{
    match actual { Ok(()) => {}, Err(_) => { panic!(); } }
}

fn expect_selector_path_error(actual: Result<(), policy::SelectorPathError>,
    invalid_relative: bool, expected: &str)
    requires match actual {
        Ok(()) => false,
        Err(policy::SelectorPathError::InvalidRelative(path)) => invalid_relative && path@ == expected@,
        Err(policy::SelectorPathError::Message(message)) => !invalid_relative && message@ == expected@,
    },
{
    match actual {
        Ok(()) => { panic!(); },
        Err(policy::SelectorPathError::InvalidRelative(path)) => {
            expect_true(invalid_relative);
            expect_true(policy::matches_expected(path, Some(expected)));
        },
        Err(policy::SelectorPathError::Message(message)) => {
            expect_true(!invalid_relative);
            expect_true(policy::matches_expected(message, Some(expected)));
        },
    }
}

fn expect_registry_path_failure<'a, R: policy::SelectorRegistryRows<'a>>(
    rows: &R, targets: &[&str], first: usize, invalid: bool, expected: &str,
)
    requires first < rows.registry_paths().len(),
        policy::selector_registry_prefix(rows.registry_paths(), targets@, first as int),
        policy::identity_registry_path_error(rows.registry_paths()[first as int], targets@)
            == Some((invalid, expected@)),
{
    let actual = policy::validate_identity_registry_paths(true, rows, targets);
    proof {
        match &actual {
            Ok(()) => {
                assert(policy::identity_registry_path_error(rows.registry_paths()[first as int], targets@).is_none());
                assert(false);
            },
            Err(error) => {
                let i = choose|i: int| #[trigger] policy::selector_registry_failure_at(
                    rows.registry_paths(), targets@, i, policy::selector_path_failure(*error));
                if i < first {
                    assert(policy::identity_registry_path_error(rows.registry_paths()[i], targets@).is_none());
                }
                if i > first {
                    assert(policy::identity_registry_path_error(rows.registry_paths()[first as int], targets@).is_none());
                }
                assert(i == first as int);
                assert(policy::selector_path_failure(*error) == (invalid, expected@));
            },
        }
    }
    expect_selector_path_error(actual, invalid, expected);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn selector_registry_paths_skip_non_v3_and_accept_empty_v3() {
    let rows = RegistryPathsFixture(vec![None, Some("../bad\0\n"), Some("other/missing")]);
    expect_selector_path_success(policy::validate_identity_registry_paths(false, &rows, &[]));
    let empty = RegistryPathsFixture(Vec::new());
    expect_selector_path_success(policy::validate_identity_registry_paths(true, &empty, &[]));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn selector_registry_paths_accept_all_registered_rows_and_repeated_targets() {
    proof { selector_fixture_path_facts(); }
    let first = ".chrono-harness/a";
    let second = ".chrono-harness/b";
    let rows = RegistryPathsFixture(vec![Some(first), Some(second), Some(first)]);
    expect_selector_path_success(policy::validate_identity_registry_paths(true, &rows, &[first, second]));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn selector_registry_paths_return_first_missing_or_invalid_row() {
    proof { selector_fixture_path_facts(); }
    let first = ".chrono-harness/a";
    let invalid = ".chrono-harness/目录é\0\n尾部";
    let missing_first = RegistryPathsFixture(vec![Some(first), None, Some(invalid)]);
    expect_registry_path_failure(&missing_first, &[first], 1, false, "Git selector registry_path required");
    let invalid_first = RegistryPathsFixture(vec![Some(first), Some(invalid), None]);
    expect_registry_path_failure(&invalid_first, &[first], 1, true, invalid);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn selector_registry_paths_check_host_scope_before_exact_membership() {
    proof { selector_fixture_path_facts(); }
    let outside = RegistryPathsFixture(vec![Some("other/policy")]);
    expect_registry_path_failure(&outside, &[], 0, false,
        "Git config selector paths must reside in .chrono-harness/");
    let different = RegistryPathsFixture(vec![Some(".chrono-harness/A")]);
    expect_registry_path_failure(&different, &[".chrono-harness/a"], 0, false,
        "Git selector registry_path must name a registered policy target");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn selector_complete_host_path_preserves_relative_host_and_self_error_priority() {
    proof { selector_fixture_path_facts(); }
    let same = ".chrono-harness/a";
    expect_selector_path_error(policy::admit_complete_selector_host_path(same, Some(same)),
        false, "Git config selector cannot select itself");
    let invalid = ".chrono-harness/../a";
    expect_selector_path_error(policy::admit_complete_selector_host_path(invalid, Some(invalid)),
        true, invalid);
    expect_selector_path_success(policy::admit_complete_selector_host_path(same, Some(".chrono-harness/A")));
}

fn selector_invalid_path_echo(path: &str) -> (out: String)
    ensures out@ == path@,
{ path.to_owned() }

fn selector_unused_path_formatter(_unused: &str) -> String
    requires false,
{ panic!(); }

#[cfg_attr(not(verus_keep_ghost), test)]
fn selector_path_error_render_keeps_full_text_and_skips_unused_formatter() {
    let original = "../目录é\0\n尾部";
    let rendered = policy::SelectorPathError::InvalidRelative(original).render(selector_invalid_path_echo);
    expect_true(policy::matches_expected(rendered.as_str(), Some(original)));
    let message = "完整错误é\0\n尾部";
    let rendered = policy::SelectorPathError::Message(message).render(selector_unused_path_formatter);
    expect_true(policy::matches_expected(rendered.as_str(), Some(message)));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn selector_binding_requires_an_input_before_checking_the_three_text_fields() {
    let program = "/git/版本";
    let wrong_program = "/git/版本\0";
    let digest = "hash";
    let wrong_digest = "HASH";
    let missing = "Git identity selector requires a declared executable input";
    let mismatch = "Git config selector identity differs from selected policy binding";
    proof {
        reveal_strlit("/git/版本"); reveal_strlit("/git/版本\0");
        reveal_strlit("hash"); reveal_strlit("HASH");
        assert(program@.len() != wrong_program@.len());
        assert(digest@[0] != wrong_digest@[0]);
    }
    expect_selector_binding_result(
        policy::admit_selector_binding(program, digest, Some(program), Some((Some(program), Some(digest)))),
        Ok(()),
    );
    expect_selector_binding_result(
        policy::admit_selector_binding(program, digest, Some(wrong_program), None), Err(missing),
    );
    expect_selector_binding_result(
        policy::admit_selector_binding(program, digest, Some(wrong_program), Some((Some(program), Some(digest)))),
        Err(mismatch),
    );
    expect_selector_binding_result(
        policy::admit_selector_binding(program, digest, Some(program), Some((Some(wrong_program), Some(digest)))),
        Err(mismatch),
    );
    expect_selector_binding_result(
        policy::admit_selector_binding(program, digest, Some(program), Some((Some(program), Some(wrong_digest)))),
        Err(mismatch),
    );
    expect_selector_binding_result(
        policy::admit_selector_binding(program, digest, Some(program), Some((Some(program), None))),
        Err(mismatch),
    );
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn input_is_optional_only_for_scoped_v4_and_other_link_constraints_remain() {
    expect_true(policy::valid_link(5, true, false, false));
    expect_true(policy::valid_link(5, true, true, false));
    expect_true(!policy::valid_link(3, true, true, false));
    expect_true(!policy::valid_link(3, true, false, false));
    expect_true(!policy::valid_link(5, false, true, false));
    expect_true(!policy::valid_link(5, true, false, true));
    expect_true(!policy::valid_link(3, true, true, true));
    expect_true(!policy::valid_link(2, true, true, false));
    expect_true(!policy::valid_link(0, true, true, false));
}

pub struct CapturedPath<'a>(pub &'a str);

pub struct ReferenceIds<'a>(pub Vec<Option<&'a str>>);

impl policy::BindingReferenceRows for ReferenceIds<'_> {
    open spec fn count(&self) -> nat { self.0@.len() }
    open spec fn id_at(&self, index: int) -> Option<&str> { self.0@[index] }
    fn len(&self) -> usize { self.0.len() }
    fn id(&self, index: usize) -> Option<&str> { self.0[index] }
}

fn expect_reference_index<R: policy::BindingReferenceRows>(rows: &R, id: &str, expected: Option<usize>)
    requires match expected {
        Some(index) => policy::unique_binding_reference_index(rows, id, index as int),
        None => forall|i: int| !#[trigger] policy::unique_binding_reference_index(rows, id, i),
    },
{
    let result = policy::unique_binding_reference(Some(rows), id);
    match expected {
        Some(index) => {
            proof {
                assert(policy::unique_binding_reference_index(rows, id, index as int));
                assert(result == Ok::<Option<usize>, &str>(Some(index)));
            }
            match result {
                Ok(Some(actual)) => { expect_true(actual == index); },
                _ => { panic!(); },
            }
        },
        None => match result {
            Ok(None) => {},
            Ok(Some(actual)) => {
                assert(!policy::unique_binding_reference_index(rows, id, actual as int));
                panic!();
            },
            Err(_) => { panic!(); },
        },
    }
}

#[cfg(verus_keep_ghost)]
fn historical_links_return_original_rows_and_first_error() {
    use policy::{BindingReferenceRows, historical_rows};
    let mut tools = ReferenceIds(Vec::new());
    tools.0.push(None);
    tools.0.push(Some("git"));
    let mut inputs = ReferenceIds(Vec::new());
    inputs.0.push(Some("exe"));
    proof { reveal_strlit("git"); reveal_strlit("exe"); reveal_strlit("other"); }
    proof {
        assert(policy::unique_binding_reference_index(&tools,"git",1));
        assert(policy::unique_binding_reference_index(&inputs,"exe",0));
        assert forall|i:int| 0 <= i < tools.0@.len() implies
            (#[trigger] policy::binding_reference_matches(&tools,i,"git") == (i == 1)) by {
            if i != 1 { assert(i == 0); }
        }
        assert forall|i:int| 0 <= i < inputs.0@.len() implies
            (#[trigger] policy::binding_reference_matches(&inputs,i,"exe") == (i == 0)) by {}
        assert forall|i:int| 0 <= i < tools.0@.len() implies
            !#[trigger] policy::binding_reference_matches(&tools,i,"other") by {
            if i != 1 { assert(i == 0); }
        }
    }
    let ok = historical_rows(Some("git"),Some(&tools),Some("exe"),Some(&inputs));
    proof {
        // Name the exact optional-row projections used in historical_result.
        assert(policy::binding_reference_matches(Some(&tools)->Some_0,1,Some("git")->Some_0));
        assert(policy::binding_reference_matches(Some(&inputs)->Some_0,0,Some("exe")->Some_0));
    }
    assert(ok == Ok::<(usize,usize),&str>((1usize,0usize)));
    proof {
        assert forall|i:int| !#[trigger] policy::unique_binding_reference_index(&tools, "other", i) by {
            if 0 <= i < tools.0@.len() { assert(!policy::binding_reference_matches(&tools,i,"other")); }
        }
        assert forall|i:usize| !#[trigger] policy::historical_result(Some("other"),Some(&tools),Ok(i)) by {
            assert(!policy::unique_binding_reference_index(&tools,"other",i as int));
        }
    }
    let absent = historical_rows(Some("other"),Some(&tools),Some("exe"),None);
    assert(absent == Err::<(usize,usize),&str>("missing historical reference"));
    let wrong = historical_rows(Some("git"),Some(&tools),Some("exe"),None);
    assert(wrong == Err::<(usize,usize),&str>("historical reference array"));
    let missing = historical_rows(None,None,Some("exe"),Some(&inputs));
    assert(missing == Err::<(usize,usize),&str>("missing historical reference"));
    inputs.0.push(None);
    inputs.0.push(Some("exe"));
    proof {
        assert(policy::binding_reference_matches(&inputs,0,"exe"));
        assert(policy::binding_reference_matches(&inputs,2,"exe"));
        assert forall|i:int| !#[trigger] policy::unique_binding_reference_index(&inputs, "exe", i) by {
            if i == 0 { assert(policy::binding_reference_matches(&inputs,2,"exe")); }
            else { assert(policy::binding_reference_matches(&inputs,0,"exe")); }
        }
    }
    let ambiguous = historical_rows(Some("git"),Some(&tools),Some("exe"),Some(&inputs));
    proof {
        let tool = Some("git");
        let tool_rows = Some(&tools);
        let input = Some("exe");
        let input_rows = Some(&inputs);
        assert(policy::unique_binding_reference_index(tool_rows.unwrap(),tool.unwrap(),1));
        assert(policy::binding_reference_matches(input_rows.unwrap(),0,input.unwrap()));
        match ambiguous {
            Ok((_, index)) => {
                assert(policy::historical_result(input,input_rows,Ok(index)));
                assert(!policy::unique_binding_reference_index(input_rows.unwrap(),input.unwrap(),index as int));
                assert(false);
            },
            Err(error) => {
                // The single matching tool can be neither absent nor ambiguous.
                assert(!policy::historical_result(tool,tool_rows,Err(error))) by {
                    assert(policy::binding_reference_matches(tool_rows.unwrap(),1,tool.unwrap()));
                    assert forall|i:int,j:int| 0 <= i < j < tool_rows.unwrap().count() implies
                        !(#[trigger] policy::binding_reference_matches(tool_rows.unwrap(),i,tool.unwrap())
                          && #[trigger] policy::binding_reference_matches(tool_rows.unwrap(),j,tool.unwrap())) by {
                        let other = if i == 1 { j } else { i };
                        assert(other != 1);
                        assert(!policy::binding_reference_matches(tool_rows.unwrap(),other,tool.unwrap()));
                    }
                };
                assert(policy::historical_result(input,input_rows,Err(error)));
                assert(error == "ambiguous historical reference");
            },
        }
    }
    assert(ambiguous == Err::<(usize,usize),&str>("ambiguous historical reference"));
    tools.0.push(None);
    tools.0.push(Some("git"));
    proof {
        assert(policy::binding_reference_matches(&tools,1,"git"));
        assert(policy::binding_reference_matches(&tools,3,"git"));
        assert forall|i:usize| !#[trigger] policy::historical_result(Some("git"),Some(&tools),Ok(i)) by {
            if i == 1 { assert(policy::binding_reference_matches(&tools,3,"git")); }
            else { assert(policy::binding_reference_matches(&tools,1,"git")); }
        }
    }
    let first = historical_rows(Some("git"),Some(&tools),Some("exe"),None);
    assert(first == Err::<(usize,usize),&str>("ambiguous historical reference"));
}

#[cfg(verus_keep_ghost)]
fn tool_failure_precedes_invalid_input_and_preserves_the_whole_id() {
    let tools = ReferenceIds(Vec::new());
    let id = "git\0λ";
    proof {
        reveal_strlit("git\0λ");
        assert(id@.len() > 0);
        assert forall|i:int| !#[trigger] policy::unique_binding_reference_index(&tools, id, i) by {}
    }
    let h = policy::BindingLink { fields: 2, tool: Some(Some(id)), input: Some(None), guard: false };
    let result = policy::binding_rows(Ok(()), 5, Some(h), Some(&tools), None);
    assert(result.is_err());
    assert((result->Err_0)@ == "missing/ambiguous facts_git reference "@ + id@);
}

#[cfg(verus_keep_ghost)]
fn binding_passes_distinct_tool_and_input_indices() {
    let mut tools = ReferenceIds(Vec::new());
    tools.0.push(None);
    tools.0.push(Some("git"));
    let mut files = ReferenceIds(Vec::new());
    files.0.push(Some("file"));
    proof {
        reveal_strlit("git"); reveal_strlit("file");
        assert(policy::unique_binding_reference_index(&tools, "git", 1));
        assert(policy::unique_binding_reference_index(&files, "file", 0));
    }
    let link = policy::BindingLink {
        fields: 3, tool: Some(Some("git")), input: Some(Some("file")), guard: true,
    };
    let ghost observed_link = Some(link);
    let selected = policy::binding_rows(Ok(()), 5, Some(link), Some(&tools), Some(&files));
    let ghost observed_selected = selected;
    proof {
        let tool_rows = Some(&tools);
        let input_rows = Some(&files);
        let tool = observed_link.unwrap().tool.unwrap();
        let input = observed_link.unwrap().input.unwrap();
        assert(policy::binding_link_valid(5, observed_link.unwrap()));
        assert(policy::binding_text_present(tool) && policy::binding_text_present(input));
        assert(policy::unique_binding_reference_index(tool_rows.unwrap(),tool.unwrap(),1));
        assert(policy::unique_binding_reference_index(input_rows.unwrap(),input.unwrap(),0));
        match observed_selected {
            Err(error) => {
                assert(!policy::reference_result(tool_rows,tool,"tool",Err(error))) by {
                    if policy::reference_result(tool_rows,tool,"tool",Err(error)) {
                        assert(!policy::unique_binding_reference_index(tool_rows.unwrap(),tool.unwrap(),1));
                    }
                };
                assert(!policy::reference_result(input_rows,input,"input",Err(error))) by {
                    if policy::reference_result(input_rows,input,"input",Err(error)) {
                        assert(!policy::unique_binding_reference_index(input_rows.unwrap(),input.unwrap(),0));
                    }
                };
                assert(false);
            },
            Ok((tool_index, input_index)) => {
                assert(input_index is Some);
                assert(policy::reference_result(tool_rows,tool,"tool",Ok(tool_index)));
                assert(policy::reference_result(input_rows,input,"input",Ok(input_index.unwrap())));
                assert(policy::binding_reference_matches(tool_rows.unwrap(),tool_index as int,tool.unwrap()));
                assert(policy::binding_reference_matches(input_rows.unwrap(),input_index.unwrap() as int,input.unwrap()));
                assert(tool_index == 1 && input_index == Some(0usize));
            },
        }
    }
    assert(selected == Ok::<(usize, Option<usize>), String>((1usize, Some(0usize))));
}

#[cfg(verus_keep_ghost)]
fn live_selector_fails_before_config(read_error: bool) {
    let b = policy::LiveBinding {
        selector: Some(("selector",b"x")),
        config: ("config",b"y"),
        read: |path:&str| -> (out:Result<Vec<u8>,String>)
            requires path == "selector",
            ensures if read_error { out matches Err(e) && e@ == "unreadable"@ }
                else { out matches Ok(bytes) && bytes@.len() == 0 },
        { if read_error { Err("unreadable".to_string()) } else { Ok(Vec::new()) } },
        executable: |_:bool| -> Result<bool,String> requires false, { panic!(); },
        guard: Some(|| -> Result<(),String> requires false, { panic!(); }),
    };
    let out = policy::verify_live_binding(Some(b),true);
    assert(out matches Err(e) && e@ == (if read_error { "unreadable"@ }
        else { "Git config selector changed"@ }));
}

#[cfg(verus_keep_ghost)]
fn live_config_stops_before_executable() {
    let b = policy::LiveBinding {
        selector: None,
        config: ("config",b"y"),
        read: |path:&str| -> (out:Result<Vec<u8>,String>)
            requires path == "config",
            ensures out matches Ok(bytes) && bytes@.len() == 0,
        { Ok(Vec::new()) },
        executable: |_:bool| -> Result<bool,String> requires false, { panic!(); },
        guard: Some(|| -> Result<(),String> requires false, { panic!(); }),
    };
    let out = policy::verify_live_binding(Some(b),false);
    assert(out matches Err(e) && e@ == "Git facts configuration changed"@);
}

#[cfg(verus_keep_ghost)]
fn live_program_and_guard(check_bytes: bool, same: bool, guarded: bool) {
    let guard = || -> (out:Result<(),String>)
        requires same,
        ensures out matches Err(e) && e@ == "input changed"@,
    { Err("input changed".to_string()) };
    let b = policy::LiveBinding {
        selector: Some(("selector",b"")),
        config: ("config",b""),
        read: |path:&str| -> (out:Result<Vec<u8>,String>)
            requires path == "selector" || path == "config",
            ensures out matches Ok(bytes) && bytes@.len() == 0,
        { Ok(Vec::new()) },
        executable: |verify:bool| -> (out:Result<bool,String>)
            requires verify == check_bytes,
            ensures out == Ok::<bool,String>(same),
        { Ok(same) },
        guard: if guarded { Some(guard) } else { None },
    };
    proof {
        assert forall|v:Vec<u8>| #[trigger] v@.len() == 0 implies v@ == b.config.1@ by {
            assert(v@ =~= b.config.1@);
        }
        assert(b.selector.unwrap().1@ =~= b.config.1@);
    }
    let out = policy::verify_live_binding(Some(b),check_bytes);
    proof {
        if !same { assert(out matches Err(e) && e@ == "Git facts executable/input changed"@); }
        else if guarded { assert(out matches Err(e) && e@ == "input changed"@); }
        else { assert(out.is_ok()); }
    }
}

#[cfg(verus_keep_ghost)]
fn fixed_config_skips_unbound_and_invalid_candidates(candidate: &str)
    requires !policy::identifiers::oid(candidate.spec_bytes()),
{
    let never = |_:&str,_:&str| -> Result<Vec<u8>,String> requires false, { panic!(); };
    let report = |msg:&'static str| -> (s:String) ensures s@ == msg@, { msg.to_string() };
    let unbound = policy::verify_fixed_config(candidate,None,never,report);
    assert(unbound.is_ok());
    let files: Option<(Option<policy::ConfigFile>,policy::ConfigFile)> = Some((Some(("selector",b"a")),("config",b"b")));
    let invalid = policy::verify_fixed_config(candidate,files,never,report);
    assert(invalid matches Err(e) && e@ == "expected full nonzero lowercase commit OID"@);
}

#[cfg(verus_keep_ghost)]
fn fixed_selector_failure_never_reads_the_target(candidate:&str, failed:bool)
    requires policy::identifiers::oid(candidate.spec_bytes()),
{
    let files: Option<(Option<policy::ConfigFile>,policy::ConfigFile)> = Some((Some(("selector",b"a")),("config",b"b")));
    let out = policy::verify_fixed_config(candidate,files,
        |oid:&str,path:&str| -> (r:Result<Vec<u8>,String>)
            requires oid == candidate && path == "selector",
            ensures if failed { r matches Err(e) && e@ == "read"@ }
                else { r matches Ok(bytes) && bytes@.len() == 0 },
        { if failed { Err("read".to_string()) } else { Ok(Vec::new()) } },
        |msg:&'static str| -> (s:String) ensures s@ == msg@, { msg.to_string() });
    assert(out matches Err(e) && e@ == (if failed { "read"@ }
        else { "Git config selector differs from fixed candidate"@ }));
}

#[cfg(verus_keep_ghost)]
fn fixed_target_matches_every_byte(candidate:&str, bytes:Vec<u8>, expected:&[u8])
    requires policy::identifiers::oid(candidate.spec_bytes()),
{
    let out = policy::verify_fixed_config(candidate,Some((None,("config",expected))),
        |oid:&str,path:&str| -> (r:Result<Vec<u8>,String>)
            requires oid == candidate && path == "config",
            ensures r matches Ok(v) && v@ == bytes@, { Ok(bytes.clone()) },
        |msg:&'static str| -> (s:String) ensures s@ == msg@, { msg.to_string() });
    proof {
        if bytes@ == expected@ { assert(out.is_ok()); }
        else { assert(out matches Err(e) && e@ == "Git facts config differs from fixed candidate"@); }
    }
}

#[cfg(verus_keep_ghost)]
fn platform_iteration_returns_the_first_failure() {
    use policy::unit::{check_platforms,platforms_prefix};
    let check = |cursor:u8| -> (r:(u8,Result<(),String>))
        ensures match cursor {
            0 => r == (1u8, Ok::<(),String>(())),
            1 => r.1 matches Err(e) && e@ == "bad second platform"@,
            _ => r.1 matches Err(e) && e@ == "late"@,
        },
    {
        match cursor {
            0 => (1,Ok(())),
            1 => (2,Err("bad second platform".to_string())),
            _ => (3,Err("late".to_string())),
        }
    };
    let result = check_platforms(0u8,3usize,check);
    proof {
        let states = choose|s:Seq<u8>| #[trigger] platforms_prefix(0u8,s,check) && match result {
            Ok(()) => s.len() == 4,
            Err(e) => s.len() <= 3 && (exists|next:u8|
                #[trigger] check.ensures((s.last(),),(next,Err::<(),String>(e)))),
        };
        assert(platforms_prefix(0u8,states,check));
        assert(states.len() > 0 && states[0] == 0);
        assert forall|j:int| 0 <= j < states.len()-1 implies
            #[trigger] check.ensures((states[j],),(states[j+1],Ok::<(),String>(()))) by {}
        assert forall|j:int| 0 <= j < states.len()-1 implies
            #[trigger] states[j] == 0u8 && states[j+1] == 1u8 by {
            assert(check.ensures((states[j],),(states[j+1],Ok::<(),String>(()))));
        }
        if states.len() > 1 {
            assert(states[0] == 0 && states[1] == 1);
            if states.len() > 2 { assert(states[1] == 0); }
        }
        assert(result matches Err(e) && e@ == "bad second platform"@);
    }
}

#[cfg(verus_keep_ghost)]
fn invalid_platform_prevents_identity_reads<'a>(path:&'a str) {
    use policy::unit::platform_paths;
    let stop = |_:bool| -> Result<Vec<&'a str>,String> requires false, { panic!(); };
    proof { reveal_strlit(""); reveal_strlit("os"); }
    let invalid = platform_paths("","",Some(path),true,true,stop);
    assert(invalid matches Err(e) && e@ == "Git config selector platform must be nonempty and literal"@);
    let plain = platform_paths("os","os",Some(path),false,false,stop);
    assert(plain matches Ok(rows) && rows.len() == 1 && rows@[0] == path);
    let historical = platform_paths("os","os",None,true,true,|v3:bool| -> (r:Result<Vec<&'a str>,String>)
        requires v3, ensures r matches Err(e) && e@ == "undeclared"@, { Err("undeclared".to_string()) });
    assert(historical matches Err(e) && e@ == "undeclared"@);
}

#[cfg(verus_keep_ghost)]
fn direct_policy_never_calls_the_endpoint(entry:&str, bytes:Vec<u8>, config:u8) {
    use policy::{GitConfigSchema, unit::resolve_document};
    let stop = |_:&str,_:Vec<u8>,_:u8,_:bool,_:bool| -> Result<(String,Vec<u8>,u8,Option<u8>),String>
        requires false, { panic!(); };
    let unsupported = resolve_document(entry,Vec::new(),config,GitConfigSchema::Unsupported,stop);
    assert(unsupported matches Err(e) && e@ == "unsupported Git config selector schema"@);
    let direct = resolve_document(entry,bytes,config,GitConfigSchema::Direct,stop);
    assert(direct matches Ok((p,b,v,None)) && p@ == entry@ && b == bytes && v == config);
}

#[cfg(verus_keep_ghost)]
fn selector_mode_and_native_platform_are_independent<'a>(local:&'a str, foreign:&'a str, path:&'a str) {
    use policy::unit::{select_host, bound_policy};
    let found = select_host(local,None,|p:&'a str| -> (r:Option<u8>)
        requires p == local, ensures r == Some(6u8), { Some(6) });
    assert(found == Ok::<_,String>((local,6u8)));
    let missing = select_host(local,Some(foreign),|p:&'a str| -> (r:Option<u8>)
        requires p == foreign, ensures r.is_none(), { None });
    assert(missing matches Err(e) && e@ == "Git config selector has no registered platform "@ + foreign@);
    let never = |_:&'a str| -> Option<(&'a str,Option<&'a str>)> requires false, { panic!(); };
    let plain = bound_policy(foreign,false,false,Some(path),None,None,never);
    assert(plain matches Ok(t) && t.path == path && t.binding.is_none() && t.registry.is_none());
    let retired = bound_policy(local,true,false,None,Some("git"),None,never);
    assert(retired matches Err(e)
        && e@ == "migrate active Git selector to chrono-git-configs/v1 (platform paths)"@);
}

#[cfg(verus_keep_ghost)]
fn policy_path_is_bound_before_open<'a>(platform:&str, path:&'a str, registry:&'a str, digest:&'a str) {
    use policy::unit::bound_policy;
    let lookup = |p:&'a str| -> (row:Option<(&'a str,Option<&'a str>)>)
        requires p == path, ensures row == Some((digest,Some(registry))), { Some((digest,Some(registry))) };
    let v2 = bound_policy(platform,true,false,None,Some("git"),Some(path),lookup);
    assert(v2 matches Ok(t) && t.path == path && t.binding == Some(("git",digest)) && t.registry.is_none());
    let v3 = bound_policy(platform,true,true,None,Some("git"),Some(path),lookup);
    assert(v3 matches Ok(t) && t.path == path && t.binding == Some(("git",digest)) && t.registry == Some(registry));
    let mismatch = bound_policy(platform,true,true,None,Some("git"),Some(path),
        |p:&'a str| -> (row:Option<(&'a str,Option<&'a str>)>)
            requires p == path, ensures row.is_none(), { None });
    assert(mismatch matches Err(e)
        && e@ == "Git config selector has no bound registry policy path for "@ + platform@ + ": "@ + path@);
}

#[cfg(verus_keep_ghost)]
fn selector_reader_and_binding_stop_on_the_first_error(path:&str, body:Vec<u8>, cause:String) {
    use policy::unit::{read_policy,validate_policy};
    let first = read_policy(path,|p:&str| -> (r:Result<Vec<u8>,String>)
        requires p == path, ensures r == Err::<Vec<u8>,String>(cause), { Err(cause) },
        |_:&Vec<u8>| -> Result<u8,String> requires false, { panic!(); });
    assert(first == Err::<(Vec<u8>,u8),String>(cause));
    let success = read_policy(path,|p:&str| -> (r:Result<Vec<u8>,String>)
        requires p == path, ensures r == Ok::<_,String>(body), { Ok(body) },
        |raw:&Vec<u8>| -> (r:Result<u8,String>) requires *raw == body,
            ensures r == Ok::<u8,String>(42), { Ok(42) });
    assert(success == Ok::<_,String>((body,42u8)));
    let stop = |_:&str,_:&str| -> Result<(),String> requires false, { panic!(); };
    let nested = validate_policy(Some(5),true,Some(("git","digest")),stop);
    assert(nested matches Err(e)
        && e@ == "Git config selector requires a direct v5 policy or historical v3/v4 data, never another selector"@);
    let unbound = validate_policy(Some(3),false,None,stop);
    assert(unbound.is_ok());
    let check = validate_policy(Some(4),false,Some(("git","sha")),
        |p:&str,d:&str| -> (r:Result<(),String>) requires p == "git" && d == "sha",
            ensures r matches Err(e) && e@ == "bad input"@, { Err("bad input".to_string()) });
    assert(check matches Err(e) && e@ == "bad input"@);
}

#[cfg(verus_keep_ghost)]
fn policy_delivery_distinguishes_original_and_selected<'a>(
    entry:&str, original:Vec<u8>, selected:&'a str, data:Vec<u8>, registry:&'a str,
) {
    use policy::unit::delivery;
    let plain = delivery(entry,original.clone(),selected,None,data.clone(),1u8,2u8,
        |_:u8,_:&str,_:&'a str| -> u8 requires false, { panic!(); });
    assert(plain.0@ == selected@ && plain.1@ == data@ && plain.2 == 1);
    assert(plain.3 matches Some(s) && s.registry_path@ == selected@ && s.observation == 2
        && s.bytes@ == original@ && s.path@ == entry@);
    let bound = delivery(entry,original,selected,Some(registry),data,1u8,2u8,
        |v:u8,key:&str,r:&'a str| -> (out:u8) requires v == 2 && key == "registry_path" && r == registry,
            ensures out == 3, { 3 });
    assert(bound.0@ == selected@ && bound.1 == data && bound.2 == 1);
    assert(bound.3 matches Some(s) && s.registry_path@ == registry@ && s.observation == 3
        && s.bytes == original && s.path@ == entry@);
}

#[cfg(verus_keep_ghost)]
fn local_entry_passes_only_resolved_values(entry:&str, data:Vec<u8>, read_error:String, bad:bool) {
    let never = |_:&str,_:Vec<u8>| -> Result<u8,String> requires false, { panic!(); };
    let unread = policy::resolve_local(entry,Err(read_error.clone()),never);
    let stopped = policy::checked_value(unread,|_:&u8| -> Result<(),String> requires false, { panic!(); });
    assert(stopped matches Err(e) && e@ == read_error@);
    let from_entry = policy::resolve_local(entry,Ok(data.clone()),
        |name:&str, bytes:Vec<u8>| -> (r:Result<u8,String>)
            requires name == entry && bytes@ == data@,
            ensures if bad { r matches Err(e) && e@ == "selector"@ } else { r == Ok::<u8,String>(8) },
        { if bad { Err("selector".to_string()) } else { Ok(8) } });
    if bad {
        assert(from_entry matches Err(e) && e@ == entry@ + ": "@ + "selector"@);
    } else {
        assert(from_entry == Ok::<u8,String>(8));
    }
}

#[cfg(verus_keep_ghost)]
fn local_validation_retains_the_selected_path(entry:&str, selected:&str, value:u8, bad:bool) {
    let check = policy::admit_local_profile(entry,selected,None,"chrono-initial-check/v2",
        || -> (r:Result<(),String>)
            ensures if bad { r matches Err(e) && e@ == "version"@ } else { r.is_ok() },
        { if bad { Err("version".to_string()) } else { Ok(()) } });
    if bad { assert(check matches Err(e) && e@ == selected@ + ": "@ + "version"@); }
    else { assert(check.is_ok()); }
    let result = policy::checked_value(Ok(value), |v:&u8| -> (r:Result<(),String>)
        requires *v == value, ensures r == check, { check });
    if bad { assert(result matches Err(e) && e@ == selected@ + ": "@ + "version"@); }
    else { assert(result == Ok::<u8,String>(value)); }
}

#[cfg(verus_keep_ghost)]
fn local_special_profiles_skip_current(entry:&str, selected:&str) {
    let never = || -> Result<(),String> requires false, { panic!(); };
    let initial = "chrono-initial-check/v2";
    let old = "chrono-initial-check/v1";
    let migration = policy::admit_local_profile(entry,selected,Some(old),initial,never);
    assert(migration matches Err(e) && e@ == entry@ + ".schema: migrate initial profile to chrono-initial-check/v2"@);
    proof {
        reveal_strlit("chrono-initial-check/v1");
        reveal_strlit("chrono-initial-check/v2");
        reveal_strlit("chrono-ci-check/v1");
        reveal_strlit("chrono-ci-check/v2");
        reveal_strlit("chrono-ci-check/v3");
        assert(old@.last() != initial@.last());
    }
    let fresh = policy::admit_local_profile(entry,selected,Some(initial),initial,never);
    let one = policy::admit_local_profile(entry,selected,Some("chrono-ci-check/v1"),initial,never);
    let two = policy::admit_local_profile(entry,selected,Some("chrono-ci-check/v2"),initial,never);
    let three = policy::admit_local_profile(entry,selected,Some("chrono-ci-check/v3"),initial,never);
    assert(fresh.is_ok() && one.is_ok() && two.is_ok() && three.is_ok());
}

#[cfg(verus_keep_ghost)]
fn request_rejection_stops_before_open_or_install(first: u8) {
    let never = || -> Result<u8,u8> requires false, { panic!(); };
    let denied = policy::validated_request(Err(first), never);
    assert(denied == Err::<u8,u8>(first));
    let opened = policy::validated_request(Ok(()),
        || -> (r: Result<u8,u8>) ensures r == Ok::<u8,u8>(7u8), { Ok(7) });
    assert(opened == Ok::<u8,u8>(7u8));
    let no_install = |_:u8,_:bool,_:bool| -> u8 requires false, { panic!(); };
    let no_check = |_:&u8| -> Result<(),u8> requires false, { panic!(); };
    let failed = policy::checked_reader(Err(first),Some((true,true)),no_install,no_check);
    assert(failed == Err::<u8,u8>(first));
    let unchanged = policy::checked_reader(opened,None,no_install,
        |x:&u8| -> (r:Result<(),u8>) requires *x == 7, ensures r == Ok::<(),u8>(()), { Ok(()) });
    assert(unchanged == opened);
}

#[cfg(verus_keep_ghost)]
fn candidate_is_checked_after_installation(failed: bool) {
    let installed = policy::checked_reader(Ok(3u8),Some((true,false)),
        |x:u8,b:bool,e:bool| -> (r:u8) requires x == 3 && b && !e, ensures r == 4, { 4 },
        |x:&u8| -> (r:Result<(),u8>) requires *x == 4,
            ensures r == if failed { Err::<(),u8>(9u8) } else { Ok(()) },
            { if failed { Err(9) } else { Ok(()) } });
    if failed { assert(installed == Err::<u8,u8>(9u8)); }
    else { assert(installed == Ok::<u8,u8>(4u8)); }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn batch_binding_and_environment_are_independent() {
    use policy::request_sources;
    let version = "v1";
    proof { reveal_strlit("v1"); reveal_strlit("v1\0"); }
    expect_true(request_sources(None,version,true,Some(true),Some(true)).is_none());
    expect_true(request_sources(Some("v1\0"),version,true,Some(true),Some(true)).is_none());
    let unbound = request_sources(Some(version),version,false,Some(true),Some(true)).unwrap();
    expect_true(!unbound.0 && unbound.1);
    let explicit = request_sources(Some(version),version,true,Some(true),Some(false)).unwrap();
    expect_true(explicit.0 && !explicit.1);
    let missing = request_sources(Some(version),version,true,None,None).unwrap();
    expect_true(!missing.0 && !missing.1);
}

#[cfg(verus_keep_ghost)]
fn argument_failure_never_consults_the_guard(count: usize, first: String) {
    let no_args = || -> Result<usize, String> requires false, { panic!(); };
    let no_guard = || -> Result<u8, String> requires false, { panic!(); };
    let refused = policy::finish_binding(Err("tool"), no_args, no_guard);
    assert(refused.is_err() && (refused->Err_0)@ == "tool"@);
    let failed = policy::finish_binding(Ok(()),
        move || -> (r: Result<usize, String>) ensures r == Err::<usize, String>(first), { Err(first) },
        no_guard);
    assert(failed == Err::<u8, String>(first));
    let empty = policy::finish_binding(Ok(()),
        || -> (r: Result<usize, String>) ensures r == Ok::<usize, String>(0usize), { Ok(0) },
        no_guard);
    assert(empty.is_err() && (empty->Err_0)@ == "facts_git requires version_argv"@);
    let observed = policy::finish_binding(Ok(()),
        || -> (r: Result<usize, String>) ensures r == Ok::<usize, String>(count), { Ok(count) },
        || -> (r: Result<u8, String>) requires count > 0,
            ensures r == Ok::<u8, String>(7u8), { Ok(7) });
    if count > 0 { assert(observed == Ok::<u8, String>(7u8)); }
    else { assert(observed.is_err()); }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn binding_reference_requires_an_array_even_when_the_requested_id_is_empty() {
    expect_identity_error(policy::unique_binding_reference::<ReferenceIds>(None, ""),
        "binding collection must be array");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn binding_reference_keeps_empty_and_nonmatching_collections_distinct_from_missing_arrays() {
    let mut rows = ReferenceIds(Vec::new());
    expect_reference_index(&rows, "id", None);
    rows.0.push(None);
    rows.0.push(Some("ID"));
    rows.0.push(Some("id\0"));
    rows.0.push(Some("idx"));
    proof {
        reveal_strlit("id"); reveal_strlit("ID"); reveal_strlit("id\0"); reveal_strlit("idx");
        assert("id"@[0] != "ID"@[0]);
        assert("id"@.len() != "id\0"@.len() && "id"@.len() != "idx"@.len());
        assert forall|i: int| !#[trigger] policy::unique_binding_reference_index(&rows, "id", i) by {}
    }
    expect_reference_index(&rows, "id", None);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn binding_reference_returns_the_original_last_index_after_missing_and_other_ids() {
    let mut rows = ReferenceIds(Vec::new());
    rows.0.push(None);
    rows.0.push(Some("other"));
    rows.0.push(Some("git"));
    proof {
        reveal_strlit("other"); reveal_strlit("git");
        assert("other"@.len() != "git"@.len());
        assert(policy::unique_binding_reference_index(&rows, "git", 2));
    }
    expect_reference_index(&rows, "git", Some(2));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn binding_reference_rejects_nonadjacent_duplicates_and_keeps_another_unique_id() {
    let mut rows = ReferenceIds(Vec::new());
    rows.0.push(Some("git"));
    rows.0.push(Some("other"));
    rows.0.push(Some("git"));
    proof {
        reveal_strlit("other"); reveal_strlit("git");
        assert("other"@.len() != "git"@.len());
        assert forall|i: int| !#[trigger] policy::unique_binding_reference_index(&rows, "git", i) by {
            if i == 0 { assert(policy::binding_reference_matches(&rows, 2, "git")); }
            else { assert(policy::binding_reference_matches(&rows, 0, "git")); }
        }
        assert(policy::unique_binding_reference_index(&rows, "other", 1));
    }
    expect_reference_index(&rows, "git", None);
    expect_reference_index(&rows, "other", Some(1));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn binding_reference_preserves_first_index_and_full_unicode_nul_and_empty_text() {
    let mut rows = ReferenceIds(Vec::new());
    rows.0.push(Some("λ\0"));
    rows.0.push(Some("λ"));
    rows.0.push(Some(""));
    proof {
        reveal_strlit("λ\0"); reveal_strlit("λ"); reveal_strlit("");
        assert("λ\0"@.len() != "λ"@.len());
        assert("λ\0"@.len() != ""@.len() && "λ"@.len() != ""@.len());
        assert(policy::unique_binding_reference_index(&rows, "λ\0", 0));
        assert(policy::unique_binding_reference_index(&rows, "", 2));
    }
    expect_reference_index(&rows, "λ\0", Some(0));
    expect_reference_index(&rows, "", Some(2));
}

impl policy::RegistryMembership for CapturedPath<'_> {
    open spec fn has_path(&self, path: &str) -> bool { path@ == self.0@ }

    fn contains_path(&self, path: &str) -> bool {
        policy::matches_expected(path, Some(self.0))
    }
}

fn expect_identity_error<T>(result: Result<T, &str>, expected: &str)
    requires match result { Ok(_) => false, Err(error) => error@ == expected@ },
{
    match result {
        Ok(_) => { panic!(); },
        Err(error) => { expect_true(policy::matches_expected(error, Some(expected))); },
    }
}

fn expect_guard_error<T>(result: Result<T, policy::GitGuardError<'_>>, prefix: &str, id: &str, suffix: &str)
    requires match result {
        Ok(_) => false,
        Err(error) => error.prefix@ == prefix@ && error.id@ == id@ && error.suffix@ == suffix@,
    },
{
    match result {
        Ok(_) => { panic!(); },
        Err(error) => {
            expect_true(policy::matches_expected(error.prefix, Some(prefix)));
            expect_true(policy::matches_expected(error.id, Some(id)));
            expect_true(policy::matches_expected(error.suffix, Some(suffix)));
        },
    }
}

// This covers every suffix after a first, uniquely resolved but malformed file.
// A missing location must win even when the presence is also invalid.
fn first_guard_location_precedes_presence<'a,T:policy::GuardRequest,R:policy::GuardFiles<'a,T>>(
    ids: &'a Vec<T>, files: &R, id: &'a str, index: usize,
)
    requires ids.len() > 0, ids@[0].text() == Some(id), id@.len() > 0,
        policy::unique_binding_reference_index(files,id,index as int),
        files.observed(index as int).location.is_none(),
        files.observed(index as int).presence.is_none(),
{
    use policy::SelectorSeen;
    let mut seen = SeenRows(Vec::new());
    proof { assert(seen.seen() =~= Set::empty()); }
    let header = policy::GuardHeader {
        fields: Some(2), schema: Some("chrono-git-inputs/v1"), inputs: true, ids: Some(ids),
    };
    let out = policy::declare_guard(Some(header),Some(files),&mut seen);
    proof {
        assert forall|j:int| #[trigger] policy::unique_binding_reference_index(files,id,j)
            implies j == index by {
            if j != index { assert(!policy::binding_reference_matches(files,j,id)); }
        }
        assert(policy::guard_keys(ids@,0) == Set::empty());
        assert forall|prefix:Seq<T>| #[trigger] policy::guard_selected(files,ids@,prefix)
            implies prefix.len() == 0 by {
            if prefix.len() > 0 {
                assert(policy::guard_choice(files,Some(id),Set::empty(),
                    Ok::<T,policy::GuardFailure>(prefix[0])));
            }
        }
    }
    match out {
        Err(policy::GuardFailure::Message(m)) => {
            expect_true(policy::matches_expected(m,Some("Git input location required")));
        },
        _ => { panic!(); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn guard_header_keeps_object_shape_schema_and_array_boundaries() {
    let shape = "Git input guard requires only schema chrono-git-inputs/v1 and inputs";
    proof {
        reveal_strlit("chrono-git-inputs/v1"); reveal_strlit("chrono-git-inputs/v1 ");
        assert("chrono-git-inputs/v1"@.len() != "chrono-git-inputs/v1 "@.len());
    }
    expect_identity_error(policy::admit_git_guard_object(None, None, false),
        "Git input guard must be an object");
    expect_identity_error(policy::admit_git_guard_object(Some(3), Some("chrono-git-inputs/v1"), true), shape);
    expect_identity_error(policy::admit_git_guard_object(Some(2), None, true), shape);
    expect_identity_error(policy::admit_git_guard_object(Some(2), Some("chrono-git-inputs/v1 "), true), shape);
    expect_identity_error(policy::admit_git_guard_object(Some(2), Some("chrono-git-inputs/v1"), false), shape);
    expect_true(policy::admit_git_guard_object(Some(2), Some("chrono-git-inputs/v1"), true).is_ok());
    expect_identity_error(policy::git_guard_ids::<u8>(None), "Git input guard requires nonempty inputs");
    expect_identity_error(policy::git_guard_ids(Some((&7u8, 0))), "Git input guard requires nonempty inputs");
    match policy::git_guard_ids(Some((&7u8, 2))) {
        Ok(original) => { expect_true(*original == 7); }, Err(_) => { panic!(); },
    }
    expect_identity_error(policy::git_guard_files::<u8>(None), "Git input guard requires file inputs");
    match policy::git_guard_files(Some(&9u8)) {
        Ok(original) => { expect_true(*original == 9); }, Err(_) => { panic!(); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn guard_ids_and_locations_preserve_complete_nonempty_literals() {
    proof { reveal_strlit(""); reveal_strlit(" λ\0 "); }
    expect_identity_error(policy::git_guard_id(None), "invalid Git input ID");
    expect_identity_error(policy::git_guard_id(Some("")), "invalid Git input ID");
    expect_identity_error(policy::git_guard_location(None), "Git input location required");
    expect_identity_error(policy::git_guard_location(Some("")), "Git input location required");
    match policy::git_guard_id(Some(" λ\0 ")) {
        Ok(original) => { expect_true(policy::matches_expected(original, Some(" λ\0 "))); },
        Err(_) => { panic!(); },
    }
    match policy::git_guard_location(Some(" λ\0 ")) {
        Ok(original) => { expect_true(policy::matches_expected(original, Some(" λ\0 "))); },
        Err(_) => { panic!(); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn guard_duplicate_precedes_lookup_and_unique_reference_preserves_original_index() {
    let mut rows = ReferenceIds(Vec::new());
    expect_guard_error(policy::git_guard_reference(&rows, " λ\0 ", false), "duplicate Git input ", " λ\0 ", "");
    proof {
        assert forall|i: int| !#[trigger] policy::unique_binding_reference_index(&rows, " λ\0 ", i) by {}
    }
    expect_guard_error(policy::git_guard_reference(&rows, " λ\0 ", true), "missing/ambiguous Git input ", " λ\0 ", "");
    rows.0.push(None);
    rows.0.push(Some("other"));
    rows.0.push(Some(" λ\0 "));
    proof {
        reveal_strlit("other"); reveal_strlit(" λ\0 ");
        assert("other"@[0] != " λ\0 "@[0]);
        assert(policy::unique_binding_reference_index(&rows, " λ\0 ", 2));
    }
    match policy::git_guard_reference(&rows, " λ\0 ", true) {
        Ok(index) => { expect_true(index == 2); }, Err(_) => { panic!(); },
    }
    rows.0.push(Some(" λ\0 "));
    proof {
        assert forall|i: int| !#[trigger] policy::unique_binding_reference_index(&rows, " λ\0 ", i) by {
            if i == 2 { assert(policy::binding_reference_matches(&rows, 3, " λ\0 ")); }
            else { assert(policy::binding_reference_matches(&rows, 2, " λ\0 ")); }
        }
    }
    expect_guard_error(policy::git_guard_reference(&rows, " λ\0 ", true), "missing/ambiguous Git input ", " λ\0 ", "");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn guard_presence_distinguishes_absent_digest_keys_and_rejects_present_digest() {
    broadcast use vstd::string::is_ascii_spec_bytes;
    let digest = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
    let suffix = " requires explicit presence without a digest";
    proof {
        reveal_strlit("0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef");
        reveal_strlit("present"); reveal_strlit("present "); reveal_strlit("ABSENT"); reveal_strlit("absent");
        reveal_strlit("");
        assert(vstd::string::is_ascii(digest));
        assert(policy::identifiers::digest_format(digest.spec_bytes()));
        assert("present"@.len() != "present "@.len());
        assert("ABSENT"@[0] != "absent"@[0] && "ABSENT"@.len() != "present"@.len());
    }
    expect_true(policy::admit_git_guard_presence(" λ\0 ", Some("absent"), false, None).is_ok());
    expect_guard_error(policy::admit_git_guard_presence(" λ\0 ", Some("absent"), true, None), "Git input ", " λ\0 ", suffix);
    expect_guard_error(policy::admit_git_guard_presence(" λ\0 ", Some("absent"), true, Some(digest)), "Git input ", " λ\0 ", suffix);
    expect_guard_error(policy::admit_git_guard_presence(" λ\0 ", None, false, None), "Git input ", " λ\0 ", suffix);
    expect_guard_error(policy::admit_git_guard_presence(" λ\0 ", Some("ABSENT"), false, None), "Git input ", " λ\0 ", suffix);
    expect_guard_error(policy::admit_git_guard_presence(" λ\0 ", Some("present"), true, None), "Git input ", " λ\0 ", suffix);
    expect_guard_error(policy::admit_git_guard_presence(" λ\0 ", Some("present"), true, Some("")), "Git input ", " λ\0 ", suffix);
    expect_guard_error(policy::admit_git_guard_presence(" λ\0 ", Some("present "), true, Some(digest)), "Git input ", " λ\0 ", suffix);
    expect_true(policy::admit_git_guard_presence(" λ\0 ", Some("present"), false, None).is_ok());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn identity_header_requires_exact_fields_then_nonempty_configurations() {
    let fields = "Git selector identity requires only program and configurations";
    expect_identity_error(policy::admit_identity_object(None, false, false),
        "Git selector identity object required");
    expect_identity_error(policy::admit_identity_object(Some(3), true, true), fields);
    expect_identity_error(policy::admit_identity_object(Some(2), false, true), fields);
    expect_identity_error(policy::admit_identity_object(Some(2), true, false), fields);
    expect_true(policy::admit_identity_object(Some(2), true, true).is_ok());
    expect_identity_error(policy::admit_identity_configurations::<u8>(None),
        "Git selector requires nonempty configurations");
    expect_identity_error(policy::admit_identity_configurations(Some((&7u8, 0))),
        "Git selector requires nonempty configurations");
    match policy::admit_identity_configurations(Some((&7u8, 1))) {
        Ok(rows) => { expect_true(*rows == 7); },
        Err(_) => { panic!(); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn identity_program_keeps_missing_empty_absolute_and_control_boundaries() {
    broadcast use vstd::string::is_ascii_spec_bytes;
    proof {
        reveal_strlit(""); reveal_strlit("/git/tool"); reveal_strlit("/git/tool ");
        reveal_strlit("/git/\0"); reveal_strlit("/git/\n"); reveal_strlit("/git/\r");
        assert(vstd::string::is_ascii("/git/tool") && vstd::string::is_ascii("/git/tool "));
        assert(vstd::string::is_ascii("/git/\0") && vstd::string::is_ascii("/git/\n")
            && vstd::string::is_ascii("/git/\r"));
        assert("/git/\0".spec_bytes()[5] == 0 && "/git/\n".spec_bytes()[5] == 10
            && "/git/\r".spec_bytes()[5] == 13);
        assert(!policy::literal_program("/git/\0", true));
        assert(!policy::literal_program("/git/\n", true));
        assert(!policy::literal_program("/git/\r", true));
    }
    let missing = "Git selector program required";
    let invalid = "Git selector program must be an absolute literal path";
    expect_identity_error(policy::admit_identity_program(None, true), missing);
    expect_identity_error(policy::admit_identity_program(Some(""), false), missing);
    expect_identity_error(policy::admit_identity_program(Some("/git/tool"), false), invalid);
    expect_identity_error(policy::admit_identity_program(Some("/git/\0"), true), invalid);
    expect_identity_error(policy::admit_identity_program(Some("/git/\n"), true), invalid);
    expect_identity_error(policy::admit_identity_program(Some("/git/\r"), true), invalid);
    match policy::admit_identity_program(Some("/git/tool "), true) {
        Ok(program) => { expect_true(policy::matches_expected(program, Some("/git/tool "))); },
        Err(_) => { panic!(); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn identity_registry_target_requires_text_and_exact_membership() {
    proof {
        reveal_strlit("a"); reveal_strlit("a\0");
        assert("a"@.len() != "a\0"@.len());
    }
    expect_identity_error(policy::identity_registry_path(None), "Git selector registry_path required");
    match policy::identity_registry_path(Some("a")) {
        Ok(path) => { expect_true(policy::matches_expected(path, Some("a"))); },
        Err(_) => { panic!(); },
    }
    expect_true(policy::admit_identity_registry_target("a", &["a", "a"]).is_ok());
    expect_identity_error(policy::admit_identity_registry_target("a", &[]),
        "Git selector registry_path must name a registered policy target");
    expect_identity_error(policy::admit_identity_registry_target("a", &["a\0"]),
        "Git selector registry_path must name a registered policy target");
}

fn expect_captured_path(paths: &[&str], values: &CapturedPath, expected: &str, index: usize)
    requires policy::unique_registry_index(paths@, values, index as int),
        paths@[index as int]@ == expected@,
{
    match policy::select_captured_target(paths, values) {
        Ok(actual) => {
            proof {
                use policy::RegistryMembership;

                let actual_index = choose|i: int| policy::unique_registry_index(paths@, values, i)
                    && paths@[i]@ == actual@;
                assert(values.has_path(paths@[actual_index]));
                assert(values.has_path(paths@[index as int]));
                assert(actual_index == index);
            }
            expect_true(policy::matches_expected(actual, Some(expected)));
        },
        Err(_) => { panic!(); },
    }
}

fn expect_no_captured_target(paths: &[&str], values: &CapturedPath)
    requires forall|i: int| !policy::unique_registry_index(paths@, values, i),
{
    match policy::select_captured_target(paths, values) {
        Ok(_) => { panic!(); },
        Err(error) => {
            expect_true(policy::matches_expected(
                error, Some("registry values require exactly one registered effective policy")));
        },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn captured_registry_requires_one_matching_slot_and_preserves_the_declared_path() {
    let values = CapturedPath("目录/é\0");
    let paths = ["", "目录/é\0", "目录/é"];
    let misses = ["", "目录/é"];
    let duplicate = ["目录/é\0", "", "目录/é\0"];
    proof {
        reveal_strlit(""); reveal_strlit("目录/é\0"); reveal_strlit("目录/é");
        assert(""@.len() == 0 && "目录/é\0"@.len() == 5 && "目录/é"@.len() == 4);
    }
    expect_captured_path(&paths, &values, "目录/é\0", 1);
    expect_no_captured_target(&[], &values);
    expect_no_captured_target(&misses, &values);
    expect_no_captured_target(&duplicate, &values);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn a_selected_feature_compares_version_components_numerically() {
    expect_true(policy::at_least((2, 10, 0), (2, 9, 10)));
    expect_true(policy::at_least((2, 9, 10), (2, 9, 10)));
    expect_true(!policy::at_least((2, 9, 9), (2, 9, 10)));
    expect_true(!policy::at_least((2, 9, 9), (3, 0, 0)));
}

// The native CLI cases supply the actual strings. In the proof, a callback
// requiring false makes any release observation on a skipped row illegal.
#[cfg(verus_keep_ghost)]
fn version_observation_follows_syntax_and_exact_selection() {
    use policy::tool_version::{feature, Version, Rejection};
    let selected = ["other", "build"];
    proof {
        reveal_strlit("other"); reveal_strlit("build"); reveal_strlit("build-all");
        assert("other"@ != "build-all"@ && "build"@ != "build-all"@);
        assert(!policy::tool_version::applies_to(selected@,"build-all")) by {
            assert forall|i:int| 0 <= i < selected.len() implies
                #[trigger] selected@[i]@ != "build-all"@ by {
                assert(i == 0 || i == 1);
            }
        }
        assert(policy::tool_version::applies_to(selected@,"build")) by {
            assert(selected@[1]@ == "build"@);
        }
    }
    let minimum = Some((2u64,10u64,0u64));
    let unread = || -> (out: Option<Version>) requires false { None };
    let skipped = feature(minimum,true,&selected,"build-all",unread);
    assert(skipped is Ok);
    let syntax = feature(None,false,&selected,"build",unread);
    assert(syntax == Err::<(),Rejection>(Rejection::Minimum));
    let duplicate = feature(minimum,false,&selected,"build",unread);
    assert(duplicate == Err::<(),Rejection>(Rejection::Declaration));
    let low = feature(minimum,true,&selected,"build",
        || -> (v: Option<Version>) ensures v == Some((2u64,9u64,99u64)) { Some((2,9,99)) });
    assert(low == Err::<(),Rejection>(Rejection::Unavailable));
    let equal = feature(minimum,true,&selected,"build",
        || -> (v: Option<Version>) ensures v == minimum { minimum });
    assert(equal is Ok);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn omitted_and_null_versions_are_scoped_only_and_invalid_values_are_rejected() {
    proof { reveal_strlit(""); reveal_strlit("version"); }
    expect_true(policy::valid_version(5, false, true, None));
    expect_true(!policy::valid_version(4, false, true, None));
    expect_true(!policy::valid_version(5, true, true, None));
    expect_true(!policy::valid_version(5, true, false, Some("version")));
}

fn expect_missing_binding_text(result: Result<&str, policy::MissingBindingText>, expected_field: &str)
    requires match result {
        Err(message) => message.prefix@ == "missing "@ && message.field@ == expected_field@,
        Ok(_) => false,
    },
{
    match result {
        Err(message) => {
            expect_true(policy::matches_expected(message.prefix, Some("missing ")));
            expect_true(policy::matches_expected(message.field, Some(expected_field)));
        },
        Ok(_) => { panic!(); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn required_binding_text_preserves_original_and_complete_missing_field_diagnostics() {
    proof {
        reveal_strlit(""); reveal_strlit(" \0工具 ");
    }
    expect_missing_binding_text(policy::required_binding_text(None, "program"), "program");
    expect_missing_binding_text(policy::required_binding_text(Some(""), "工具\0"), "工具\0");
    expect_missing_binding_text(policy::required_binding_text(None, ""), "");
    match policy::required_binding_text(Some(" \0工具 "), "program") {
        Ok(text) => { expect_true(policy::matches_expected(text, Some(" \0工具 "))); },
        Err(_) => { panic!(); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn binding_tool_checks_program_before_all_other_invalid_fields() {
    proof { reveal_strlit(""); reveal_strlit("git"); }
    expect_identity_error(policy::admit_binding_tool(3, None, (false, false, None), None,
        Some((None, None, None))), "missing program");
    expect_identity_error(policy::admit_binding_tool(4, Some(""), (false, false, None), None,
        Some((None, None, None))), "missing program");
    expect_identity_error(policy::admit_binding_tool(4, Some("git"), (true, false, None), None,
        Some((None, None, None))), "facts_git requires v5 without expected_version");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn binding_tool_rejects_old_schemas_and_explicit_versions() {
    proof { reveal_strlit("git"); reveal_strlit(""); reveal_strlit(" \0v "); }
    let error = "facts_git requires v5 without expected_version";
    expect_identity_error(policy::admit_binding_tool(3, Some("git"), (true, true, None),
        Some("PATH-once"), None), error);
    expect_true(policy::admit_binding_tool(5, Some("git"), (false, true, None),
        Some("PATH-once"), None).is_ok());
    expect_identity_error(policy::admit_binding_tool(5, Some("git"), (true, true, None),
        Some("PATH-once"), None), error);
    expect_identity_error(policy::admit_binding_tool(5, Some("git"), (true, false, Some("1.2.3")),
        Some("PATH-once"), None), error);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn binding_tool_requires_exact_resolution_before_examining_optional_input() {
    proof {
        reveal_strlit(""); reveal_strlit("git"); reveal_strlit("PATH-once"); reveal_strlit("path-once");
        reveal_strlit("PATH-once\0");
        assert("PATH-once"@[0] != "path-once"@[0]);
        assert("PATH-once"@.len() != "PATH-once\0"@.len());
    }
    let error = "facts_git requires a PATH-once tool";
    let input = Some((None, None, None));
    expect_identity_error(policy::admit_binding_tool(5, Some("git"), (false, true, None), None, input), error);
    expect_identity_error(policy::admit_binding_tool(5, Some("git"), (false, true, None),
        Some("path-once"), input), error);
    expect_identity_error(policy::admit_binding_tool(5, Some("git"), (false, true, None),
        Some("PATH-once\0"), input), error);
    expect_identity_error(policy::admit_binding_tool(5, Some("git"), (false, true, None),
        Some("PATH-once"), input), "missing location");
    expect_identity_error(policy::admit_binding_tool(5, Some("git"), (false, true, None),
        Some("PATH-once"), Some((Some(""), None, None))), "missing location");
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn binding_tool_requires_unpinned_present_input_and_preserves_nonempty_literals() {
    let digest = "0000000000000000000000000000000000000000000000000000000000000000";
    let uppercase = "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA";
    let short = "000000000000000000000000000000000000000000000000000000000000000";
    proof {
        reveal_strlit("0000000000000000000000000000000000000000000000000000000000000000");
        reveal_strlit("AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA");
        reveal_strlit("000000000000000000000000000000000000000000000000000000000000000");
        reveal_strlit(" \0工具 "); reveal_strlit("present"); reveal_strlit("present\0");
        assert(vstd::string::is_ascii(digest) && vstd::string::is_ascii(uppercase) && vstd::string::is_ascii(short));
        vstd::string::is_ascii_spec_bytes(digest);
        vstd::string::is_ascii_spec_bytes(uppercase);
        vstd::string::is_ascii_spec_bytes(short);
        assert(policy::identifiers::digest_format(digest.spec_bytes()));
        assert(uppercase.spec_bytes()[0] == 65);
        assert(!policy::identifiers::digest_format(uppercase.spec_bytes()));
        assert(short.spec_bytes().len() == 63);
        assert(!policy::identifiers::digest_format(short.spec_bytes()));
        assert("present"@.len() != "present\0"@.len());
    }
    let error = "facts_git requires a present input without digest when declared";
    expect_identity_error(policy::admit_binding_tool(5, Some(" \0工具 "), (false, true, None),
        Some("PATH-once"), Some((Some(" \0工具 "), None, Some(digest)))), error);
    expect_identity_error(policy::admit_binding_tool(5, Some(" \0工具 "), (false, true, None),
        Some("PATH-once"), Some((Some(" \0工具 "), Some("present\0"), Some(digest)))), error);
    expect_identity_error(policy::admit_binding_tool(5, Some(" \0工具 "), (false, true, None),
        Some("PATH-once"), Some((Some(" \0工具 "), Some("present"), Some(digest)))), error);
    expect_identity_error(policy::admit_binding_tool(5, Some(" \0工具 "), (false, true, None),
        Some("PATH-once"), Some((Some(" \0工具 "), Some("present"), Some(uppercase)))), error);
    expect_identity_error(policy::admit_binding_tool(5, Some(" \0工具 "), (false, true, None),
        Some("PATH-once"), Some((Some(" \0工具 "), Some("present"), Some(short)))), error);
    expect_true(policy::admit_binding_tool(5, Some(" \0工具 "), (false, true, None),
        Some("PATH-once"), Some((Some(" \0工具 "), Some("present"), None))).is_ok());
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn binding_version_arguments_reject_only_the_empty_decoded_array() {
    expect_identity_error(policy::admit_binding_version_argv(0), "facts_git requires version_argv");
    expect_true(policy::admit_binding_version_argv(1).is_ok());
    expect_true(policy::admit_binding_version_argv(usize::MAX).is_ok());
}

pub struct TargetRows<'a>(pub &'a [(Option<&'a str>, Option<&'a str>)]);

impl policy::GitTargetRows for TargetRows<'_> {
    open spec fn count(&self) -> nat { self.0@.len() }

    open spec fn text_at(&self, index: int, field: policy::GitTargetField) -> Option<&str> {
        match field {
            policy::GitTargetField::Digest => self.0@[index].0,
            policy::GitTargetField::Path => self.0@[index].1,
        }
    }

    fn len(&self) -> usize { self.0.len() }

    fn text(&self, index: usize, field: &policy::GitTargetField) -> Option<&str> {
        let (digest, path) = self.0[index];
        match field {
            policy::GitTargetField::Digest => digest,
            policy::GitTargetField::Path => path,
        }
    }
}

proof fn first_target_unique(
    rows: &TargetRows, field: policy::GitTargetField, text: Option<&str>,
    a: Option<usize>, b: Option<usize>,
)
    requires policy::first_target(rows, field, text, a), policy::first_target(rows, field, text, b),
    ensures a == b,
{
    match (a, b) {
        (Some(a), Some(b)) => {
            assert(policy::target_matches(rows, a as int, field, text));
            assert(policy::target_matches(rows, b as int, field, text));
        },
        (Some(a), None) => { assert(policy::target_matches(rows, a as int, field, text)); },
        (None, Some(b)) => { assert(policy::target_matches(rows, b as int, field, text)); },
        (None, None) => {},
    }
}

fn expect_target(rows: &TargetRows, digest: Option<&str>, path: Option<&str>, expected: Option<usize>)
    requires policy::preferred_target(rows, digest, path, expected),
{
    let actual = policy::select_git_target(rows, digest, path);
    proof {
        use policy::GitTargetField::{Digest, Path};
        if actual.is_some() && policy::first_target(rows, Digest, digest, actual) {
            if policy::first_target(rows, Digest, digest, None) {
                first_target_unique(rows, Digest, digest, actual, None);
            }
            first_target_unique(rows, Digest, digest, actual, expected);
        } else {
            if expected.is_some() && policy::first_target(rows, Digest, digest, expected) {
                first_target_unique(rows, Digest, digest, expected, None);
            }
            first_target_unique(rows, Path, path, actual, expected);
        }
    }
    match (actual, expected) {
        (Some(a), Some(e)) => expect_true(a == e),
        (None, None) => {},
        _ => { panic!(); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn git_target_prefers_digest_then_first_path_and_never_guesses() {
    let input = [(Some("old"), Some("a")), (Some("actual"), Some("b")),
        (Some("actual"), Some("a")), (None, None)];
    let rows = TargetRows(&input);
    use policy::GitTargetRows;
    use policy::GitTargetField::{Digest, Path};
    proof {
        reveal_strlit("old"); reveal_strlit("actual"); reveal_strlit("a");
        reveal_strlit("b"); reveal_strlit("none"); reveal_strlit("a\0");
        assert("old"@.len() != "actual"@.len() && "old"@.len() != "none"@.len());
        assert("actual"@.len() != "none"@.len());
        assert("a"@[0] != "b"@[0]);
        assert("a\0"@.len() != "a"@.len() && "a\0"@.len() != "b"@.len());
        assert(rows.count() == 4);
        assert(rows.text_at(0, Digest) == Some("old"));
        assert(rows.text_at(1, Digest) == Some("actual"));
        assert(rows.text_at(2, Digest) == Some("actual"));
        assert(rows.text_at(3, Digest).is_none());
        assert(rows.text_at(0, Path) == Some("a"));
        assert(rows.text_at(1, Path) == Some("b"));
        assert(rows.text_at(2, Path) == Some("a"));
        assert(rows.text_at(3, Path).is_none());
        assert forall|i: int| 0 <= i < 4 implies
            !policy::target_matches(&rows, i, Digest, Some("none")) by {
            assert(i == 0 || i == 1 || i == 2 || i == 3);
        }
        assert forall|i: int| 0 <= i < 4 implies
            !policy::target_matches(&rows, i, Path, Some("a\0")) by {
            assert(i == 0 || i == 1 || i == 2 || i == 3);
        }
    }
    expect_target(&rows, Some("actual"), Some("a"), Some(1));
    expect_target(&rows, Some("none"), Some("a"), Some(0));
    expect_target(&rows, None, Some("b"), Some(1));
    expect_target(&rows, Some("actual"), None, Some(1));
    expect_target(&rows, Some("none"), None, None);
    expect_target(&rows, None, Some("a\0"), None);
    expect_target(&rows, None, None, None);
    expect_target(&TargetRows(&[]), Some("actual"), Some("a"), None);
}

fn an_observation_is_not_an_implicit_allowlist(actual: &str) {
    expect_true(policy::matches_expected(actual, None));
    expect_true(policy::matches_expected(actual, Some(actual)));
}

fn a_declared_expectation_rejects_any_different_text(actual: &str, expected: &str)
    requires actual@ != expected@,
{
    expect_true(!policy::matches_expected(actual, Some(expected)));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn observations_keep_empty_unicode_and_control_bytes_and_expectations_are_exact() {
    proof {
        reveal_strlit(""); reveal_strlit("git"); reveal_strlit("git ");
        reveal_strlit("GIT"); reveal_strlit("git\0");
        assert("git"@.len() != "git "@.len());
        assert("git"@.len() != "git\0"@.len());
        assert("git"@[0] != "GIT"@[0]);
    }
    an_observation_is_not_an_implicit_allowlist("");
    an_observation_is_not_an_implicit_allowlist("Git 版本 λ\0\n");
    a_declared_expectation_rejects_any_different_text("git", "git ");
    a_declared_expectation_rejects_any_different_text("git", "git\0");
    a_declared_expectation_rejects_any_different_text("git", "GIT");
}

fn expect_selector_error<T>(actual: Result<T, &str>, expected: &str)
    requires match actual { Ok(_) => false, Err(error) => error@ == expected@ },
{
    match actual {
        Ok(_) => { panic!(); },
        Err(error) => { expect_true(policy::matches_expected(error, Some(expected))); },
    }
}

fn expect_platform_name(name: &str, trimmed: &str, expected: bool)
    requires expected == (name@.len() > 0 && name@ == trimmed@),
{
    match policy::admit_selector_platform_name(name, trimmed) {
        Ok(()) => { expect_true(expected); },
        Err(error) => {
            expect_true(!expected);
            expect_true(policy::matches_expected(error, Some(
                "Git config selector platform must be nonempty and literal")));
        },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn platform_names_require_nonempty_original_text_equal_to_the_trim_observation() {
    proof {
        reveal_strlit(""); reveal_strlit("linux"); reveal_strlit(" linux");
        reveal_strlit("linux\n"); reveal_strlit("\u{2003}λ"); reveal_strlit("λ");
        reveal_strlit("\0"); reveal_strlit("lin\nux"); reveal_strlit("\u{200b}");
        assert("linux"@.len() != " linux"@.len());
        assert("linux"@.len() != "linux\n"@.len());
        assert("\u{2003}λ"@.len() != "λ"@.len());
    }
    expect_platform_name("", "", false);
    expect_platform_name("linux", "linux", true);
    expect_platform_name(" linux", "linux", false);
    expect_platform_name("linux\n", "linux", false);
    expect_platform_name("\u{2003}λ", "λ", false);
    expect_platform_name("λ", "λ", true);
    expect_platform_name("\0", "\0", true);
    expect_platform_name("lin\nux", "lin\nux", true);
    expect_platform_name("\u{200b}", "\u{200b}", true);
}

fn expect_selector_bytes(actual: &[u8], captured: &[u8], unchanged: bool)
    requires unchanged == (actual@ == captured@),
{
    match policy::admit_selector_bytes(actual, captured) {
        Ok(()) => { expect_true(unchanged); },
        Err(error) => {
            expect_true(!unchanged);
            expect_true(policy::matches_expected(error, Some("Git config selector changed")));
        },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn selector_stability_compares_every_original_byte_including_non_utf8() {
    let captured: &[u8] = &[0u8, 255, 10];
    let shorter: &[u8] = &[0u8, 255];
    let longer: &[u8] = &[0u8, 255, 10, 0];
    let empty: &[u8] = &[];
    let nul: &[u8] = &[0u8];
    proof {
        assert(captured@.len() == 3);
        assert(shorter@.len() == 2);
        assert(longer@.len() == 4);
        assert(empty@.len() == 0 && nul@.len() == 1);
    }
    expect_selector_bytes(&[], &[], true);
    expect_selector_bytes(&[0u8, 255, 10], &[0u8, 255, 10], true);
    expect_selector_bytes(&[0u8, 254, 10], &[0u8, 255, 10], false);
    expect_selector_bytes(shorter, captured, false);
    expect_selector_bytes(longer, captured, false);
    expect_selector_bytes(empty, nul, false);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn selector_envelope_requires_exact_fields_and_a_nonempty_platform_object() {
    let shape = "Git config selector requires only schema and platforms";
    let platforms = "Git config selector requires nonempty platforms";
    expect_selector_error(policy::admit_selector_object(None, false), "Git config selector object required");
    expect_selector_error(policy::admit_selector_object(Some(2), false), shape);
    expect_selector_error(policy::admit_selector_object(Some(3), true), shape);
    expect_true(policy::admit_selector_object(Some(2), true).is_ok());
    expect_selector_error(policy::admit_selector_platforms::<u8>(None), platforms);
    expect_selector_error(policy::admit_selector_platforms(Some((&7u8, 0))), platforms);
    match policy::admit_selector_platforms(Some((&7u8, 1))) {
        Ok(value) => { expect_true(*value == 7); },
        Err(_) => { panic!(); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn selector_path_rejects_neighbor_prefix_and_self_after_host_admission() {
    broadcast use vstd::string::is_ascii_spec_bytes;
    let root = ".chrono-harness/";
    let target = ".chrono-harness/a";
    let neighbor = ".chrono-harness-x";
    proof {
        reveal_strlit(".chrono-harness/");
        reveal_strlit(".chrono-harness/a");
        reveal_strlit(".chrono-harness-x");
        assert(vstd::string::is_ascii(root) && vstd::string::is_ascii(target)
            && vstd::string::is_ascii(neighbor));
        assert(root.spec_bytes().len() == 16);
        assert(target.spec_bytes().take(16) =~= root.spec_bytes());
        assert(neighbor.spec_bytes()[15] != root.spec_bytes()[15]);
    }
    expect_true(policy::admit_selector_host_path(target, None).is_ok());
    expect_true(policy::admit_selector_host_path(target, Some(root)).is_ok());
    expect_selector_error(
        policy::admit_selector_host_path(target, Some(target)),
        "Git config selector cannot select itself",
    );
    expect_selector_error(
        policy::admit_selector_host_path(neighbor, Some(neighbor)),
        "Git config selector paths must reside in .chrono-harness/",
    );
}

fn expect_schema(schema: Option<&str>, expected: policy::GitConfigSchema)
    requires policy::git_config_schema(schema) == expected,
{
    use policy::GitConfigSchema::*;
    let actual = policy::classify_git_config_schema(schema);
    let admission = actual.admit_selector();
    match &expected {
        Unsupported => expect_selector_error(admission, "unsupported Git config selector schema"),
        Direct => match admission {
            Ok(selected) => expect_true(!selected),
            Err(_) => { panic!(); },
        },
        V1 | V2 | V3 => match admission {
            Ok(selected) => expect_true(selected),
            Err(_) => { panic!(); },
        },
    }
    let same = match (actual, expected) {
        (Direct, Direct) | (V1, V1) | (V2, V2) | (V3, V3) | (Unsupported, Unsupported) => true,
        _ => false,
    };
    expect_true(same);
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn git_selector_schema_distinguishes_exact_versions_from_direct_and_unknown() {
    use policy::GitConfigSchema::*;
    broadcast use vstd::string::is_ascii_spec_bytes;
    proof {
        reveal_strlit(""); reveal_strlit("chrono-git-configs");
        reveal_strlit("Chrono-git-configs/v1"); reveal_strlit("chrono-git-configs/v1");
        reveal_strlit("chrono-git-configs/v2"); reveal_strlit("chrono-git-configs/v3");
        reveal_strlit("chrono-git-configs/"); reveal_strlit("chrono-git-configs/v4");
        reveal_strlit("chrono-git-configs/v1\0");
        assert(vstd::string::is_ascii("") && vstd::string::is_ascii("chrono-git-configs"));
        assert(vstd::string::is_ascii("Chrono-git-configs/v1")
            && vstd::string::is_ascii("chrono-git-configs/"));
        assert(vstd::string::is_ascii("chrono-git-configs/v4")
            && vstd::string::is_ascii("chrono-git-configs/v1\0"));
        assert("".spec_bytes().len() == 0 && "chrono-git-configs".spec_bytes().len() == 18);
        assert("chrono-git-configs/".spec_bytes().len() == 19);
        assert("chrono-git-configs/"@.len() == 19);
        assert("chrono-git-configs/".spec_bytes().take(19) =~= "chrono-git-configs/".spec_bytes());
        assert("chrono-git-configs/v1"@[20] == '1' && "chrono-git-configs/v2"@[20] == '2'
            && "chrono-git-configs/v3"@[20] == '3' && "chrono-git-configs/v4"@[20] == '4');
        assert("chrono-git-configs/v1\0"@.len() == 22 && "chrono-git-configs/v1"@.len() == 21
            && "chrono-git-configs/v2"@.len() == 21 && "chrono-git-configs/v3"@.len() == 21);
        assert("Chrono-git-configs/v1".spec_bytes()[0] != "chrono-git-configs/".spec_bytes()[0]);
        assert("chrono-git-configs/v4".spec_bytes().take(19) =~= "chrono-git-configs/".spec_bytes());
        assert("chrono-git-configs/v1\0".spec_bytes().take(19) =~= "chrono-git-configs/".spec_bytes());
    }
    expect_schema(None, Direct);
    expect_schema(Some(""), Direct);
    expect_schema(Some("chrono-git-configs"), Direct);
    expect_schema(Some("Chrono-git-configs/v1"), Direct);
    expect_schema(Some("chrono-git-configs/v1"), V1);
    expect_schema(Some("chrono-git-configs/v2"), V2);
    expect_schema(Some("chrono-git-configs/v3"), V3);
    expect_schema(Some("chrono-git-configs/"), Unsupported);
    expect_schema(Some("chrono-git-configs/v4"), Unsupported);
    expect_schema(Some("chrono-git-configs/v1\0"), Unsupported);
}

pub struct SeenRows<'a>(pub Vec<&'a str>);

impl<'a> policy::SelectorSeen<'a> for SeenRows<'a> {
    open spec fn seen(&self) -> Set<Seq<char>> {
        self.0@.map_values(|text: &str| text@).to_set()
    }

    fn record(&mut self, text: &'a str) -> bool {
        let ghost keys = self.0@.map_values(|value: &str| value@);
        let mut i = 0;
        while i < self.0.len()
            invariant 0 <= i <= self.0.len(), keys == self.0@.map_values(|value: &str| value@),
                forall|j: int| 0 <= j < i ==> #[trigger] keys[j] != text@,
            decreases self.0.len() - i,
        {
            if policy::matches_expected(self.0[i], Some(text)) {
                assert(keys[i as int] == text@);
                assert(keys.contains(text@));
                assert(keys.to_set().insert(text@) =~= keys.to_set());
                return false;
            }
            i += 1;
        }
        proof {
            assert(!keys.contains(text@));
            keys.lemma_push_to_set_commute(text@);
            self.0@.lemma_push_map_commute(|value: &str| value@, text);
        }
        self.0.push(text);
        true
    }
}

#[cfg(verus_keep_ghost)]
fn registry_duplicate_precedes_later_invalid_path() {
    use policy::{registry_paths,distinct_reads,blob_keys,registry_path_failure,SelectorSeen};
    let paths = vec![".chrono-harness/a".to_string(),".chrono-harness/A".to_string(),
        ".chrono-harness/a".to_string(),".chrono-harness/../a".to_string()];
    let mut seen = SeenRows(Vec::new());
    assert(seen.seen() =~= Set::<Seq<char>>::empty());
    let out = registry_paths(&paths,&mut seen);
    proof {
        selector_fixture_path_facts();
        reveal_with_fuel(blob_keys,5);
        if out is Ok {
            let r = choose|r:Seq<&str>| #[trigger] distinct_reads(paths@,r,4);
            assert(r[2]@ == paths@[0]@);
            assert(false);
        }
        let e = out.unwrap_err();
        let (i,r) = choose|i:int,r:Seq<&str>| 0 <= i < 4 &&
            #[trigger] distinct_reads(paths@,r,i) && seen.seen() == blob_keys(paths@,i)
            && registry_path_failure(paths@,i,e);
        if i > 2 { assert(r[2]@ == paths@[0]@); }
        assert(i == 0 || i == 1 || i == 2);
        assert(i == 2);
        assert(e matches policy::SelectorPathError::Message(m) && m@ == "duplicate registered blob path"@);
        assert(seen.seen() =~= set![".chrono-harness/a"@,".chrono-harness/A"@]);
    }
}

#[cfg(verus_keep_ghost)]
fn registry_case_distinct_paths_are_admitted() {
    use policy::{registry_paths,distinct_reads,blob_keys,registry_path_failure,SelectorSeen};
    let paths = vec![".chrono-harness/a".to_string(),".chrono-harness/A".to_string()];
    let mut seen = SeenRows(Vec::new());
    assert(seen.seen() =~= Set::<Seq<char>>::empty());
    let out = registry_paths(&paths,&mut seen);
    proof {
        selector_fixture_path_facts();
        reveal_with_fuel(blob_keys,3);
        if out is Err {
            let e = out->Err_0;
            let (i,r) = choose|i:int,r:Seq<&str>| 0 <= i < 2 &&
                #[trigger] distinct_reads(paths@,r,i) && seen.seen() == blob_keys(paths@,i)
                && registry_path_failure(paths@,i,e);
            assert(i == 0 || i == 1);
            assert(false);
        }
        assert(seen.seen() =~= set![".chrono-harness/a"@,".chrono-harness/A"@]);
    }
}

#[cfg(verus_keep_ghost)]
fn mixed_paths_preserve_first_miss_order() {
    use policy::{missing_blob_paths,valid_reads,missing_reads,SelectorSeen};
    let mut seen = SeenRows(Vec::new());
    assert(seen.seen() =~= Set::<Seq<char>>::empty());
    let cache = CapturedPath(".chrono-harness/b");
    let paths = vec![".chrono-harness/A".to_string(), ".chrono-harness/b".to_string(),
        ".chrono-harness/A".to_string(), ".chrono-harness/a".to_string()];
    let out = missing_blob_paths(&paths,&cache,&mut seen);
    proof {
        selector_fixture_path_facts();
        reveal_strlit(".chrono-harness/A"); reveal_strlit(".chrono-harness/a");
        reveal_strlit(".chrono-harness/b");
        assert(".chrono-harness/A"@[16] != ".chrono-harness/b"@[16]);
        assert(".chrono-harness/a"@[16] != ".chrono-harness/b"@[16]);
        if let Err(e) = out {
            let (i,r) = choose|i:int,r:Seq<&str>| 0 <= i < paths.len()
                && #[trigger] valid_reads(paths@,r,i) && e@ == paths@[i]@
                && seen.seen() == policy::blob_keys(paths@,i);
            assert(i == 0 || i == 1 || i == 2 || i == 3);
            assert(false);
        }
        let rows = out.unwrap();
        let r = choose|r:Seq<&str>| #[trigger] valid_reads(paths@,r,paths.len() as int)
            && rows@.map_values(|s:String| s@) == missing_reads(paths@,r,&cache);
        assert(r[0]@ == ".chrono-harness/A"@ && r[1]@ == cache.0@);
        assert(r[2]@ == r[0]@ && r[3]@ == ".chrono-harness/a"@);
        reveal_with_fuel(policy::blob_keys,5);
        reveal_with_fuel(missing_reads,5);
        assert(rows@.map_values(|s:String| s@) =~= seq![r[0]@,r[3]@]);
        assert(rows.len() == 2 && rows@[0]@ == ".chrono-harness/A"@ && rows@[1]@ == ".chrono-harness/a"@);
    }
}

#[cfg(verus_keep_ghost)]
fn first_invalid_blob_stops_before_fetch() {
    use policy::SelectorSeen;
    let paths = vec![".chrono-harness/b".to_string(),".chrono-harness/../a".to_string(),String::new()];
    let mut seen = SeenRows(Vec::new());
    assert(seen.seen() =~= Set::<Seq<char>>::empty());
    let out = policy::missing_blob_paths(&paths,&CapturedPath(".chrono-harness/b"),&mut seen);
    proof {
        selector_fixture_path_facts();
        if out is Ok {
            let r = choose|r:Seq<&str>| #[trigger] policy::valid_reads(paths@,r,3);
            assert(r[1]@ == ".chrono-harness/../a"@);
            assert(false);
        }
        let e = out.unwrap_err();
        let (i,r) = choose|i:int,r:Seq<&str>| 0 <= i < paths.len()
            && #[trigger] policy::valid_reads(paths@,r,i) && e@ == paths@[i]@
            && seen.seen() == policy::blob_keys(paths@,i);
        if i > 1 { assert(r[1]@ == ".chrono-harness/../a"@); }
        assert(i == 1 && e@ == ".chrono-harness/../a"@);
    }
    let refused = policy::acquire_selected(Err("invalid".to_string()),None,
        |_:Vec<String>,_:usize| -> Result<Vec<u8>,String> requires false, { panic!(); },
        |_:usize,_:&u8| -> () requires false, { panic!(); });
    assert(refused matches Err(e) && e@ == "invalid"@);
}

#[cfg(verus_keep_ghost)]
fn fetched_receipts_keep_the_requested_batch() {
    let rows = vec!["x".to_string(),"y".to_string()];
    let ghost names = rows;
    let result = policy::acquire_selected(Ok(rows),Some(1024),
        |asked:Vec<String>,limit:usize| -> (out:Result<Vec<u8>,String>)
            requires asked == names, limit == 1024,
            ensures out matches Ok(v) && v@ == seq![11u8,17u8],
            { Ok(vec![11u8,17u8]) },
        |i:usize,receipt:&u8| -> ()
            requires (i == 0 && *receipt == 11) || (i == 1 && *receipt == 17),
            { });
    assert(result matches Ok(v) && v@ == seq![11u8,17u8]);
}

fn expect_row_error(actual: Result<&str, &str>, expected: &str)
    requires match actual { Ok(_) => false, Err(error) => error@ == expected@ },
{
    match actual {
        Ok(_) => { panic!(); },
        Err(error) => { expect_true(policy::matches_expected(error, Some(expected))); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn selector_identity_rows_keep_shape_digest_and_path_error_order() {
    use policy::SelectorSeen;

    let mut hashes = SeenRows(Vec::new());
    let mut paths = SeenRows(Vec::new());
    let zero = "0000000000000000000000000000000000000000000000000000000000000000";
    let one = "1111111111111111111111111111111111111111111111111111111111111111";
    let target = ".chrono-harness/git.json";
    let malformed = "Git selector configuration requires a unique digest/path and the declared v3 registry_path only";
    proof {
        reveal_strlit("0000000000000000000000000000000000000000000000000000000000000000");
        reveal_strlit("1111111111111111111111111111111111111111111111111111111111111111");
        assert(vstd::string::is_ascii(zero) && vstd::string::is_ascii(one));
        vstd::string::is_ascii_spec_bytes(zero);
        vstd::string::is_ascii_spec_bytes(one);
        assert(zero.spec_bytes().len() == 64 && one.spec_bytes().len() == 64);
        assert(policy::identifiers::digest_format(zero.spec_bytes()));
        assert(policy::identifiers::digest_format(one.spec_bytes()));
        assert(zero@[0] != one@[0]);
        assert(hashes.seen() =~= Set::empty() && paths.seen() =~= Set::empty());
    }
    expect_row_error(policy::admit_identity_row(policy::SelectorRow {
        fields: None, digest: None, path_present: false, path: None, registry_path_present: false,
    }, true, &mut hashes, &mut paths), "Git selector configuration object required");
    expect_row_error(policy::admit_identity_row(policy::SelectorRow {
        fields: Some(1), digest: None, path_present: false, path: None, registry_path_present: false,
    }, true, &mut hashes, &mut paths), "Git selector configuration digest required");
    expect_row_error(policy::admit_identity_row(policy::SelectorRow {
        fields: Some(3), digest: Some(zero), path_present: true, path: Some(target), registry_path_present: false,
    }, true, &mut hashes, &mut paths), malformed);
    let accepted = policy::admit_identity_row(policy::SelectorRow {
        fields: Some(3), digest: Some(zero), path_present: true, path: Some(target), registry_path_present: true,
    }, true, &mut hashes, &mut paths);
    match accepted {
        Ok(path) => { expect_true(policy::matches_expected(path, Some(target))); },
        Err(_) => { panic!(); },
    }
    expect_row_error(policy::admit_identity_row(policy::SelectorRow {
        fields: Some(3), digest: Some(zero), path_present: true, path: None, registry_path_present: true,
    }, true, &mut hashes, &mut paths), malformed);
    expect_row_error(policy::admit_identity_row(policy::SelectorRow {
        fields: Some(2), digest: Some(one), path_present: true, path: Some(target), registry_path_present: false,
    }, false, &mut hashes, &mut paths), "Git selector configuration paths must be unique");
}

pub struct ObservedRows<'a>(pub Vec<policy::SelectorRow<'a>>);

impl<'a> policy::SelectorRows<'a> for ObservedRows<'a> {
    open spec fn rows(&self) -> Seq<policy::SelectorRow<'a>> { self.0@ }

    fn len(&self) -> usize { self.0.len() }

    fn row(&self, index: usize) -> policy::SelectorRow<'a> {
        let row = &self.0[index];
        policy::SelectorRow {
            fields: row.fields, digest: row.digest, path_present: row.path_present,
            path: row.path, registry_path_present: row.registry_path_present,
        }
    }
}

fn observed_row<'a>(digest: &'a str, path: &'a str) -> (row: policy::SelectorRow<'a>)
    ensures row.fields == Some(2usize), row.digest == Some(digest), row.path_present,
        row.path == Some(path), !row.registry_path_present,
        row.digest.unwrap().spec_bytes() == digest.spec_bytes(),
{
    policy::SelectorRow {
        fields: Some(2), digest: Some(digest), path_present: true,
        path: Some(path), registry_path_present: false,
    }
}

proof fn valid_walk_digest_literals()
    ensures policy::identifiers::digest_format(
        "0000000000000000000000000000000000000000000000000000000000000000".spec_bytes()),
        policy::identifiers::digest_format(
        "1111111111111111111111111111111111111111111111111111111111111111".spec_bytes()),
        "0000000000000000000000000000000000000000000000000000000000000000"@
            != "1111111111111111111111111111111111111111111111111111111111111111"@,
{
    let zero = "0000000000000000000000000000000000000000000000000000000000000000";
    let one = "1111111111111111111111111111111111111111111111111111111111111111";
    reveal_strlit("0000000000000000000000000000000000000000000000000000000000000000");
    reveal_strlit("1111111111111111111111111111111111111111111111111111111111111111");
    assert(vstd::string::is_ascii(zero) && vstd::string::is_ascii(one));
    vstd::string::is_ascii_spec_bytes(zero);
    vstd::string::is_ascii_spec_bytes(one);
    assert(zero.spec_bytes().len() == 64 && one.spec_bytes().len() == 64);
    assert(policy::identifiers::digest_format(zero.spec_bytes()));
    assert(policy::identifiers::digest_format(one.spec_bytes()));
    assert(zero@[0] != one@[0]);
}

// The same observed rows can have a present but non-string registry_path.
// The adapter then supplies no text for that index.
impl<'a> policy::SelectorRegistryRows<'a> for ObservedRows<'a> {
    open spec fn registry_paths(&self) -> Seq<Option<&'a str>> {
        Seq::new(self.0@.len(), |i:int| None)
    }

    fn len(&self) -> usize { self.0.len() }

    fn registry_path(&self, _index: usize) -> Option<&'a str> { None }
}

#[cfg(verus_keep_ghost)]
fn target_header_reports_the_first_defect(step:u8) {
    use policy::{SelectorSeen,SelectorPathError};
    let mut hashes = SeenRows(Vec::new());
    let mut paths = SeenRows(Vec::new());
    let rows = ObservedRows(Vec::new());
    proof {
        reveal_strlit("/git");
        assert(hashes.seen() =~= Set::empty() && paths.seen() =~= Set::empty());
        assert(vstd::string::is_ascii("/git"));
        vstd::string::is_ascii_spec_bytes("/git");
        assert(policy::literal_program("/git",true));
    }
    let answer = policy::checked_targets(Some(2),step != 0,true,
        Some("/git"),step > 1,Some(&rows),true,&mut hashes,&mut paths);
    match step {
        0 => assert(answer matches Err(SelectorPathError::Message(m))
            && m@ == "Git selector identity requires only program and configurations"@),
        1 => assert(answer matches Err(SelectorPathError::Message(m))
            && m@ == "Git selector program must be an absolute literal path"@),
        _ => assert(answer matches Err(SelectorPathError::Message(m))
            && m@ == "Git selector requires nonempty configurations"@),
    }
}

#[cfg(verus_keep_ghost)]
fn targets_keep_v2_paths_and_reject_non_string_v3_link(v3:bool) {
    use policy::{SelectorSeen,SelectorPathError,SelectorRegistryRows};
    let digest = "0000000000000000000000000000000000000000000000000000000000000000";
    let path = ".chrono-harness/a";
    let mut rows = ObservedRows(Vec::new());
    rows.0.push(policy::SelectorRow {
        fields:Some(if v3 { 3usize } else { 2usize }), digest:Some(digest),
        path_present:true, path:Some(path), registry_path_present:v3,
    });
    let mut hashes = SeenRows(Vec::new());
    let mut paths = SeenRows(Vec::new());
    proof {
        reveal_strlit("/git");
        assert(vstd::string::is_ascii("/git"));
        vstd::string::is_ascii_spec_bytes("/git");
        assert(policy::literal_program("/git",true));
        valid_walk_digest_literals();
        assert(hashes.seen() =~= Set::empty() && paths.seen() =~= Set::empty());
        assert(policy::identity_row_error(&rows.0@[0],v3,
            policy::identity_prefix_hashes(rows.0@,0),policy::identity_prefix_paths(rows.0@,0)).is_none());
        assert(rows.registry_paths()[0].is_none());
    }
    let answer = policy::checked_targets(Some(2),true,true,Some("/git"),true,
        Some(&rows),v3,&mut hashes,&mut paths);
    match answer {
        Ok(targets) => {
            assert(targets.len() == 1 && targets[0] == path);
            assert(policy::identity_registry_path_error(rows.registry_paths()[0],targets@).is_some());
            assert(!v3);
        },
        Err(e) => {
            proof {
                assert(!policy::identity_failure_at(rows.0@,v3,0,policy::selector_path_failure(e).1));
                assert(v3);
                let (targets,i) = choose|targets:Seq<&str>,i:int|
                    policy::original_targets(rows.0@,targets)
                    && #[trigger] policy::selector_registry_failure_at(
                        rows.registry_paths(),targets,i,policy::selector_path_failure(e));
                assert(i == 0);
                assert(e matches SelectorPathError::Message(m) && m@ == "Git selector registry_path required"@);
            }
        },
    }
}

fn expect_walk_error(
    rows: &ObservedRows, v3: bool, index: usize, expected: &str,
    result: Result<Vec<&str>, &str>,
)
    requires policy::identity_failure_at(rows.0@, v3, index as int, expected@),
        match result {
            Ok(_) => policy::identity_prefix_valid(rows.0@, v3, rows.0@.len() as int),
            Err(error) => exists|i: int| policy::identity_failure_at(rows.0@, v3, i, error@),
        },
{
    match result {
        Ok(_) => { panic!(); },
        Err(error) => {
            proof {
                let first = choose|i: int| policy::identity_failure_at(rows.0@, v3, i, error@);
                if first < index {
                    assert(policy::identity_row_error(&rows.0@[first], v3,
                        policy::identity_prefix_hashes(rows.0@, first),
                        policy::identity_prefix_paths(rows.0@, first)).is_none());
                } else if first > index {
                    assert(policy::identity_row_error(&rows.0@[index as int], v3,
                        policy::identity_prefix_hashes(rows.0@, index as int),
                        policy::identity_prefix_paths(rows.0@, index as int)).is_none());
                }
                assert(first == index);
                assert(error@ == expected@);
            }
            expect_true(policy::matches_expected(error, Some(expected)));
        },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn identity_row_walk_preserves_empty_and_ordered_original_paths() {
    use policy::SelectorSeen;
    let mut hashes = SeenRows(Vec::new());
    let mut paths = SeenRows(Vec::new());
    let empty = ObservedRows(Vec::new());
    proof { assert(hashes.seen() =~= Set::empty() && paths.seen() =~= Set::empty()); }
    match policy::collect_identity_paths(&empty, false, &mut hashes, &mut paths) {
        Ok(collected) => { expect_true(collected.len() == 0); },
        Err(_) => { panic!(); },
    }
    let mut rows = ObservedRows(Vec::new());
    rows.0.push(observed_row(
        "0000000000000000000000000000000000000000000000000000000000000000", ""));
    rows.0.push(observed_row(
        "1111111111111111111111111111111111111111111111111111111111111111", "λ\0"));
    proof {
        valid_walk_digest_literals();
        reveal_strlit(""); reveal_strlit("λ\0");
        assert(""@.len() != "λ\0"@.len());
        assert(policy::identifiers::digest_format(rows.0@[0].digest.unwrap().spec_bytes()));
        assert(policy::identifiers::digest_format(rows.0@[1].digest.unwrap().spec_bytes()));
        assert(policy::identity_prefix_hashes(rows.0@, 1) =~=
            Set::empty().insert(rows.0@[0].digest.unwrap()@));
        assert(policy::identity_prefix_paths(rows.0@, 1) =~= Set::empty().insert(""@));
        assert(policy::identity_row_error(&rows.0@[0], false,
            policy::identity_prefix_hashes(rows.0@, 0), policy::identity_prefix_paths(rows.0@, 0)) == None::<Seq<char>>);
        assert(policy::identity_row_error(&rows.0@[1], false,
            policy::identity_prefix_hashes(rows.0@, 1), policy::identity_prefix_paths(rows.0@, 1)) == None::<Seq<char>>);
        assert(policy::identity_prefix_valid(rows.0@, false, 2));
    }
    match policy::collect_identity_paths(&rows, false, &mut hashes, &mut paths) {
        Ok(collected) => {
            expect_true(collected.len() == 2);
            expect_true(policy::matches_expected(collected[0], Some("")));
            expect_true(policy::matches_expected(collected[1], Some("λ\0")));
        },
        Err(_) => { panic!(); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn identity_row_walk_stops_at_the_first_malformed_row() {
    use policy::SelectorSeen;
    let mut hashes = SeenRows(Vec::new());
    let mut paths = SeenRows(Vec::new());
    let mut rows = ObservedRows(Vec::new());
    rows.0.push(policy::SelectorRow {
        fields: None, digest: None, path_present: false, path: None, registry_path_present: false,
    });
    rows.0.push(observed_row(
        "0000000000000000000000000000000000000000000000000000000000000000", "later"));
    proof { assert(hashes.seen() =~= Set::empty() && paths.seen() =~= Set::empty()); }
    let result = policy::collect_identity_paths(&rows, false, &mut hashes, &mut paths);
    expect_walk_error(&rows, false, 0, "Git selector configuration object required", result);
    proof { assert(hashes.seen() =~= Set::empty() && paths.seen() =~= Set::empty()); }
    expect_true(hashes.record(
        "0000000000000000000000000000000000000000000000000000000000000000"));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn identity_row_walk_rejects_nonadjacent_digest_reuse_before_collecting_its_path() {
    use policy::SelectorSeen;
    let mut hashes = SeenRows(Vec::new());
    let mut paths = SeenRows(Vec::new());
    let mut rows = ObservedRows(Vec::new());
    let zero = "0000000000000000000000000000000000000000000000000000000000000000";
    let one = "1111111111111111111111111111111111111111111111111111111111111111";
    rows.0.push(observed_row(zero, "a"));
    rows.0.push(observed_row(one, "b"));
    rows.0.push(observed_row(zero, "later"));
    let expected = "Git selector configuration requires a unique digest/path and the declared v3 registry_path only";
    proof {
        valid_walk_digest_literals();
        reveal_strlit("a"); reveal_strlit("b"); reveal_strlit("later");
        assert("a"@[0] != "b"@[0]);
        assert(hashes.seen() =~= Set::empty() && paths.seen() =~= Set::empty());
        assert(policy::identity_row_error(&rows.0@[0], false,
            policy::identity_prefix_hashes(rows.0@, 0), policy::identity_prefix_paths(rows.0@, 0)) == None::<Seq<char>>);
        assert(policy::identity_row_error(&rows.0@[1], false,
            policy::identity_prefix_hashes(rows.0@, 1), policy::identity_prefix_paths(rows.0@, 1)) == None::<Seq<char>>);
        assert(policy::identity_prefix_valid(rows.0@, false, 2));
        assert(policy::identity_failure_at(rows.0@, false, 2, expected@));
    }
    let result = policy::collect_identity_paths(&rows, false, &mut hashes, &mut paths);
    expect_walk_error(&rows, false, 2, expected, result);
    expect_true(paths.record("later"));
    expect_true(!hashes.record(zero));
    expect_true(!hashes.record(one));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn identity_row_walk_keeps_the_second_digest_when_its_path_is_a_duplicate() {
    use policy::SelectorSeen;
    let mut hashes = SeenRows(Vec::new());
    let mut paths = SeenRows(Vec::new());
    let mut rows = ObservedRows(Vec::new());
    let zero = "0000000000000000000000000000000000000000000000000000000000000000";
    let one = "1111111111111111111111111111111111111111111111111111111111111111";
    rows.0.push(observed_row(zero, "a"));
    rows.0.push(observed_row(one, "a"));
    let expected = "Git selector configuration paths must be unique";
    proof {
        valid_walk_digest_literals();
        assert(hashes.seen() =~= Set::empty() && paths.seen() =~= Set::empty());
        assert(policy::identity_row_error(&rows.0@[0], false,
            policy::identity_prefix_hashes(rows.0@, 0), policy::identity_prefix_paths(rows.0@, 0)) == None::<Seq<char>>);
        assert(policy::identity_prefix_valid(rows.0@, false, 1));
        assert(policy::identity_failure_at(rows.0@, false, 1, expected@));
    }
    let result = policy::collect_identity_paths(&rows, false, &mut hashes, &mut paths);
    expect_walk_error(&rows, false, 1, expected, result);
    expect_true(!hashes.record(zero));
    expect_true(!hashes.record(one));
    expect_true(!paths.record("a"));
}

fn expect_target_schema(version: Option<u64>, schema_present: bool, expected: bool)
    requires expected == (!schema_present && (version == Some(3u64) || version == Some(4u64) || version == Some(5u64))),
{
    match policy::admit_git_selector_target(version, schema_present) {
        Ok(()) => { expect_true(expected); },
        Err(message) => {
            expect_true(!expected);
            expect_true(policy::matches_expected(message, Some(
                "Git config selector requires a direct v5 policy or historical v3/v4 data, never another selector")));
        },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn git_selector_target_accepts_only_direct_v3_v4_or_v5_without_a_schema_key() {
    expect_target_schema(None, false, false);
    expect_target_schema(Some(2), false, false);
    expect_target_schema(Some(3), false, true);
    expect_target_schema(Some(4), false, true);
    expect_target_schema(Some(5), false, true);
    expect_target_schema(Some(u64::MAX), false, false);
    expect_target_schema(Some(3), true, false);
    expect_target_schema(Some(4), true, false);
}

fn expect_absent_observation(result: Result<Option<(&str, u64)>, (&str, &str, &str)>)
    requires match result { Ok(value) => value.is_none(), Err(_) => false },
{
    match result {
        Ok(None) => (),
        _ => { panic!(); },
    }
}

fn expect_present_observation(
    digest: &str, length: u64, result: Result<Option<(&str, u64)>, (&str, &str, &str)>,
)
    requires match result {
        Ok(Some((actual_digest, actual_length))) => actual_digest@ == digest@ && actual_length == length,
        _ => false,
    },
{
    match result {
        Ok(Some((actual_digest, actual_length))) => {
            expect_true(policy::matches_expected(actual_digest, Some(digest)));
            expect_true(actual_length == length);
        },
        _ => { panic!(); },
    }
}

fn expect_observation_mismatch(id: &str, result: Result<Option<(&str, u64)>, (&str, &str, &str)>)
    requires match result {
        Err((prefix, actual_id, suffix)) => prefix@ == "Git input "@ && actual_id@ == id@
            && suffix@ == " digest/presence mismatch"@,
        _ => false,
    },
{
    match result {
        Err((prefix, actual_id, suffix)) => {
            expect_true(policy::matches_expected(prefix, Some("Git input ")));
            expect_true(policy::matches_expected(actual_id, Some(id)));
            expect_true(policy::matches_expected(suffix, Some(" digest/presence mismatch")));
        },
        _ => { panic!(); },
    }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn guard_absence_requires_exact_presence_and_does_not_check_a_digest() {
    proof {
        reveal_strlit("absent"); reveal_strlit("present");
        reveal_strlit(""); reveal_strlit("absent\0");
        assert("absent"@.len() != "present"@.len());
        assert("absent"@.len() != ""@.len());
        assert("absent"@.len() != "absent\0"@.len());
    }
    expect_absent_observation(policy::admit_git_guard_observation("id", Some("absent"), None, None));
    expect_absent_observation(policy::admit_git_guard_observation("id", Some("absent"), Some("arbitrary"), None));
    expect_observation_mismatch("id", policy::admit_git_guard_observation("id", None, None, None));
    expect_observation_mismatch("id", policy::admit_git_guard_observation("id", Some("present"), Some("hash"), None));
    expect_observation_mismatch("id", policy::admit_git_guard_observation("id", Some(""), None, None));
    expect_observation_mismatch("id", policy::admit_git_guard_observation("id", Some("absent\0"), None, None));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn guard_present_observation_preserves_the_original_digest_and_boundary_lengths() {
    expect_present_observation("hash", 0, policy::admit_git_guard_observation(
        "id", Some("present"), None, Some(("hash", 0))));
    expect_present_observation("hash", u64::MAX, policy::admit_git_guard_observation(
        "id", Some("present"), None, Some(("hash", u64::MAX))));
    expect_present_observation("", 1, policy::admit_git_guard_observation(
        "id", Some("present"), None, Some(("", 1))));
    expect_present_observation("摘要\0λ", 7, policy::admit_git_guard_observation(
        "id", Some("present"), None, Some(("摘要\0λ", 7))));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn guard_digest_comparison_keeps_case_unicode_nul_and_empty_text() {
    proof {
        reveal_strlit("hash"); reveal_strlit("HASH"); reveal_strlit("");
        reveal_strlit("hash\0"); reveal_strlit("摘要"); reveal_strlit("摘要λ");
        assert("hash"@[0] != "HASH"@[0]);
        assert("hash"@.len() != ""@.len());
        assert("hash"@.len() != "hash\0"@.len());
        assert("摘要"@.len() != "摘要λ"@.len());
    }
    expect_observation_mismatch("id", policy::admit_git_guard_observation(
        "id", Some("present"), Some("hash"), Some(("hash", 0))));
    expect_observation_mismatch("id", policy::admit_git_guard_observation(
        "id", Some("present"), Some("HASH"), Some(("hash", 0))));
    expect_observation_mismatch("id", policy::admit_git_guard_observation(
        "id", Some("present"), Some(""), Some(("hash", 0))));
    expect_observation_mismatch("id", policy::admit_git_guard_observation(
        "id", Some("present"), Some("hash\0"), Some(("hash", 0))));
    expect_observation_mismatch("id", policy::admit_git_guard_observation(
        "id", Some("present"), Some("摘要λ"), Some(("摘要", 0))));
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn guard_presence_mismatch_keeps_the_complete_original_id() {
    proof {
        reveal_strlit("absent"); reveal_strlit("present");
        reveal_strlit("present\0"); reveal_strlit("PRESENT");
        assert("absent"@.len() != "present"@.len());
        assert("present"@.len() != "present\0"@.len());
        assert("present"@[0] != "PRESENT"@[0]);
    }
    let id = "输入 λ\0 ";
    expect_observation_mismatch(id, policy::admit_git_guard_observation(
        id, Some("absent"), Some("hash"), Some(("hash", 9))));
    expect_observation_mismatch(id, policy::admit_git_guard_observation(
        id, None, Some("hash"), Some(("hash", 9))));
    expect_observation_mismatch(id, policy::admit_git_guard_observation(
        id, Some("present\0"), Some("hash"), Some(("hash", 9))));
    expect_observation_mismatch("", policy::admit_git_guard_observation(
        "", Some("PRESENT"), Some("hash"), Some(("hash", u64::MAX))));
}

}

#[cfg(not(verus_keep_ghost))]
#[test]
fn supplied_guard_reads_once_and_keeps_the_original_return() {
    let mut observer = FileObserver { trace: Vec::new() };
    assert_eq!(
        policy::observe_declared_guard(Some(7), &mut observer),
        Ok(Some(7))
    );
    assert_eq!(
        policy::observe_declared_guard(Some(0), &mut observer),
        Err(42)
    );
    assert_eq!(observer.trace, [(7, Ok(7)), (0, Err(42))]);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn json_git_references_preserve_full_ids_and_reject_nonadjacent_duplicates() {
    use chrono_harness::facts::git_declaration;
    use serde_json::{Value, json};

    let original = json!({
        "schema_version": 5,
        "facts_git": {
            "tool": "gλ\0t", "input": "bin\0λ",
            "guard": {"schema":"chrono-git-inputs/v1","inputs":["cfgλ"]}
        },
        "tools": [
            {"id": "gλ", "program": "other"},
            {"id": 7}, {},
            {"id":"gλ\0t","program":"git-wrapper","resolution":"PATH-once",
             "version_argv":["--version"]}
        ],
        "environment":{"inputs":[
            {"id": "bin","location":"other","presence":"absent"},
            {"id":null},
            {"id":"cfgλ","location":"config","presence":"absent"},
            {"id":"bin\0λ","location":"wrapper","presence":"present"}
        ]}
    });
    let selected = git_declaration(&original).unwrap();
    assert!(std::ptr::eq(selected.tool, &original["tools"][3]));
    assert!(std::ptr::eq(
        selected.input.unwrap(),
        &original["environment"]["inputs"][3]
    ));
    let mut reordered = original.clone();
    reordered["environment"]["inputs"]
        .as_array_mut()
        .unwrap()
        .swap(0, 3);
    let selected = git_declaration(&reordered).unwrap();
    assert!(std::ptr::eq(selected.tool, &reordered["tools"][3]));
    assert!(std::ptr::eq(
        selected.input.unwrap(),
        &reordered["environment"]["inputs"][0]
    ));
    let mut bare = original.clone();
    bare["facts_git"] = json!({"tool":"gλ\0t"});
    assert!(git_declaration(&bare).unwrap().input.is_none());

    let check = |edit: fn(&mut Value), expected: &str| {
        let mut config = original.clone();
        edit(&mut config);
        assert_eq!(git_declaration(&config).err().as_deref(), Some(expected));
    };
    check(|v| v["facts_git"]["tool"] = json!(7), "missing tool");
    check(|v| v["facts_git"]["input"] = json!(""), "missing input");
    check(
        |v| {
            v["facts_git"]["tool"] = json!("unknown");
            v["facts_git"]["input"] = Value::Null;
        },
        "missing/ambiguous facts_git reference unknown",
    );
    check(
        |v| {
            v["facts_git"]["input"] = Value::Null;
            v["tools"][3]["program"] = Value::Null;
        },
        "missing input",
    );
    check(
        |v| {
            v["facts_git"]["tool"] = Value::Null;
            v["facts_git"]["extra"] = json!(0);
        },
        "facts_git requires tool; only input and guard are optional in v5",
    );
    check(
        |v| {
            v["tools"][3]["version_argv"] = json!([false]);
            v["facts_git"]["guard"] = Value::Null;
        },
        "invalid type: boolean `false`, expected a string",
    );
    check(
        |v| v["tools"][0]["id"] = json!("gλ\0t"),
        "missing/ambiguous facts_git reference gλ\0t",
    );
    check(
        |v| v["environment"]["inputs"][0]["id"] = json!("bin\0λ"),
        "missing/ambiguous facts_git reference bin\0λ",
    );
    check(
        |v| v["environment"]["inputs"][3]["id"] = json!(false),
        "missing/ambiguous facts_git reference bin\0λ",
    );
    check(
        |v| v["environment"]["inputs"][0]["id"] = json!("cfgλ"),
        "missing/ambiguous Git input cfgλ",
    );
    check(
        |v| v["facts_git"]["guard"]["inputs"] = json!(["cfgλ", "cfgλ"]),
        "duplicate Git input cfgλ",
    );
    let mut final_guard = original.clone();
    final_guard["facts_git"]["guard"]["inputs"] = json!(["bin\0λ"]);
    assert!(git_declaration(&final_guard).is_ok());
    check(
        |v| v["facts_git"]["guard"]["inputs"] = json!(["bin\0"]),
        "missing/ambiguous Git input bin\0",
    );
    check(
        |v| {
            v["tools"][3]["version_argv"] = json!([]);
            v["facts_git"]["guard"]["inputs"] = json!([]);
        },
        "facts_git requires version_argv",
    );
    check(
        |v| {
            v["tools"][3]["resolution"] = json!("PATH");
            v["tools"][3]["version_argv"] = json!([]);
        },
        "facts_git requires a PATH-once tool",
    );
    check(
        |v| {
            v["tools"][3]["version_requirements"] = json!([]);
            v["facts_git"]["tool"] = json!(false);
        },
        "tools[3]: version_requirements must be nonempty when declared",
    );
    check(
        |v| {
            v["tools"][0]["version_requirements"] = json!([]);
            v["tools"][3]["version_argv"] = json!([]);
        },
        "tools[0]: version_requirements must be nonempty when declared",
    );
    check(
        |v| {
            v["environment"].as_object_mut().unwrap().remove("inputs");
        },
        "binding collection must be array",
    );
    check(
        |v| v["environment"]["inputs"][2]["presence"] = json!("present "),
        "Git input cfgλ requires explicit presence without a digest",
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn local_profile_preserves_the_entry_and_selected_policy_errors() {
    use chrono_harness::load_selected_config;
    use serde_json::json;
    use std::{env::consts, fs, os::unix::fs::symlink};

    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    fs::create_dir(root.join(".chrono-harness")).unwrap();
    let entry = ".chrono-harness/入口.json";
    let selected = ".chrono-harness/policy λ.json";
    let load = || load_selected_config(&root, entry);
    let write = |path: &str, doc: &serde_json::Value| {
        fs::write(root.join(path), serde_json::to_vec(doc).unwrap()).unwrap()
    };
    let missing = fs::read(root.join(entry)).unwrap_err().to_string();
    assert_eq!(load(), Err(missing));
    for schema in [
        "chrono-initial-check/v2",
        "chrono-ci-check/v1",
        "chrono-ci-check/v2",
        "chrono-ci-check/v3",
    ] {
        let document = json!({"schema":schema,"policy":{"keep":true}});
        write(entry, &document);
        assert_eq!(load(), Ok(document));
    }
    write(entry, &json!({"schema":"chrono-initial-check/v1"}));
    assert_eq!(
        load(),
        Err(format!(
            "{entry}.schema: migrate initial profile to chrono-initial-check/v2"
        ))
    );
    for schema in [
        json!(null),
        json!(9),
        json!("chrono-ci-check/v3 "),
        json!("chrono-initial-check/v20"),
    ] {
        write(entry, &json!({"schema":schema}));
        assert_eq!(
            load(),
            Err(format!(
                "{entry}: schema_version: migrate active config to v5"
            ))
        );
    }

    let platform = format!("{}-{}", consts::OS, consts::ARCH);
    write(
        entry,
        &json!({"schema":"chrono-git-configs/v1","platforms":{platform:selected}}),
    );
    let policy = json!({"schema_version":5,"tools":[],"environment":{}});
    write(selected, &policy);
    assert_eq!(load(), Ok(policy));
    write(selected, &json!({"schema_version":4}));
    assert_eq!(
        load(),
        Err(format!(
            "{selected}: schema_version: migrate active config to v5"
        ))
    );
    write(selected, &json!({"schema_version":5}));
    assert_eq!(load(), Err(format!("{selected}: tools: expected array")));
    fs::remove_file(root.join(selected)).unwrap();
    symlink(entry, root.join(selected)).unwrap();
    assert_eq!(
        load(),
        Err(format!(
            "{entry}: symlink path is not allowed: {}",
            root.join(selected).display()
        ))
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn fixed_selector_validates_the_entire_map_before_one_target_read() {
    use chrono_harness::facts::selected_config_with;
    use serde_json::{Value, json};
    use std::env::consts;

    let entry = ".chrono-harness/entry.json";
    let selected = ".chrono-harness/policy λ.json";
    let platform = format!("{}-{}", consts::OS, consts::ARCH);
    let selector =
        json!({"schema":"chrono-git-configs/v1","platforms":{(platform.clone()):selected}});
    let check = |document: &Value, next: Option<Result<Vec<u8>, String>>, want| {
        let mut reads = vec![(entry, Ok(serde_json::to_vec(document).unwrap()))];
        if let Some(result) = next {
            reads.push((selected, result));
        }
        let mut pending = reads.into_iter();
        let result = selected_config_with(entry, |path| {
            let (expected, value) = pending.next().expect("unexpected policy read");
            assert_eq!(path, expected);
            value
        });
        assert_eq!(result, want);
        assert!(pending.next().is_none());
    };
    let direct = json!({"schema_version":5, "original":1});
    check(&direct, None, Ok(direct.clone()));
    check(
        &json!({"schema":"chrono-git-configs/v40"}),
        None,
        Err("unsupported Git config selector schema".into()),
    );
    let mut malformed = selector.clone();
    malformed["platforms"]["zz-unused"] = json!(entry);
    check(
        &malformed,
        None,
        Err("Git config selector cannot select itself".into()),
    );
    malformed["platforms"]["zz-unused"] = json!(false);
    check(
        &malformed,
        None,
        Err("Git config selector path required".into()),
    );
    malformed["platforms"] = json!({"foreign":selected});
    check(
        &malformed,
        None,
        Err(format!(
            "Git config selector has no registered platform {platform}"
        )),
    );
    check(
        &selector,
        Some(Err("fixed reader λ".into())),
        Err("fixed reader λ".into()),
    );
    for version in [3, 4, 5] {
        let policy = json!({"schema_version":version,"retained":true});
        check(
            &selector,
            Some(Ok(serde_json::to_vec(&policy).unwrap())),
            Ok(policy),
        );
    }
    let reject = "Git config selector requires a direct v5 policy or historical v3/v4 data, never another selector";
    for invalid in [
        json!({"schema_version":4,"schema":null}),
        json!({"schema_version":5,"schema":"chrono-git-configs/v1"}),
        json!({"schema_version":6}),
    ] {
        check(
            &selector,
            Some(Ok(serde_json::to_vec(&invalid).unwrap())),
            Err(reject.into()),
        );
    }
    let historical = json!({"schema":"chrono-git-configs/v2","platforms":{(platform):{
        "program":"/retired/git","configurations":[{"sha256":"a".repeat(64),"path":selected}]
    }}});
    check(
        &historical,
        None,
        Err("migrate active Git selector to chrono-git-configs/v1 (platform paths)".into()),
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn historical_policy_uses_the_bound_row_and_checks_its_original_identity() {
    use chrono_harness::facts::registry_identity;
    use serde_json::json;
    use std::{collections::BTreeMap, env::consts};

    let entry = ".chrono-harness/selector";
    let selected = ".chrono-harness/selected λ";
    let other = ".chrono-harness/registry";
    let platform = format!("{}-{}", consts::OS, consts::ARCH);
    let program = "/retired/bin/git";
    let digest = "a".repeat(64);
    let selector = json!({"schema":"chrono-git-configs/v3","platforms":{(platform.clone()):{
    "program":program, "configurations":[
        {"path":other,"sha256":"b".repeat(64),"registry_path":selected},
        {"path":selected,"sha256":digest,"registry_path":other}
    ]}}});
    let original = json!({"schema_version":4,"facts_git":{"tool":"tool","input":"file"},
        "tools":[{"id":"tool","program":program}],
        "environment":{"inputs":[{"id":"file","location":program,"sha256":digest}]}});
    let identify = |policy| {
        registry_identity(
            &BTreeMap::from([
                (entry.to_owned(), selector.clone()),
                (selected.to_owned(), policy),
            ]),
            entry,
        )
    };
    let id = identify(original.clone()).unwrap();
    assert_eq!(id.entry_path, entry);
    assert_eq!(id.effective_path, selected);
    assert_eq!(
        id.selection,
        Some(json!({"schema":"chrono-registry-selection/v1",
        "path":entry,"platform":platform,"config_path":selected,"registry_path":other}))
    );
    for field in ["location", "sha256"] {
        let mut changed = original.clone();
        changed["environment"]["inputs"][0][field] = json!("different");
        assert_eq!(
            identify(changed).unwrap_err(),
            "Git config selector identity differs from selected policy binding"
        );
    }
    let mut bad = original;
    bad["tools"] = json!([{"id":"tool"},{"id":"tool"}]);
    bad["environment"] = json!(null);
    assert_eq!(
        identify(bad.clone()).unwrap_err(),
        "ambiguous historical reference"
    );
    bad["schema"] = json!(null);
    assert_eq!(
        identify(bad).unwrap_err(),
        "Git config selector requires a direct v5 policy or historical v3/v4 data, never another selector"
    );
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn active_config_reports_the_same_first_fault_before_any_consumer_runs() {
    use chrono_harness::{facts::git_declaration, load_selected_config, prepared::declaration};
    use serde_json::{Value, json};
    use std::fs;

    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    let entry = "active.json";
    let load = |cfg: &Value| {
        fs::write(root.join(entry), serde_json::to_vec(cfg).unwrap()).unwrap();
        load_selected_config(&root, entry)
    };
    let reject = |cfg: &Value, reason: &str| {
        let actual = (
            load(cfg).err(),
            git_declaration(cfg).err(),
            declaration(cfg).err(),
        );
        assert_eq!(
            actual,
            (
                Some(format!("{entry}: {reason}")),
                Some(reason.into()),
                Some(reason.into())
            )
        );
    };

    let mut cfg = json!({
        "schema_version": "5", "extra": null,
        "runner": {"path": "../bad", "extra": true},
        "canonical_check": {
            "operation": "validate.delta", "argv": ["runner","check"],
            "profile": ".chrono-harness/check.json",
            "inputs": {"local":{"operation":"prepare.local","tool":"producer","argv":["run"]}}
        },
        "facts_git": {"tool":"git"},
        "tools": [
            {"id":"git","program":"git","resolution":"PATH-once","version_argv":["--version"],
             "extra":null,"version_requirements":[]},
            {"id":"producer","extra":null}
        ],
        "environment": {"inherit":["CHRONO_CHECK_SOURCE"], "extra":null, "inputs":[
            {"relative_to_sysroot":{"tool":"git","target":"a","sdk_root":null},
             "sdk_alias":{"links":[{"path":"a","target":"b"},{"tool":null}]},
             "system_alias":{}},
            {"extra":null}
        ]},
        "artifacts":[{"path":".chrono-harness/state/","tracked":false}]
    });
    reject(&cfg, "schema_version: migrate active config to v5");
    cfg["schema_version"] = json!(5.0);
    reject(&cfg, "schema_version: migrate active config to v5");
    cfg["schema_version"] = json!(5);
    reject(&cfg, "$.extra: unexpected field in v5");
    cfg.as_object_mut().unwrap().remove("extra");
    reject(&cfg, "runner.extra: unexpected field in v5");
    cfg["runner"].as_object_mut().unwrap().remove("extra");
    reject(&cfg, "invalid relative path: \"../bad\"");
    cfg["runner"]["path"] = Value::Null;
    reject(&cfg, "runner.path");
    cfg["runner"]["path"] = json!("runner");
    reject(&cfg, "tools[0].extra: unexpected field in v5");
    cfg["tools"][0].as_object_mut().unwrap().remove("extra");
    reject(
        &cfg,
        "tools[0]: version_requirements must be nonempty when declared",
    );
    cfg["tools"][0]
        .as_object_mut()
        .unwrap()
        .remove("version_requirements");
    reject(&cfg, "tools[1].extra: unexpected field in v5");
    cfg["tools"][1].as_object_mut().unwrap().remove("extra");
    reject(&cfg, "environment.extra: unexpected field in v5");
    cfg["environment"].as_object_mut().unwrap().remove("extra");
    reject(
        &cfg,
        "environment.inputs[0].relative_to_sysroot.sdk_root: unexpected field in v5",
    );
    cfg["environment"]["inputs"][0]["relative_to_sysroot"]
        .as_object_mut()
        .unwrap()
        .remove("sdk_root");
    // A single bad link isolates field membership from alias precedence.
    let mut single = cfg.clone();
    single["environment"]["inputs"][0]["system_alias"]["links"] = json!([]);
    single["environment"]["inputs"][1] = json!({});
    reject(
        &single,
        "environment.inputs[0].sdk_alias.links[1].tool: unexpected field in v5",
    );
    reject(
        &cfg,
        "environment.inputs[0].sdk_alias.links[1].tool: unexpected field in v5",
    );
    cfg["environment"]["inputs"][0]["sdk_alias"]["links"][1] = Value::Null;
    reject(
        &cfg,
        "environment.inputs[0].sdk_alias.links[1]: expected object",
    );
    cfg["environment"]["inputs"][0]["sdk_alias"]["links"][1] = json!({});
    reject(&cfg, "alias.links");
    cfg["environment"]["inputs"][0]["system_alias"]["links"] = Value::Null;
    reject(&cfg, "alias.links");
    cfg["environment"]["inputs"][0]["system_alias"]["links"] = json!([]);
    reject(&cfg, "environment.inputs[1].extra: unexpected field in v5");
    cfg["environment"]["inputs"][1] = json!({"system_alias":{"links":[{"unknown":1}]}});
    reject(
        &cfg,
        "environment.inputs[1].system_alias.links[0].unknown: unexpected field in v5",
    );
    cfg["environment"]["inputs"][1] = json!({});
    assert_eq!(load(&cfg).unwrap(), cfg);
    assert!(std::ptr::eq(
        git_declaration(&cfg).unwrap().tool,
        &cfg["tools"][0]
    ));
    assert_eq!(declaration(&cfg).unwrap().argv, ["runner", "check"]);
    let mut ordered = cfg.clone();
    ordered["runner"] = json!({"z": true, "path":"../bad", "a":null});
    reject(&ordered, "runner.a: unexpected field in v5");

    // Reject names legal only in a different object, even with no later error.
    let mut scoped = cfg.clone();
    scoped["environment"]["inputs"][0]["sdk_alias"]["target"] = json!("wrong scope");
    reject(
        &scoped,
        "environment.inputs[0].sdk_alias.target: unexpected field in v5",
    );
    let mut absent = cfg.clone();
    absent.as_object_mut().unwrap().remove("schema_version");
    reject(&absent, "schema_version: migrate active config to v5");
    absent["schema_version"] = Value::Null;
    reject(&absent, "schema_version: migrate active config to v5");

    cfg["environment"]["inputs"] = Value::Null;
    reject(&cfg, "environment.inputs: expected array");
    cfg["environment"].as_object_mut().unwrap().remove("inputs");
    assert_eq!(load(&cfg).unwrap(), cfg);
    cfg["environment"] = Value::Null;
    reject(&cfg, "environment: expected object");
    cfg["tools"] = json!({});
    reject(&cfg, "tools: expected array");
    cfg["runner"] = Value::Null;
    reject(&cfg, "runner: expected object");
}

verus! {
#[cfg(verus_keep_ghost)]
fn v5_sysroot_and_link_have_different_fields(key: &str, index: usize) {
    use policy::selector_admission::{permits, Site, SYSROOT_FIELDS, LINK_FIELDS};
    let root = permits(Site::Sysroot(index), key);
    let link = permits(Site::Link(index, "sdk_alias", 0), key);
    proof {
        assert(SYSROOT_FIELDS@[0] == "tool" && SYSROOT_FIELDS@[1] == "target");
        assert(LINK_FIELDS@[0] == "path" && LINK_FIELDS@[1] == "target");
        assert forall|j:int| 0 <= j < 2 implies
            (#[trigger] SYSROOT_FIELDS@[j]@ == "tool"@ || SYSROOT_FIELDS@[j]@ == "target"@)
            && (#[trigger] LINK_FIELDS@[j]@ == "path"@ || LINK_FIELDS@[j]@ == "target"@) by {
            assert(j == 0 || j == 1);
        }
        assert(root == (key@ == "tool"@ || key@ == "target"@));
        assert(link == (key@ == "path"@ || key@ == "target"@));
    }
}

#[cfg(verus_keep_ghost)]
fn v5_stops_at_the_first_invalid_row() {
    use policy::selector_admission::{Fault, Site, Verdict, visit, first};
    let rows = [true, false, false];
    let check = |i:usize, valid:&bool| -> (r: Verdict)
        ensures r == if *valid { Ok::<(),Fault>(()) } else { Err::<(),Fault>(Fault::Object(Site::Input(i))) },
    {
        if *valid { Ok(()) } else { Err(Fault::Object(Site::Input(i))) }
    };
    let result = visit(&rows, check, Ghost(|i:usize, valid:&bool|
        if *valid { Ok(()) } else { Err(Fault::Object(Site::Input(i))) }));
    proof {
        reveal_with_fuel(first, 3);
        assert(result == Err::<(),Fault>(Fault::Object(Site::Input(1))));
    }
}
}
