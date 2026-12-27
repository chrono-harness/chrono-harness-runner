//! Git object identities shared by checkout and retained registry blobs.
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
#[path = "../../runner/src/checkout.rs"]
mod checkout;
#[cfg(verus_keep_ghost)]
#[path = "support/cli_child.rs"]
mod cli_child;
#[cfg(verus_keep_ghost)]
use checkout::{git_facts_session, identifiers, initial};
#[cfg(verus_keep_ghost)]
#[path = "protocol_v1.rs"]
mod protocol;
#[cfg(verus_keep_ghost)]
#[path = "support/protocol_judge.rs"]
mod protocol_judge;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns, vpanic as panic};

#[cfg(verus_keep_ghost)]
verus! {
fn registry_envelope_precedes_object_diagnostics() {
    use checkout::git_objects::*;
    let refuse = |_:&str,_:usize| -> (out:Result<BlobObject,String>)
        ensures out matches Err(e) && e@ == "object"@,
    { Err("object".to_string()) };
    let bad = registry_metadata(None,3,40,refuse);
    let short = registry_metadata(Some(None),3,40,refuse);
    let rows = vec!["x"];
    proof {
        reveal_strlit("x");
        assert(vstd::string::is_ascii("x"));
        vstd::string::is_ascii_spec_bytes("x");
    }
    let count = registry_metadata(Some(Some(rows)),3,40,refuse);
    assert(bad matches Err(e) && e@ == "non UTF-8 batch metadata"@);
    assert(short matches Err(e) && e@ == "missing batch metadata terminator"@);
    assert(count matches Err(e) && e@ == "batch metadata count mismatch"@);
}

fn registry_metadata_preserves_the_first_parse_error() {
    use checkout::git_objects::*;
    let parse = |row:&str,_:usize| -> (out:Result<BlobObject,String>)
        ensures out matches Err(e) && e@ == row@,
    { Err(row.to_string()) };
    let rows = vec!["bad","late"];
    proof {
        reveal_strlit("bad"); reveal_strlit("late");
        assert(vstd::string::is_ascii("bad")); assert(vstd::string::is_ascii("late"));
        vstd::string::is_ascii_spec_bytes("bad");
        vstd::string::is_ascii_spec_bytes("late");
        assert forall|i:int| 0 <= i < 2 implies (#[trigger] rows@[i]).spec_bytes().len() < usize::MAX by {
            assert(i == 0 || i == 1);
        }
    }
    let out = registry_metadata(Some(Some(rows)),2,40,parse);
    proof {
        if out is Ok {
            assert(parse.ensures((rows@[0],40usize),Ok::<BlobObject,String>((out->Ok_0)@[0].0)));
            assert(false);
        }
        let e = out->Err_0;
        let prior = choose|p:Seq<(BlobObject,usize)>| p.len() < 2 &&
            #[trigger] parsed_rows(rows@,40,parse,p) &&
            parse.ensures((rows@[p.len() as int],40usize),Err::<BlobObject,String>(e));
        if prior.len() > 0 {
            assert(parse.ensures((rows@[0],40usize),Ok::<BlobObject,String>(prior[0].0)));
            assert(false);
        }
        assert(e@ == "bad"@);
    }
}

fn registry_rows_preserve_width_order_and_byte_lengths() {
    use checkout::git_objects::*;
    let parse = |row:&str,w:usize| -> (out:Result<BlobObject,String>)
        ensures out is Ok && out->Ok_0.oid@ == row@ && out->Ok_0.length == w,
    { Ok(BlobObject { oid:row.to_string(),length:w }) };
    let rows = vec!["a","bb"];
    proof {
        reveal_strlit("a"); reveal_strlit("bb");
        assert(vstd::string::is_ascii("a")); assert(vstd::string::is_ascii("bb"));
        vstd::string::is_ascii_spec_bytes("a");
        vstd::string::is_ascii_spec_bytes("bb");
        assert forall|i:int| 0 <= i < 2 implies (#[trigger] rows@[i]).spec_bytes().len() < usize::MAX by {
            assert(i == 0 || i == 1);
        }
    }
    let out = registry_metadata(Some(Some(rows)),2,64,parse);
    proof {
        if out is Err {
            let e = out->Err_0;
            let prior = choose|p:Seq<(BlobObject,usize)>| p.len() < 2 &&
                #[trigger] parsed_rows(rows@,64,parse,p) &&
                parse.ensures((rows@[p.len() as int],64usize),Err::<BlobObject,String>(e));
            assert(false);
        }
        let v = out.unwrap();
        assert(v.len() == 2);
        assert(parse.ensures((rows@[0],64usize),Ok::<BlobObject,String>(v@[0].0)));
        assert(parse.ensures((rows@[1],64usize),Ok::<BlobObject,String>(v@[1].0)));
        assert(v@[0].0.oid@ == "a"@ && v@[1].0.oid@ == "bb"@);
        assert(v@[0].0.length == 64 && v@[1].0.length == 64);
        assert(v@[0].1 == 2 && v@[1].1 == 3);
    }
}

fn receipt_lookup_and_capture_stop_on_errors() {
    use checkout::receipt_reuse::*;
    let wrong = || -> (out:Result<(),u8>) ensures out == Err::<(),u8>(4), { Err(4) };
    let no_lookup = || -> Option<u8> requires false, { panic!() };
    let denied = source(true,wrong,no_lookup);
    assert(denied == Err::<Source<u8>,u8>(4));
    let never = |_:u8| -> Result<u8,u8> requires false, { panic!() };
    let failed = || -> (out:Result<u8,u8>) ensures out == Err::<u8,u8>(8), { Err(8) };
    let no_cache = |_:&u8| -> Result<(),u8> requires false, { panic!() };
    let result = obtain(Source::<u8>::Capture,never,failed,no_cache);
    assert(result == Err::<u8,u8>(8));
    let cached = |r:u8| -> (out:Result<u8,u8>) ensures out == Ok::<u8,u8>(r), { Ok(r) };
    let no_read = || -> Result<u8,u8> requires false, { panic!() };
    let no_write = |_:&u8| -> Result<(),u8> requires false, { panic!() };
    let hit = obtain(Source::Cached(3u8),cached,no_read,no_write);
    assert(hit == Ok::<u8,u8>(3));
}

fn batch_copy_requires_verified_complete_hits_and_the_final_guard() {
    use checkout::receipt_reuse::*;
    let no_copy = || -> Result<u8,u8> requires false, { panic!(); };
    let mixed = finish_batch(true,true,2,1,vec![4u8],no_copy);
    assert(mixed is Ok && mixed->Ok_0 is Acquired && mixed->Ok_0->Acquired_0@[0] == 4);
    let unverified = finish_batch(true,false,2,0,Vec::<u8>::new(),no_copy);
    assert(unverified is Ok && unverified->Ok_0 is Acquired);
    let prefetch = finish_batch(false,true,2,0,Vec::<u8>::new(),no_copy);
    assert(prefetch is Ok && prefetch->Ok_0 is Acquired);
    let empty = finish_batch(true,true,0,0,Vec::<u8>::new(),no_copy);
    assert(empty is Ok && empty->Ok_0 is Acquired);
    let corrupt = || -> (r:Result<u8,u8>) ensures r == Err::<u8,u8>(3), { Err(3) };
    let bad = finish_batch(true,true,2,0,Vec::<u8>::new(),corrupt);
    assert(bad == Err::<Batch<u8,u8>,u8>(3));
    let ok = || -> (out:Result<(),u8>) ensures out is Ok, { Ok(()) };
    let copy = || -> (out:Result<Batch<u8,u8>,u8>)
        ensures out == Ok::<_,u8>(Batch::<u8,u8>::Cached(9)),
    {
        let rows = || -> (r:Result<u8,u8>) ensures r == Ok::<u8,u8>(9), { Ok(9) };
        finish_batch(true,true,2,0,Vec::<u8>::new(),rows)
    };
    let changed = || -> (out:Result<(),u8>) ensures out == Err::<(),u8>(7), { Err(7) };
    let denied = guarded(ok,copy,ok,changed);
    assert(denied == Err::<Batch<u8,u8>,u8>(7));
}

fn stale_receipts_never_escape_post_read_guards() {
    use checkout::receipt_reuse::*;
    let ok = || -> (out:Result<(),u8>) ensures out is Ok, { Ok(()) };
    let bytes = || -> (out:Result<u8,u8>) ensures out == Ok::<u8,u8>(6), { Ok(6) };
    let drift = || -> (out:Result<(),u8>) ensures out == Err::<(),u8>(7), { Err(7) };
    let never = || -> Result<(),u8> requires false, { panic!() };
    let denied = guarded(ok,bytes,drift,never);
    assert(denied == Err::<u8,u8>(7));
    let hash = || -> (out:Result<bool,u8>) ensures out == Ok::<bool,u8>(false), { Ok(false) };
    let no_location = || -> Result<bool,u8> requires false, { panic!() };
    let changed = executable_unchanged(true,true,hash,no_location);
    assert(changed == Ok::<bool,u8>(false));
    let frame = [10u8,0u8,255u8,10u8];
    let payload = receipt_bytes(frame.as_slice(),1,3);
    assert(payload is Ok && payload->Ok_0.len() == 2 && payload->Ok_0@[0] == 0 && payload->Ok_0@[1] == 255);
    let truncated = receipt_bytes(frame.as_slice(),1,5);
    assert(truncated is Err);
    let empty = last_process(0);
    assert(empty is Err);
    let no_exit = |_:i32| -> String requires false, { panic!() };
    let error = process_output(Some("interrupted"),7,frame.as_slice(),no_exit);
    assert(error is Err && error->Err_0@ == "interrupted"@);
}

fn registry_rechecks_after_admission_and_stops_on_failure() {
    use checkout::registry_reads::*;
    let full = || -> (ok:bool) ensures ok, { true };
    let stale = || -> (ok:bool) ensures !ok, { false };
    let fail = || -> (out:Result<(),u8>) ensures out == Err::<(),u8>(7), { Err(7) };
    let failed = prepare_registry(true,full,stale,fail);
    assert(failed == Err::<(),u8>(7));
    let unavailable = || -> bool requires false, { panic!() };
    let no_batch = || -> Result<u8,u8> requires false, { panic!() };
    let no_single = || -> Result<u8,u8> requires false, { panic!() };
    let result = registry_read(failed,unavailable,no_batch,no_single);
    assert(result == Err::<u8,u8>(7));
    let now = || -> (ok:bool) ensures ok, { true };
    let batch = || -> (out:Result<u8,u8>) ensures out == Ok::<u8,u8>(5), { Ok(5) };
    let forbidden = || -> Result<u8,u8> requires false, { panic!() };
    let got = registry_read(Ok::<(),u8>(()),now,batch,forbidden);
    assert(got == Ok::<u8,u8>(5));
    let skip = |_:&str| -> Result<(),u8> requires false, { panic!() };
    let profiles = with_profile(Vec::new(),true,Some("../invalid"),skip);
    assert(profiles is Ok && profiles->Ok_0.len() == 0);
}

fn registry_rejects_links_and_skips_unrelated_or_empty_reads() {
    use checkout::registry_reads::*;
    let other = || -> bool requires false, { panic!() };
    let ignored = sibling("a/FILEMAP.json","b/filemap.x.json",Some("a"),Some("b"),other,"blob","100644");
    assert(ignored is Ok && ignored->Ok_0 is None);
    let yes = || -> (ok:bool) ensures ok, { true };
    let link = sibling("root","filemap.x.json",None,None,yes,"blob","120000");
    assert(link == Err::<Option<&str>,&str>("filemap.x.json"));
    let never = |_:&[String]| -> Result<Vec<Vec<u8>>,u8> requires false, { panic!() };
    let empty = read_pending(&[],never);
    assert(empty is Ok && empty->Ok_0.len() == 0);
    let missing = filemap_path(None);
    assert(missing == Err::<&str,&str>("missing registry path filemap"));
}

fn checkout_reads_skip_unavailable_sources() {
    use checkout::checkout_reads::*;
    let unopened = || -> Option<u8> requires false, { panic!() };
    let link = checkout_source("blob","120000",unopened);
    assert(link is None);
    let over = |_: u64| -> Option<Vec<u8>> requires false, { panic!() };
    let mismatch = |_: &Vec<u8>| -> (ok:bool) ensures !ok, { false };
    let rejected = checked_file(true,3,2,over,mismatch);
    assert(rejected is None);
    let grew = |cap:u64| -> (out:Option<Vec<u8>>)
        requires cap == 2, ensures out is Some && out->Some_0.len() == 2,
        { Some(vec![1u8,2u8]) };
    let never_hash = |b:&Vec<u8>| -> bool requires b.len() == 1, { b.len() == 1 };
    let changed = checked_file(true,1,1,grew,never_hash);
    assert(changed is None);
    let never_fetch = || -> Result<u8,u8> requires false, { panic!() };
    let kept = cached_or_git(Some(7u8),never_fetch);
    assert(kept == Ok::<u8,u8>(7));
    let never_index = || -> Result<u8,u8> requires false, { panic!() };
    let compare = |_:u8,_:u8| -> Result<u8,u8> { Ok(9) };
    let tree_error = tracked(Err::<u8,u8>(4),never_index,compare);
    assert(tree_error == Err::<u8,u8>(4));
    let no_git = || -> Result<u8,u8> requires false, { panic!() };
    let invalid = check_parent_source(Err::<(),u8>(5),no_git);
    assert(invalid == Err::<u8,u8>(5));
}

fn checkout_prefetch_charges_hits_and_preserves_miss_order() {
    use checkout::checkout_reads::*;
    let paths = vec!["hit".to_string(),"miss".to_string(),"large".to_string()];
    let read = |path:&String, _n:u64| -> (out: Option<Vec<u8>>)
        ensures if path@ == "miss"@ { out is None }
            else { out is Some && out->Some_0.len() == 1 && out->Some_0@[0] == 8 },
        { if path.as_str() == "miss" { None } else { Some(vec![8u8]) } };
    let save = |_:bool, path:String, bytes:Vec<u8>| -> (saved:bool)
        ensures saved == (path@ == "hit"@ && bytes.len() == 1 && bytes@[0] == 8),
        { path.as_str() == "hit" && bytes.len() == 1 && bytes[0] == 8 };
    let result = prefetch(false,paths.as_slice(),1,read,save);
    assert(exists|h:Seq<Step<bool>>| #[trigger] prefetch_prefix(paths@,h,read,save)
        && h.len() == paths.len()+1 && h[0] == (false,1u64,Seq::empty())
        && h.last() == (result.0,result.1,result.2@));
    let ghost h = choose|h:Seq<Step<bool>>| #[trigger] prefetch_prefix(paths@,h,read,save)
        && h.len() == paths.len()+1 && h[0] == (false,1u64,Seq::empty())
        && h.last() == (result.0,result.1,result.2@);
    assert(prefetch_prefix(paths@,h,read,save));
    assert(h.len() == 4);
    assert forall|j:int| 0 <= j < 3 implies
        prefetch_step(&paths@[j],#[trigger] h[j],h[j+1],read,save) by {
        assert(prefetch_step(&paths@[j],h[j],h[j+1],read,save));
    }
    assert(prefetch_step(&paths@[0],h[0],h[1],read,save));
    assert(h[1] == (true,0u64,Seq::<String>::empty()));
    assert(prefetch_step(&paths@[1],h[1],h[2],read,save));
    assert(prefetch_step(&paths@[2],h[2],h[3],read,save));
    assert(result.0 && result.1 == 0 && result.2.len() == 2);
    assert(result.2@[0]@ == "miss"@ && result.2@[1]@ == "large"@);
}

fn recorded_hit_still_checks_the_suffix_and_stdin() {
    use checkout::git_objects::*;
    let parse = |h: &[u8], w: usize| -> (r: Result<BlobObject,String>)
        ensures r is Ok && r->Ok_0.length == 1
            && r->Ok_0.oid@ == if h@ == seq![65u8] && w == 1 { "a"@ } else { "b"@ },
    {
        assert((h@ =~= seq![65u8]) == (h.len() == 1 && h@[0] == 65));
        let key = if h.len() == 1 && h[0] == 65 && w == 1 { "a" } else { "b" };
        Ok(BlobObject { oid: key.to_string(), length: 1 })
    };
    let valid = |o: &BlobObject, data: &[u8]| -> (yes: bool)
        ensures yes == (data.len() == 1 && data@[0] == 42),
    { data.len() == 1 && data[0] == 42 };
    let digest = |s: &str| -> (d: String) ensures d@ == s@, { s.to_string() };
    let ghost decode = |h: Seq<u8>, w: usize|
        Ok::<(Seq<char>,usize),Seq<char>>((
            if h == seq![65u8] && w == 1 { "a"@ } else { "b"@ }, 1usize));
    let ghost check = |id: Seq<char>, n: usize, data: Seq<u8>| data.len() == 1 && data[0] == 42;
    let ghost hash = |s: Seq<char>| s;
    let bytes = [65u8,10,42,10,66,10,43,10];
    let partial = [65u8,10,42,10,66];
    let repeat = [65u8,10,42,10,65,10,43,10];
    let complete = read_recorded_batch(bytes.as_slice(), "a", "a\nb\n", parse, valid, digest,
        Ghost(decode), Ghost(check), Ghost(hash));
    let reversed = read_recorded_batch(bytes.as_slice(), "a", "b\na\n", parse, valid, digest,
        Ghost(decode), Ghost(check), Ghost(hash));
    let truncated = read_recorded_batch(partial.as_slice(), "a", "a\n", parse, valid, digest,
        Ghost(decode), Ghost(check), Ghost(hash));
    let duplicate = read_recorded_batch(repeat.as_slice(), "a", "a\na\n", parse, valid, digest,
        Ghost(decode), Ghost(check), Ghost(hash));
    proof {
        reveal_strlit("a"); reveal_strlit("b");
        reveal_strlit("a\nb\n"); reveal_strlit("b\na\n");
        identifiers::header_line_end_is(bytes@, 1);
        identifiers::header_line_end_is(bytes@.skip(4), 1);
        identifiers::header_line_end_is(partial@, 1);
        identifiers::header_line_end_is(partial@.skip(4), 1);
        identifiers::header_line_end_is(repeat@, 1);
        identifiers::header_line_end_is(repeat@.skip(4), 1);
        assert(bytes@.skip(2).skip(2) =~= bytes@.skip(4));
        assert(partial@.skip(2).skip(2) =~= partial@.skip(4));
        assert(repeat@.skip(2).skip(2) =~= repeat@.skip(4));
        assert(bytes@.take(1) =~= seq![65u8]);
        assert(partial@.take(1) =~= seq![65u8]);
        assert(repeat@.take(1) =~= seq![65u8]);
        assert(repeat@.skip(4).take(1) =~= seq![65u8]);
        assert(bytes@.skip(4).take(1)[0] == 66);
        assert(bytes@.skip(4).take(1) != seq![65u8]);
        assert("a"@ + seq!['\n'] + "b"@ + seq!['\n'] =~= "a\nb\n"@);
        assert("a\nb\n"@[0] != "b\na\n"@[0]);
        reveal_with_fuel(batch_record, 3);
        vstd::string::is_ascii_spec_bytes("a");
        assert("a".spec_bytes().len() == 1);
        assert("a"@[0] != "b"@[0]);
        assert(bytes@.skip(2).take(1) =~= seq![42u8]);
        assert(Seq::<char>::empty() + "a"@ =~= "a"@);
        assert(complete is Ok);
        assert(complete->Ok_0 is Some);
        assert(complete is Ok && complete->Ok_0 is Some && complete->Ok_0->Some_0@ =~= seq![42u8]);
        assert(reversed is Err && reversed->Err_0@ == "registry batch differs from recorded Git input"@);
        assert(truncated is Err && truncated->Err_0@ == "incomplete batch header"@);
        assert(duplicate is Err && duplicate->Err_0@ == "registry blob differs from fixed Git tree"@);
    }
}

fn object_reads_stop_before_forbidden_calls() {
    use checkout::git_objects::*;
    let oversized = |n: usize| -> (s: String) requires n == 7, ensures s@ == "large"@,
        { "large".to_string() };
    let never = |_: usize, _: usize| -> Result<u8,String> requires false, { panic!() };
    let rejected = read_immutable("7", Some((7,"7".to_string())), 6, oversized, never);
    assert(rejected is Err && rejected->Err_0@ == "large"@);
    let unused = |_: usize| -> String requires false, { panic!() };
    let read = |n: usize, cap: usize| -> (out: Result<u8,String>)
        requires n == 0 && cap == 1, ensures out == Ok::<u8,String>(3), { Ok(3) };
    let empty = read_immutable("0", Some((0,"0".to_string())), 1, unused, read);
    assert(empty == Ok::<u8,String>(3));
    let skip = || -> u8 requires false, { panic!() };
    let observed = || -> (out: u8) ensures out == 5, { 5 };
    let actual = bound_read(true, skip, observed);
    assert(actual == 5);
    let old = [6u8];
    let other = [7u8];
    let no_hash = |_: &[u8]| -> bool requires false, { panic!() };
    let keep = retain_object("x","y",Some(old.as_slice()),other.as_slice(),no_hash);
    assert(keep is Ok && keep->Ok_0 is Some && keep->Ok_0->Some_0@ == old@);
}

fn registered_frame_keeps_empty_ranges_and_validates_only_complete_content() {
    use checkout::git_objects::checked_frame;
    let accept_empty = |bytes:&[u8]| -> (ok:bool)
        ensures ok == (bytes.len() == 0), { bytes.len() == 0 };
    let stream = [99u8,72,10,10,72,10,42,10];
    let header = [72u8,10];
    let empty = checked_frame(stream.as_slice(),1,header.as_slice(),0,accept_empty);
    let wrong = checked_frame(stream.as_slice(),4,header.as_slice(),1,accept_empty);
    let shifted = checked_frame(stream.as_slice(),2,header.as_slice(),0,accept_empty);
    let short = checked_frame(stream.as_slice(),4,header.as_slice(),3,accept_empty);
    let overflow = checked_frame(stream.as_slice(),1,header.as_slice(),usize::MAX,accept_empty);
    let end = checked_frame(stream.as_slice(),4,header.as_slice(),2,accept_empty);
    proof {
        assert(stream@.subrange(1,3) =~= header@);
        assert(stream@.subrange(4,6) =~= header@);
        assert(stream@.subrange(2,4)[0] != header@[0]);
        assert(empty == Ok::<_,&str>((3usize,3usize)));
        assert(wrong == Err::<(usize,usize),&str>("batch blob bytes/terminator mismatch"));
        assert(shifted == Err::<(usize,usize),&str>("batch blob header mismatch"));
        assert(short == Err::<(usize,usize),&str>("truncated batch blob"));
        assert(overflow == Err::<(usize,usize),&str>("batch blob length overflow"));
        assert(end == Err::<(usize,usize),&str>("batch blob bytes/terminator mismatch"));
    }
}

fn metadata_needs_valid_inputs_and_space(oid:&str)
    requires identifiers::oid(oid.spec_bytes()),
{
    use checkout::git_objects::*;
    let good = || -> (r:Result<(),String>) ensures r == Ok::<(),String>(()) { Ok(()) };
    let bad = || -> (r:Result<(),String>) ensures r matches Err(e) && e@ == "path"@ { Err("path".to_string()) };
    let forbidden = || -> Result<Vec<(BlobObject,usize)>,String> requires false { panic!(); };
    let failed = || -> (r:Result<Vec<(BlobObject,usize)>,String>)
        ensures r matches Err(e) && e@ == "transport"@ { Err("transport".to_string()) };
    let invalid = registry_inputs(oid,3,273,bad,forbidden);
    let small = registry_inputs(oid,3,272,good,forbidden);
    let two = registry_inputs(oid,2,usize::MAX,good,forbidden);
    let exact = registry_inputs(oid,3,273,good,failed);
    assert(invalid matches Err(e) && e@ == "path"@);
    assert(small matches Ok(None));
    assert(two matches Ok(None));
    assert(exact matches Err(e) && e@ == "transport"@);
}

fn original_show_requires_the_recorded_object_when_present(ok:bool) {
    use checkout::git_objects::*;
    let object = BlobObject { oid:"id".to_string(), length:2 };
    let valid = |m:&BlobObject,b:&[u8]| -> (v:bool)
        ensures v == (ok && m.length == 2 && b@ =~= seq![7u8,9u8]),
    { ok && m.length == 2 && b.len() == 2 && b[0] == 7 && b[1] == 9 };
    let error = |why:&str| -> (e:String) ensures e@ == why@ { why.to_string() };
    let result = checked_show(Some(&object),Ok((41,vec![7u8,9])),valid,error);
    if ok { assert(result matches Ok((p,v)) && p == 41 && v@ == seq![7u8,9u8]); }
    else { assert(result matches Err(e) && e@ == "blob bytes differ from batch metadata"@); }
    let direct = checked_show(None,Ok((13,vec![2u8])),valid,error);
    assert(direct matches Ok((p,v)) && p == 13 && v@ == seq![2u8]);
    let failed = checked_show(Some(&object),Err("io".to_string()),valid,error);
    assert(failed matches Err(e) && e@ == "io"@);
}

fn each_standalone_show_sees_the_previous_result() {
    use checkout::git_objects::*;
    let read = |n:usize,r:RegistryRead| -> (out:Result<usize,String>)
        ensures match r {
            RegistryRead::Show(i,None) if i == n && n < 2 => out == Ok::<usize,String>((n+1) as usize),
            _ => out is Err,
        },
    {
        match r {
            RegistryRead::Show(i,None) if i == n && n < 2 => Ok(n+1),
            _ => Err("wrong call".to_string()),
        }
    };
    let empty = registry_groups(None,0,0,0usize,read);
    let result = registry_groups(None,0,2,0usize,read);
    proof {
        reveal_with_fuel(remaining_groups,4);
        assert(empty == Ok::<usize,String>(0));
        assert(result == Ok::<usize,String>(2));
    }
}

fn middle_show_binds_the_index_and_stops_on_the_original_error(fail:bool) {
    use checkout::git_objects::*;
    let metadata = [
        (BlobObject { oid:"a".to_string(), length:1 },48usize),
        (BlobObject { oid:"b".to_string(), length:0 },48usize),
        (BlobObject { oid:"c".to_string(), length:430 },50usize),
        (BlobObject { oid:"d".to_string(), length:1 },48usize),
        (BlobObject { oid:"e".to_string(), length:2 },48usize),
    ];
    let read = |n:u8,r:RegistryRead| -> (out:Result<u8,String>)
        ensures match r {
            RegistryRead::Batch(0,2,m) if n == 0 && m.len()==5 => out == Ok::<u8,String>(1),
            RegistryRead::Show(2,Some(obj)) if n == 1 && obj.length==430 =>
                if fail { out matches Err(e) && e@ == "middle"@ } else { out == Ok::<u8,String>(2) },
            RegistryRead::Batch(3,5,m) if n == 2 && m.len()==5 => out == Ok::<u8,String>(3),
            _ => out is Err,
        },
    {
        match r {
            RegistryRead::Batch(0,2,m) if n == 0 && m.len()==5 => Ok(1u8),
            RegistryRead::Show(2,Some(obj)) if n == 1 && obj.length==430 =>
                if fail { Err("middle".to_string()) } else { Ok(2u8) },
            RegistryRead::Batch(3,5,m) if n == 2 && m.len()==5 => Ok(3u8),
            _ => Err("wrong request".to_string()),
        }
    };
    let result = registry_groups(Some(metadata.as_slice()),455,5,0u8,read);
    proof {
        reveal_with_fuel(batch_bytes,6);
        reveal_with_fuel(remaining_groups,5);
        if fail { assert(result matches Err(e) && e@ == "middle"@); }
        else { assert(result == Ok::<u8,String>(3)); }
    }
}

fn registry_group_splits_at_the_first_unaffordable_frame() {
    use checkout::git_objects::*;
    let entries = [
        (BlobObject { oid: "a".to_string(), length: 86 }, 49usize),
        (BlobObject { oid: "b".to_string(), length: 87 }, 49usize),
        (BlobObject { oid: "c".to_string(), length: 6 }, 48usize),
    ];
    let rows = entries.as_slice();
    let exact = registry_group(rows, 0, 273);
    let over = registry_group(rows, 0, 272);
    let resumed = registry_group(rows, 1, 272);
    let tail = registry_group(rows, 2, 273);
    let tiny = registry_group(rows, 0, 0);
    proof {
        reveal_with_fuel(batch_bytes, 4);
        assert(batch_bytes(rows@,0,2) == 273);
        assert(batch_bytes(rows@,0,3) == 328);
        assert(batch_bytes(rows@,1,3) == 192);
        assert(exact == (2usize,false));
        assert(over == (1usize,true));
        assert(resumed == (3usize,false));
        assert(tail == (3usize,true));
        assert(tiny == (1usize,true));
    }
}

fn object_receipts_and_snapshot_budgets() {
    use checkout::git_objects::*;
    let frame = [88u8, 72u8, 0u8, 10u8];
    let header = [72u8];
    assert(frame@.subrange(1,2) =~= header@);
    assert(frame@.subrange(2,3)[0] == 0);
    let exact = batch_payload(frame.as_slice(),1,header.as_slice(),1);
    assert(exact is Ok && exact->Ok_0.0 == 2 && exact->Ok_0.1 == 3 && exact->Ok_0.2@[0] == 0);
    let short = batch_payload(frame.as_slice(),1,header.as_slice(),2);
    assert(short is Err);
    let fits = next_total(3,2,4,10);
    let over = next_total(3,2,4,9);
    let wrapped = next_total(0,1,usize::MAX,usize::MAX);
    assert(fits == Some(10usize) && over is None && wrapped is None);
    let exhausted = snapshot_allocation(4,4,"a","a",4,4);
    assert(exhausted == Ok::<(u64,Option<usize>),&str>((0,Some(0))));
    let external = snapshot_allocation(4,4,"a","a",4,3);
    assert(external == Ok::<(u64,Option<usize>),&str>((0,None)));
    let wrong = snapshot_allocation(4,4,"b","a",3,4);
    assert(wrong == Err::<(u64,Option<usize>),&str>("snapshot object metadata differs from fixed tree"));
    let too_large = snapshot_allocation(4,4,"a","a",3,4);
    assert(too_large is Err);
}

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
fn registered_objects_bind_exact_frames_and_reject_trailing_data() {
    use chrono_harness::facts::acquire_registry_blobs;
    let commit = "a".repeat(40);
    let oid = "ce013625030ba8dba906f756967f9e9ca394464a";
    let paths = ["one".to_string(), "two".to_string(), "three".to_string()];
    let header = format!("{oid} blob 6\n");
    let frame = format!("{header}hello\n\n");
    let body = frame.repeat(3);
    let read = |stream: &[u8]| {
        let mut calls = 0;
        let result = acquire_registry_blobs(
            &commit,
            &paths,
            273,
            |args, stdin| {
                calls += 1;
                match calls {
                    1 => {
                        assert_eq!(args, ["cat-file", "--batch-check"]);
                        assert_eq!(
                            stdin,
                            format!("{commit}:one\n{commit}:two\n{commit}:three\n").as_bytes()
                        );
                        Ok((0, header.repeat(3).into_bytes()))
                    }
                    2 => {
                        assert_eq!(args, ["cat-file", "--batch"]);
                        assert_eq!(stdin, format!("{oid}\n").repeat(3).as_bytes());
                        Ok((1, stream.to_vec()))
                    }
                    _ => panic!("unexpected extra read"),
                }
            },
            str::to_owned,
        );
        assert_eq!(calls, 2);
        result
    };
    let rows = read(body.as_bytes()).unwrap();
    assert_eq!(rows.len(), paths.len());
    for (row, path) in rows.iter().zip(&paths) {
        assert_eq!(&row.path, path);
        assert_eq!(row.bytes, b"hello\n");
    }
    for (bytes, expected) in [
        (&body.as_bytes()[..body.len() - 2], "truncated batch blob"),
        (
            &body.as_bytes()[..body.len() - 1],
            "batch blob bytes/terminator mismatch",
        ),
        (b"bad header".as_slice(), "batch blob header mismatch"),
        (format!("{body}x").as_bytes(), "trailing batch blob output"),
        (
            body.replacen("hello", "HELLO", 1).as_bytes(),
            "batch blob bytes/terminator mismatch",
        ),
    ] {
        assert_eq!(read(bytes).err().as_deref(), Some(expected));
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn a_middle_show_cannot_replace_or_truncate_the_two_batches() {
    use chrono_harness::facts::acquire_registry_blobs;
    use sha1::{Digest, Sha1};

    let head = "b".repeat(40);
    let paths = ["first", "second", "middle", "fourth", "last"].map(str::to_owned);
    let data = [vec![1], vec![], vec![2; 430], vec![3], vec![4, 5]];
    let ids = data.each_ref().map(|bytes| {
        let mut hash = Sha1::new();
        hash.update(format!("blob {}\0", bytes.len()));
        hash.update(bytes);
        hash.finalize()
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect::<String>()
    });
    let headers: [String; 5] =
        std::array::from_fn(|i| format!("{} blob {}\n", ids[i], data[i].len()));
    // 455 permits a metadata read. The middle payload fits a show but its frame does not.
    let mut failures = Vec::new();
    for (case, last, expected) in [
        ("good", 4, None),
        (
            "mismatch",
            3,
            Some("reader: blob bytes differ from batch metadata"),
        ),
        ("show", 3, Some("show failed")),
        ("tail", 4, Some("tail failed")),
    ] {
        let mut calls = 0;
        let result = acquire_registry_blobs(
            &head,
            &paths,
            455,
            |args, input| {
                calls += 1;
                match calls {
                    1 => {
                        assert_eq!(args, ["cat-file", "--batch-check"]);
                        assert_eq!(
                            input,
                            paths
                                .iter()
                                .map(|p| format!("{head}:{p}\n"))
                                .collect::<String>()
                                .as_bytes()
                        );
                        Ok((12, headers.concat().into_bytes()))
                    }
                    2 | 4 => {
                        assert_eq!(args, ["cat-file", "--batch"]);
                        let range = if calls == 2 { 0..2 } else { 3..5 };
                        assert_eq!(
                            input,
                            format!("{}\n", ids[range.clone()].join("\n")).as_bytes()
                        );
                        if calls == 4 && case == "tail" {
                            return Err("tail failed".to_string());
                        }
                        let mut frames = Vec::new();
                        for i in range {
                            frames.extend_from_slice(headers[i].as_bytes());
                            frames.extend_from_slice(&data[i]);
                            frames.push(b'\n');
                        }
                        Ok((12 + calls, frames))
                    }
                    3 => {
                        assert_eq!(args, ["show", &format!("{head}:middle")]);
                        assert!(input.is_empty());
                        if case == "show" {
                            return Err("show failed".to_string());
                        }
                        let mut content = data[2].clone();
                        if case == "mismatch" {
                            content[429] ^= 1;
                        }
                        Ok((15, content))
                    }
                    _ => panic!("unexpected call {calls}"),
                }
            },
            |e| format!("reader: {e}"),
        );
        let outcome = result.as_ref().err().map(String::as_str);
        if calls != last || outcome != expected {
            failures.push((case, calls, outcome.map(str::to_owned)));
        } else if let Ok(rows) = result {
            assert_eq!(rows.len(), paths.len());
            for (i, row) in rows.iter().enumerate() {
                assert_eq!(row.path, paths[i]);
                assert_eq!(row.bytes, data[i]);
            }
        }
    }
    assert!(failures.is_empty(), "{failures:?}");
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn registered_batches_use_the_longest_prefix_and_resume_after_one_show() {
    use chrono_harness::facts::acquire_registry_blobs;
    use sha1::{Digest, Sha1};

    let commit = "a".repeat(40);
    let paths = ["one".to_string(), "two".to_string(), "three".to_string()];
    for (second, batch, single) in [(87, 0..2, 2), (88, 1..3, 0)] {
        let contents = [vec![0u8; 86], vec![255u8; second], vec![10u8; 6]];
        let ids = contents.each_ref().map(|bytes| {
            let mut hash = Sha1::new();
            hash.update(format!("blob {}\0", bytes.len()));
            hash.update(bytes);
            hash.finalize()
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect::<String>()
        });
        let headers: [_; 3] =
            std::array::from_fn(|i| format!("{} blob {}\n", ids[i], contents[i].len()));
        let mut frames = Vec::new();
        for i in batch.clone() {
            frames.extend_from_slice(headers[i].as_bytes());
            frames.extend_from_slice(&contents[i]);
            frames.push(b'\n');
        }
        assert_eq!(frames.len(), if second == 87 { 273 } else { 193 });
        let read = |stream: &[u8], expected_calls| {
            let mut calls = 0;
            let result = acquire_registry_blobs(
                &commit,
                &paths,
                273,
                |args, stdin| {
                    calls += 1;
                    match calls {
                        1 => {
                            assert_eq!(args, ["cat-file", "--batch-check"]);
                            assert_eq!(
                                stdin,
                                format!("{commit}:one\n{commit}:two\n{commit}:three\n").as_bytes()
                            );
                            Ok((0, headers.concat().into_bytes()))
                        }
                        2 | 3 if calls == batch.start + 2 => {
                            assert_eq!(args, ["cat-file", "--batch"]);
                            assert_eq!(
                                stdin,
                                format!("{}\n", ids[batch.clone()].join("\n")).as_bytes()
                            );
                            Ok((calls - 1, stream.to_vec()))
                        }
                        2 | 3 => {
                            assert_eq!(args, ["show", &format!("{commit}:{}", paths[single])]);
                            assert!(stdin.is_empty());
                            Ok((calls - 1, contents[single].clone()))
                        }
                        _ => panic!("unexpected read {calls}"),
                    }
                },
                str::to_owned,
            );
            assert_eq!(calls, expected_calls);
            result
        };
        let rows = read(&frames, 3).unwrap();
        assert_eq!(rows.len(), 3);
        for (i, row) in rows.iter().enumerate() {
            assert_eq!(row.path, paths[i]);
            assert_eq!(row.bytes, contents[i]);
        }
        let through_batch = batch.start + 2;
        assert_eq!(
            read(&frames[..frames.len() - 2], through_batch)
                .err()
                .as_deref(),
            Some("truncated batch blob")
        );
        frames.push(0);
        assert_eq!(
            read(&frames, through_batch).err().as_deref(),
            Some("trailing batch blob output")
        );
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn immutable_input_rejects_bad_budgets_before_metadata_and_noncanonical_lengths_before_data() {
    use chrono_harness::facts::acquire_immutable_input;
    let commit = "a".repeat(40);
    for limit in [0, 67108865] {
        let err = acquire_immutable_input(&commit, "one", limit, |_, _, _| {
            panic!("unexpected metadata read")
        })
        .unwrap_err();
        assert_eq!(err, "invalid immutable input limit");
    }
    let mut calls = 0;
    let err = acquire_immutable_input(&commit, "one", 1, |args, stdin, limit| {
        calls += 1;
        assert_eq!(args, ["cat-file", "--batch-check", "-z"]);
        assert_eq!(stdin, format!("{commit}:one\0").as_bytes());
        assert_eq!(limit, None);
        Ok(format!("{commit} blob 02\n").into_bytes())
    })
    .unwrap_err();
    assert_eq!(calls, 1);
    assert_eq!(err, "noncanonical immutable input length");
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

#[cfg(not(verus_keep_ghost))]
#[test]
fn registry_rejects_the_first_invalid_request_before_transport() {
    use chrono_harness::facts::acquire_registry_blobs;
    let commit = "b".repeat(40);
    for (oid, names, expected) in [
        (
            "0",
            ["x", "x", "../bad"],
            "expected full nonzero lowercase commit OID",
        ),
        (
            &commit,
            ["x", "../bad", "x"],
            "invalid relative path: \"../bad\"",
        ),
        (
            &commit,
            ["x", "x", "../bad"],
            "reader: duplicate registered blob path",
        ),
        (
            &commit,
            ["λ", "x", "λ"],
            "reader: duplicate registered blob path",
        ),
    ] {
        let result = acquire_registry_blobs(
            oid,
            &names.map(str::to_owned),
            273,
            |_, _| panic!("invalid request reached transport"),
            |e| format!("reader: {e}"),
        );
        assert_eq!(result.err().as_deref(), Some(expected));
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn registry_metadata_preserves_failure_order_and_stops_before_content() {
    use chrono_harness::facts::acquire_registry_blobs;
    let commit = "b".repeat(64);
    let oid = "c".repeat(64);
    let paths = ["one", "λ", "three"].map(str::to_owned);
    let input = format!("{commit}:one\n{commit}:λ\n{commit}:three\n");
    for (metadata, expected) in [
        (Err("transport".to_owned()), "transport"),
        (Ok(vec![255]), "reader: non UTF-8 batch metadata"),
        (
            Ok(b"bad".to_vec()),
            "reader: missing batch metadata terminator",
        ),
        (
            Ok(b"bad\n".to_vec()),
            "reader: batch metadata count mismatch",
        ),
        (
            Ok(b"bad\nbad\nbad\n\n".to_vec()),
            "reader: batch metadata count mismatch",
        ),
        (
            Ok(format!("{} blob 0\n{oid} blob x\nbad\n", "a".repeat(40)).into_bytes()),
            "reader: expected exact blob metadata",
        ),
        (
            Ok(format!("{oid} blob 0\n{oid} blob x\nbad\n").into_bytes()),
            "reader: invalid blob length",
        ),
        (
            Ok(format!("{oid} blob 0\n{oid} blob 10\n{oid} blob 01\n").into_bytes()),
            "reader: noncanonical blob metadata",
        ),
    ] {
        let mut once = Some(metadata);
        let result = acquire_registry_blobs(
            &commit,
            &paths,
            273,
            |args, stdin| {
                assert_eq!(args, ["cat-file", "--batch-check"]);
                assert_eq!(stdin, input.as_bytes());
                once.take().expect("extra request").map(|bytes| (7, bytes))
            },
            |e| format!("reader: {e}"),
        );
        assert!(once.is_none());
        assert_eq!(result.err().as_deref(), Some(expected));
    }
}
