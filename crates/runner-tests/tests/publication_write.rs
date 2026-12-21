#![allow(unexpected_cfgs)]
#[path = "../../runner/src/retained_artifacts/publication_write.rs"]
mod policy;

use policy::*;
use vstd::{prelude::*, vpanic as panic};

verus! {

fn overflow_precedes_lease_and_capacity_is_inclusive() {
    let overflow = charge(u64::MAX,1,0,1,u64::MAX,
        || -> Result<(),String> requires false, { panic!(); });
    assert(overflow is Err && overflow->Err_0@ == "output byte overflow"@);
    let ok = || -> (o:Result<(),String>) ensures o is Ok, { Ok(()) };
    let last = charge(60,4,1,2,64,ok);
    let bytes = charge(60,5,2,2,64,ok);
    let nodes = charge(64,0,2,2,64,ok);
    assert(last == Ok::<(u64,usize),String>((64u64,2usize)));
    assert(bytes is Err && bytes->Err_0@ == "output byte capacity exceeded before writing"@);
    assert(nodes is Err && nodes->Err_0@ == "output node capacity exceeded before writing"@);
    let lost = checked_length(Err("lease".to_string()),65,64);
    assert(lost is Err && lost->Err_0@ == "lease"@);
}

fn target_requires_exact_name_or_a_descendant_of_a_tree() {
    let owner = [97u8,98u8];
    let child = [97u8,98u8,47u8,99u8];
    let other = [97u8,98u8,99u8,47u8];
    let short = [97u8];
    let exact = inside(false,&owner,&owner);
    let nested = inside(true,&owner,&child);
    let leaf = inside(false,&owner,&child);
    let prefix = inside(true,&owner,&other);
    let parent = inside(true,&owner,&short);
    assert(child@.take(2) =~= owner@);
    assert(exact && nested && !leaf && !prefix && !parent);
    let changed = destination(false,"slot","slot",
        || -> (r:Result<bool,String>) ensures r == Ok::<bool,String>(false), { Ok(false) },
        || -> Result<(),String> requires false, { panic!(); });
    assert(changed is Err && changed->Err_0@ == "publication output identity changed"@);
}

fn denied_budget_never_resolves_a_path() {
    let denied = authorize(Err("full".to_string()),
        || -> Result<bool,String> requires false, { panic!(); },
        |_: (u64,usize)| -> Result<u8,String> requires false, { panic!(); });
    assert(denied is Err && denied->Err_0@ == "full"@);
    let unready = authorize(Ok((4u64,2usize)),
        || -> (r:Result<bool,String>) ensures r == Ok::<bool,String>(false), { Ok(false) },
        |_: (u64,usize)| -> Result<(),String> requires false, { panic!(); });
    assert(unready is Err && unready->Err_0@ == "output is not materialized"@);
}

fn short_copy_never_reads_an_extra_byte() {
    let short = exact_copy(Ok(3),4, || -> Result<usize,String> requires false, { panic!(); });
    let long = exact_copy(Ok(4),4, || -> (r:Result<usize,String>)
        ensures r == Ok::<usize,String>(1usize), { Ok(1) });
    let exact = exact_copy(Ok(4),4, || -> (r:Result<usize,String>)
        ensures r == Ok::<usize,String>(0usize), { Ok(0) });
    assert(short is Err && long is Err && exact is Ok);
    let bad = regular(false,true, || -> Result<(),String> requires false, { panic!(); });
    assert(bad is Err && bad->Err_0@ == "hard-link input must be a physical regular file"@);
}

fn directory_creation_requires_absence_and_a_valid_parent() {
    let never = || -> Result<(),String> requires false, { panic!(); };
    let existing = ensure_directory(Ok(true),never);
    let occupied = ensure_directory(Ok(false),never);
    let unreadable = ensure_directory(Err((false,"denied".to_string())),never);
    assert(existing is Ok && occupied is Err);
    assert(unreadable is Err && unreadable->Err_0@ == "denied"@);
    let denied = create_after_parent(Err("parent".to_string()),
        || -> Result<u8,String> requires false, { panic!(); },
        |_:u8| -> (r:Result<(),String>) ensures r is Ok, { Ok(()) });
    assert(denied is Err && denied->Err_0@ == "parent"@);
}

fn failed_writes_and_permissions_do_not_report_synced_output() {
    let failure = write_reserved(Ok(1u8),
        |p:u8| -> (r:Result<u8,String>) requires p == 1, ensures r == Ok::<u8,String>(p), { Ok(p) },
        |_:u8| -> (r:Result<u8,String>) ensures r is Err && r->Err_0@ == "write"@,
            { Err("write".to_string()) },
        |_:u8| -> Result<(),String> requires false, { panic!(); });
    assert(failure is Err && failure->Err_0@ == "write"@);
    let permissions = sync_after(Err("mode".to_string()),
        || -> Result<(),String> requires false, { panic!(); });
    assert(permissions is Err && permissions->Err_0@ == "mode"@);
}

fn adopted_writes_never_fall_back_after_a_refusal() {
    let denied = adopted(Some(5u8),
        |p:u8| -> (r:Result<(),String>) requires p == 5, ensures r is Err, { Err("quota".to_string()) },
        || -> Result<(),String> requires false, { panic!(); });
    let legacy = adopted(None,
        |_:u8| -> Result<(),String> requires false, { panic!(); },
        || -> (r:Result<(),String>) ensures r is Ok, { Ok(()) });
    assert(denied is Err && legacy is Ok);
}

fn consumer_snapshot_requires_a_live_lease() {
    let denied = transfer(Err("lost".to_string()),
        || -> u8 requires false, { panic!(); },
        |_:&u8| -> Result<(),String> { Ok(()) });
    let live = transfer(Ok(()), || -> (n:u8) ensures n == 8, { 8 },
        |n:&u8| -> (r:Result<(),String>) requires *n == 8, ensures r is Ok, { Ok(()) });
    assert(denied is Err && denied->Err_0@ == "lost"@ && live == Ok::<u8,String>(8u8));
}

fn completion_modes_preserve_consumer_and_do_not_shorten_diagnostics() {
    let normal = completion(Finish::Ordinary,4,9);
    let diagnostic = completion(Finish::Diagnostic,4,9);
    let longer = completion(Finish::Diagnostic,12,9);
    let sealed = completion(Finish::Sealed,4,9);
    let release = completion(Finish::Release("consumer"),4,9);
    assert(normal == (4u64,None::<&str>,false) && diagnostic.0 == 9 && longer.0 == 12);
    assert(sealed == (4u64,None::<&str>,true) && release == (4u64,Some("consumer"),false));
    let before = deadline(99,100);
    let equal = deadline(100,100);
    assert(!before && equal);
}

fn handoff_preserves_accounting_errors() {
    let denied = handoff(1u8,Err("remember".to_string()),
        |_:&u8| -> Result<(u64,usize),String> requires false, { panic!(); },
        |_:u8| -> u8 requires false, { panic!(); }, |_:u8| {});
    let failed = handoff(2u8,Ok(()),
        |p:&u8| -> (r:Result<(u64,usize),String>) requires *p == 2,
            ensures r is Err && r->Err_0@ == "account"@, { Err("account".to_string()) },
        |_:u8| -> u8 requires false, { panic!(); }, |_:u8| {});
    let success = handoff(3u8,Ok(()),
        |p:&u8| -> (r:Result<(u64,usize),String>) requires *p == 3, ensures r is Ok,
            { Ok((4,1)) },
        |p:u8| -> (r:u8) requires p == 3, ensures r == 9, { 9 },
        |root:u8| requires root == 9, {});
    assert(success is Ok);
    assert(denied is Err && denied->Err_0@ == "remember"@);
    assert(failed is Err && failed->Err_0@ == "account"@);
}
}
