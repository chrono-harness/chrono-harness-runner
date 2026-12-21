//! Independent expectations for read admission, failure priority and handoff.
#![allow(unexpected_cfgs)]
#[path = "../../runner/src/retained_artifacts/read_access.rs"]
mod access;
#[path = "support/retention_child.rs"]
mod child;
use access::*;
use vstd::{prelude::*, vpanic as panic};

verus! {

fn unknown_or_disposing_never_reads() {
    let none = if_enrolled(None::<u8>,
        |_:u8| -> Result<Option<u8>,String> requires false, { panic!() });
    let refused = read_time("disposing",|| -> Result<u64,String> requires false, { panic!() });
    let error = read_time("released",|| -> (v:Result<u64,String>)
        ensures v is Err && v->Err_0@ == "clock"@, { Err("clock".to_string()) });
    assert(none == Ok::<Option<u8>,String>(None));
    assert(refused is Err && error is Err && error->Err_0@ == "clock"@);
}

fn recovery_needs_a_consumer_a_birth_and_expiry() {
    let recovery = |g:u8,p:&str| -> (r:Result<u8,String>)
        requires g == 4 && p@ == "old"@, ensures r == Ok::<u8,String>(2), { Ok(2) };
    let ordinary = |g:u8,t:u64| -> (r:Result<u8,String>)
        requires g == 4 && t == 10, ensures r == Ok::<u8,String>(1), { Ok(1) };
    let expired = read_route(4u8,Some("old"),Some((Some(3),10)),10,recovery,
        |_:u8,_:u64| -> Result<u8,String> requires false, { panic!() });
    let missing = read_route(4u8,Some("old"),Some((None,9)),10,recovery,ordinary);
    let rollback = read_route(4u8,Some("old"),Some((Some(11),9)),10,recovery,ordinary);
    let early = read_route(4u8,Some("old"),Some((Some(3),11)),10,recovery,ordinary);
    let unowned = read_route(4u8,None,Some((Some(3),9)),10,recovery,ordinary);
    assert(expired == Ok::<u8,String>(2));
    assert(missing == Ok::<u8,String>(1) && rollback == missing && early == missing && unowned == missing);
}

fn gate_failure_wins_before_forwarding() {
    let validate = |g:u8| -> (v:Result<(),String>)
        ensures v is Err && v->Err_0@ == "gate"@, { Err("gate".to_string()) };
    let hold = |_:&u8| -> (v:Result<(),String>)
        ensures v is Err && v->Err_0@ == "forward"@, { Err("forward".to_string()) };
    let denied = guarded_lease(1u8,Err("denied".to_string()),"busy",
        || -> Result<Option<u8>,String> requires false, { panic!() },validate,hold);
    let busy = guarded_lease(1u8,Ok(()),"busy",
        || -> (v:Result<Option<u8>,String>) ensures v == Ok::<Option<u8>,String>(None), { Ok(None) },validate,hold);
    let lease = || -> (r:Result<Option<u8>,String>) ensures r == Ok::<Option<u8>,String>(Some(7)), { Ok(Some(7)) };
    let gate = guarded_lease(1u8,Ok(()),"busy",lease,validate,hold);
    let valid = |_:u8| -> (r:Result<(),String>) ensures r is Ok, { Ok(()) };
    let failed = guarded_lease(1u8,Ok(()),"busy",lease,valid,hold);
    let passed = guarded_lease(1u8,Ok(()),"busy",lease,valid,
        |_:&u8| -> (r:Result<(),String>) ensures r is Ok, { Ok(()) });
    assert(denied is Err && denied->Err_0@ == "denied"@);
    assert(busy is Err && busy->Err_0@ == "busy"@);
    assert(gate is Err && gate->Err_0@ == "gate"@);
    assert(failed is Err && failed->Err_0@ == "forward"@ && passed == Ok::<u8,String>(7));
}

fn collection_requires_a_completed_tree() {
    let publishing = member_phase("publishing");
    let sealing = member_phase("sealing");
    let released = member_phase("released");
    let disposing = member_phase("disposing");
    let untouched = || -> Result<u8,String> requires false, { panic!() };
    let absent = completed(publishing,untouched);
    let blocked = completed(disposing,untouched);
    assert(absent == Ok::<Option<u8>,String>(None) && blocked is Err);
    assert(sealing == Ok::<bool,String>(true) && released == sealing);
    let replaced = tree_identity("after","before");
    assert(replaced is Err);
}

fn sealed_members_are_checked_before_and_after_read() {
    let unused = || -> Option<u8> requires false, { panic!() };
    let validate = |_:u8| -> (v:Result<(),String>) ensures v is Ok, { Ok(()) };
    let unsealed = check_member(false,false,unused,validate);
    let dir = check_member(true,true,unused,validate);
    let missing = check_member(false,true,|| -> (r:Option<u8>) ensures r is None, { None },validate);
    assert(unsealed is Ok && dir is Err && missing is Err);
    let earlier = confirmed(Err::<u8,String>("read".to_string()),
        |_:&u8| -> Result<(),String> requires false, { panic!() });
    let replaced = confirmed(Ok(4u8),|v:&u8| -> (r:Result<(),String>)
        requires *v == 4, ensures r is Err && r->Err_0@ == "changed"@, { Err("changed".to_string()) });
    assert(earlier is Err && earlier->Err_0@ == "read"@);
    assert(replaced is Err && replaced->Err_0@ == "changed"@);
}

fn report_and_direct_reader_use_different_protection() {
    let same = active_scope(true,1);
    let dead = active_scope(false,0);
    let live = active_scope(false,1);
    assert(!same && !dead && live);
    let no_edge = |_:&str| -> Result<(),String> requires false, { panic!() };
    let no_fd = || -> Result<(),String> requires false, { panic!() };
    let foreign = forward_scope(false,true,true,None,"out",no_edge,no_fd);
    let skipped = forward_scope(true,false,false,Some("parent"),"out",no_edge,no_fd);
    let own = forward_scope(true,true,true,Some("out"),"out",no_edge,no_fd);
    let child = forward_scope(true,false,true,Some("parent"),"out",
        |p:&str| -> (r:Result<(),String>) requires p@ == "parent"@,
            ensures r is Err && r->Err_0@ == "edge"@, { Err("edge".to_string()) },no_fd);
    let direct = forward_scope(true,true,false,None,"out",no_edge,
        || -> (r:Result<(),String>) ensures r is Err && r->Err_0@ == "fd"@, { Err("fd".to_string()) });
    assert(foreign is Ok && skipped is Ok && own is Ok);
    assert(child is Err && child->Err_0@ == "edge"@ && direct is Err && direct->Err_0@ == "fd"@);
}

fn inherited_descriptors_require_exact_identity() {
    let ids = vec!["1:17".to_string(),"1:12".to_string()];
    let expected = child::inherited_capability(&ids,"1:12");
    let unrelated = child::inherited_capability(&ids,"1:1");
    assert(expected && !unrelated);
}

fn existing_capability_is_reused_at_capacity() {
    let unused = || -> Result<u8,String> requires false, { panic!() };
    let no_insert = |_:u8| -> () requires false, { panic!() };
    let same = reserve_capability(true,1,1,unused,no_insert);
    let full = reserve_capability(false,1,1,unused,no_insert);
    let failed = reserve_capability(false,0,1,|| -> (r:Result<u8,String>)
        ensures r is Err && r->Err_0@ == "duplicate"@, { Err("duplicate".to_string()) },|_:u8| {});
    assert(same is Ok && full is Err && failed is Err && failed->Err_0@ == "duplicate"@);
}

}
