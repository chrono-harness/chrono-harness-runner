//! Independent expectations for read admission, failure priority and handoff.
#![allow(unexpected_cfgs)]
#[path = "../../runner/src/retained_artifacts/read_access.rs"]
mod access;
#[path = "support/retention_child.rs"]
mod child;
use access::*;
use vstd::{prelude::*, vpanic as panic};

verus! {

fn handoff_keeps_the_consumed_identity_and_first_error() {
    let absent = handoff_input(None,
        |_:Member| -> Result<(),String> requires false, { panic!(); });
    assert(absent is Err && absent->Err_0@ == "consumer handoff input capability has no original"@);
    let result = handoff_input(Some("prepared"),
        |item:Member| -> (v:Result<(),String>)
            requires item == Member::Input("prepared"),
            ensures v is Err && v->Err_0@ == "lease"@,
        { Err("lease".to_string()) });
    assert(result is Err && result->Err_0@ == "lease"@);
    let kept = handoff_input(Some("second"),
        |item:Member| -> (v:Result<(),String>)
            requires item == Member::Input("second"),
            ensures v is Ok,
        { Ok(()) });
    assert(kept is Ok);
}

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

fn scope_registration_requires_the_exact_parent_and_resolved_root() {
    let missing = enter_scope(Err::<u8,String>("root".to_string()), ScopeOwner::Report(9u8),
        |_:u8,_:bool,_:Option<u8>| -> u8 requires false, { panic!() },
        |_:u8,_:&u8| -> Result<(),String> requires false, { panic!() });
    assert(missing is Err && missing->Err_0@ == "root"@);

    let caller = enter_scope(Ok(5u8), ScopeOwner::<u8>::Reader,
        |r:u8,keep:bool,parent:Option<u8>| -> (s:u8)
            requires r == 5 && keep && parent is None, ensures s == 7, { 7 },
        |_:u8,_:&u8| -> Result<(),String> requires false, { panic!() });
    assert(caller == Ok::<u8,String>(7));

    let read = enter_scope(Ok(6u8), ScopeOwner::Report(8u8),
        |r:u8,keep:bool,parent:Option<u8>| -> (s:u8)
            requires r == 6 && keep && parent == Some(8u8), ensures s == 10, { 10 },
        |p:u8,s:&u8| -> (v:Result<(),String>)
            requires p == 8, ensures v.is_ok() == (*s == 10),
            { if *s == 10 { Ok(()) } else { Err("wrong scope".to_string()) } });
    assert(read == Ok::<u8,String>(10));

    let output = enter_scope(Ok(3u8), ScopeOwner::Outputs(4u8),
        |r:u8,keep:bool,parent:Option<u8>| -> (s:u8)
            requires r == 3 && !keep && parent == Some(4u8), ensures s == 5, { 5 },
        |p:u8,s:&u8| -> (v:Result<(),String>)
            requires p == 4,
            ensures v is Err && (*s == 5 ==> v->Err_0@ == "lease"@),
            { Err("lease".to_string()) });
    assert(output is Err && output->Err_0@ == "lease"@);
}

fn scope_members_forward_only_the_covered_id() {
    let no_edge = |_:&str,_:&str| -> Result<(),String> requires false, { panic!() };
    let no_fd = || -> Result<(),String> requires false, { panic!() };
    let edge = |parent:&str,child:&str| -> (v:Result<(),String>)
        requires parent@ == "parent"@ && child@ == "child"@,
        ensures v is Err && v->Err_0@ == "dependency"@, { Err("dependency".to_string()) };
    let skipped = forward_member(true,false,Member::Input("child"),Some("parent"),no_edge,no_fd);
    let child = forward_member(true,false,Member::Output("child"),Some("parent"),edge,no_fd);
    let read = forward_member(true,true,Member::Input("child"),Some("parent"),edge,no_fd);
    let foreign = forward_member(false,true,Member::Output("child"),Some("parent"),no_edge,no_fd);
    let own = forward_member(true,false,Member::Output("parent"),Some("parent"),no_edge,no_fd);
    let direct = forward_member(true,true,Member::Input("child"),None,no_edge,
        || -> (v:Result<(),String>) ensures v is Err && v->Err_0@ == "capacity"@,
            { Err("capacity".to_string()) });
    assert(skipped is Ok && own is Ok && foreign is Ok);
    assert(read is Err && read->Err_0@ == "dependency"@);
    assert(child is Err && child->Err_0@ == "dependency"@);
    assert(direct is Err && direct->Err_0@ == "capacity"@);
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

fn frontier_counts_distinct_parents_and_the_current_output() {
    let exact = graph_room(1,2,4);
    let extra = graph_room(1,3,4);
    let huge = graph_room(1,usize::MAX,usize::MAX);
    let full = graph_room(4,0,4);
    assert(exact && !extra && !huge && !full);
    let failed = search(0u8,4,|_:u8| -> (r:Result<Visit<u8,u8>,String>)
        ensures r is Err && r->Err_0@ == "read failed"@, { Err("read failed".to_string()) });
    assert(failed is Err);
}

fn old_incoming_edges_are_not_authority() {
    let unused = |_:u8| -> Result<Visit<u8,u8>,String> requires false, { panic!(); };
    let stale = discover(4u8,true,false,"publishing",false,unused);
    let unsealed = discover(4u8,false,false,"released",false,unused);
    let wrong_phase = discover(4u8,true,true,"sealing",true,unused);
    assert(stale == Ok::<Visit<u8,u8>,String>(Visit::Skip(4)));
    assert(unsealed is Err && wrong_phase is Err);
    let direct = preferred(Some(7u8),Some(1u8));
    let next = preferred(None,Some(1u8));
    assert(direct == Some(7u8) && next == Some(1u8));
}

fn discovery_does_not_grant_a_lease_to_an_ancestor() {
    let row = Address { path:"a", physical:"i", lease:"p", lease_id:"v", window:None };
    let replaced = Address { path:"a", physical:"i", lease:"p", lease_id:"x", window:None };
    let no_lease = || -> Result<u8,String> requires false, { panic!(); };
    let old = original_lease(Some(9u8),"parent","leaf",&replaced,&row,no_lease);
    let bad = original_lease(None,"leaf","leaf",&replaced,&row,no_lease);
    let ok = original_lease(None,"leaf","leaf",&row,&row,
        || -> (out:Result<u8,String>) ensures out == Ok::<u8,String>(6), { Ok(6) });
    let physical = recovery_identity("new","old");
    assert(old == Ok::<Option<u8>,String>(Some(9)));
    assert(bad is Err && physical is Err && ok == Ok::<Option<u8>,String>(Some(6)));
}

fn direct_members_need_the_reverse_role() {
    let no_more = |_:u8| -> (u8,usize) requires false, { panic!(); };
    let no_check = |_:u8| -> Result<u8,String> requires false, { panic!(); };
    let one_way = owner_or_parents(5u8,true,false,no_more,no_check);
    let member = owner_or_parents(5u8,true,true,no_more,
        |s:u8| -> (out:Result<u8,String>) requires s == 5,
            ensures out is Err && out->Err_0@ == "path"@, { Err("path".to_string()) });
    let indirect = owner_or_parents(5u8,false,true,
        |s:u8| -> (out:(u8,usize)) requires s == 5, ensures out == (6u8,2usize), { (6,2) },no_check);
    assert(one_way is Err && one_way->Err_0@ == "existing consumer membership is not reciprocal"@);
    assert(member is Err && member->Err_0@ == "path"@);
    assert(indirect == Ok::<Visit<u8,u8>,String>(Visit::Expand(6,2)));
}

fn the_path_must_end_at_the_original() {
    let terminal = |_:&'static str| -> (r:Option<Option<&'static str>>)
        ensures r == Some(None::<&str>), { Some(None) };
    let direct = recovery_path("leaf","leaf",1,terminal);
    let wrong = recovery_path("owner","leaf",1,terminal);
    let no_slot = recovery_path("leaf","leaf",0,terminal);
    let missing = recovery_path("leaf","leaf",1,
        |_:&'static str| -> (r:Option<Option<&'static str>>) ensures r is None, { None });
    proof {
        assert forall|ids:Seq<&'static str>, member:&str|
            #[trigger] chain(ids,member,terminal) implies ids.len() == 1 by {
            if ids.len() > 1 {
                assert(terminal.ensures((ids[0],),Some(Some(ids[1]))));
            }
        }
    }
    assert(direct is Ok && direct->Ok_0.len() == 1);
    assert(wrong is Err && wrong->Err_0@ == "existing consumer reference path is incomplete"@);
    assert(missing is Err && no_slot is Err);
    assert(no_slot->Err_0@ == "existing consumer path exceeds related retention graph capacity"@);
}

fn changed_lifetime_only_matters_at_the_locked_original() {
    let prior = Address { path:"p", physical:"i", lease:"m", lease_id:"l", window:Some((Some(1),2)) };
    let later = Address { path:"p", physical:"i", lease:"m", lease_id:"l", window:Some((Some(1),3)) };
    let lost = Address { path:"p", physical:"i", lease:"m", lease_id:"l", window:Some((None,2)) };
    let initial = matches_address(&prior,&later,false);
    let missing_birth = matches_address(&prior,&lost,true);
    let leaf = recheck_row("released",true,false,Some(true),None,"leaf","leaf",&later,&prior);
    let ancestor = recheck_row("released",true,true,None,Some(true),"root","leaf",&later,&prior);
    let direct = recheck_row("released",true,true,None,None,"leaf","leaf",&prior,&prior);
    assert(initial && !missing_birth && direct is Ok && ancestor is Ok);
    assert(leaf is Err && leaf->Err_0@ == "existing consumer original address or lifetime changed"@);
}

fn locked_policy_seal_membership_and_edges_fail_in_order() {
    let row = Address { path:"p", physical:"i", lease:"m", lease_id:"l", window:None };
    let policy = recovery_output("old","new",None::<u8>);
    let absent = recovery_output("old","old",None::<u8>);
    let phase = recheck_row("released",false,false,None,Some(false),"a","b",&row,&row);
    let role = recheck_row("released",true,false,None,Some(false),"a","b",&row,&row);
    let parent = recheck_row("released",true,false,Some(false),Some(true),"a","b",&row,&row);
    let child = recheck_row("released",true,true,Some(true),Some(false),"a","b",&row,&row);
    assert(policy is Err && policy->Err_0@ == "retention policy migration required; original record preserved"@);
    assert(absent is Err && absent->Err_0@ == "existing consumer original unavailable"@);
    assert(phase is Err && phase->Err_0@ == "existing consumer original is not a sealed released output"@);
    assert(role is Err && role->Err_0@ == "existing consumer membership is not reciprocal"@);
    assert(parent is Err && child is Err && parent->Err_0@ == "existing consumer reference path changed"@);
}

fn locked_reads_cannot_skip_a_failed_middle_row() {
    let ids = vec!["root","middle","leaf"];
    let read = |p:Option<&str>, id:&str, c:Option<&str>| -> (r:Result<(),String>)
        ensures if id@ == "middle"@ && p is Some && p->Some_0@ == "root"@
            && c is Some && c->Some_0@ == "leaf"@ {
            r is Err && r->Err_0@ == "middle failed"@
        } else { r is Ok },
    {
        if let (Some(a),Some(b)) = (p,c) {
            if id == "middle" && a == "root" && b == "leaf" { return Err("middle failed".to_string()); }
        }
        Ok(())
    };
    let gone = recheck_path(false,&ids,read);
    let error = recheck_path(true,&ids,read);
    assert(gone is Err && gone->Err_0@ == "existing consumer membership changed"@);
    proof {
        if error is Ok {
            assert(read.ensures(neighbors(ids@,1),Ok(())));
        } else {
            let index = choose|i:int| 0 <= i < ids.len()
                && read.ensures(#[trigger] neighbors(ids@,i),Err(error->Err_0));
            assert(index == 0 || index == 1 || index == 2);
        }
    }
    assert(error is Err && error->Err_0@ == "middle failed"@);
}

fn recovery_stops_before_owner_or_descriptor_handoff() {
    let no_owner = || -> Result<(),String> requires false, { panic!(); };
    let owner = || -> (r:Result<(),String>) ensures r is Ok, { Ok(()) };
    let descriptor = |_:&u8| -> (r:Result<(),String>) ensures r is Ok, { Ok(()) };
    let bad = finish_recovery(Err("path".to_string()),no_owner,Some(5u8),descriptor);
    let stale = finish_recovery(Ok(()),|| -> (r:Result<(),String>)
        ensures r is Err && r->Err_0@ == "owner"@, { Err("owner".to_string()) },None,descriptor);
    let absent = finish_recovery(Ok(()),owner,None,descriptor);
    let busy = finish_recovery(Ok(()),owner,Some(5u8),|v:&u8| -> (r:Result<(),String>)
        requires *v == 5, ensures r is Err && r->Err_0@ == "lease"@, { Err("lease".to_string()) });
    let granted = finish_recovery(Ok(()),owner,Some(5u8),descriptor);
    assert(bad is Err && bad->Err_0@ == "path"@ && stale is Err && stale->Err_0@ == "owner"@);
    assert(absent is Err && busy is Err && busy->Err_0@ == "lease"@);
    assert(granted == Ok::<u8,String>(5));
}

}
