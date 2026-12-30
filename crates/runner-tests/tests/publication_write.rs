#![allow(unexpected_cfgs)]
#[path = "../../runner/src/retained_artifacts/publication_write.rs"]
mod policy;

use policy::*;
use vstd::{prelude::*, vpanic as panic};

verus! {

fn reuse_needs_a_live_identity_and_preserves_the_protection_error(prefix:&str,id:&str) {
    let never = |_:String| -> Result<(),String> requires false, { panic!(); };
    let unavailable = protect_reuse(Err("stale".to_string()),None,never);
    let legacy = protect_reuse(Ok(None),Some(prefix),never);
    let independent = protect_reuse(Ok(Some(id.to_string())),None,never);
    let denied = protect_reuse(Ok(Some(id.to_string())),Some(prefix),
        |name:String| -> (r:Result<(),String>)
            requires name@ == prefix@ + ":"@ + id@,
            ensures r is Err && r->Err_0@ == "busy"@,
        { Err("busy".to_string()) });
    let kept = protect_reuse(Ok(Some(id.to_string())),Some(prefix),
        |name:String| -> (r:Result<(),String>)
            requires name@ == prefix@ + ":"@ + id@,
            ensures r is Ok,
        { Ok(()) });
    assert(unavailable is Err && unavailable->Err_0@ == "stale"@);
    assert(legacy is Ok && independent is Ok && kept is Ok);
    assert(denied is Err && denied->Err_0@ == "busy"@);
}

fn failure_prevents_completion_and_the_first_error_survives() {
    let never = || -> Result<(),String> requires false, { panic!(); };
    let done = || -> (r:Result<(),String>) ensures r is Ok, { Ok(()) };
    let full = || -> (r:Result<(),String>) ensures r is Err && r->Err_0@ == "disk"@,
        { Err("disk".to_string()) };
    let failed = || -> (r:Result<(),String>) ensures r is Err && r->Err_0@ == "save"@,
        { Err("save".to_string()) };
    let write = finish_original(Err("copy".to_string()),never,never);
    let sync = finish_original(Ok(()),full,never);
    let accounting = finish_original(Ok(()),done,failed);
    let success = finish_original(Ok(()),done,done);
    assert(write is Err && write->Err_0@ == "copy"@);
    assert(sync is Err && sync->Err_0@ == "disk"@);
    assert(accounting is Err && accounting->Err_0@ == "save"@);
    assert(success is Ok);
}

fn creation_returns_only_the_bound_lease(token:u64) {
    let never = || -> Result<Option<u64>,String> requires false, { panic!(); };
    let no_save = |_:&u64| -> Result<(),String> requires false, { panic!(); };
    let unavailable = || -> (r:Result<Option<u64>,String>) ensures r is Err && r->Err_0@ == "open"@,
        { Err("open".to_string()) };
    let busy = || -> (r:Result<Option<u64>,String>) ensures r == Ok::<Option<u64>,String>(None),
        { Ok(None) };
    let lock = || -> (r:Result<Option<u64>,String>) ensures r == Ok::<Option<u64>,String>(Some(token)),
        { Ok(Some(token)) };
    let denied = |id:&u64| -> (r:Result<(),String>) requires *id == token,
        ensures r is Err && r->Err_0@ == "bind"@, { Err("bind".to_string()) };
    let persist = |id:&u64| -> (r:Result<(),String>) requires *id == token,
        ensures r is Ok, { Ok(()) };
    let intent = acquire_creation(Err("intent".to_string()),never,no_save);
    let failed = acquire_creation(Ok(()),unavailable,no_save);
    let taken = acquire_creation(Ok(()),busy,no_save);
    let lost = acquire_creation(Ok(()),lock,denied);
    let durable = acquire_creation(Ok(()),lock,persist);
    assert(intent is Err && intent->Err_0@ == "intent"@);
    assert(failed is Err && failed->Err_0@ == "open"@);
    assert(taken is Err && taken->Err_0@ == "output publication busy"@);
    assert(lost is Err && lost->Err_0@ == "bind"@);
    assert(durable == Ok::<u64,String>(token));
}

fn metadata_limit_precedes_encoding_and_exact_identity_precedes_overlap(
    state:&[u8], path:&[u8], large:&[u8], child:&[u8], sibling:&[u8])
    requires state.len() > 0, path.len() == 4096, large.len() == 4097,
        path@[0] != state@[0],
        child@ == state@ + seq![b'/', b'x'],
        sibling@ == state@ + seq![b'x'],
{
    let never = || -> Result<usize,String> requires false, { panic!(); };
    let exact = || -> (r:Result<usize,String>) ensures r == Ok::<usize,String>(16384), { Ok(16384) };
    let over = || -> (r:Result<usize,String>) ensures r == Ok::<usize,String>(16385), { Ok(16385) };
    let bad = || -> (r:Result<usize,String>) ensures r is Err && r->Err_0@ == "encode"@,
        { Err("encode".to_string()) };
    assert(child@.take(state.len() as int) =~= state@);
    assert(sibling@.take(state.len() as int) =~= state@);
    assert(path@ != state@);
    if state.len() < path.len() { assert(path@.take(state.len() as int) != state@); }
    let root = reservation_metadata(state,state,never);
    let nested = reservation_metadata(state,child,never);
    let huge = reservation_metadata(state,large,never);
    let last = reservation_metadata(state,path,exact);
    let excess = reservation_metadata(state,path,over);
    let failed = reservation_metadata(state,path,bad);
    assert(root is Err && root->Err_0@ == "retention metadata is never a producer output"@);
    assert(nested is Err && nested->Err_0@ == root->Err_0@);
    assert(huge is Err && last is Ok);
    assert(excess is Err && excess->Err_0@ == "output identity/outcome metadata bound"@);
    assert(failed is Err && failed->Err_0@ == "encode"@);
    let parent = reservation_conflict(state,child);
    let descendant = reservation_conflict(child,state);
    let equal = reservation_conflict(state,state);
    let adjacent = reservation_conflict(state,sibling);
    let reverse = reservation_conflict(sibling,state);
    assert(parent && descendant && equal && !adjacent && !reverse);
}

fn filesystem_extent_is_exact_or_is_not_requested(n:u64)
    requires 0 < n <= i64::MAX,
{
    let never = |_:i64| -> Result<(),String> requires false, { panic!(); };
    let ok = |size:i64| -> (r:Result<(),String>) requires size == n, ensures r is Ok, { Ok(()) };
    let fail = |size:i64| -> (r:Result<(),String>) requires size == i64::MAX,
        ensures r is Err && r->Err_0@ == "allocate"@, { Err("allocate".to_string()) };
    let zero = reserve_extent(0,never);
    let positive = reserve_extent(n,ok);
    let last = reserve_extent(i64::MAX as u64,fail);
    let first_bad = reserve_extent(i64::MAX as u64 + 1,never);
    let max = reserve_extent(u64::MAX,never);
    assert(zero is Ok && positive is Ok && last is Err && last->Err_0@ == "allocate"@);
    assert(first_bad is Err && first_bad->Err_0@ == "original length exceeds filesystem offset range"@);
    assert(max is Err && max->Err_0@ == first_bad->Err_0@);
}

fn cloned_content_skips_all_writes_and_allocation_failure_blocks_the_writer() {
    let no_reserve = |_:&u8| -> Result<(),String> requires false, { panic!(); };
    let no_write = |_:u8| -> Result<(),String> requires false, { panic!(); };
    let full = |f:&u8| -> (r:Result<(),String>) requires *f == 9,
        ensures r is Err && r->Err_0@ == "full"@, { Err("full".to_string()) };
    let ok = |f:&u8| -> (r:Result<(),String>) requires *f == 9, ensures r is Ok, { Ok(()) };
    let copy = |f:u8| -> (r:Result<(),String>) requires f == 9,
        ensures r is Ok, { Ok(()) };
    let error = |_:u8| -> (r:Result<(),String>) ensures r is Err && r->Err_0@ == "write"@,
        { Err("write".to_string()) };
    let cloned = fill_original(9u8,true,no_reserve,no_write);
    let refused = fill_original(9u8,false,full,no_write);
    let copied = fill_original(9u8,false,ok,copy);
    let failed = fill_original(9u8,false,ok,error);
    assert(cloned is Ok && copied is Ok);
    assert(refused is Err && refused->Err_0@ == "full"@);
    assert(failed is Err && failed->Err_0@ == "write"@);
}

fn digest_length_and_end_of_input_are_independent(good:&str, wrong:&str)
    requires good@ != wrong@,
{
    let never = || -> Result<usize,String> requires false, { panic!(); };
    let done = || -> (r:Result<usize,String>) ensures r == Ok::<usize,String>(0), { Ok(0) };
    let more = || -> (r:Result<usize,String>) ensures r == Ok::<usize,String>(1), { Ok(1) };
    let io = || -> (r:Result<usize,String>) ensures r is Err && r->Err_0@ == "read"@,
        { Err("read".to_string()) };
    let a = original_content(good,1,good,1,done);
    let b = original_content(good,1,good,1,more);
    let c = original_content(good,1,good,1,io);
    let d = original_content(wrong,1,good,1,never);
    let e = original_content(good,0,good,1,never);
    assert(a is Ok && b is Err && d is Err && e is Err);
    assert(c is Err && c->Err_0@ == "read"@);
    let same = reuse_original(good,1,good,1);
    let mismatch = reuse_original(wrong,1,good,1);
    let short = reuse_original(good,0,good,1);
    assert(same is Ok && mismatch is Err && short is Err);
    let source = original_source(true,0,0);
    let nonfile = original_source(false,0,0);
    let bad_size = original_source(true,0,1);
    assert(source is Ok && nonfile is Err && bad_size is Err);
    let success = report_consumer(true);
    let failure = report_consumer(false);
    assert(success@ == "publication-recheck"@ && failure@ == "report-recheck"@);
}

fn snapshot_fallback_preserves_unknown_and_storage_errors() {
    let codes = [18i32,95,38,25,95];
    let absent = copy_instead(None,codes,true,22);
    let full = copy_instead(Some(28),codes,true,22);
    let invalid = copy_instead(Some(22),codes,false,22);
    let unsupported = copy_instead(Some(22),codes,true,22);
    let cross_volume = copy_instead(Some(18),codes,false,22);
    let alias = copy_instead(Some(95),codes,true,22);
    let distinct = copy_instead(Some(102),[18,45,78,25,102],false,22);
    assert(!absent && !full && !invalid);
    assert(unsupported && cross_volume && alias && distinct);
}

fn snapshot_rechecks_the_observed_bytes(good:&str, wrong:&str)
    requires good@ != wrong@,
{
    let never = || -> Result<(String,u64),String> requires false, { panic!(); };
    let ok = || -> (r:Result<(String,u64),String>) ensures r is Ok
        && r->Ok_0.0@ == good@ && r->Ok_0.1 == 5, { Ok((good.to_string(),5)) };
    let failed = || -> (r:Result<(String,u64),String>) ensures r is Err && r->Err_0@ == "hash"@,
        { Err("hash".to_string()) };
    let size = snapshot_content(5,6,good,never);
    let mismatch = snapshot_content(5,5,wrong,ok);
    let short = snapshot_content(6,6,good,ok);
    let exact = snapshot_content(5,5,good,ok);
    let error = snapshot_content(5,5,good,failed);
    assert(size is Err && mismatch is Err && short is Err && exact is Ok);
    assert(error is Err && error->Err_0@ == "hash"@);
}

fn only_a_missing_destination_can_enter_stage_recovery(old:&str, new:&str)
    requires old@ != new@,
{
    let replaced = creation_parent(new,old);
    let original = creation_parent(old,old);
    assert(original is Ok && replaced is Err && replaced->Err_0@ ==
        "creation parent identity changed; preserve output"@);
    let no_file = |_:u8| -> Result<(),String> requires false, { panic!(); };
    let no_fallback = || -> Result<(),String> requires false, { panic!(); };
    let ready = |id:u8| -> (r:Result<(),String>) requires id == 4, ensures r is Ok, { Ok(()) };
    let cleanup = || -> (r:Result<(),String>) ensures r is Err && r->Err_0@ == "staged"@,
        { Err("staged".to_string()) };
    let present = at_destination(Ok(Some(4u8)),ready,no_fallback);
    let denied = at_destination(Err("io".to_string()),no_file,no_fallback);
    let missing = at_destination(Ok(None),no_file,cleanup);
    assert(present is Ok && denied is Err && denied->Err_0@ == "io"@);
    assert(missing is Err && missing->Err_0@ == "staged"@);
}

fn failed_recovery_preserves_the_entire_creation(token:u64) {
    let mut value = 7u8;
    let mut phase = "creating".to_string();
    let mut intent = Some(token);
    let never = |_:&u8| -> u8 requires false, { panic!(); };
    let failed = finish_creation(Err("cleanup".to_string()),&mut value,&mut phase,&mut intent,never);
    assert(failed is Err && failed->Err_0@ == "cleanup"@);
    assert(value == 7 && phase@ == "creating"@ && intent == Some(token));
    let record = |old:&u8| -> (v:u8) requires *old == 7, ensures v == 8, { *old + 1 };
    let ok = finish_creation(Ok(()),&mut value,&mut phase,&mut intent,record);
    assert(ok is Ok && value == 8 && phase@ == "sealing"@ && intent is None);
}

fn handoff_claim_must_be_single_listed_and_identical<'a>(claim:&'a [&'a str],name:&'a str, other:&'a str)
    requires claim.len() == 1, claim@[0] == name, name@ != other@,
{
    let path = |s:&&'a str| -> (p:&'a str) ensures p == *s, { *s };
    let yes = |p:&str| -> (ok:bool) requires p@ == name@, ensures ok, { true };
    let no = |_:&str| -> (ok:bool) ensures !ok, { false };
    let exact = report_input(claim,path,yes,Some(name));
    let mismatch = report_input(claim,path,yes,Some(other));
    let unlisted = report_input(claim,path,no,Some(name));
    let missing = report_input(claim,path,yes,None);
    assert(exact is Ok && mismatch is Err && unlisted is Err && missing is Err);
    let skip = |_:&u8| -> &'a str requires false, { panic!(); };
    let uncalled = |_:&str| -> bool requires false, { panic!(); };
    let none = report_input(&[],skip,uncalled,None);
    let multiple = report_input(&[1u8,2u8],skip,uncalled,Some(name));
    assert(none is Err && multiple is Err);
}

fn creation_admission_rejects_zero_excess_and_unbounded_batches() {
    let zero = reservation_limit(Some(0u64),9);
    let empty = reservation_limit(None,0);
    let over = reservation_limit(Some(10u64),9);
    let default = reservation_limit(None,9);
    let requested = reservation_limit(Some(4u64),9);
    let last = reservation_limit(Some(9u64),9);
    assert(zero is Err && empty is Err && over is Err);
    assert(default == Ok::<u64,String>(9) && last == default && requested == Ok::<u64,String>(4));
    let missing = batch_window(None);
    let present = batch_window(Some(1u64));
    assert(missing is Err && present is Ok);
}

fn only_unused_roles_enter_the_last_slot() {
    let skip = || -> bool requires false, { panic!(); };
    let vacant = || -> (b:bool) ensures !b, { false };
    let occupied = || -> (b:bool) ensures b, { true };
    let empty = admit_creation_root(0,skip,0,1);
    let over = admit_creation_root(257,skip,0,1);
    let full = admit_creation_root(1,vacant,1,1);
    let taken = admit_creation_root(256,occupied,0,1);
    let last = admit_creation_root(256,vacant,0,1);
    assert(empty is Err && over is Err && full is Err && taken is Err && last is Ok);
}

fn supplied_names_are_preserved_at_the_registration_limits(prefix:&str, owner:&str)
    requires prefix.len() == 210, owner.len() == 256,
{
    proof {
        reveal_strlit("");
        reveal_strlit(" ");
        vstd::string::is_ascii_spec_bytes("");
        vstd::string::is_ascii_spec_bytes(" ");
    }
    let valid = creation_prefix(prefix,false);
    let reference = owner_reference(owner);
    assert(valid == Ok::<&str,String>(prefix));
    assert(reference == Ok::<&str,String>(owner));
    let blank = creation_prefix(" ",true);
    let too_long = creation_prefix(owner,false);
    let empty = owner_reference("");
    assert(blank is Err && too_long is Err && empty is Err);
    let literal = owner_reference(" ");
    assert(literal is Ok && literal->Ok_0@ == " "@);
}

fn oversized_names_never_bind(owner:&str)
    requires owner.len() > 256,
{
    let long = owner_reference(owner);
    assert(long is Err && long->Err_0@ == "invalid original owner reference"@);
    let bad = creation_prefix(owner,false);
    assert(bad is Err && bad->Err_0@ == "invalid bounded creation consumer prefix"@);
}

fn only_lifecycle_outputs_enter_recovery_and_only_callers_get_ids() {
    let roots = creation_roots("lifecycle-original","report");
    let ordinary = creation_roots("check-original","report");
    assert(roots.len() == 1 && roots@[0]@ == "recovery:"@ + "report"@);
    assert(ordinary.len() == 0);
    let named = creation_consumer(Some("caller"),"42");
    let none = creation_consumer(None,"42");
    assert(named is Some && named->Some_0@ == "caller"@ + ":"@ + "42"@);
    assert(none is None);
}

fn consumer_name_is_decided_before_persistence(exact:&str, over:&str)
    requires exact.len() == 247, over.len() == 248,
{
    let never = || -> Result<u8,String> requires false, { panic!(); };
    let stored = || -> (r:Result<u8,String>) ensures r == Ok::<u8,String>(7),
        { Ok(7) };
    let failed = || -> (r:Result<u8,String>) ensures r is Err && r->Err_0@ == "save"@,
        { Err("save".to_string()) };
    let rejected = save_creation(Some(over),never);
    let limit = save_creation(Some(exact),stored);
    let anonymous = save_creation(None,stored);
    let error = save_creation(Some(exact),failed);
    assert(rejected is Err && rejected->Err_0@ == "invalid retention consumer identity"@);
    assert(limit == Ok::<u8,String>(7) && anonymous == limit);
    assert(error is Err && error->Err_0@ == "save"@);
}

fn materialization_locks_only_the_claimed_roles() {
    let ordinary = creation_roles(None,None);
    let consumer = creation_roles(Some("consumer:x"),None);
    let owner = creation_roles(None,Some("owner"));
    let both = creation_roles(Some("consumer:x"),Some("owner"));
    assert(ordinary.len() == 0);
    assert(consumer.len() == 1 && consumer@[0]@ == "consumer:x"@);
    assert(owner.len() == 1 && owner@[0]@ == "owner"@);
    assert(both.len() == 2 && both@[0]@ == "consumer:x"@ && both@[1]@ == "owner"@);
}

fn no_destination_reuse_without_a_known_matching_identity() {
    let never = || -> Result<bool,String> requires false, { panic!(); };
    let yes = || -> (r:Result<bool,String>) ensures r == Ok::<bool,String>(true), { Ok(true) };
    let no = || -> (r:Result<bool,String>) ensures r == Ok::<bool,String>(false), { Ok(false) };
    let error = || -> (r:Result<bool,String>) ensures r is Err && r->Err_0@ == "stat"@,
        { Err("stat".to_string()) };
    let unbound = creation_destination(false,never);
    let replaced = creation_destination(true,no);
    let same = creation_destination(true,yes);
    let failed = creation_destination(true,error);
    assert(unbound is Err && replaced is Err && unbound->Err_0@ == replaced->Err_0@);
    assert(same is Ok && failed is Err && failed->Err_0@ == "stat"@);
}

fn stage_type_and_emptiness_precede_identity() {
    let never = || -> Result<bool,String> requires false, { panic!(); };
    let yes = || -> (r:Result<bool,String>) ensures r == Ok::<bool,String>(true), { Ok(true) };
    let no = || -> (r:Result<bool,String>) ensures r == Ok::<bool,String>(false), { Ok(false) };
    let error = || -> (r:Result<bool,String>) ensures r is Err && r->Err_0@ == "io"@,
        { Err("io".to_string()) };
    let file = empty_stage(false,false,true,0,never);
    let bytes = empty_stage(false,false,true,1,never);
    let special = empty_stage(false,false,false,0,never);
    let wrong_file = empty_stage(true,false,true,0,never);
    let wrong_dir = empty_stage(false,true,false,0,never);
    let dir = empty_stage(true,true,false,512,yes);
    let entries = empty_stage(true,true,false,0,no);
    let unreadable = empty_stage(true,true,false,0,error);
    assert(special == Ok::<bool,String>(false) && wrong_file == special && wrong_dir == special);
    let free = creation_stage(file,false,never);
    let reused = creation_stage(dir,true,yes);
    let content = creation_stage(bytes,true,never);
    let nonempty = creation_stage(entries,false,never);
    let changed = creation_stage(Ok(true),true,no);
    let read_error = creation_stage(unreadable,true,never);
    let stat_error = creation_stage(Ok(true),true,error);
    assert(free is Ok && reused is Ok);
    assert(content is Err && nonempty is Err && changed is Err);
    assert(read_error is Err && read_error->Err_0@ == "io"@);
    assert(stat_error is Err && stat_error->Err_0@ == "io"@);
}

fn only_unfinished_directories_can_be_resumed() {
    let single = vec!["one".to_string()];
    let many = vec!["one".to_string(),"two".to_string()];
    let exact = recovery_id(&single,true);
    let duplicate = recovery_id(&many,true);
    let empty = recovery_id(&[],false);
    assert(exact is Ok && exact->Ok_0@ == "one"@);
    assert(duplicate is Err && duplicate->Err_0@ == "creation recovery requires exactly one original"@);
    assert(empty is Err && empty->Err_0@ == "expected one rooted original"@);
    let leased = resumable_directory(true,true,"creating");
    let before_lease = resumable_directory(true,true,"reserving");
    let file = resumable_directory(false,true,"creating");
    let missing = resumable_directory(true,false,"reserving");
    let published = resumable_directory(true,true,"publishing");
    let other = resumable_directory(true,true," creating");
    assert(leased is Ok && before_lease is Ok);
    assert(file is Err && missing is Err && published is Err && other is Err);
}

fn neither_address_part_can_supply_a_parent() {
    let head = address_parts(&[b'a',b'/'],&[]);
    let tail = address_parts(&[],&[b'/',b'b']);
    let flat = address_parts(&[b'a',b'-'],&[b'.',b'b']);
    let plain = address_parts(&[],&[]);
    assert(head is Err && tail is Err && flat is Ok && plain is Ok);
}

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

fn oversized_metadata_never_reaches_the_slot(limit:u64)
    requires limit < u64::MAX,
{
    let full = write_metadata(limit,limit,|| -> (r:Result<(),String>)
        ensures r is Err && r->Err_0@ == "slot"@, { Err("slot".to_string()) });
    assert(full is Err && full->Err_0@ == "slot"@);
    let excess = write_metadata(limit+1,limit,
        || -> Result<(),String> requires false, { panic!(); });
    assert(excess is Err && excess->Err_0@ == "retention metadata bound; preserve outputs"@);
}

fn only_missing_or_regular_slots_can_open() {
    let changed = || -> (r:u8) ensures r == 9, { 9 };
    let never = || -> u8 requires false, { panic!(); };
    let file = replacement_slot(Ok((true,false)),never);
    let missing = replacement_slot(Err((true,5u8)),never);
    let refused = replacement_slot(Err((false,5u8)),never);
    let directory = replacement_slot(Ok((false,false)),changed);
    let link = replacement_slot(Ok((false,true)),changed);
    let conflict = replacement_slot(Ok((true,true)),changed);
    assert(file is Ok && missing is Ok);
    assert(refused == Err::<(),u8>(5));
    assert(directory == Err::<(),u8>(9));
    assert(link == Err::<(),u8>(9));
    assert(conflict == Err::<(),u8>(9));
}

fn failed_probe_never_opens_or_publishes() {
    let probe = replacement_slot(Err((false,3u8)),|| -> u8 requires false, { panic!(); });
    let denied = write_reserved(probe,
        |_:()| -> Result<u8,u8> requires false, { panic!(); },
        |_:u8| -> Result<u8,u8> requires false, { panic!(); },
        |_:u8| -> Result<(),u8> requires false, { panic!(); });
    assert(denied == Err::<(),u8>(3));
}

fn failed_file_sync_skips_rename_and_failed_rename_skips_directory_sync() {
    let never = || -> Result<(),u8> requires false, { panic!(); };
    let failed = sync_after(Err(4u8),never);
    assert(failed == Err::<(),u8>(4));
    let renamed = sync_after(Ok(()),|| -> (r:Result<(),u8>)
        ensures r == Err::<(),u8>(5), { Err(5) });
    let result = sync_after(renamed,never);
    assert(result == Err::<(),u8>(5));
    let published = sync_after(Ok(()),|| -> (r:Result<(),u8>)
        ensures r == Err::<(),u8>(6), { Err(6) });
    assert(published == Err::<(),u8>(6));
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

fn synchronous_first_step_and_global_limit() {
    use policy::accounting::*;
    let cap = step_limit(usize::MAX);
    let small = step_limit(3);
    assert(cap == usize::MAX && small == 12);
    let exhausted = |s:u8,_:usize| -> (r:(u8,bool)) ensures r == (s,true), { (s,true) };
    let step = |s:u8| -> (r:(u8,bool,Option<String>)) ensures r.1 && r.2 is None, { (s,true,None) };
    let first = scan(0u8,false,0,1,true,exhausted,step);
    let closed = scan(0u8,false,1,1,true,exhausted,step);
    let sealed = scan(0u8,true,0,1,true,exhausted,step);
    let defer = allow_step(false,0,true);
    let stop = allow_step(true,1,true);
    assert(first.used == 1 && closed.used == 1 && sealed.used == 0);
    assert(!defer && !stop);
}

fn stalled_sealing_cannot_return_a_finished_original() {
    use policy::accounting::*;
    let stalled = |s:u8,n:usize| -> (r:(u8,Result<Checkpoint,String>))
        ensures r.1 is Ok && !r.1->Ok_0.sealed && r.1->Ok_0.used == n && r.1->Ok_0.measured == (8u64,2usize),
    { (s,Ok(Checkpoint { used:n,sealed:false,measured:(8,2) })) };
    let incomplete = drive(0u8,8,true,stalled);
    let partial = drive(0u8,8,false,stalled);
    assert(incomplete is Err && partial == Ok::<(u64,usize),String>((8u64,2usize)));
}

fn metadata_capacity_and_expiry_have_distinct_overflow_rules() {
    use policy::accounting::*;
    let boundary = check_metadata(16384);
    let excess = check_metadata(16385);
    let debit = metadata(Some(7),7);
    let over = metadata(Some(6),7);
    let enough = room(Some(14),7);
    let not_enough = room(Some(13),7);
    assert(boundary is Ok && excess is Err && debit == Ok::<Option<u64>,String>(Some(0u64)));
    assert(over is Err && enough && !not_enough);
    let invalid = deadline_from(u64::MAX,1);
    let capped = expires(Some(1),|| -> (r:Result<u64,String>)
        ensures r == Ok::<u64,String>(u64::MAX), { Ok(u64::MAX) });
    let no_clock = expires(None, || -> Result<u64,String> requires false, { panic!(); });
    assert(invalid is Err && capped == Ok::<Option<u64>,String>(Some(u64::MAX)));
    assert(no_clock == Ok::<Option<u64>,String>(None));
}

fn recovery_preserves_outcome_and_never_releases_the_reservation() {
    use policy::accounting::*;
    let mut outcome = 3u8;
    let mut phase = "publishing".to_string();
    let mut reserved = 12u64;
    let mut cursor = 2u8;
    begin(&mut outcome,&mut phase,None);
    let reset = new_cursor(None,true,12,12);
    let over = new_cursor(None,true,13,12);
    project(&mut phase,&mut reserved,&mut cursor,8,false,reset,
        || -> (c:u8) ensures c == 0, { 0 });
    assert(reset && !over && phase@ == "publishing"@ && reserved == 12 && cursor == 0 && outcome == 3);
    begin(&mut outcome,&mut phase,Some(5));
    assert(outcome == 5 && phase@ == "sealing"@);
    let finish = new_cursor(Some(4),true,8,12);
    project(&mut phase,&mut reserved,&mut cursor,8,true,finish,
        || -> u8 requires false, { panic!(); });
    assert(phase@ == "released"@ && reserved == 8 && cursor == 0);
}

fn digest_and_repair_only_follow_matching_identity() {
    use policy::accounting::*;
    let never = || -> Result<(String,u64),String> requires false, { panic!(); };
    let changed = file_bytes(false,false,never);
    let tree = file_bytes(true,true,never);
    assert(changed is Err && tree == Ok::<Option<(String,u64)>,String>(None));
    let mut digest = None;
    let mut length = None;
    assign_file(&mut digest,&mut length,Some(("hash".to_string(),7)));
    assert(length == Some(7u64) && digest is Some && digest->Some_0@ == "hash"@);
    let denied = repair_directory(true,
        || -> (r:Result<bool,String>) ensures r == Ok::<bool,String>(false), { Ok(false) },
        || -> Result<(),String> requires false, { panic!(); });
    let partial = resumable("p","p",true,false,"sealing",true);
    let complete = resumable("p","p",true,false,"sealing",false);
    assert(denied is Err && partial is Ok && complete is Err);
}

fn graph_fields_require_the_original_lifetime_and_lease() {
    use policy::accounting::*;
    let observed = |n:u64| -> (b:Binding<'static>)
        ensures b.lifetime == Some((Some(1u64),n)), b.path@ == "a"@, b.identity@ == "i"@,
            b.lease@ == "l"@, b.lease_id@ == "key"@,
    { Binding { path:"a",identity:"i",lease:"l",lease_id:"key",lifetime:Some((Some(1),n)) } };
    let changed = binding(observed(10),observed(11),"sealing");
    let disposing = binding(observed(10),observed(10),"disposing");
    let same = binding(observed(10),observed(10),"sealing");
    let fields = merge(same,5u8,Some(7u8));
    assert(changed is Err && disposing is Err);
    assert(fields == Ok::<(u8,Option<u8>),String>((5u8,Some(7u8))));
}

fn consumer_release_requires_exact_membership_and_complete_accounting() {
    use policy::accounting::*;
    let names = vec!["a".to_string(),"b".to_string()];
    let ambiguous = sole_member(Some(&names),"a");
    let absent = sole_member(None,"a");
    let blank = role_name(" ",true);
    assert(ambiguous is Err && absent is Err && blank is Err);
    let never = |_:u8,_:&str| -> Result<u8,String> requires false, { panic!(); };
    let store = |n:u8| -> (r:Result<(),String>) ensures r.is_ok() == (n == 1),
        { if n == 1 { Ok(()) } else { Err("wrong ledger".to_string()) } };
    let failed = persist(1u8,Some("c"),false,10,10,never,store);
    let excess = persist(1u8,Some("c"),true,11,10,never,store);
    let released = persist(0u8,Some("c"),true,10,10,
        |n:u8,role:&str| -> (r:Result<u8,String>) requires n == 0 && role@ == "c"@,
            ensures r == Ok::<u8,String>(1u8), { Ok(1) },store);
    assert(failed is Ok && excess is Ok && released is Ok);
}

fn save_failure_precedes_step_failure_and_quota() {
    use policy::accounting::*;
    let io = saved(Err("save".to_string()),Some("scan".to_string()),true,11,10);
    let scan_error = saved(Ok(()),Some("scan".to_string()),true,11,10);
    let over = saved(Ok(()),None,true,11,10);
    assert(io is Err && io->Err_0@ == "save"@);
    assert(scan_error is Err && scan_error->Err_0@ == "scan"@);
    assert(over is Err && over->Err_0@ == "output byte capacity exceeded; consumer original preserved"@);
}

fn slot_validation_precedes_adoption_and_lock() {
    let never = |_:u8| -> Result<u8,String> requires false, { panic!(); };
    let invalid = claim_slot(Err("path".to_string()),
        || -> Result<Option<u8>,String> requires false, { panic!(); },never);
    let unavailable = claim_slot(Ok(()),
        || -> (r:Result<Option<u8>,String>) ensures r is Err && r->Err_0@ == "open"@,
            { Err("open".to_string()) },never);
    let absent = claim_slot(Ok(()),
        || -> (r:Result<Option<u8>,String>) ensures r == Ok::<Option<u8>,String>(None),
            { Ok(None) },never);
    assert(invalid is Err && invalid->Err_0@ == "path"@);
    assert(unavailable is Err && unavailable->Err_0@ == "open"@);
    assert(absent == Ok::<Option<u8>,String>(None));
    let retry = held(absent, |g:&Option<u8>| -> (r:Result<(),String>)
        requires g is None, ensures r is Err && r->Err_0@ == "adopted again"@,
        { Err("adopted again".to_string()) });
    assert(retry is Err && retry->Err_0@ == "adopted again"@);
}

fn reference_preserves_the_exact_lease_and_first_error() {
    let found = || -> (r:Result<Option<u8>,String>)
        ensures r == Ok::<Option<u8>,String>(Some(7u8)), { Ok(Some(7)) };
    let busy = claim_slot(Ok(()),found,
        |_:u8| -> (r:Result<u8,String>) ensures r is Err && r->Err_0@ == "busy"@,
            { Err("busy".to_string()) });
    let failed = held(busy, |_:&Option<u8>| -> Result<(),String> requires false, { panic!(); });
    assert(failed is Err && failed->Err_0@ == "busy"@);
    let lease = claim_slot(Ok(()),found, |t:u8| -> (r:Result<u8,String>)
        requires t == 7, ensures r == Ok::<u8,String>(9u8), { Ok(9) });
    let retained = held(lease, |g:&Option<u8>| -> (r:Result<(),String>)
        requires *g == Some(9u8), ensures r is Ok, { Ok(()) });
    assert(retained == Ok::<Option<u8>,String>(Some(9u8)));
}

fn delivery_must_follow_dependencies_and_slot_extension() {
    let never = |_:String,_:&str| -> Result<(),String> requires false, { panic!(); };
    let edges = stage_report(Err("edge".to_string()),"new",Some("r"),
        |_:&str| -> Result<(),String> requires false, { panic!(); },never);
    let extend = stage_report(Ok(()),"new",Some("r"),
        |p:&str| -> (r:Result<(),String>) requires p@ == "new"@,
            ensures r is Err && r->Err_0@ == "slot"@, { Err("slot".to_string()) },never);
    let added = |p:&str| -> (r:Result<(),String>) requires p@ == "new"@, ensures r is Ok, { Ok(()) };
    let local = stage_report(Ok(()),"new",None,added,never);
    assert("native-delivery:"@ + "r"@ == "native-delivery:r"@) by (compute);
    let native = stage_report(Ok(()),"new",Some("r"),added,
        |role:String,p:&str| -> (r:Result<(),String>)
            requires role@ == "native-delivery:r"@, p@ == "new"@,
            ensures r is Err && r->Err_0@ == "native"@, { Err("native".to_string()) });
    assert(edges is Err && edges->Err_0@ == "edge"@);
    assert(extend is Err && extend->Err_0@ == "slot"@);
    assert(local is Ok && native is Err && native->Err_0@ == "native"@);
}

fn report_roles_keep_the_exact_slot_hash_and_request_identity() {
    let bytes = [1u8,2u8];
    let current = slot_role(&bytes, |s:&[u8]| -> (name:String)
        requires s@ == bytes@, ensures name@ == "ab"@, { "ab".to_string() });
    let native = delivery_role(Some("nested"),Some("wrong"));
    let fallback = delivery_role(None,Some("flat"));
    let missing = delivery_role(None,None);
    let diagnostic = report_root(ReportRoot::Diagnostic,"d");
    let publication = report_root(ReportRoot::Publication,"p");
    assert("current-report:"@ + "ab"@ == "current-report:ab"@) by (compute);
    assert("native-delivery:"@ + "nested"@ == "native-delivery:nested"@) by (compute);
    assert("native-delivery:"@ + "flat"@ == "native-delivery:flat"@) by (compute);
    assert("consumer:report-recheck:"@ + "d"@ == "consumer:report-recheck:d"@) by (compute);
    assert("consumer:publication-recheck:"@ + "p"@ == "consumer:publication-recheck:p"@) by (compute);
    assert(current@ == "current-report:ab"@);
    assert(native is Ok && native->Ok_0@ == "native-delivery:nested"@);
    assert(fallback is Ok && fallback->Ok_0@ == "native-delivery:flat"@);
    assert(missing is Err && missing->Err_0@ == "native delivery request identity"@);
    assert(diagnostic@ == "consumer:report-recheck:d"@);
    assert(publication@ == "consumer:publication-recheck:p"@);
}

fn failed_report_preservation_blocks_both_releases() {
    let never = || -> Result<(),String> requires false, { panic!(); };
    let kept = || -> (r:Result<(),String>) ensures r is Ok, { Ok(()) };
    let failure = || -> (r:Result<(),String>) ensures r is Err && r->Err_0@ == "retain"@,
        { Err("retain".to_string()) };
    let save = settle_row("a","a","sealing",true,false,failure,never,never);
    let clear = settle_row("a","a","released",true,false,kept,
        || -> (r:Result<(),String>) ensures r is Err && r->Err_0@ == "clear"@,
            { Err("clear".to_string()) },never);
    let success = settle_row("a","a","released",true,true,never,kept,kept);
    assert(save is Err && save->Err_0@ == "retain"@);
    assert(clear is Err && clear->Err_0@ == "clear"@);
    assert(success is Ok);
}

fn unrelated_rows_only_release_the_publication_recheck() {
    let never = || -> Result<(),String> requires false, { panic!(); };
    let publish = || -> (r:Result<(),String>) ensures r is Err && r->Err_0@ == "publish"@,
        { Err("publish".to_string()) };
    let other = settle_row("b","a","sealing",true,false,never,never,publish);
    let open = settle_row("a","a","publishing",true,false,never,never,publish);
    let absent = settle_row("a","a","released",false,false,never,never,publish);
    assert(other is Err && other->Err_0@ == "publish"@);
    assert(open is Err && open->Err_0@ == "publish"@);
    assert(absent is Err && absent->Err_0@ == "publish"@);
}

fn delivery_rejects_bad_identity_before_read_and_bad_bytes_before_decode() {
    let zero = delivery_identity(0, || -> bool requires false, { panic!(); });
    let invalid = delivery_identity(1, || -> (b:bool) ensures !b, { false });
    let valid = delivery_identity(1, || -> (b:bool) ensures b, { true });
    let changed = checked_report("a","b", || -> Result<u8,String> requires false, { panic!(); });
    let decode = checked_report("a","a", || -> (r:Result<u8,String>)
        ensures r is Err && r->Err_0@ == "json"@, { Err("json".to_string()) });
    assert(zero is Err && zero->Err_0@ == "native artifact delivery identity missing"@);
    assert(invalid is Err && valid is Ok);
    assert(changed is Err && changed->Err_0@ == "native delivery report digest differs"@);
    assert(decode is Err && decode->Err_0@ == "json"@);
}

fn delivery_needs_the_only_member_and_a_persisted_receipt() {
    let row = 7u8;
    let two = vec!["x".to_string(),"y".to_string()];
    let one = vec!["x".to_string()];
    let missing = delivery_member::<u8>(None,None);
    let duplicate = delivery_member(None,Some((&row,"x")));
    let ambiguous = delivery_member(Some(&two),Some((&row,"x")));
    let wrong = delivery_member(Some(&one),Some((&row,"y")));
    let exact = delivery_member(Some(&one),Some((&row,"x")));
    assert(missing is Err && missing->Err_0@ == "native delivery output not enrolled"@);
    assert(duplicate is Err && duplicate->Err_0@ == "native delivery root differs or already released"@);
    assert(ambiguous is Err && wrong is Err && exact == Ok::<&u8,String>(&row));
    let failed = held(Ok(row), |v:&u8| -> (r:Result<(),String>) requires *v == 7,
        ensures r is Err && r->Err_0@ == "save"@, { Err("save".to_string()) });
    assert(failed is Err && failed->Err_0@ == "save"@);
}
}
