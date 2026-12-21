use super::*;

#[cfg(verus_keep_ghost)]
verus! {
fn distinct_kernel_transitions() {
    let exit = darwin_observation(0x8000_0000, 0x8000_0000);
    let reap = darwin_observation(0x1000_0000, 0x8000_0000);
    let both = darwin_observation(0x9000_0000, 0x8000_0000);
    assert((0x8000_0000u32 & 0x1000_0000u32) == 0) by(bit_vector);
    assert((0x8000_0000u32 & 0x8000_0000u32) != 0) by(bit_vector);
    assert((0x1000_0000u32 & 0x8000_0000u32) == 0) by(bit_vector);
    assert((0x1000_0000u32 & 0x1000_0000u32) != 0) by(bit_vector);
    assert((0x9000_0000u32 & 0x8000_0000u32) != 0) by(bit_vector);
    assert((0x9000_0000u32 & 0x1000_0000u32) != 0) by(bit_vector);
    assert(exit == (true, false) && reap == (false, true) && both == (true, true));
}
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn bounded_walk_reads_each_parent_only_after_admission() {
    use std::cell::Cell;
    let reads = Cell::new(0);
    let cycle = |i| {
        reads.set(reads.get() + 1);
        Some(i)
    };
    assert_eq!(ancestry(0, cycle), Ancestry::Invalid);
    assert_eq!(reads.get(), CAPACITY);
    assert_eq!(ancestry(CAPACITY, |_| panic!()), Ancestry::Root);
    assert_eq!(ancestry(1, |i| [None, Some(0)][i]), Ancestry::Cancelled);
    assert!(descends(2, 0, |i| [CAPACITY, 0, 1][i]));
    assert!(!descends(2, 2, |i| [CAPACITY, 0, 1][i]));
    assert!(!descends(1, 2, |i| i));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn descriptors_and_parent_are_checked_in_order() {
    assert!(!inherited_fd(1, 1));
    assert!(inherited_fd(-1, 1));
    assert_eq!(ownership_header(-1, true, 0), Header::Absent);
    assert_eq!(ownership_header(-1, false, 0), Header::Error);
    assert_eq!(ownership_header(7, false, MAGIC), Header::Collision);
    assert_eq!(ownership_header(8, false, MAGIC), Header::Context);
    assert_eq!(context_slot(16, 4096), None);
    assert_eq!(context_slot(16, 4095), Some(4095));
    assert!(parent_live(CAPACITY, 0, || panic!(), || panic!()));
    assert!(!parent_live(0, 7, || 1, || panic!()));
    assert!(!parent_live(0, 7, || 2, || 8));
    assert!(!may_launch(true, 2, 7, || panic!()));
    assert!(may_launch(false, 2, 7, || 7));
    assert!(!configure_three(|| 0, || -1, || panic!()));
    assert!(configure_three(|| 0, || 0, || 0));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn identity_cannot_wrap_or_cross_generations() {
    let max = usize::MAX / 8192;
    assert_eq!(cookie_for(4095, max, || max), Some(usize::MAX - 1));
    assert_eq!(cookie_for(0, max + 1, || max + 1), None);
    assert_eq!(cookie_for(CAPACITY, 1, || panic!()), None);
    assert_eq!(cookie_for(1, 2, || 3), None);
    assert_eq!(register_cookie(None, |_| panic!()), (-1, None));
    let id = cookie_for(2, 1, || 1).unwrap();
    assert_eq!(
        register_cookie(Some(id), |_| register_once(true, || panic!())),
        (0, Some(8196))
    );
    assert_eq!(register_cookie(Some(id), |_| 5), (5, None));
    assert!(!active(id, 0, || panic!()));
    assert!(!active(id, 2, || 2));
    assert_eq!(completion(id, 2, true), Completion::Stale);
    assert_eq!(completion(id, 1, false), Completion::Exited);
    assert_eq!(completion(id, 1, true), Completion::Reaped);
    assert_eq!(completion(id + 1, 1, true), Completion::Launcher);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn observer_recycles_only_eligible_slots_until_quiescent() {
    use std::cell::Cell;
    assert!(releasable(
        3,
        || panic!(),
        || panic!(),
        || panic!(),
        || panic!(),
        || panic!()
    ));
    assert!(!releasable(
        2,
        || 2,
        || true,
        || false,
        || panic!(),
        || panic!()
    ));
    assert!(!releasable(2, || 2, || true, || true, || true, || true));
    assert!(releasable(2, || 2, || true, || true, || true, || false));
    assert!(!live_child(0, 0, || panic!(), || panic!()));
    let passes = Cell::new(0);
    assert!(recycle(|| {
        passes.set(passes.get() + 1);
        passes.get() < 3
    }));
    assert_eq!(passes.get(), 3);
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn both_kernels_distinguish_exit_from_reaping() {
    let exit = 0x8000_0000;
    assert_eq!(darwin_interest(true, exit), 0x9000_0000);
    assert_eq!(darwin_flags(5, 1, 16), 17);
    assert_eq!(darwin_event(1, 1, 0x9000_0000, exit), (false, false));
    assert_eq!(darwin_event(0, 1, 0x9000_0000, exit), (true, true));
    assert_eq!(pidfd_event(17, 1, 16), (true, true));
    assert_eq!(pidfd_transition(2, true, false, 1), (true, 0));
    assert_eq!(pidfd_transition(2, false, true, 0), (false, 0));
    assert_eq!(pidfd_transition(3, true, false, 1), (false, 1));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn handoff_needs_a_complete_ack_in_the_original_budget() {
    assert_eq!(packet(1, 32, false), Packet::Hint);
    assert_eq!(packet(32, 32, false), Packet::Incomplete);
    assert_eq!(packet(32, 32, true), Packet::Handoff);
    assert_eq!(send_retry(5, 1, 2, 3, 0, || panic!()), Ok::<_, ()>(false));
    assert_eq!(
        send_retry(3, 1, 2, 3, 0, || Ok(999_999_999)),
        Ok::<_, ()>(true)
    );
    assert_eq!(send_retry(1, 1, 2, 3, 0, || Err(7)), Err(7));
    assert_eq!(handoff_wait(999_999_999, 0), 1);
    assert_eq!(handoff_wait(1_000_000_000, 0), 0);
    assert_eq!(poll_result(1, 0, || panic!()), Ok::<_, ()>(Poll::Read));
    assert_eq!(
        poll_result(0, 0, || Ok(1_000_000_000)),
        Ok::<_, ()>(Poll::Expired)
    );
    for (n, code, out) in [
        (-1, 0, Ack::ReadError),
        (3, 0, Ack::Short),
        (4, -1, Ack::Retired),
        (4, -2, Ack::Missing),
        (4, 9, Ack::Os(9)),
        (4, 0, Ack::Accepted),
    ] {
        assert_eq!(acknowledgement(n, 4, code), out);
    }
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn forced_cleanup_cannot_report_success() {
    assert_eq!(
        drain_step(true, false, false, || panic!()),
        Drain::Done(true)
    );
    assert_eq!(
        drain_step(true, false, true, || panic!()),
        Drain::Done(false)
    );
    assert_eq!(drain_step(true, true, false, || panic!()), Drain::Wait);
    assert_eq!(drain_step(false, false, false, || 499), Drain::Wait);
    assert_eq!(drain_step(false, false, false, || 500), Drain::Force);
    assert_eq!(owner_group(true, || panic!()), None);
    assert_eq!(owner_group(false, || 17), Some(-17));
    assert_eq!(killed_group(i32::MIN), None);
    assert_eq!(killed_group(0), None);
    assert_eq!(drain_until(999, || 999), Some(1000));
    assert_eq!(drain_until(1000, || panic!()), None);
    assert_eq!(deadline_ns(Some(u64::MAX), 1), None);
    assert!(!timely(0, Some(100)));
    assert!(!timely(100, Some(100)));
    assert!(timely(99, Some(100)));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn interrupted_diagnostics_have_a_fixed_attempt_budget() {
    use std::cell::Cell;
    let writes = Cell::new(0);
    assert_eq!(
        diagnostic_write(12, |off| {
            writes.set(writes.get() + 1);
            if off == 0 { (4, false) } else { (-1, true) }
        }),
        4
    );
    assert_eq!(writes.get(), 12);
    assert_eq!(diagnostic_errno(5, 22), 5);
    assert_eq!(next_count(u64::MAX), u32::MAX as u64);
    assert_eq!(observation_delta(1, 2), Some(0));
}

#[cfg(not(verus_keep_ghost))]
#[test]
fn reserve_stops_at_first_claim_and_release_requires_acknowledgement() {
    assert_eq!(
        reserve(|i| {
            assert!(i <= 5);
            i == 5
        }),
        Some(5)
    );
    assert_eq!(reserve(|_| false), None);
    assert_eq!(release_request(false), None);
    assert_eq!(release_request(true), Some(3));
    assert_eq!(failure_detail(0, 0), None);
    assert_eq!(
        failure_detail(4, 3),
        Some("process ownership live exit handoff identity retired")
    );
}
