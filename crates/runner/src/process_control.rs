//! Decisions shared by the native launch protocol and the strict exit proof.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(any(test, verus_keep_ghost))]
#[path = "../../runner-tests/tests/process_control.rs"]
mod tests;

verus! {
// An even cookie identifies a child. After exit, keep its descriptor
// for the hangup notification without requesting further reads.
pub fn pidfd_transition(cookie: usize, terminal: bool, reaped: bool, interests: i16)
    -> (next: (bool, i16))
    ensures
        next.0 == (if cookie % 2 == 0 { !reaped } else { !terminal }),
        next.1 == (if cookie % 2 == 0 && terminal { 0i16 } else { interests }),
{
    if cookie % 2 != 0 {
        (!terminal, interests)
    } else {
        (!reaped, if terminal { 0i16 } else { interests })
    }
}
/// The Darwin <sys/event.h> ABI emits EXIT before a child can be waited on;
/// proc_reap later emits REAP to non-parent observers as well.
pub const DARWIN_NOTE_REAP: u32 = 0x1000_0000;

pub fn darwin_interest(child: bool, exit: u32) -> (interest: u32)
    ensures interest == (if child { exit | 0x1000_0000u32 } else { exit }),
{
    if child { exit | DARWIN_NOTE_REAP } else { exit }
}

pub fn darwin_observation(flags: u32, exit: u32) -> (observed: (bool, bool))
    ensures observed.0 == ((flags & exit) != 0),
        observed.1 == ((flags & 0x1000_0000u32) != 0),
{
    ((flags & exit) != 0, (flags & DARWIN_NOTE_REAP) != 0)
}


pub const CAPACITY: usize = 4096;
pub const MAGIC: u64 = 0x4348524f4e4f5036;

#[derive(PartialEq, Eq, Debug, Clone, Copy)]
pub enum Ancestry { Root, Cancelled, Invalid }

// One read per visited slot. None denotes a cancellation seen before
// reading its parent. A full walk without a sentinel fails closed.
pub fn ancestry<F>(start: usize, parent: F) -> (out: Ancestry)
    where F: Fn(usize) -> Option<usize>,
    requires forall|i: usize| i < CAPACITY ==> parent.requires((i,)),
    ensures exists|path: Seq<usize>| path.len() > 0 && path.len() <= CAPACITY + 1
        && #[trigger] path[0] == start
        && (forall|j: int| 0 <= j < path.len() - 1 ==> #[trigger] path[j] < CAPACITY
            && parent.ensures((path[j],), Some(path[j+1])))
        && match out {
            Ancestry::Root => path.len() <= CAPACITY && path.last() == CAPACITY,
            Ancestry::Cancelled => path.len() <= CAPACITY && path.last() < CAPACITY
                && parent.ensures((path.last(),), None),
            Ancestry::Invalid => path.len() == CAPACITY + 1 || path.last() > CAPACITY,
        },
{
    let mut index = start;
    let mut left = CAPACITY;
    let ghost mut path = seq![start];
    while left > 0
        invariant
            forall|i: usize| i < CAPACITY ==> parent.requires((i,)),
            path.len() + left == CAPACITY + 1, path.len() > 0,
            path[0] == start, path.last() == index,
            forall|j: int| 0 <= j < path.len() - 1 ==> #[trigger] path[j] < CAPACITY
                && parent.ensures((path[j],), Some(path[j+1])),
        decreases left,
    {
        if index == CAPACITY { return Ancestry::Root; }
        if index > CAPACITY { return Ancestry::Invalid; }
        match parent(index) {
            None => return Ancestry::Cancelled,
            Some(next) => {
                proof { path = path.push(next); }
                index = next;
            }
        }
        left -= 1;
    }
    Ancestry::Invalid
}

pub fn descends<F>(start: usize, ancestor: usize, parent: F) -> (found: bool)
    where F: Fn(usize) -> usize,
    requires forall|i: usize| i < CAPACITY ==> parent.requires((i,)),
    ensures exists|path: Seq<usize>| path.len() > 0 && path.len() <= CAPACITY + 1
        && #[trigger] path[0] == start
        && (forall|j: int| 0 <= j < path.len() - 1 ==> #[trigger] path[j] < CAPACITY
            && parent.ensures((path[j],), path[j+1])
            && (j > 0 ==> path[j] != ancestor))
        && found == (path.len() > 1 && path.last() == ancestor)
        && (!found ==> path.len() == CAPACITY + 1 || path.last() >= CAPACITY),
{
    let mut index = start;
    let mut left = CAPACITY;
    let ghost mut path = seq![start];
    while left > 0 && index < CAPACITY
        invariant
            forall|i: usize| i < CAPACITY ==> parent.requires((i,)),
            path.len() + left == CAPACITY + 1, path.len() > 0,
            path[0] == start, path.last() == index,
            path.len() > 1 ==> index != ancestor,
            forall|j: int| 0 <= j < path.len() - 1 ==> #[trigger] path[j] < CAPACITY
                && parent.ensures((path[j],), path[j+1]) && (j > 0 ==> path[j] != ancestor),
        decreases left,
    {
        index = parent(index);
        proof { path = path.push(index); }
        if index == ancestor {
            assert(path[0] == start);
            assert(path.last() == ancestor);
            return true;
        }
        left -= 1;
    }
    false
}

pub fn inherited_fd(flags: i32, mask: i32) -> (read: bool)
    ensures read == (flags < 0 || (flags & mask) == 0),
{
    !(flags >= 0 && flags & mask != 0)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Header { Absent, Error, Collision, Context }

pub fn ownership_header(n: isize, bad_fd: bool, magic: u64) -> (out: Header)
    ensures (out == Header::Absent) == (n < 0 && bad_fd),
        (out == Header::Error) == (n < 0 && !bad_fd),
        (out == Header::Collision) == (n >= 0 && (n != 8 || magic != MAGIC)),
        (out == Header::Context) == (n == 8 && magic == MAGIC),
{
    if n < 0 {
        if bad_fd { Header::Absent } else { Header::Error }
    } else if n != 8 || magic != MAGIC {
        Header::Collision
    } else {
        Header::Context
    }
}

pub fn context_slot(n: isize, slot: u64) -> (out: Option<usize>)
    ensures out is Some <==> n == 16 && slot < CAPACITY,
        out is Some ==> out->Some_0 == slot,
{
    if n == 16 && slot < CAPACITY as u64 { Some(slot as usize) } else { None }
}

pub fn parent_live<S, G>(parent: usize, expected: usize, state: S, generation: G) -> (live: bool)
    where S: FnOnce() -> u8, G: FnOnce() -> usize,
    requires parent != CAPACITY ==> state.requires(()),
        parent != CAPACITY && state.ensures((), 2) ==> generation.requires(()),
    ensures parent == CAPACITY ==> live,
        parent != CAPACITY && live ==> state.ensures((), 2) && generation.ensures((), expected),
        !live ==> (exists|s: u8| #[trigger] state.ensures((), s) && s != 2)
            || (state.ensures((), 2) &&
                exists|g: usize| #[trigger] generation.ensures((), g) && g != expected),
{
    parent == CAPACITY || (state() == 2 && generation() == expected)
}

pub fn may_launch<G>(cancelled: bool, parent: usize, expected: usize, generation: G) -> (ok: bool)
    where G: FnOnce() -> usize,
    requires !cancelled && parent != CAPACITY ==> generation.requires(()),
    ensures cancelled || parent == CAPACITY ==> ok == !cancelled,
        !cancelled && parent != CAPACITY ==> exists|g: usize|
            #[trigger] generation.ensures((), g) && ok == (g == expected),
{
    !cancelled && (parent == CAPACITY || generation() == expected)
}

// Stop on the first failure, before another descriptor operation can replace errno.
pub fn configure_three<A, B, C>(first: A, second: B, third: C) -> (ok: bool)
    where A: FnOnce() -> i32, B: FnOnce() -> i32, C: FnOnce() -> i32,
    requires first.requires(()), second.requires(()), third.requires(()),
    ensures exists|a: i32| #[trigger] first.ensures((), a) &&
        (if a < 0 { !ok } else { exists|b: i32| #[trigger] second.ensures((), b) &&
            (if b < 0 { !ok } else { exists|c: i32| #[trigger] third.ensures((), c)
                && ok == (c >= 0) }) }),
{
    first() >= 0 && second() >= 0 && third() >= 0
}

pub fn time_ns(seconds: i64, nanos: i64) -> (out: Option<u64>)
    ensures out is Some <==> seconds >= 0 && nanos >= 0
            && seconds * 1_000_000_000 + nanos <= u64::MAX,
        out is Some ==> out->Some_0 == seconds * 1_000_000_000 + nanos,
{
    if seconds < 0 || nanos < 0 { return None; }
    (seconds as u64).checked_mul(1_000_000_000)?.checked_add(nanos as u64)
}

pub fn deadline_ns(now: Option<u64>, timeout: u128) -> (out: Option<u64>)
    ensures out is Some <==> now is Some && now->Some_0 + timeout <= u64::MAX,
        out is Some ==> out->Some_0 == now->Some_0 + timeout,
{
    if timeout > u64::MAX as u128 { return None; }
    now?.checked_add(timeout as u64)
}

pub fn timely(observed: u64, deadline: Option<u64>) -> (ok: bool)
    ensures ok == (observed > 0 && deadline is Some && observed < deadline->Some_0),
{
    match deadline { Some(limit) => observed != 0 && observed < limit, None => false }
}

pub fn slot_report(state: u8) -> (out: (usize, bool))
    ensures out.0 == (if state < 4 { state as int } else { 4 }), out.1 == (state != 0),
{
    (if state > 4 { 4 } else { state as usize }, state != 0)
}

pub fn poll_ms(ms: u128) -> (out: i32)
    ensures out == (if ms > i32::MAX { i32::MAX as int } else { ms as int }),
{
    if ms > i32::MAX as u128 { i32::MAX } else { ms as i32 }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Packet { Hint, Incomplete, Handoff }
pub fn packet(n: isize, expected: usize, header: bool) -> (out: Packet)
    ensures (out == Packet::Hint) == (n == 1 && !header),
        (out == Packet::Handoff) == (n == expected && header),
        (out == Packet::Incomplete) == (if header { n != expected } else { n != 1 }),
{
    if !header && n == 1 { Packet::Hint }
    else if !header || n < 0 || n as usize != expected { Packet::Incomplete }
    else { Packet::Handoff }
}

pub fn cookie_for<G>(index: usize, generation: usize, current: G) -> (out: Option<usize>)
    where G: FnOnce() -> usize,
    requires index < CAPACITY ==> current.requires(()),
    ensures out is Some ==> index < CAPACITY && current.ensures((), generation)
        && out->Some_0 == generation * 8192 + index * 2
        && out->Some_0 < usize::MAX && out->Some_0 % 2 == 0
        && (out->Some_0 / 2) % CAPACITY == index
        && out->Some_0 / 8192 == generation,
        out is None ==> index >= CAPACITY || generation > usize::MAX / 8192
            || exists|g: usize| #[trigger] current.ensures((), g) && g != generation,
{
    if index >= CAPACITY || current() != generation || generation > usize::MAX / 8192 {
        return None;
    }
    assert(usize::MAX % 8192 == 8191) by (compute);
    Some(generation * CAPACITY * 2 + index * 2)
}

pub fn cookie_slot(cookie: usize) -> (index: usize)
    ensures index < CAPACITY, index == (cookie / 2) % CAPACITY,
{
    (cookie / 2) % CAPACITY
}

pub fn active<G>(cookie: usize, state: u8, current: G) -> (keep: bool)
    where G: FnOnce() -> usize,
    requires state != 0 ==> current.requires(()),
    ensures state == 0 ==> !keep, state != 0 ==> exists|g: usize|
        #[trigger] current.ensures((), g) && keep == (g == cookie / 8192),
{
    state != 0 && current() == cookie / 8192
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Completion { Stale, Reaped, Exited, Launcher }
pub fn completion(cookie: usize, generation: usize, reaped: bool) -> (out: Completion)
    ensures (out == Completion::Stale) == (generation != cookie / 8192),
        generation == cookie / 8192 ==> (
            (out == Completion::Launcher) == (cookie % 2 == 1)
            && (out == Completion::Reaped) == (cookie % 2 == 0 && reaped)
            && (out == Completion::Exited) == (cookie % 2 == 0 && !reaped)),
{
    if generation != cookie / 8192 { Completion::Stale }
    else if cookie % 2 != 0 { Completion::Launcher }
    else if reaped { Completion::Reaped }
    else { Completion::Exited }
}

pub fn live_child<S, D>(child: usize, owner: usize, state: S, descends: D) -> (live: bool)
    where S: FnOnce() -> u8, D: FnOnce() -> bool,
    requires child != owner ==> state.requires(()),
        child != owner && state.ensures((), 2) ==> descends.requires(()),
    ensures live ==> child != owner && state.ensures((), 2) && descends.ensures((), true),
        !live ==> child == owner || (exists|s: u8| #[trigger] state.ensures((), s) && s != 2)
            || (state.ensures((), 2) && descends.ensures((), false)),
{
    child != owner && state() == 2 && descends()
}

// Preserve the observer's separate state reads. A slot acknowledged
// between them is retired on a later pass.
pub fn releasable<S, T, R, L, D>(first: u8, state: S, terminal: T, reaped: R,
    launcher: L, descendants: D) -> (free: bool)
    where S: FnOnce() -> u8, T: FnOnce() -> bool, R: FnOnce() -> bool,
        L: FnOnce() -> bool, D: FnOnce() -> bool,
    requires state.requires(()), terminal.requires(()), reaped.requires(()),
        launcher.requires(()), descendants.requires(()),
    ensures first == 3 ==> free,
        free && first != 3 ==> state.ensures((), 2) && terminal.ensures((), true)
            && reaped.ensures((), true) && launcher.ensures((), true)
            && descendants.ensures((), false),
        !free ==> (exists|s: u8| #[trigger] state.ensures((), s) && s != 2)
            || terminal.ensures((), false) || reaped.ensures((), false)
            || launcher.ensures((), false) || descendants.ensures((), true),
{
    first == 3 || (state() == 2 && terminal() && reaped() && launcher() && !descendants())
}

pub fn recycle<F>(pass: F) -> (changed: bool)
    where F: Fn() -> bool,
    requires pass.requires(()),
    ensures changed ==> pass.ensures((), true), !changed ==> pass.ensures((), false),
{
    let mut passes = 0usize;
    while passes < CAPACITY
        invariant pass.requires(()), passes > 0 ==> pass.ensures((), true),
        decreases CAPACITY - passes,
    {
        if !pass() { return passes != 0; }
        passes += 1;
    }
    true
}

pub fn register_cookie<R>(cookie: Option<usize>, register: R) -> (reply: (i32, Option<usize>))
    where R: FnOnce(usize) -> i32,
    requires cookie is Some ==> register.requires((cookie->Some_0,)),
    ensures cookie is None ==> reply == (-1i32, None::<usize>),
        cookie is Some ==> register.ensures((cookie->Some_0,), reply.0),
        reply.1 == (if reply.0 == 0 { cookie } else { None::<usize> }),
{
    match cookie {
        None => (-1, None),
        Some(id) => {
            let code = register(id);
            (code, if code == 0 { Some(id) } else { None })
        }
    }
}

pub fn register_once<F>(known: bool, register: F) -> (code: i32)
    where F: FnOnce() -> i32,
    requires !known ==> register.requires(()),
    ensures if known { code == 0 } else { register.ensures((), code) },
{
    if known { 0 } else { register() }
}

pub fn killed_group(pid: i32) -> (group: Option<i32>)
    ensures group is Some <==> pid > 0, group is Some ==> group->Some_0 == -pid,
{
    if pid > 0 { Some(-pid) } else { None }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Drain { Done(bool), Force, Wait }

pub fn drain_step<C>(empty: bool, initializing: bool, forced: bool, elapsed: C) -> (step: Drain)
    where C: FnOnce() -> u128,
    requires !empty && !forced ==> elapsed.requires(()),
    ensures empty && !initializing ==> step == Drain::Done(!forced),
        empty && initializing || (!empty && forced) ==> step == Drain::Wait,
        !empty && !forced ==> exists|ms: u128| #[trigger] elapsed.ensures((), ms)
            && step == (if ms >= 500 { Drain::Force } else { Drain::Wait }),
{
    if empty && !initializing { Drain::Done(!forced) }
    else if !forced && !empty && elapsed() >= 500 { Drain::Force }
    else { Drain::Wait }
}

pub fn drain_until<C>(elapsed: u128, next: C) -> (ms: Option<u64>)
    where C: FnOnce() -> u128,
    requires elapsed < 1000 ==> next.requires(()),
    ensures ms is None <==> elapsed >= 1000,
        ms is Some ==> exists|t: u128| #[trigger] next.ensures((), t) &&
            ms->Some_0 == (if t < 500 { 500int } else { 1000int }),
{
    if elapsed >= 1000 { None } else if next() < 500 { Some(500) } else { Some(1000) }
}

pub fn retryable(errno: i32, again: i32, interrupted: i32, buffers: i32) -> (retry: bool)
    ensures retry == (errno == again || errno == interrupted || errno == buffers),
{
    errno == again || errno == interrupted || errno == buffers
}

pub fn within_budget(now: u128, start: u128) -> (retry: bool)
    ensures retry == (now < start + 1_000_000_000),
{
    now.saturating_sub(start) < 1_000_000_000
}

pub fn handoff_wait(now: u128, start: u128) -> (ms: i32)
    ensures 0 <= ms <= 10,
        ms == (if now < start + 990_000_000 { 10int }
            else if now >= start + 1_000_000_000 { 0int }
            else { 1000 - (now - start) / 1_000_000 }),
{
    let left = 1000u128.saturating_sub(now.saturating_sub(start) / 1_000_000);
    if left < 10 { left as i32 } else { 10 }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Ack { ReadError, Short, Retired, Missing, Os(i32), Accepted }

pub fn acknowledgement(n: isize, expected: isize, code: i32) -> (out: Ack)
    ensures (out == Ack::ReadError) == (n < 0),
        (out == Ack::Short) == (n >= 0 && n != expected),
        n >= 0 && n == expected ==> out == match code {
            -1 => Ack::Retired, -2 => Ack::Missing, 0 => Ack::Accepted, _ => Ack::Os(code),
        },
{
    if n < 0 { Ack::ReadError }
    else if n != expected { Ack::Short }
    else if code == -1 { Ack::Retired }
    else if code == -2 { Ack::Missing }
    else if code != 0 { Ack::Os(code) }
    else { Ack::Accepted }
}

pub fn diagnostic_write<F>(length: usize, write: F) -> (written: usize)
    where F: Fn(usize) -> (isize, bool),
    requires forall|i: usize| i < length ==> write.requires((i,)),
    ensures written <= length,
        written < length ==> exists|off: usize, n: isize, interrupted: bool|
            off <= written && #[trigger] write.ensures((off,), (n, interrupted))
                && (off == written || (n > 0 && off + n == written)),
{
    let mut written = 0usize;
    let mut remaining = length;
    while remaining > 0 && written < length
        invariant written <= length, remaining <= length,
            forall|i: usize| i < length ==> write.requires((i,)),
            remaining < length ==> exists|off: usize, n: isize, interrupted: bool|
                off <= written && #[trigger] write.ensures((off,), (n, interrupted))
                    && (off == written || (n > 0 && off + n == written)),
        decreases remaining,
    {
        let (n, interrupted) = write(written);
        if n > 0 && n as usize <= length - written {
            written += n as usize;
        } else if n >= 0 || !interrupted { return written; }
        remaining -= 1;
    }
    written
}

pub fn diagnostic_errno(errno: i32, fallback: i32) -> (out: i32)
    ensures out == (if errno == 0 { fallback } else { errno }),
{
    if errno == 0 { fallback } else { errno }
}

pub fn observation_delta(before: u64, now: u64) -> (out: Option<u64>)
    ensures out is Some <==> before != now,
        out is Some ==> out->Some_0 == (if (now >> 32) < (before >> 32) { 0int }
            else { (now >> 32) - (before >> 32) }),
{
    if before == now { None } else { Some((now >> 32).saturating_sub(before >> 32)) }
}

pub fn next_count(packed: u64) -> (out: u64)
    ensures out == (if (packed >> 32) >= u32::MAX { u32::MAX as int }
        else { (packed >> 32) + 1 }),
{
    let count = packed >> 32;
    if count < u32::MAX as u64 { count + 1 } else { u32::MAX as u64 }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Poll { Failed, Read, Retry, Expired }

pub fn poll_result<E, C>(rc: i32, start: u128, clock: C) -> (out: Result<Poll, E>)
    where C: FnOnce() -> Result<u128, E>,
    requires rc >= 0 && rc != 1 ==> clock.requires(()),
    ensures rc < 0 ==> out == Ok::<Poll, E>(Poll::Failed),
        rc == 1 ==> out == Ok::<Poll, E>(Poll::Read),
        rc >= 0 && rc != 1 ==> match out {
            Err(e) => clock.ensures((), Err(e)),
            Ok(step) => exists|now: u128| #[trigger] clock.ensures((), Ok(now)) &&
                step == (if now < start + 1_000_000_000 { Poll::Retry } else { Poll::Expired }),
        },
{
    if rc < 0 { return Ok(Poll::Failed); }
    if rc == 1 { return Ok(Poll::Read); }
    if within_budget(clock()?, start) { Ok(Poll::Retry) } else { Ok(Poll::Expired) }
}

pub fn send_retry<E, C>(errno: i32, again: i32, interrupted: i32, buffers: i32,
    start: u128, clock: C) -> (out: Result<bool, E>)
    where C: FnOnce() -> Result<u128, E>,
    requires clock.requires(()),
    ensures if errno == again || errno == interrupted || errno == buffers {
        match out {
            Err(e) => clock.ensures((), Err(e)),
            Ok(retry) => exists|now: u128| #[trigger] clock.ensures((), Ok(now))
                && retry == (now < start + 1_000_000_000),
        }
    } else { out == Ok::<bool, E>(false) },
{
    Ok(retryable(errno, again, interrupted, buffers) && within_budget(clock()?, start))
}

pub fn owner_group<F>(terminal: bool, pid: F) -> (group: Option<i32>)
    where F: FnOnce() -> i32,
    requires !terminal ==> pid.requires(()),
    ensures terminal ==> group is None,
        !terminal ==> exists|p: i32| #[trigger] pid.ensures((), p)
            && (group is Some <==> p > 0) && (group is Some ==> group->Some_0 == -p),
{
    if terminal { None } else { killed_group(pid()) }
}

pub fn receive_error(errno: i32, again: i32, interrupted: i32) -> (record: bool)
    ensures record == (errno != again && errno != interrupted),
{
    !(errno == again || errno == interrupted)
}

pub fn darwin_flags(cookie: usize, add: u16, once: u16) -> (flags: u16)
    ensures flags == (if cookie % 2 == 0 { add } else { add | once }),
{
    if cookie % 2 == 0 { add } else { add | once }
}

pub fn darwin_event(flags: u16, error: u16, notes: u32, exit: u32) -> (event: (bool, bool))
    ensures event.0 == ((flags & error) == 0 && (notes & exit) != 0),
        event.1 == ((flags & error) == 0 && (notes & 0x1000_0000u32) != 0),
{
    if flags & error != 0 { (false, false) } else { darwin_observation(notes, exit) }
}

pub fn pidfd_event(events: i16, input: i16, hangup: i16) -> (event: (bool, bool))
    ensures event.0 == ((events & input) != 0), event.1 == ((events & hangup) != 0),
{
    (events & input != 0, events & hangup != 0)
}

pub fn reserve<F>(take: F) -> (index: Option<usize>)
    where F: Fn(usize) -> bool,
    requires forall|i: usize| i < CAPACITY ==> take.requires((i,)),
    ensures index is Some ==> index->Some_0 < CAPACITY && take.ensures((index->Some_0,), true),
        forall|i: usize| i < (if index is Some { index->Some_0 } else { CAPACITY })
            ==> take.ensures((i,), false),
{
    let mut i = 0usize;
    while i < CAPACITY
        invariant forall|j: usize| j < CAPACITY ==> take.requires((j,)),
            forall|j: usize| j < i ==> take.ensures((j,), false),
        decreases CAPACITY - i,
    {
        if take(i) { return Some(i); }
        i += 1;
    }
    None
}

pub fn release_request(acknowledged: bool) -> (state: Option<u8>)
    ensures state == (if acknowledged { Some(3u8) } else { None }),
{
    if acknowledged { Some(3) } else { None }
}

pub fn failure_detail(stage: i32, reason: i32) -> (detail: Option<&'static str>)
    ensures match (stage, reason) {
        (1, 1) => detail is Some && detail->Some_0@ == "process ownership exit handoff send"@,
        (2, 1) => detail is Some && detail->Some_0@ == "process ownership live exit handoff poll"@,
        (3, 1) => detail is Some && detail->Some_0@ == "process ownership live exit handoff read"@,
        (2, 2) => detail is Some && detail->Some_0@ == "process ownership live exit handoff failed (poll timeout)"@,
        (3, 2) => detail is Some && detail->Some_0@ == "process ownership live exit handoff failed (short read)"@,
        (4, 1) => detail is Some && detail->Some_0@ == "process ownership live exit registration"@,
        (4, 3) => detail is Some && detail->Some_0@ == "process ownership live exit handoff identity retired"@,
        (4, 4) => detail is Some && detail->Some_0@ == "process ownership live exit registration failed without OS errno"@,
        (5, 1) => detail is Some && detail->Some_0@ == "process ownership descriptor duplication"@,
        (6, 1) => detail is Some && detail->Some_0@ == "process ownership descriptor flags"@,
        (7, 5) => detail is Some && detail->Some_0@ == "process cancelled by enclosing owner before exec"@,
        (7, 6) => detail is Some && detail->Some_0@ == "invalid process ownership ancestry"@,
        (8, 1) => detail is Some && detail->Some_0@ == "process ownership live exit handoff clock"@,
        _ => detail is None,
    },
{
    match (stage, reason) {
        (1, 1) => Some("process ownership exit handoff send"),
        (2, 1) => Some("process ownership live exit handoff poll"),
        (3, 1) => Some("process ownership live exit handoff read"),
        (2, 2) => Some("process ownership live exit handoff failed (poll timeout)"),
        (3, 2) => Some("process ownership live exit handoff failed (short read)"),
        (4, 1) => Some("process ownership live exit registration"),
        (4, 3) => Some("process ownership live exit handoff identity retired"),
        (4, 4) => Some("process ownership live exit registration failed without OS errno"),
        (5, 1) => Some("process ownership descriptor duplication"),
        (6, 1) => Some("process ownership descriptor flags"),
        (7, 5) => Some("process cancelled by enclosing owner before exec"),
        (7, 6) => Some("invalid process ownership ancestry"),
        (8, 1) => Some("process ownership live exit handoff clock"),
        _ => None,
    }
}
}
