//! Direct Child status ownership, separate from advisory kernel exit events.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub enum ProbeAction<S> {
    Reaped(S),
    Join,
    Pending,
}

/// An actual status or a native error takes precedence over an advisory exit event.
pub fn probe_action<S, E>(status: Result<Option<S>, E>, observed: bool, expired: bool)
    -> (action: Result<ProbeAction<S>, E>)
    ensures action == match status {
        Err(e) => Err(e),
        Ok(Some(s)) => Ok(ProbeAction::Reaped(s)),
        Ok(None) => if observed && !expired { Ok(ProbeAction::Join) } else { Ok(ProbeAction::Pending) },
    },
{
    match status {
        Err(error) => Err(error),
        Ok(Some(status)) => Ok(ProbeAction::Reaped(status)),
        Ok(None) if observed && !expired => Ok(ProbeAction::Join),
        Ok(None) => Ok(ProbeAction::Pending),
    }
}

/// A completed status is final. A transferred child has exactly one
/// status source, even while that source has nothing to publish.
pub fn resolve_status<S: Copy, E, T, W, D>(
    cached: &mut Option<S>, waiting: bool, owner: T, waiter: W, direct: D,
) -> (out: Result<Option<S>, E>)
    where W: FnOnce(T) -> Result<Option<S>, E>, D: FnOnce(T) -> Result<Option<S>, E>,
    requires
        (*old(cached)) is None && waiting ==> waiter.requires((owner,)),
        (*old(cached)) is None && !waiting ==> direct.requires((owner,)),
    ensures
        if (*old(cached)) is Some { out == Ok::<Option<S>, E>(*old(cached)) }
        else if waiting { waiter.ensures((owner,), out) }
        else { direct.ensures((owner,), out) },
        *final(cached) == match out { Ok(Some(s)) => Some(s), _ => *old(cached) },
{
    if let Some(s) = *cached { return Ok(Some(s)); }
    let result = if waiting { waiter(owner) } else { direct(owner) };
    if let Ok(Some(s)) = result { *cached = Some(s); }
    result
}

/// A published error also requires joining. A join failure takes precedence.
pub fn collect_probe<S, E, J>(published: Option<Result<S, E>>, join: J)
    -> (out: Result<Option<S>, E>)
    where J: FnOnce() -> Result<(), E>,
    requires published is Some ==> join.requires(()),
    ensures match published {
        None => out == Ok::<Option<S>, E>(None),
        Some(result) => exists|joined: Result<(), E>| #[trigger] join.ensures((), joined)
            && out == match joined {
                Err(e) => Err(e),
                Ok(()) => match result { Ok(s) => Ok(Some(s)), Err(e) => Err(e) },
            },
    },
{
    let result = match published { None => return Ok(None), Some(result) => result };
    match join() {
        Err(e) => Err(e),
        Ok(()) => match result { Ok(s) => Ok(Some(s)), Err(e) => Err(e) },
    }
}

pub fn apply_probe<S, E, T, R, J>(
    action: ProbeAction<S>, owner: T, reaped: R, start: J,
) -> (out: Result<Option<S>, E>)
    where R: FnOnce(T), J: FnOnce(T) -> Result<(), E>,
    requires
        action is Reaped ==> reaped.requires((owner,)),
        action is Join ==> start.requires((owner,)),
    ensures match action {
        ProbeAction::Reaped(s) => reaped.ensures((owner,), ()) && out == Ok::<Option<S>, E>(Some(s)),
        ProbeAction::Join => exists|started: Result<(), E>| #[trigger] start.ensures((owner,), started)
            && out == match started { Ok(()) => Ok(None), Err(e) => Err(e) },
        ProbeAction::Pending => out == Ok::<Option<S>, E>(None),
    },
{
    match action {
        ProbeAction::Reaped(s) => { reaped(owner); Ok(Some(s)) },
        ProbeAction::Join => match start(owner) { Ok(()) => Ok(None), Err(e) => Err(e) },
        ProbeAction::Pending => Ok(None),
    }
}

/// The thread owns the child only after a successful spawn. On failure
/// recover it from the shared slot before returning the original error.
pub fn install_waiter<C, W, E, F>(child: &mut Option<C>, waiter: &mut Option<W>,
    spawned: Result<W, E>, recover: F) -> (out: Result<(), E>)
    where F: FnOnce() -> Option<C>,
    requires spawned is Err ==> recover.requires(()),
    ensures match spawned {
        Ok(w) => out == Ok::<(), E>(()) && *final(waiter) == Some(w) && *final(child) == *old(child),
        Err(e) => out == Err::<(), E>(e) && *final(waiter) == *old(waiter)
            && recover.ensures((), *final(child)),
    },
{
    match spawned {
        Ok(w) => { *waiter = Some(w); Ok(()) },
        Err(e) => { *child = recover(); Err(e) },
    }
}

pub fn signal_owned<C, E, F>(complete: bool, child: Option<C>, signal: F) -> (out: Result<(), E>)
    where F: FnOnce(C) -> Result<(), E>,
    requires !complete && child is Some ==> signal.requires((child->Some_0,)),
    ensures if !complete && child is Some { signal.ensures((child->Some_0,), out) }
        else { out == Ok::<(), E>(()) },
{
    if complete { return Ok(()); }
    match child { Some(child) => signal(child), None => Ok(()) }
}

/// Reaping is still required when the best-effort kill fails.
pub fn cleanup_child<T, K, W>(complete: bool, owner: T, kill: K, wait: W)
    where K: FnOnce(T) -> T, W: FnOnce(T),
    requires
        !complete ==> kill.requires((owner,)),
        !complete ==> forall|t: T| #[trigger] kill.ensures((owner,), t) ==> wait.requires((t,)),
    ensures !complete ==> exists|t: T| #[trigger] kill.ensures((owner,), t) && wait.ensures((t,), ()),
{
    if !complete { wait(kill(owner)); }
}

pub fn mark_waited<S, E>(joined: &mut bool, result: Result<S, E>) -> (out: Result<S, E>)
    ensures out == result, *final(joined) == (*old(joined) || result is Ok),
{
    if result.is_ok() { *joined = true; }
    result
}
}

#[cfg(not(verus_keep_ghost))]
use std::{
    io,
    ops::{Deref, DerefMut},
    process::{Child, ExitStatus},
    sync::{Arc, Mutex},
    thread::JoinHandle,
};

#[cfg(not(verus_keep_ghost))]
#[cfg(feature = "retention-test")]
static STATUS_PROBES: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

#[cfg(not(verus_keep_ghost))]
/// Read actual monitor probes in the isolated completion-wait fixture.
#[cfg(feature = "retention-test")]
// verus-boundary df4c7c2bf239391463c24bb7f10270b6640f7573fbe8b020bca11a58c2e0010f Read the native atomic counter used by the isolated process monitor fixture.
pub fn direct_child_status_probe_count() -> usize {
    STATUS_PROBES.load(std::sync::atomic::Ordering::Relaxed)
}

#[cfg(not(verus_keep_ghost))]
struct ReapOnDrop {
    child: Child,
    joined: bool,
}
#[cfg(not(verus_keep_ghost))]
impl ReapOnDrop {
    // verus-boundary e66c1ee70b882347ae4625df463abd912ae6bf0f2011a07947a0df52d9ce8bdc Pass the kernel wait result to mark_waited and retain the original OS error.
    fn wait(&mut self) -> io::Result<ExitStatus> {
        mark_waited(&mut self.joined, self.child.wait())
    }
}
#[cfg(not(verus_keep_ghost))]
impl Drop for ReapOnDrop {
    // verus-boundary 9b32f84a86c6b31d2694a04d37e07993b5f45c6fd4277e9b60e801484a39f5aa Connect cleanup_child to the real Child kill and wait operations.
    fn drop(&mut self) {
        cleanup_child(
            self.joined,
            &mut self.child,
            |child| {
                let _ = child.kill();
                child
            },
            |child| {
                let _ = child.wait();
            },
        );
    }
}

#[cfg(not(verus_keep_ghost))]
struct WaitState {
    child: Option<ReapOnDrop>,
    result: Option<io::Result<ExitStatus>>,
}
#[cfg(not(verus_keep_ghost))]
struct Waiter {
    state: Arc<Mutex<WaitState>>,
    thread: JoinHandle<()>,
}

#[cfg(not(verus_keep_ghost))]
pub(crate) struct DirectChild {
    pid: u32,
    child: Option<ReapOnDrop>,
    waiter: Option<Waiter>,
    status: Option<ExitStatus>,
}

#[cfg(not(verus_keep_ghost))]
impl DirectChild {
    // verus-boundary b819b55c5eb1b7ceff26ba94907ff528476a3b3427c48c71994f1c570f234d12 Capture the kernel PID and acquire the native Child handle and pipe ownership.
    pub(crate) fn new(child: Child) -> Self {
        Self {
            pid: child.id(),
            child: Some(ReapOnDrop {
                child,
                joined: false,
            }),
            waiter: None,
            status: None,
        }
    }

    // verus-boundary 375b14f535a246c31368a45de45aab85f694836f2dd82a99e6fd39a708b3e7cc Return the kernel PID captured at spawn even after the handle passed to a waiter.
    pub(crate) fn id(&self) -> u32 {
        self.pid
    }

    // verus-boundary 02e6538a7dd1ac4e25dd720c6174b2ea9e42d8d017bded47200c3de1a0d8085a Count monitor observations in the native fixture and bind Child::try_wait.
    pub(crate) fn probe(
        &mut self,
        observed: bool,
        expired: bool,
        wake: impl FnOnce() + Send + 'static,
    ) -> io::Result<Option<ExitStatus>> {
        #[cfg(feature = "retention-test")]
        STATUS_PROBES.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        self.probe_with(observed, expired, wake, Child::try_wait)
    }

    // The dedicated fixture controls only the status-probe ordering; its exit
    // observation and the final Child status still come from the real kernel.
    // verus-boundary 04fb62b654d473865419e756e7ffb4b189cc510d2914b498a71ea3dab859263a Bind resolve_status, collect_probe and apply_probe to the locked publication, join and Child probe.
    pub(crate) fn probe_with(
        &mut self,
        observed: bool,
        expired: bool,
        wake: impl FnOnce() + Send + 'static,
        probe: impl FnOnce(&mut Child) -> io::Result<Option<ExitStatus>>,
    ) -> io::Result<Option<ExitStatus>> {
        let child = &mut self.child;
        resolve_status(
            &mut self.status,
            self.waiter.is_some(),
            &mut self.waiter,
            |slot| {
                let published = slot
                    .as_ref()
                    .expect("active Child waiter")
                    .state
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .result
                    .take();
                collect_probe(published, || {
                    slot.take()
                        .expect("active Child waiter")
                        .thread
                        .join()
                        .map_err(|_| io::Error::other("Child waiter panicked"))
                })
            },
            |slot| {
                let native = &mut child.as_mut().expect("direct Child owner").child;
                let action = probe_action(probe(native), observed, expired)?;
                apply_probe(
                    action,
                    child,
                    |owner| owner.as_mut().expect("direct Child owner").joined = true,
                    |owner| Self::start_join(owner, slot, wake),
                )
            },
        )
    }

    // NOTE_EXIT may precede waitability. The monitor retains the deadline
    // and cancellation while the blocking waiter owns the child.
    // verus-boundary 7de91aa4f2424b1c7a54f291172263c72bf1c6228a735392d26beab6da1740e1 Transfer the handle through a mutex, spawn the waiter, publish before waking and pass spawn to install_waiter.
    fn start_join(
        child: &mut Option<ReapOnDrop>,
        waiter: &mut Option<Waiter>,
        wake: impl FnOnce() + Send + 'static,
    ) -> io::Result<()> {
        let builder = std::thread::Builder::new().name("chrono-child-join".into());
        let state = Arc::new(Mutex::new(WaitState {
            child: None,
            result: None,
        }));
        state.lock().unwrap_or_else(|e| e.into_inner()).child = child.take();
        let joining = state.clone();
        let spawned = builder.spawn(move || {
            let mut child = joining
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .child
                .take()
                .expect("transferred Child");
            let result = child.wait();
            drop(child);
            // Publish the actual wait result before notifying. A final hint
            // cannot be consumed while that result is still unpublished.
            joining.lock().unwrap_or_else(|e| e.into_inner()).result = Some(result);
            wake();
        });
        let installed = spawned.map(|thread| Waiter {
            state: Arc::clone(&state),
            thread,
        });
        install_waiter(child, waiter, installed, || {
            state.lock().unwrap_or_else(|e| e.into_inner()).child.take()
        })
    }

    // verus-boundary f568636b58151e3981222caca6378de9b0bc172c60dcca76cfdc77c16c7e3956 Bind resolve_status to the thread join and blocking Child wait, translating missing OS status.
    pub(crate) fn wait(&mut self) -> io::Result<ExitStatus> {
        let child = &mut self.child;
        resolve_status(
            &mut self.status,
            self.waiter.is_some(),
            &mut self.waiter,
            |slot| {
                let waiter = slot.take().expect("active Child waiter");
                waiter
                    .thread
                    .join()
                    .map_err(|_| io::Error::other("Child waiter panicked"))?;
                waiter
                    .state
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .result
                    .take()
                    .transpose()
            },
            |_| {
                child
                    .as_mut()
                    .ok_or_else(|| io::Error::other("Child status unavailable"))?
                    .wait()
                    .map(Some)
            },
        )?
        .ok_or_else(|| io::Error::other("Child waiter returned no status"))
    }

    // verus-boundary de344af561e6ecf542a716f8a80a399ac7c345b2925f68efd6821c13273e6ba0 Pass only the retained Child handle to signal_owned for a native kill.
    pub(crate) fn kill(&mut self) -> io::Result<()> {
        // OwnedProcess terminates the registered group before joining. Never
        // signal a numeric PID after the child has passed to the waiter.
        signal_owned(self.status.is_some(), self.child.as_mut(), |owner| {
            owner.child.kill()
        })
    }
}

// Pipe extraction happens before any blocking join starts.
#[cfg(not(verus_keep_ghost))]
impl Deref for DirectChild {
    type Target = Child;
    // verus-boundary d8cfb9018d8aacdfe0cb1705b90fec55cf1e10f58e423f6489ef80c2ce6b18cc Borrow native Child pipes before transfer.
    fn deref(&self) -> &Child {
        &self.child.as_ref().expect("Child pipes before join").child
    }
}
#[cfg(not(verus_keep_ghost))]
impl DerefMut for DirectChild {
    // verus-boundary 1893f70991528adbc38d927514758c4d89f59a8dba5e8267e0480bd07698c77b Borrow native Child pipes mutably before transfer.
    fn deref_mut(&mut self) -> &mut Child {
        &mut self.child.as_mut().expect("Child pipes before join").child
    }
}
#[cfg(not(verus_keep_ghost))]
impl Drop for DirectChild {
    // verus-boundary f890c20aefc5891e9d3ccbe6146c62498e0e4ed369f512c153a9f0a9cc5c58d7 Bind cleanup_child to owned termination and blocking status collection.
    fn drop(&mut self) {
        cleanup_child(
            self.status.is_some(),
            self,
            |child| {
                let _ = child.kill();
                child
            },
            |child| {
                let _ = child.wait();
            },
        );
    }
}
