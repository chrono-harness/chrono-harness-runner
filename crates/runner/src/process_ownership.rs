//! Unix runner-owned launch tree. Anonymous inherited descriptors carry ownership,
//! never argv/environment policy. Each launcher reaps its own children on cancellation.
#[path = "process_control.rs"]
mod control;
#[cfg(not(verus_keep_ghost))]
use self::control::*;

#[cfg(not(verus_keep_ghost))]
use crate::ProcessFailure;
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeMap,
    fs::File,
    os::fd::{AsRawFd, FromRawFd},
    ptr::NonNull,
    sync::{
        Arc, OnceLock,
        atomic::{AtomicBool, AtomicI32, AtomicU8, AtomicU64, AtomicUsize, Ordering},
    },
    time::{Duration, Instant},
};
#[cfg(not(verus_keep_ghost))]
const TREE_FD: i32 = 198;
#[cfg(not(verus_keep_ghost))]
const CONTEXT_FD: i32 = 199;
#[cfg(not(verus_keep_ghost))]
const OBSERVER_FD: i32 = 200;
// Private copies must not alias the fixed inherited transport descriptors.
#[cfg(not(verus_keep_ghost))]
pub(crate) const PRIVATE_FD_MIN: i32 = 202;

#[repr(i32)]
#[cfg(not(verus_keep_ghost))]
enum LaunchStage {
    HandoffSend = 1,
    HandoffPoll,
    HandoffRead,
    Registration,
    Descriptors,
    DescriptorFlags,
    Ancestry,
    HandoffClock,
}
#[repr(i32)]
#[cfg(not(verus_keep_ghost))]
enum LaunchReason {
    Os = 1,
    Unavailable,
    IdentityRetired,
    MissingErrno,
    Cancelled,
    InvalidAncestry,
}
// Stack-only child errors. The private diagnostic follows the unchanged two-u64
// launch identity. No formatting, allocation or allocator-backed error may occur
// between fork and exec, even when publishing this record fails.
#[cfg(not(verus_keep_ghost))]
struct LaunchFailure {
    stage: LaunchStage,
    reason: LaunchReason,
    errno: i32,
}

// The existing private handoff socket also carries wake hints after the child
// has consumed its registration acknowledgement. Hints never establish exit.
#[derive(Clone)]
#[cfg(not(verus_keep_ghost))]
pub(crate) struct Wake(Arc<File>);
#[cfg(not(verus_keep_ghost))]
impl Wake {
    // verus-boundary cd4f08de228aa60a06d81db6a20b92b4d3cc6dd24c38530a94f6f282f3bbf87c Borrow the Unix wake descriptor from its Arc.
    pub(crate) fn notify(&self) {
        notify(self.0.as_raw_fd());
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 0bd9e9646f554386be2c5848ccbd24e641aa9dde424b39ba08a512f0766935a3 Send the advisory byte through libc without blocking.
fn notify(fd: i32) {
    let hint = 1u8;
    unsafe {
        libc::send(
            fd,
            (&hint as *const u8).cast(),
            1,
            libc::MSG_DONTWAIT | libc::MSG_NOSIGNAL,
        );
    }
}
#[cfg(not(verus_keep_ghost))]
impl LaunchFailure {
    // verus-boundary 2249e16f7827268f833b798d074d0d709b90a2b58ec913267a725877aa65079b Construct a stack record carrying the OS error number.
    fn os(stage: LaunchStage, errno: i32) -> Self {
        Self {
            stage,
            reason: LaunchReason::Os,
            errno,
        }
    }
    // verus-boundary aa899f98301bd89435d38912f46b71bc87bb8a63cca0333721525bddea28dd9e Read thread-local errno immediately after a failed syscall.
    fn last_os(stage: LaunchStage) -> Self {
        Self::os(
            stage,
            std::io::Error::last_os_error()
                .raw_os_error()
                .unwrap_or(libc::EINVAL),
        )
    }
    // verus-boundary c92b6cc11799ee2cad7d18081420c0e6032e94e412db3c900eec84bcc296de9c Construct a stack record for the native launch failure channel.
    fn owner(stage: LaunchStage, reason: LaunchReason) -> Self {
        Self {
            stage,
            reason,
            errno: 0,
        }
    }
    // verus-boundary fe3d9f87ba371bbb15db523c5e456df74f32ad4e2154eb87b9f4f6aee1579c9e Supply pwrite and errno observations to diagnostic_write and diagnostic_errno on the stack.
    fn publish(self, fd: i32) -> std::io::Error {
        let record = [self.stage as i32, self.reason as i32, self.errno];
        let bytes = unsafe {
            std::slice::from_raw_parts(record.as_ptr().cast::<u8>(), std::mem::size_of_val(&record))
        };
        // Partial diagnostics must not replace the original exec error.
        diagnostic_write(bytes.len(), |written| {
            let n = unsafe {
                libc::pwrite(
                    fd,
                    bytes[written..].as_ptr().cast(),
                    bytes.len() - written,
                    16 + written as libc::off_t,
                )
            };
            (
                n,
                n < 0 && std::io::Error::last_os_error().raw_os_error() == Some(libc::EINTR),
            )
        });
        std::io::Error::from_raw_os_error(diagnostic_errno(self.errno, libc::EINVAL))
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 877db4fa54cd6a26ae2e3ad44e61cd58efb3af9d6113fd8fbf3bf9593ebb08ea Sample CLOCK_MONOTONIC and translate the OS timespec to the handoff clock.
fn handoff_clock() -> Result<u128, LaunchFailure> {
    let mut now: libc::timespec = unsafe { std::mem::zeroed() };
    if unsafe { libc::clock_gettime(libc::CLOCK_MONOTONIC, &mut now) } < 0 {
        return Err(LaunchFailure::last_os(LaunchStage::HandoffClock));
    }
    Ok((now.tv_sec as u128)
        .saturating_mul(1_000_000_000)
        .saturating_add(now.tv_nsec as u128))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary f67fa02c83fbe2423173ea304b75fb08fdced41140c7e7b1d3d64d1a9a7146b1 Read the platform clock and pass the native timespec to time_ns.
fn monotonic_ns() -> Option<u64> {
    // Match std::time::Instant, including Apple's suspend behavior. The
    // process-local representation of Instant itself cannot cross this mapping.
    #[cfg(target_vendor = "apple")]
    let clock = libc::CLOCK_UPTIME_RAW;
    #[cfg(not(target_vendor = "apple"))]
    let clock = libc::CLOCK_MONOTONIC;
    let mut now: libc::timespec = unsafe { std::mem::zeroed() };
    if unsafe { libc::clock_gettime(clock, &mut now) } < 0 {
        return None;
    }
    time_ns(now.tv_sec, now.tv_nsec)
}
// The shared observer can run in a different process. Use the same monotonic
// clock domain; an unavailable or unrepresentable reading supplies no evidence.
#[cfg(not(verus_keep_ghost))]
// verus-boundary d04ae1afd123bb4ebcc5650f15286c7edc44b345b55f1f16091c9514722fa9da Pass the native Duration and process clock sample to deadline_ns.
pub(crate) fn terminal_deadline(timeout: Duration) -> Option<u64> {
    deadline_ns(monotonic_ns(), timeout.as_nanos())
}
#[repr(C)]
#[cfg(not(verus_keep_ghost))]
struct Slot {
    state: AtomicU8,
    cancelled: AtomicBool,
    pid: AtomicI32,
    parent: AtomicUsize,
    generation: AtomicUsize,
    terminal: AtomicBool,
    reaped: AtomicBool,
    terminal_observed_ns: AtomicU64,
    launcher_terminal: AtomicBool,
}
#[repr(C)]
#[cfg(not(verus_keep_ghost))]
struct Shared {
    magic: u64,
    next_generation: AtomicUsize,
    receive_errors: AtomicU64,
    incomplete_handoffs: AtomicU64,
    slots: [Slot; CAPACITY],
}
// One observer writes each packed counter/detail observation. Readers obtain
// both in one load; a later receive failure cannot replace only the detail.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 08266abe84c4843a97f574c7c87c5e66470cf5f6d3530c8b007e1abb6d4a2b82 Pack next_count and the native detail into one atomic release store.
fn observe_receive_failure(observation: &AtomicU64, detail: i32) {
    let count = next_count(observation.load(Ordering::Relaxed));
    observation.store((count << 32) | detail as u32 as u64, Ordering::Release);
}
#[derive(Clone, Copy)]
#[cfg(not(verus_keep_ghost))]
struct ReceiveSnapshot {
    errors: u64,
    incomplete: u64,
}
#[cfg(not(verus_keep_ghost))]
impl ReceiveSnapshot {
    // verus-boundary 4da0bf019040107e77ac68ab56468aaae0c8dd7175a1da31a6ed2fe65fdfc17d Acquire the shared observer counters from the mapping.
    fn read(shared: &Shared) -> Self {
        Self {
            errors: shared.receive_errors.load(Ordering::Acquire),
            incomplete: shared.incomplete_handoffs.load(Ordering::Acquire),
        }
    }
    // verus-boundary e1cbd037a55919c679f7eaac4d72f05b34d8076ca261a8a62b7b8df3cfc66d58 Render native error strings and observation_delta results.
    fn describe_since(self, before: Self) -> String {
        let mut details = Vec::new();
        if let Some(count) = observation_delta(before.errors, self.errors) {
            details.push(format!(
                "observer receive failures during launch: {}; last recvmsg error: {}",
                count,
                std::io::Error::from_raw_os_error(self.errors as i32)
            ));
        }
        if let Some(count) = observation_delta(before.incomplete, self.incomplete) {
            details.push(format!(
                "observer incomplete handoffs during launch: {}; last msg_flags: {}",
                count, self.incomplete as i32
            ));
        }
        if details.is_empty() {
            String::new()
        } else {
            format!(
                "; {} (shared observer observations, not attributed to this child)",
                details.join("; ")
            )
        }
    }
}
#[cfg(not(verus_keep_ghost))]
struct Tree {
    file: File,
    memory: NonNull<Shared>,
    registration: Arc<File>,
    observer: Option<ExitObserver>,
}
// MAP_SHARED is synchronized exclusively by the atomic slot protocol.
#[cfg(not(verus_keep_ghost))]
unsafe impl Send for Tree {}
#[cfg(not(verus_keep_ghost))]
unsafe impl Sync for Tree {}
#[cfg(not(verus_keep_ghost))]
impl Drop for Tree {
    // verus-boundary 2dac942cee2a3b3542581fc6703fdaed0de1a95a279576adab8447e63133830f Join the observer handle before unmapping the shared allocation.
    fn drop(&mut self) {
        if let Some(mut observer) = self.observer.take() {
            observer.join();
        }
        unsafe {
            libc::munmap(self.memory.as_ptr().cast(), std::mem::size_of::<Shared>());
        }
    }
}
#[cfg(not(verus_keep_ghost))]
impl Tree {
    // verus-boundary 9bd97b5332855e8fe6f1d5212691ead1d5a01e8f1ab848cfbbc5317c8560dedf Borrow the live mmap through its non-null address.
    fn memory(&self) -> &Shared {
        unsafe { self.memory.as_ref() }
    }
    // verus-boundary bfa7d695aacf869b92f0e93d6db425b8e8d8d9c1ab6679972818a1baeb8510fa Borrow the slot array for the mapping lifetime.
    fn slots(&self) -> &[Slot; CAPACITY] {
        unsafe { &self.memory.as_ref().slots }
    }
    // verus-boundary 66ea12a8ae2ad51c20aabd43996fb641969659003b7462db5bee34b8b01aee05 Check the native mapping size and obtain the shared memory address from mmap.
    fn map(file: File, registration: File) -> Result<Arc<Self>, ProcessFailure> {
        if file.metadata().map_err(ProcessFailure::from)?.len()
            != std::mem::size_of::<Shared>() as u64
        {
            return Err("process ownership descriptor size mismatch".into());
        }
        let p = unsafe {
            libc::mmap(
                std::ptr::null_mut(),
                std::mem::size_of::<Shared>(),
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_SHARED,
                file.as_raw_fd(),
                0,
            )
        };
        if p == libc::MAP_FAILED {
            let error = std::io::Error::last_os_error();
            return Err(ProcessFailure::native(
                "E_PROCESS_OWNERSHIP_MAP",
                format!("process ownership map: {error}"),
                error,
            ));
        }
        Ok(Arc::new(Self {
            file,
            memory: NonNull::new(p.cast()).unwrap(),
            registration: Arc::new(registration),
            observer: None,
        }))
    }
    // verus-boundary 491ee0b52ff0c0cf9eb476b338cae4d44c84c7f40aca9ec0a208632088d68e3b Create the backing file and Unix datagram pair and initialize atomics before starting the observer.
    fn create() -> Result<Arc<Self>, ProcessFailure> {
        let file = high_descriptor(tempfile::tempfile().map_err(ProcessFailure::from)?)?;
        file.set_len(std::mem::size_of::<Shared>() as u64)
            .map_err(ProcessFailure::from)?;
        let (sender, receiver) =
            std::os::unix::net::UnixDatagram::pair().map_err(ProcessFailure::from)?;
        let mut tree = Self::map(
            file,
            high_descriptor(File::from(std::os::fd::OwnedFd::from(sender)))?,
        )?;
        unsafe {
            tree.memory.as_ptr().write(Shared {
                magic: MAGIC,
                next_generation: AtomicUsize::new(1),
                receive_errors: AtomicU64::new(0),
                incomplete_handoffs: AtomicU64::new(0),
                slots: std::array::from_fn(|_| Slot {
                    state: AtomicU8::new(0),
                    cancelled: AtomicBool::new(false),
                    pid: AtomicI32::new(0),
                    parent: AtomicUsize::new(CAPACITY),
                    generation: AtomicUsize::new(0),
                    terminal: AtomicBool::new(false),
                    reaped: AtomicBool::new(false),
                    terminal_observed_ns: AtomicU64::new(0),
                    launcher_terminal: AtomicBool::new(false),
                }),
            });
        }
        let observer = ExitObserver::start(
            File::from(std::os::fd::OwnedFd::from(receiver)),
            tree.registration.clone(),
            tree.memory.as_ptr() as usize,
        )?;
        Arc::get_mut(&mut tree).unwrap().observer = Some(observer);
        Ok(tree)
    }
    // verus-boundary 0d21ddcdc72e3fee451f25a77689d36a777e815ccf87256a413ad0ba928cb7e7 Apply ancestry to the mapping and accept only a root termination.
    fn cancelled(&self, index: usize) -> bool {
        cancellation(self.slots(), index) != Ancestry::Root
    }
    // verus-boundary 9e06cfd7f4a6e20fd8329c787ce6ec4b6293921bcef715e9bd4fdf694a5fd1b1 Borrow the mapped slots for descendant.
    fn descendant(&self, index: usize, ancestor: usize) -> bool {
        descendant(self.slots(), index, ancestor)
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 13a4d2b9d9c3ceb649b9e022bcd78722ddfcaf46a35be675b699973cd2f51e83 Pass atomic cancellation and parent reads to ancestry in acquisition order.
fn cancellation(slots: &[Slot; CAPACITY], index: usize) -> Ancestry {
    ancestry(index, |i| {
        let slot = &slots[i];
        if slot.cancelled.load(Ordering::Acquire) {
            None
        } else {
            Some(slot.parent.load(Ordering::Acquire))
        }
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary d4048872fe90a0ff3bbd269419afe113917490548c3e7a745908ce8109e02b45 Supply mapped parent loads to descends.
fn descendant(slots: &[Slot; CAPACITY], index: usize, ancestor: usize) -> bool {
    descends(index, ancestor, |i| slots[i].parent.load(Ordering::Acquire))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary fe46594b61777931098d367e596672a9a36c312cb42be3dc1b0770c0b89d4c6a Duplicate the Unix descriptor with F_DUPFD_CLOEXEC.
fn high_descriptor(file: File) -> Result<File, ProcessFailure> {
    let fd = unsafe { libc::fcntl(file.as_raw_fd(), libc::F_DUPFD_CLOEXEC, PRIVATE_FD_MIN) };
    if fd < 0 {
        return Err(std::io::Error::last_os_error().into());
    }
    Ok(unsafe { File::from_raw_fd(fd) })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 3e0c5b98136adc2551982a05765e3310dc7ab2e16846fe83d3f0f9a7ce52ba40 Cache inherited descriptors in OnceLock and pass pread results to ownership_header and context_slot.
fn inherited() -> Result<Option<(Arc<Tree>, usize, usize)>, ProcessFailure> {
    static INHERITED: OnceLock<Result<Option<(Arc<Tree>, usize, usize)>, Arc<ProcessFailure>>> =
        OnceLock::new();
    INHERITED
        .get_or_init(|| {
            (|| -> Result<_, ProcessFailure> {
                // Transport descriptors survive exec. A CLOEXEC descriptor at
                // this number was opened by this process, possibly before its
                // first engine call; it is not an inherited ownership tree.
                let flags = unsafe { libc::fcntl(TREE_FD, libc::F_GETFD) };
                if !inherited_fd(flags, libc::FD_CLOEXEC) {
                    return Ok(None);
                }
                let mut magic = 0u64;
                let n = unsafe { libc::pread(TREE_FD, (&mut magic as *mut u64).cast(), 8, 0) };
                let error = (n < 0).then(std::io::Error::last_os_error);
                match ownership_header(
                    n,
                    error.as_ref().and_then(|e| e.raw_os_error()) == Some(libc::EBADF),
                    magic,
                ) {
                    Header::Absent => return Ok(None),
                    Header::Error => {
                        return Err(ProcessFailure::native(
                            "E_PROCESS_OWNERSHIP_READ",
                            "process ownership descriptor read",
                            error.unwrap(),
                        ));
                    }
                    Header::Collision => {
                        return Err("process ownership descriptor collision".into());
                    }
                    Header::Context => {}
                }
                let mut context = [CAPACITY as u64, 0];
                let n = unsafe { libc::pread(CONTEXT_FD, context.as_mut_ptr().cast(), 16, 0) };
                if n < 0 {
                    return Err(ProcessFailure::native(
                        "E_PROCESS_OWNERSHIP_CONTEXT_READ",
                        "process ownership context missing",
                        std::io::Error::last_os_error(),
                    ));
                }
                let index =
                    context_slot(n, context[0]).ok_or("process ownership context missing")?;
                let fd = unsafe { libc::fcntl(TREE_FD, libc::F_DUPFD_CLOEXEC, PRIVATE_FD_MIN) };
                if fd < 0 {
                    return Err(std::io::Error::last_os_error().into());
                }
                let observer_fd =
                    unsafe { libc::fcntl(OBSERVER_FD, libc::F_DUPFD_CLOEXEC, PRIVATE_FD_MIN) };
                if observer_fd < 0 {
                    let error = std::io::Error::last_os_error();
                    return Err(ProcessFailure::native(
                        "E_PROCESS_OWNERSHIP_OBSERVER",
                        "process ownership exit observer missing",
                        error,
                    ));
                }
                let tree = Tree::map(unsafe { File::from_raw_fd(fd) }, unsafe {
                    File::from_raw_fd(observer_fd)
                })?;
                Ok(Some((tree, index, context[1] as usize)))
            })()
            .map_err(Arc::new)
        })
        .clone()
        .map_err(ProcessFailure::shared)
}
#[cfg(not(verus_keep_ghost))]
pub(crate) struct Launch {
    tree: Arc<Tree>,
    receive_before: ReceiveSnapshot,
    index: usize,
    context: File,
    acknowledged: AtomicBool,
    acknowledgement: File,
    acknowledgement_sender: Arc<File>,
}
#[cfg(not(verus_keep_ghost))]
impl Drop for Launch {
    // verus-boundary 410451c720163fffc208a776b0c44941572d5ef27b039ce6f1b8e07266b10c12 Publish release_request by atomic store and wake the observer.
    fn drop(&mut self) {
        let slot = &self.tree.slots()[self.index];
        // A crashed nested owner must not let its ancestry slot be reused by
        // an unrelated launch while retained descendants still reference it.
        // Only the observer releases acknowledged slots for reuse, after its
        // current batch of identity events has finished writing their markers.
        if let Some(state) = release_request(self.acknowledged.load(Ordering::Acquire)) {
            slot.state.store(state, Ordering::Release);
            notify(self.tree.registration.as_raw_fd());
        }
    }
}
#[cfg(not(verus_keep_ghost))]
impl Launch {
    /// Read only this already registered launch identity; no process discovery
    /// or additional ownership/terminal observation is performed.
    // verus-boundary 6f7a5f4eb8429388cbdbd868cd452cb007cebd4fa11bffc6ea4c17a58f4a6742 Trace atomic identity observations.
    pub(crate) fn log_identity(&self) {
        let slot = &self.tree.slots()[self.index];
        tracing::debug!(
            event_id = "process.ownership_identity",
            slot = self.index,
            generation = slot.generation.load(Ordering::Acquire),
            parent_slot = slot.parent.load(Ordering::Acquire),
            "registered launch identity; parent sentinel means root"
        );
    }
    // verus-boundary 7389fe17979b595686319e86230a2a5c961c38735265a05733ffa0a3f82172d3 Acquire Unix handles, supply atomics to parent_live, reserve and may_launch, and write the context file.
    pub(crate) fn prepare() -> Result<Self, ProcessFailure> {
        let (tree, parent, parent_generation) = match inherited()? {
            Some(v) => v,
            None => (Tree::create()?, CAPACITY, 0),
        };
        if !parent_live(
            parent,
            parent_generation,
            || tree.slots()[parent].state.load(Ordering::Acquire),
            || tree.slots()[parent].generation.load(Ordering::Acquire),
        ) {
            return Err("process ownership inherited launch identity retired".into());
        }
        // Acquire fallible resources before publishing a reservation. A failed
        // descriptor allocation has no launched child and must not strand a slot.
        let context = high_descriptor(tempfile::tempfile().map_err(ProcessFailure::from)?)?;
        let (acknowledgement, acknowledgement_sender) =
            std::os::unix::net::UnixStream::pair().map_err(ProcessFailure::from)?;
        let acknowledgement =
            high_descriptor(File::from(std::os::fd::OwnedFd::from(acknowledgement)))?;
        let acknowledgement_sender = high_descriptor(File::from(std::os::fd::OwnedFd::from(
            acknowledgement_sender,
        )))?;
        let index = reserve(|i| {
            tree.slots()[i]
                .state
                .compare_exchange(0, 1, Ordering::AcqRel, Ordering::Acquire)
                .is_ok()
        })
        .ok_or("process ownership capacity exhausted")?;
        let slot = &tree.slots()[index];
        slot.pid.store(0, Ordering::Release);
        slot.generation.store(
            tree.memory().next_generation.fetch_add(1, Ordering::AcqRel),
            Ordering::Release,
        );
        slot.terminal.store(false, Ordering::Release);
        slot.reaped.store(false, Ordering::Release);
        slot.terminal_observed_ns.store(0, Ordering::Release);
        slot.launcher_terminal.store(false, Ordering::Release);
        slot.cancelled.store(false, Ordering::Release);
        slot.parent.store(parent, Ordering::Release);
        slot.state.store(2, Ordering::Release);
        let launch = Self {
            receive_before: ReceiveSnapshot::read(tree.memory()),
            tree,
            index,
            context,
            acknowledged: AtomicBool::new(true),
            acknowledgement,
            acknowledgement_sender: Arc::new(acknowledgement_sender),
        };
        use std::os::unix::fs::FileExt;
        launch
            .context
            .write_all_at(&(index as u64).to_ne_bytes(), 0)
            .map_err(ProcessFailure::from)?;
        launch
            .context
            .write_all_at(
                &(launch.tree.slots()[index]
                    .generation
                    .load(Ordering::Acquire) as u64)
                    .to_ne_bytes(),
                8,
            )
            .map_err(ProcessFailure::from)?;
        if !may_launch(launch.cancelled(), parent, parent_generation, || {
            launch.tree.slots()[parent]
                .generation
                .load(Ordering::Acquire)
        }) {
            return Err("process cancelled by enclosing owner before launch".into());
        }
        Ok(launch)
    }
    // verus-boundary 617f51c791b50d7f18400b5078eff3edab7df2ddfc8bc435942f194a070c810f Bind pre_exec, dup2 and fcntl to configure_three and the mapped ancestry walk.
    pub(crate) fn configure(&self, command: &mut std::process::Command) {
        use std::os::unix::process::CommandExt;
        let tree_fd = self.tree.file.as_raw_fd();
        let context_fd = self.context.as_raw_fd();
        let memory = self.tree.memory.as_ptr() as usize;
        let index = self.index;
        let observer_fd = self.tree.registration.as_raw_fd();
        let acknowledgement_fd = self.acknowledgement.as_raw_fd();
        let sender_fd = self.acknowledgement_sender.as_raw_fd();
        unsafe {
            command.pre_exec(move || {
                let result = (|| {
                    let shared = &*(memory as *const Shared);
                    shared.slots[index]
                        .pid
                        .store(libc::getpid(), Ordering::Release);
                    register_exit(
                        observer_fd,
                        acknowledgement_fd,
                        sender_fd,
                        index,
                        shared.slots[index].generation.load(Ordering::Acquire),
                    )?;
                    if !configure_three(
                        || libc::dup2(tree_fd, TREE_FD),
                        || libc::dup2(context_fd, CONTEXT_FD),
                        || libc::dup2(observer_fd, OBSERVER_FD),
                    ) {
                        return Err(LaunchFailure::last_os(LaunchStage::Descriptors));
                    }
                    if !configure_three(
                        || libc::fcntl(TREE_FD, libc::F_SETFD, 0),
                        || libc::fcntl(CONTEXT_FD, libc::F_SETFD, 0),
                        || libc::fcntl(OBSERVER_FD, libc::F_SETFD, 0),
                    ) {
                        return Err(LaunchFailure::last_os(LaunchStage::DescriptorFlags));
                    }
                    match cancellation(&shared.slots, index) {
                        Ancestry::Root => Ok(()),
                        Ancestry::Cancelled => Err(LaunchFailure::owner(
                            LaunchStage::Ancestry,
                            LaunchReason::Cancelled,
                        )),
                        Ancestry::Invalid => Err(LaunchFailure::owner(
                            LaunchStage::Ancestry,
                            LaunchReason::InvalidAncestry,
                        )),
                    }
                })();
                result.map_err(|failure| failure.publish(context_fd))
            });
        }
    }
    // verus-boundary 8299f7f47c691acf782752119faa7896ec7b7aa524a9b4147cd716257ff6c36e Read and render the native diagnostic record using failure_detail.
    pub(crate) fn spawn_error(&self, error: &std::io::Error) -> String {
        use std::os::unix::fs::FileExt;
        let observations =
            ReceiveSnapshot::read(self.tree.memory()).describe_since(self.receive_before);
        let mut bytes = [0u8; 12];
        if self.context.read_exact_at(&mut bytes, 16).is_err() {
            return format!("{error}{observations}");
        }
        let [stage, reason, errno] = std::array::from_fn(|i| {
            i32::from_ne_bytes(bytes[i * 4..i * 4 + 4].try_into().unwrap())
        });
        // Render only in the parent, after spawn has returned and reaped a
        // failed pre-exec child. Incomplete or unknown records are diagnostic
        // absence, never evidence of a process exit or successful registration.
        let Some(detail) = failure_detail(stage, reason) else {
            return format!("{error}{observations}");
        };
        if errno == 0 {
            format!("{error}; {detail}{observations}")
        } else {
            format!(
                "{error}; {detail}: {}{observations}",
                std::io::Error::from_raw_os_error(errno)
            )
        }
    }
    /// The parent records raw observations separately from the spawn cause.
    /// Shared receive counters cannot establish attribution to this child.
    // verus-boundary ef0f609dc7e77563935031866a5f2788b29f86cea9dbb39eed168e38392f07ba Serialize pre-exec bytes and observation_delta into native JSON.
    pub(crate) fn spawn_observation(&self) -> serde_json::Value {
        use std::os::unix::fs::FileExt;
        let now = ReceiveSnapshot::read(self.tree.memory());
        let mut bytes = [0u8; 12];
        let pre_exec = match self.context.read_exact_at(&mut bytes, 16) {
            Ok(()) => {
                let [stage, reason, errno] = std::array::from_fn(|i| {
                    i32::from_ne_bytes(bytes[i * 4..i * 4 + 4].try_into().unwrap())
                });
                serde_json::json!({"stage":stage,"reason":reason,"errno":errno})
            }
            Err(error) => serde_json::json!({
                "unavailable": crate::process_error::Failure::wrap(
                    "E_PROCESS_OWNERSHIP_DIAGNOSTIC_READ", "pre-exec diagnostic unavailable",
                    crate::process_error::NativeIoError::new(error),
                ).record()
            }),
        };
        serde_json::json!({
            "pre_exec": pre_exec,
            "observer": {
                "attributed_to_child": false,
                "receive_errors_before": self.receive_before.errors >> 32,
                "receive_errors_after": now.errors >> 32,
                "last_receive_errno": observation_delta(self.receive_before.errors, now.errors).map(|_| now.errors as i32),
                "incomplete_handoffs_before": self.receive_before.incomplete >> 32,
                "incomplete_handoffs_after": now.incomplete >> 32,
                "last_msg_flags": observation_delta(self.receive_before.incomplete, now.incomplete).map(|_| now.incomplete as i32),
            }
        })
    }
    // verus-boundary be06b6ffcf90efd027f8f7e7089f3458fd5bff7e6901daa211171997a99d8ca0 Borrow the launch mapping for the bounded cancellation walk.
    pub(crate) fn cancelled(&self) -> bool {
        self.tree.cancelled(self.index)
    }
    // verus-boundary e2b882eba2ce8fa5690bbd84f96796e4cfa9317954177c5f0d5fec387589bdca Acquire the recorded monotonic timestamp for timely.
    pub(crate) fn observed_exit_before(&self, deadline: Option<u64>) -> bool {
        let observed = self.tree.slots()[self.index]
            .terminal_observed_ns
            .load(Ordering::Acquire);
        timely(observed, deadline)
    }
    // verus-boundary db86eea6eef1f9ddf08df12ab4df08c4659893f84b0ae959dd7a57b59cfdb6a2 Serialize independent atomic loads and slot_report buckets into JSON.
    pub(crate) fn monitor_observation(&self) -> serde_json::Value {
        let slots = self.tree.slots();
        let slot = &slots[self.index];
        let mut states = [0usize; 5];
        let mut launches = Vec::new();
        for (index, slot) in slots.iter().enumerate() {
            let state = slot.state.load(Ordering::Acquire);
            let (bucket, visible) = slot_report(state);
            states[bucket] += 1;
            if visible {
                let parent = slot.parent.load(Ordering::Acquire);
                launches.push(serde_json::json!({
                    "slot":index,
                    "generation":slot.generation.load(Ordering::Acquire),
                    "state":state,
                    "parent_slot":(parent < CAPACITY).then_some(parent),
                    "child_pid":slot.pid.load(Ordering::Acquire),
                    "terminal":slot.terminal.load(Ordering::Acquire),
                    "reaped":slot.reaped.load(Ordering::Acquire),
                    "terminal_observed_ns":slot.terminal_observed_ns.load(Ordering::Acquire),
                    "launcher_terminal":slot.launcher_terminal.load(Ordering::Acquire),
                    "cancelled":slot.cancelled.load(Ordering::Acquire),
                }));
            }
        }
        let parent = slot.parent.load(Ordering::Acquire);
        let parent = slots.get(parent).map(|slot| {
            serde_json::json!({
                "state":slot.state.load(Ordering::Acquire),
                "generation":slot.generation.load(Ordering::Acquire),
                "cancelled":slot.cancelled.load(Ordering::Acquire),
                "terminal":slot.terminal.load(Ordering::Acquire),
                "reaped":slot.reaped.load(Ordering::Acquire),
            })
        });
        serde_json::json!({
            "consistency":"independent atomic reads",
            "slot":self.index,
            "generation":slot.generation.load(Ordering::Acquire),
            "state":slot.state.load(Ordering::Acquire),
            "child_pid":slot.pid.load(Ordering::Acquire),
            "terminal":slot.terminal.load(Ordering::Acquire),
            "reaped":slot.reaped.load(Ordering::Acquire),
            "terminal_observed_ns":slot.terminal_observed_ns.load(Ordering::Acquire),
            "observed_at_ns":monotonic_ns(),
            "launcher_terminal":slot.launcher_terminal.load(Ordering::Acquire),
            "cancelled":slot.cancelled.load(Ordering::Acquire),
            "inherited_cancellation":self.cancelled(),
            "parent":parent,
            "slot_counts":{"vacant":states[0],"initializing":states[1],
                "active":states[2],"released":states[3],"unknown":states[4]},
            "launches":launches,
        })
    }
    // verus-boundary 7abdfc03b97ae2fc8039ef84e3a11133c968fe3ceb3882c5342df67642458f43 Clone an Arc for the live acknowledgement endpoint.
    pub(crate) fn wake(&self) -> Wake {
        Wake(self.acknowledgement_sender.clone())
    }
    // verus-boundary 0444fecc228ad4a21e9e0e8e8076f368701548d7fae0b6eba4256acfd4003fab Poll with poll_ms and consume only advisory bytes.
    pub(crate) fn wait_for_wake(&self, interval: Duration) {
        let mut pending = libc::pollfd {
            fd: self.acknowledgement.as_raw_fd(),
            events: libc::POLLIN,
            revents: 0,
        };
        let timeout = poll_ms(interval.as_millis());
        if unsafe { libc::poll(&mut pending, 1, timeout) } > 0 {
            // Consume only an advisory notification. The process monitor must
            // still probe Child::try_wait and enforce cancellation/output bounds.
            let mut hints = [0u8; 32];
            unsafe {
                libc::recv(
                    pending.fd,
                    hints.as_mut_ptr().cast(),
                    hints.len(),
                    libc::MSG_DONTWAIT,
                );
            }
        }
    }
    /// Cancellation is scoped to this launch. Allow nested engines to kill and
    /// reap their children before terminating the enclosing group. If an owner
    /// crashed, terminate only its explicitly recorded groups and report failure.
    // verus-boundary dc97468bb9cfe04f77f6de6a1c88b4fc991abe5f108e3b8ac753bf0d558cd7f3 Drive drain_step and drain_until with Instant, live_child observations and signals to verified groups.
    pub(crate) fn drain(&self) -> bool {
        self.tree.slots()[self.index]
            .cancelled
            .store(true, Ordering::Release);
        // Wake the sole existing observer so it can relay cancellation to live
        // nested launches, including those waiting with no output activity.
        notify(self.tree.registration.as_raw_fd());
        let start = Instant::now();
        let mut forced = false;
        loop {
            let descendants: Vec<_> = self
                .tree
                .slots()
                .iter()
                .enumerate()
                .filter(|(i, s)| {
                    live_child(
                        *i,
                        self.index,
                        || s.state.load(Ordering::Acquire),
                        || self.tree.descendant(*i, self.index),
                    )
                })
                .map(|(_, s)| s.pid.load(Ordering::Acquire))
                .collect();
            let initializing = self
                .tree
                .slots()
                .iter()
                .any(|s| s.state.load(Ordering::Acquire) == 1);
            match drain_step(descendants.is_empty(), initializing, forced, || {
                start.elapsed().as_millis()
            }) {
                Drain::Done(success) => return success,
                Drain::Wait => {}
                Drain::Force => {
                    // Leave half the original allowance for kernel completion.
                    forced = true;
                    let slot = &self.tree.slots()[self.index];
                    if let Some(group) = owner_group(slot.terminal.load(Ordering::Acquire), || {
                        slot.pid.load(Ordering::Acquire)
                    }) {
                        unsafe {
                            libc::kill(group, libc::SIGKILL);
                        }
                    }
                    for group in descendants.into_iter().filter_map(killed_group) {
                        unsafe {
                            libc::kill(group, libc::SIGKILL);
                        }
                    }
                }
            }
            let Some(ms) = drain_until(start.elapsed().as_millis(), || start.elapsed().as_millis())
            else {
                self.acknowledged.store(false, Ordering::Release);
                return false;
            };
            self.wait_for_wake(Duration::from_millis(ms).saturating_sub(start.elapsed()));
        }
    }
}

// The first engine owns one joined observer for its finite launch tree. Children
// hand off a live identity before exec; the observer stays with the surviving
// root even if an intermediate launcher is killed. No process discovery occurs.
#[cfg(not(verus_keep_ghost))]
struct ExitObserver {
    stop: Arc<AtomicBool>,
    wake: Arc<File>,
    thread: Option<std::thread::JoinHandle<()>>,
}
#[cfg(not(verus_keep_ghost))]
impl ExitObserver {
    // verus-boundary 98c390e6ab34e00b29f9cf24817a08816b0bcb5dc3fc06114de111cf20b4445d Wake and join the OS observer thread and trace its returned status.
    fn join(&mut self) {
        self.stop.store(true, Ordering::Release);
        notify(self.wake.as_raw_fd());
        if let Some(thread) = self.thread.take() {
            tracing::debug!(
                event_id = "process.observer_join",
                "joining the existing kernel exit observer"
            );
            let result = thread.join();
            tracing::debug!(
                event_id = "process.observer_joined",
                panicked = result.is_err(),
                "kernel exit observer join returned"
            );
        }
    }
    // verus-boundary 2c773896d5f77d4b4868b79031805f3c6551eb7fc7fc4ff0374c81d967d6a11d Drive the Unix recvmsg and kernel wait loop with packet, register_cookie, active, completion and recycle decisions.
    fn start(receiver: File, wake: Arc<File>, memory: usize) -> Result<Self, ProcessFailure> {
        let flags = unsafe { libc::fcntl(receiver.as_raw_fd(), libc::F_GETFL) };
        if flags < 0
            || unsafe {
                libc::fcntl(
                    receiver.as_raw_fd(),
                    libc::F_SETFL,
                    flags | libc::O_NONBLOCK,
                )
            } < 0
        {
            return Err(std::io::Error::last_os_error().into());
        }
        let mut identities = ExitIdentities::new()?;
        let stop = Arc::new(AtomicBool::new(false));
        let stopping = stop.clone();
        let thread = std::thread::Builder::new()
            .name("chrono-owned-exits".into())
            .spawn(move || {
                let shared = unsafe { &*(memory as *const Shared) };
                let mut wake = BTreeMap::new();
                while !stopping.load(Ordering::Acquire) {
                    let mut changed = false;
                    // Receive only explicit launch handoffs. The reply descriptor is
                    // specific to this child, so sibling registrations cannot steal it.
                    loop {
                        let mut data = [0usize; 4];
                        let mut control = [0usize; 8];
                        let mut iov = libc::iovec {
                            iov_base: data.as_mut_ptr().cast(),
                            iov_len: std::mem::size_of_val(&data),
                        };
                        let mut msg: libc::msghdr = unsafe { std::mem::zeroed() };
                        msg.msg_iov = &mut iov;
                        msg.msg_iovlen = 1;
                        msg.msg_control = control.as_mut_ptr().cast();
                        msg.msg_controllen = std::mem::size_of_val(&control) as _;
                        let n = unsafe { libc::recvmsg(receiver.as_raw_fd(), &mut msg, 0) };
                        if n < 0 {
                            let errno = std::io::Error::last_os_error()
                                .raw_os_error()
                                .unwrap_or(libc::EINVAL);
                            if receive_error(errno, libc::EAGAIN, libc::EINTR) {
                                observe_receive_failure(&shared.receive_errors, errno);
                            }
                            break;
                        }
                        let header = unsafe { libc::CMSG_FIRSTHDR(&msg) };
                        match packet(n, std::mem::size_of_val(&data), !header.is_null()) {
                            Packet::Hint => {
                                changed = true;
                                continue;
                            }
                            Packet::Incomplete => {
                                observe_receive_failure(&shared.incomplete_handoffs, msg.msg_flags);
                                continue;
                            }
                            Packet::Handoff => {}
                        }
                        let reply =
                            unsafe { File::from_raw_fd(*(libc::CMSG_DATA(header).cast::<i32>())) };
                        let [index, generation, pid, launcher] = data;
                        // The observer retains this endpoint until exit. It is
                        // private notification state, not a child capability.
                        let (ack, registered) = if unsafe {
                            libc::fcntl(reply.as_raw_fd(), libc::F_SETFD, libc::FD_CLOEXEC)
                        } < 0
                        {
                            (
                                std::io::Error::last_os_error().raw_os_error().unwrap_or(-2),
                                None,
                            )
                        } else {
                            let cookie = cookie_for(index, generation, || {
                                shared.slots[index].generation.load(Ordering::Acquire)
                            });
                            register_cookie(cookie, |id| {
                                register_once(wake.contains_key(&id), || {
                                    identities
                                        .register(pid as i32, launcher as i32, id)
                                        .err()
                                        .map_or(0, |e| e.raw_os_error().unwrap_or(-2))
                                })
                            })
                        };
                        unsafe {
                            libc::send(
                                reply.as_raw_fd(),
                                (&ack as *const i32).cast(),
                                std::mem::size_of_val(&ack),
                                libc::MSG_NOSIGNAL,
                            );
                        }
                        if let Some(id) = registered {
                            changed = true;
                            wake.entry(id).or_insert(reply);
                        }
                    }
                    let keep = |cookie| {
                        let slot = &shared.slots[cookie_slot(cookie)];
                        active(cookie, slot.state.load(Ordering::Acquire), || {
                            slot.generation.load(Ordering::Acquire)
                        })
                    };
                    identities.retain(keep);
                    wake.retain(|cookie, _| keep(*cookie));
                    identities.completed(|cookie, reaped| {
                        let slot = &shared.slots[cookie_slot(cookie)];
                        match completion(cookie, slot.generation.load(Ordering::Acquire), reaped) {
                            Completion::Stale => return,
                            Completion::Reaped => slot.reaped.store(true, Ordering::Release),
                            Completion::Exited => {
                                if let Some(observed) = monotonic_ns() {
                                    slot.terminal_observed_ns.store(observed, Ordering::Release);
                                }
                                slot.terminal.store(true, Ordering::Release);
                            }
                            Completion::Launcher => {
                                slot.launcher_terminal.store(true, Ordering::Release)
                            }
                        }
                        changed = true;
                    });
                    // This thread is the sole slot recycler. Complete the event
                    // batch before freeing any slot: a delayed event cannot pass
                    // a generation check and then write into a reused slot.
                    // Retire newly eligible ancestors in this event batch too:
                    // there may be no later kernel event to wake another pass.
                    changed |= recycle(|| {
                        let mut released = false;
                        for (index, slot) in shared.slots.iter().enumerate() {
                            if releasable(
                                slot.state.load(Ordering::Acquire),
                                || slot.state.load(Ordering::Acquire),
                                || slot.terminal.load(Ordering::Acquire),
                                || slot.reaped.load(Ordering::Acquire),
                                || slot.launcher_terminal.load(Ordering::Acquire),
                                || {
                                    shared.slots.iter().enumerate().any(|(child, s)| {
                                        live_child(
                                            child,
                                            index,
                                            || s.state.load(Ordering::Acquire),
                                            || descendant(&shared.slots, child, index),
                                        )
                                    })
                                },
                            ) {
                                slot.state.store(0, Ordering::Release);
                                released = true;
                            }
                        }
                        released
                    });
                    if changed {
                        // Retain endpoints through terminal observation until
                        // slot release. An enclosing join also needs child and
                        // launcher retirement notifications. Each receiver still
                        // checks its own identity, cancellation and real exit.
                        for reply in wake.values() {
                            notify(reply.as_raw_fd());
                        }
                    }
                    if !stopping.load(Ordering::Acquire) {
                        identities.wait(receiver.as_raw_fd());
                    }
                }
            })
            .map_err(ProcessFailure::from)?;
        Ok(Self {
            stop,
            wake,
            thread: Some(thread),
        })
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary b72974a5a26dddb69c933d8ac02d26db620648a309694c50f4dc63b0dcfa3b76 Issue sendmsg, poll and read with send_retry, handoff_wait, poll_result and acknowledgement on the stack.
fn register_exit(
    observer: i32,
    acknowledgement: i32,
    reply: i32,
    index: usize,
    generation: usize,
) -> Result<(), LaunchFailure> {
    let mut data = [
        index,
        generation,
        unsafe { libc::getpid() } as usize,
        unsafe { libc::getppid() } as usize,
    ];
    let mut control = [0usize; 8];
    let mut iov = libc::iovec {
        iov_base: data.as_mut_ptr().cast(),
        iov_len: std::mem::size_of_val(&data),
    };
    let mut msg: libc::msghdr = unsafe { std::mem::zeroed() };
    msg.msg_iov = &mut iov;
    msg.msg_iovlen = 1;
    msg.msg_control = control.as_mut_ptr().cast();
    msg.msg_controllen = unsafe { libc::CMSG_SPACE(std::mem::size_of::<i32>() as _) } as _;
    unsafe {
        let header = libc::CMSG_FIRSTHDR(&msg);
        (*header).cmsg_level = libc::SOL_SOCKET;
        (*header).cmsg_type = libc::SCM_RIGHTS;
        (*header).cmsg_len = libc::CMSG_LEN(std::mem::size_of::<i32>() as _) as _;
        *(libc::CMSG_DATA(header).cast::<i32>()) = reply;
        let start = handoff_clock()?;
        loop {
            loop {
                if libc::sendmsg(observer, &msg, libc::MSG_DONTWAIT | libc::MSG_NOSIGNAL) >= 0 {
                    break;
                }
                let failure = LaunchFailure::last_os(LaunchStage::HandoffSend);
                if !send_retry(
                    failure.errno,
                    libc::EAGAIN,
                    libc::EINTR,
                    libc::ENOBUFS,
                    start,
                    handoff_clock,
                )? {
                    return Err(failure);
                }
                // ENOBUFS may succeed once kernel buffers become available, just as
                // finite anonymous transport can exert backpressure under ordinary
                // concurrent launches. No child has exec'd; retain one handoff and
                // the existing one-second bound instead of losing its registration.
                let pause = libc::timespec {
                    tv_sec: 0,
                    tv_nsec: 1_000_000,
                };
                libc::nanosleep(&pause, std::ptr::null_mut());
            }
            let mut poll = libc::pollfd {
                fd: acknowledgement,
                events: libc::POLLIN,
                revents: 0,
            };
            let mut ack = 0i32;
            let polled = libc::poll(&mut poll, 1, handoff_wait(handoff_clock()?, start));
            // Retry the same identity and endpoint within the original budget.
            match poll_result(polled, start, handoff_clock)? {
                Poll::Failed => return Err(LaunchFailure::last_os(LaunchStage::HandoffPoll)),
                Poll::Read => {}
                Poll::Retry => continue,
                Poll::Expired => {
                    return Err(LaunchFailure::owner(
                        LaunchStage::HandoffPoll,
                        LaunchReason::Unavailable,
                    ));
                }
            }
            let received = libc::read(
                acknowledgement,
                (&mut ack as *mut i32).cast(),
                std::mem::size_of_val(&ack),
            );
            return match control::acknowledgement(
                received,
                std::mem::size_of_val(&ack) as isize,
                ack,
            ) {
                Ack::ReadError => Err(LaunchFailure::last_os(LaunchStage::HandoffRead)),
                Ack::Short => Err(LaunchFailure::owner(
                    LaunchStage::HandoffRead,
                    LaunchReason::Unavailable,
                )),
                Ack::Retired => Err(LaunchFailure::owner(
                    LaunchStage::Registration,
                    LaunchReason::IdentityRetired,
                )),
                Ack::Missing => Err(LaunchFailure::owner(
                    LaunchStage::Registration,
                    LaunchReason::MissingErrno,
                )),
                Ack::Os(errno) => Err(LaunchFailure::os(LaunchStage::Registration, errno)),
                Ack::Accepted => Ok(()),
            };
        }
    }
}

#[cfg(target_os = "macos")]
#[cfg(not(verus_keep_ghost))]
struct KqueueIdentities(Vec<(File, usize, i16)>);
#[cfg(target_os = "macos")]
#[cfg(not(verus_keep_ghost))]
type ExitIdentities = KqueueIdentities;
#[cfg(target_os = "macos")]
#[cfg(not(verus_keep_ghost))]
impl KqueueIdentities {
    // verus-boundary 793fc51762b47004749e512daa300f01dc1fb55b168a85b6eb17863fbe37326a Install kevent filters selected by darwin_flags and darwin_interest.
    fn register(&mut self, pid: i32, launcher: i32, cookie: usize) -> std::io::Result<()> {
        let fd = unsafe { libc::kqueue() };
        if fd < 0 {
            return Err(std::io::Error::last_os_error());
        }
        let queue = unsafe { File::from_raw_fd(fd) };
        unsafe {
            libc::fcntl(fd, libc::F_SETFD, libc::FD_CLOEXEC);
        }
        let events = [(pid, cookie), (launcher, cookie + 1)].map(|(pid, cookie)| libc::kevent {
            ident: pid as _,
            filter: libc::EVFILT_PROC,
            flags: darwin_flags(cookie, libc::EV_ADD, libc::EV_ONESHOT),
            fflags: darwin_interest(cookie % 2 == 0, libc::NOTE_EXIT),
            data: 0,
            udata: cookie as *mut libc::c_void,
        });
        if unsafe {
            libc::kevent(
                queue.as_raw_fd(),
                events.as_ptr(),
                2,
                std::ptr::null_mut(),
                0,
                std::ptr::null(),
            )
        } < 0
        {
            return Err(std::io::Error::last_os_error());
        }
        self.0.push((queue, cookie, libc::POLLIN));
        Ok(())
    }
    // verus-boundary 4c61abdacce46a72b794a749ff76ea674d49783fac61f4b08d0b00b372e4a566 Read ready kqueues and dispatch darwin_event observations.
    fn completed(&mut self, mut accept: impl FnMut(usize, bool)) {
        // One kernel readiness query for the declared handles; do not repeatedly
        // query every empty queue while unrelated fixture owners are running.
        let mut ready: Vec<_> = self
            .0
            .iter()
            .map(|(queue, _, events)| libc::pollfd {
                fd: queue.as_raw_fd(),
                events: *events,
                revents: 0,
            })
            .collect();
        if unsafe { libc::poll(ready.as_mut_ptr(), ready.len() as _, 0) } <= 0 {
            return;
        }
        let timeout = libc::timespec {
            tv_sec: 0,
            tv_nsec: 0,
        };
        for ((queue, _, _), ready) in self.0.iter().zip(ready) {
            if ready.revents & libc::POLLIN == 0 {
                continue;
            }
            let mut events: [libc::kevent; 2] = unsafe { std::mem::zeroed() };
            let n = unsafe {
                libc::kevent(
                    queue.as_raw_fd(),
                    std::ptr::null(),
                    0,
                    events.as_mut_ptr(),
                    2,
                    &timeout,
                )
            };
            for event in events.iter().take(n.max(0) as usize) {
                let (exited, reaped) =
                    darwin_event(event.flags, libc::EV_ERROR, event.fflags, libc::NOTE_EXIT);
                if exited {
                    accept(event.udata as usize, false);
                }
                if reaped {
                    accept(event.udata as usize, true);
                }
            }
        }
    }
}
#[cfg(target_os = "linux")]
#[cfg(not(verus_keep_ghost))]
struct PidfdIdentities(Vec<(File, usize, i16)>);
#[cfg(target_os = "linux")]
#[cfg(not(verus_keep_ghost))]
type ExitIdentities = PidfdIdentities;
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[cfg(not(verus_keep_ghost))]
impl ExitIdentities {
    // verus-boundary de200bfe65c118c564f3dc4dbf65c991979520b933d75c058e8cf56daed5273f Own native kernel descriptors in a process-local vector.
    fn new() -> Result<Self, ProcessFailure> {
        Ok(Self(Vec::new()))
    }
    // verus-boundary 8718e6764ca3321a79b8c9d315dec59c17554523843a190e837b283400dbd089 Retain owned File handles according to the active callback.
    fn retain(&mut self, mut active: impl FnMut(usize) -> bool) {
        self.0.retain(|(_, cookie, _)| active(*cookie));
    }
    // verus-boundary 682d4c0d1f6a24a108a2751cee12e9bf77937866e0037f1beb96404e3d9fc2ee Block in poll on the registered Unix and kernel descriptors.
    fn wait(&self, registration: i32) {
        let mut pending: Vec<_> = std::iter::once(libc::pollfd {
            fd: registration,
            events: libc::POLLIN,
            revents: 0,
        })
        .chain(self.0.iter().map(|(identity, _, events)| libc::pollfd {
            fd: identity.as_raw_fd(),
            events: *events,
            revents: 0,
        }))
        .collect();
        // Readiness is only a wake hint. completed() still obtains the actual
        // kernel event, checks its identity and records the observation time.
        // Stop, cancellation and slot recycling notify the same registration
        // socket. With no transition, block until a real registered kernel event.
        unsafe { libc::poll(pending.as_mut_ptr(), pending.len() as _, -1) };
    }
}
#[cfg(target_os = "linux")]
#[cfg(not(verus_keep_ghost))]
impl PidfdIdentities {
    // verus-boundary 6d3dee01a6b604f37f88dea29b07d237d4c73fd93e6561e9a6de93f0b38c508c Open pidfds for the child and launcher and keep their File lifetimes.
    fn register(&mut self, pid: i32, launcher: i32, cookie: usize) -> std::io::Result<()> {
        let open = |pid: libc::pid_t| {
            let fd = unsafe { libc::syscall(libc::SYS_pidfd_open, pid, 0) } as i32;
            if fd < 0 {
                Err(std::io::Error::last_os_error())
            } else {
                Ok(unsafe { File::from_raw_fd(fd) })
            }
        };
        let child = open(pid)?;
        let owner = open(launcher)?;
        self.0.extend([
            (child, cookie, libc::POLLIN),
            (owner, cookie + 1, libc::POLLIN),
        ]);
        Ok(())
    }
    // verus-boundary e4eaf194fbacf860545177c72f3bc299f1239ad3d99d7a59905d22d0db5a0dc7 Pass poll bits to pidfd_event and apply pidfd_transition to the live handles.
    fn completed(&mut self, mut accept: impl FnMut(usize, bool)) {
        let mut ready: Vec<_> = self
            .0
            .iter()
            .map(|(file, _, events)| libc::pollfd {
                fd: file.as_raw_fd(),
                events: *events,
                revents: 0,
            })
            .collect();
        if unsafe { libc::poll(ready.as_mut_ptr(), ready.len() as _, 0) } <= 0 {
            return;
        }
        let mut index = 0;
        self.0.retain_mut(|(_, cookie, interests)| {
            let events = ready[index].revents;
            index += 1;
            let (terminal, reaped) = pidfd_event(events, libc::POLLIN, libc::POLLHUP);
            if terminal {
                accept(*cookie, false);
            }
            if reaped {
                accept(*cookie, true);
            }
            let (retain, next) = pidfd_transition(*cookie, terminal, reaped, *interests);
            *interests = next;
            retain
        });
    }
}
