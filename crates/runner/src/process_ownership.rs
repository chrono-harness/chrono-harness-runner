//! Unix runner-owned launch tree. Anonymous inherited descriptors carry ownership,
//! never argv/environment policy. Each launcher reaps its own children on cancellation.
#[cfg(all(not(verus_keep_ghost), any(target_os = "macos", target_os = "linux")))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(any(target_os = "linux", verus_keep_ghost))]
verus! {
// An even cookie identifies a child. After exit, keep its descriptor
// for the hangup notification without requesting further reads.
fn pidfd_transition(cookie: usize, terminal: bool, reaped: bool, interests: i16)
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
}

#[cfg(any(target_os = "macos", verus_keep_ghost))]
verus! {
/// The Darwin <sys/event.h> ABI emits EXIT before a child can be waited on;
/// proc_reap later emits REAP to non-parent observers as well.
const DARWIN_NOTE_REAP: u32 = 0x1000_0000;

fn darwin_interest(child: bool, exit: u32) -> (interest: u32)
    ensures interest == (if child { exit | 0x1000_0000u32 } else { exit }),
{
    if child { exit | DARWIN_NOTE_REAP } else { exit }
}

fn darwin_observation(flags: u32, exit: u32) -> (observed: (bool, bool))
    ensures observed.0 == ((flags & exit) != 0),
        observed.1 == ((flags & 0x1000_0000u32) != 0),
{
    ((flags & exit) != 0, (flags & DARWIN_NOTE_REAP) != 0)
}

#[cfg(verus_keep_ghost)]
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
// V6 distinguishes kernel exit from reaping. Coupled nested engines must
// agree on completion before an interrupted launcher can release its slot.
#[cfg(not(verus_keep_ghost))]
const MAGIC: u64 = 0x4348524f4e4f5036;
#[cfg(not(verus_keep_ghost))]
const OBSERVER_FD: i32 = 200;
// Private copies must not alias the fixed inherited transport descriptors.
#[cfg(not(verus_keep_ghost))]
pub(crate) const PRIVATE_FD_MIN: i32 = 202;
#[cfg(not(verus_keep_ghost))]
const CAPACITY: usize = 4096;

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
    pub(crate) fn notify(&self) {
        notify(self.0.as_raw_fd());
    }
}
#[cfg(not(verus_keep_ghost))]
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
    fn os(stage: LaunchStage, errno: i32) -> Self {
        Self {
            stage,
            reason: LaunchReason::Os,
            errno,
        }
    }
    fn last_os(stage: LaunchStage) -> Self {
        Self::os(
            stage,
            std::io::Error::last_os_error()
                .raw_os_error()
                .unwrap_or(libc::EINVAL),
        )
    }
    fn owner(stage: LaunchStage, reason: LaunchReason) -> Self {
        Self {
            stage,
            reason,
            errno: 0,
        }
    }
    fn publish(self, fd: i32) -> std::io::Error {
        let record = [self.stage as i32, self.reason as i32, self.errno];
        let bytes = unsafe {
            std::slice::from_raw_parts(record.as_ptr().cast::<u8>(), std::mem::size_of_val(&record))
        };
        let mut written = 0;
        // Bound retries, including EINTR. Partial/unavailable diagnostics never
        // change the original errno transported by Command's exec error pipe.
        for _ in 0..bytes.len() {
            let n = unsafe {
                libc::pwrite(
                    fd,
                    bytes[written..].as_ptr().cast(),
                    bytes.len() - written,
                    16 + written as libc::off_t,
                )
            };
            if n > 0 {
                written += n as usize;
                if written == bytes.len() {
                    break;
                }
            } else if n == 0 || std::io::Error::last_os_error().raw_os_error() != Some(libc::EINTR)
            {
                break;
            }
        }
        std::io::Error::from_raw_os_error(if self.errno == 0 {
            libc::EINVAL
        } else {
            self.errno
        })
    }
}

#[cfg(not(verus_keep_ghost))]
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
    let seconds = u64::try_from(now.tv_sec).ok()?;
    let nanoseconds = u64::try_from(now.tv_nsec).ok()?;
    seconds.checked_mul(1_000_000_000)?.checked_add(nanoseconds)
}
// The shared observer can run in a different process. Use the same monotonic
// clock domain; an unavailable or unrepresentable reading supplies no evidence.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn terminal_deadline(timeout: Duration) -> Option<u64> {
    monotonic_ns()?.checked_add(timeout.as_nanos().try_into().ok()?)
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
fn observe_receive_failure(observation: &AtomicU64, detail: i32) {
    let count = (observation.load(Ordering::Relaxed) >> 32).saturating_add(1);
    observation.store(
        (count.min(u32::MAX as u64) << 32) | detail as u32 as u64,
        Ordering::Release,
    );
}
#[derive(Clone, Copy)]
#[cfg(not(verus_keep_ghost))]
struct ReceiveSnapshot {
    errors: u64,
    incomplete: u64,
}
#[cfg(not(verus_keep_ghost))]
impl ReceiveSnapshot {
    fn read(shared: &Shared) -> Self {
        Self {
            errors: shared.receive_errors.load(Ordering::Acquire),
            incomplete: shared.incomplete_handoffs.load(Ordering::Acquire),
        }
    }
    fn describe_since(self, before: Self) -> String {
        let mut details = Vec::new();
        if self.errors != before.errors {
            details.push(format!(
                "observer receive failures during launch: {}; last recvmsg error: {}",
                (self.errors >> 32).saturating_sub(before.errors >> 32),
                std::io::Error::from_raw_os_error(self.errors as i32)
            ));
        }
        if self.incomplete != before.incomplete {
            details.push(format!(
                "observer incomplete handoffs during launch: {}; last msg_flags: {}",
                (self.incomplete >> 32).saturating_sub(before.incomplete >> 32),
                self.incomplete as i32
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
    fn memory(&self) -> &Shared {
        unsafe { self.memory.as_ref() }
    }
    fn slots(&self) -> &[Slot; CAPACITY] {
        unsafe { &self.memory.as_ref().slots }
    }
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
    fn cancelled(&self, mut index: usize) -> bool {
        for _ in 0..CAPACITY {
            if index == CAPACITY {
                return false;
            }
            let slot = &self.slots()[index];
            if slot.cancelled.load(Ordering::Acquire) {
                return true;
            }
            index = slot.parent.load(Ordering::Acquire);
        }
        true
    }
    fn descendant(&self, index: usize, ancestor: usize) -> bool {
        descendant(self.slots(), index, ancestor)
    }
}
#[cfg(not(verus_keep_ghost))]
fn descendant(slots: &[Slot; CAPACITY], mut index: usize, ancestor: usize) -> bool {
    for _ in 0..CAPACITY {
        if index == CAPACITY {
            return false;
        }
        index = slots[index].parent.load(Ordering::Acquire);
        if index == ancestor {
            return true;
        }
    }
    false
}

#[cfg(not(verus_keep_ghost))]
fn high_descriptor(file: File) -> Result<File, ProcessFailure> {
    let fd = unsafe { libc::fcntl(file.as_raw_fd(), libc::F_DUPFD_CLOEXEC, PRIVATE_FD_MIN) };
    if fd < 0 {
        return Err(std::io::Error::last_os_error().into());
    }
    Ok(unsafe { File::from_raw_fd(fd) })
}
#[cfg(not(verus_keep_ghost))]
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
                if flags >= 0 && flags & libc::FD_CLOEXEC != 0 {
                    return Ok(None);
                }
                let mut magic = 0u64;
                let n = unsafe { libc::pread(TREE_FD, (&mut magic as *mut u64).cast(), 8, 0) };
                if n < 0 {
                    let error = std::io::Error::last_os_error();
                    if error.raw_os_error() == Some(libc::EBADF) {
                        return Ok(None);
                    }
                    return Err(ProcessFailure::native(
                        "E_PROCESS_OWNERSHIP_READ",
                        "process ownership descriptor read",
                        error,
                    ));
                }
                if n != 8 || magic != MAGIC {
                    return Err("process ownership descriptor collision".into());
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
                if n != 16 || context[0] >= CAPACITY as u64 {
                    return Err("process ownership context missing".into());
                }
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
                Ok(Some((tree, context[0] as usize, context[1] as usize)))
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
    fn drop(&mut self) {
        let slot = &self.tree.slots()[self.index];
        // A crashed nested owner must not let its ancestry slot be reused by
        // an unrelated launch while retained descendants still reference it.
        // Only the observer releases acknowledged slots for reuse, after its
        // current batch of identity events has finished writing their markers.
        if self.acknowledged.load(Ordering::Acquire) {
            slot.state.store(3, Ordering::Release);
            notify(self.tree.registration.as_raw_fd());
        }
    }
}
#[cfg(not(verus_keep_ghost))]
impl Launch {
    /// Read only this already registered launch identity; no process discovery
    /// or additional ownership/terminal observation is performed.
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
    pub(crate) fn prepare() -> Result<Self, ProcessFailure> {
        let (tree, parent, parent_generation) = match inherited()? {
            Some(v) => v,
            None => (Tree::create()?, CAPACITY, 0),
        };
        if parent != CAPACITY
            && (tree.slots()[parent].state.load(Ordering::Acquire) != 2
                || tree.slots()[parent].generation.load(Ordering::Acquire) != parent_generation)
        {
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
        let index = tree
            .slots()
            .iter()
            .position(|s| {
                s.state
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
        if launch.cancelled()
            || (parent != CAPACITY
                && launch.tree.slots()[parent]
                    .generation
                    .load(Ordering::Acquire)
                    != parent_generation)
        {
            return Err("process cancelled by enclosing owner before launch".into());
        }
        Ok(launch)
    }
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
                    if libc::dup2(tree_fd, TREE_FD) < 0
                        || libc::dup2(context_fd, CONTEXT_FD) < 0
                        || libc::dup2(observer_fd, OBSERVER_FD) < 0
                    {
                        return Err(LaunchFailure::last_os(LaunchStage::Descriptors));
                    }
                    if libc::fcntl(TREE_FD, libc::F_SETFD, 0) < 0
                        || libc::fcntl(CONTEXT_FD, libc::F_SETFD, 0) < 0
                        || libc::fcntl(OBSERVER_FD, libc::F_SETFD, 0) < 0
                    {
                        return Err(LaunchFailure::last_os(LaunchStage::DescriptorFlags));
                    }
                    let mut at = index;
                    for _ in 0..CAPACITY {
                        if at == CAPACITY {
                            return Ok(());
                        }
                        if shared.slots[at].cancelled.load(Ordering::Acquire) {
                            return Err(LaunchFailure::owner(
                                LaunchStage::Ancestry,
                                LaunchReason::Cancelled,
                            ));
                        }
                        at = shared.slots[at].parent.load(Ordering::Acquire);
                    }
                    Err(LaunchFailure::owner(
                        LaunchStage::Ancestry,
                        LaunchReason::InvalidAncestry,
                    ))
                })();
                result.map_err(|failure| failure.publish(context_fd))
            });
        }
    }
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
        let detail = match (stage, reason) {
            (1, 1) => "process ownership exit handoff send",
            (2, 1) => "process ownership live exit handoff poll",
            (3, 1) => "process ownership live exit handoff read",
            (2, 2) => "process ownership live exit handoff failed (poll timeout)",
            (3, 2) => "process ownership live exit handoff failed (short read)",
            (4, 1) => "process ownership live exit registration",
            (4, 3) => "process ownership live exit handoff identity retired",
            (4, 4) => "process ownership live exit registration failed without OS errno",
            (5, 1) => "process ownership descriptor duplication",
            (6, 1) => "process ownership descriptor flags",
            (7, 5) => "process cancelled by enclosing owner before exec",
            (7, 6) => "invalid process ownership ancestry",
            (8, 1) => "process ownership live exit handoff clock",
            _ => return format!("{error}{observations}"),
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
                "last_receive_errno": if now.errors != self.receive_before.errors { Some(now.errors as i32) } else { None },
                "incomplete_handoffs_before": self.receive_before.incomplete >> 32,
                "incomplete_handoffs_after": now.incomplete >> 32,
                "last_msg_flags": if now.incomplete != self.receive_before.incomplete { Some(now.incomplete as i32) } else { None },
            }
        })
    }
    pub(crate) fn cancelled(&self) -> bool {
        self.tree.cancelled(self.index)
    }
    pub(crate) fn observed_exit_before(&self, deadline: Option<u64>) -> bool {
        let observed = self.tree.slots()[self.index]
            .terminal_observed_ns
            .load(Ordering::Acquire);
        deadline.is_some_and(|deadline| observed != 0 && observed < deadline)
    }
    pub(crate) fn monitor_observation(&self) -> serde_json::Value {
        let slots = self.tree.slots();
        let slot = &slots[self.index];
        let mut states = [0usize; 5];
        let mut launches = Vec::new();
        for (index, slot) in slots.iter().enumerate() {
            let state = slot.state.load(Ordering::Acquire);
            states[usize::from(state).min(4)] += 1;
            if state != 0 {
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
    pub(crate) fn wake(&self) -> Wake {
        Wake(self.acknowledgement_sender.clone())
    }
    pub(crate) fn wait_for_wake(&self, interval: Duration) {
        let mut pending = libc::pollfd {
            fd: self.acknowledgement.as_raw_fd(),
            events: libc::POLLIN,
            revents: 0,
        };
        let timeout = interval.as_millis().min(i32::MAX as u128) as i32;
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
                    *i != self.index
                        && s.state.load(Ordering::Acquire) == 2
                        && self.tree.descendant(*i, self.index)
                })
                .map(|(_, s)| s.pid.load(Ordering::Acquire))
                .collect();
            let initializing = self
                .tree
                .slots()
                .iter()
                .any(|s| s.state.load(Ordering::Acquire) == 1);
            if descendants.is_empty() && !initializing {
                return !forced;
            }
            // Leave the second half of the existing one-second allowance for
            // kernel completion. A suspended launcher cannot reap its child;
            // terminate the known launch groups together so its child can be
            // reparented and reaped. Forced cleanup remains a failure.
            if !forced && !descendants.is_empty() && start.elapsed() >= Duration::from_millis(500) {
                forced = true;
                let slot = &self.tree.slots()[self.index];
                if !slot.terminal.load(Ordering::Acquire) {
                    let pid = slot.pid.load(Ordering::Acquire);
                    if pid > 0 {
                        unsafe {
                            libc::kill(-pid, libc::SIGKILL);
                        }
                    }
                }
                for pid in &descendants {
                    if *pid > 0 {
                        unsafe {
                            libc::kill(-*pid, libc::SIGKILL);
                        }
                    }
                }
            }
            if start.elapsed() >= Duration::from_secs(1) {
                self.acknowledged.store(false, Ordering::Release);
                return false;
            }
            let next = if start.elapsed() < Duration::from_millis(500) {
                Duration::from_millis(500)
            } else {
                Duration::from_secs(1)
            };
            self.wait_for_wake(next.saturating_sub(start.elapsed()));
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
                            if !matches!(errno, libc::EAGAIN | libc::EINTR) {
                                observe_receive_failure(&shared.receive_errors, errno);
                            }
                            break;
                        }
                        let header = unsafe { libc::CMSG_FIRSTHDR(&msg) };
                        if n == 1 && header.is_null() {
                            // A lifecycle transition or observer shutdown, on
                            // the same channel as launch handoffs. This hint
                            // carries no task identity or terminal verdict.
                            changed = true;
                            continue;
                        }
                        if n as usize != std::mem::size_of_val(&data) || header.is_null() {
                            observe_receive_failure(&shared.incomplete_handoffs, msg.msg_flags);
                            continue;
                        }
                        let reply =
                            unsafe { File::from_raw_fd(*(libc::CMSG_DATA(header).cast::<i32>())) };
                        let [index, generation, pid, launcher] = data;
                        // The observer retains this endpoint until exit. It is
                        // private notification state, not a child capability.
                        let ack: i32 = if unsafe {
                            libc::fcntl(reply.as_raw_fd(), libc::F_SETFD, libc::FD_CLOEXEC)
                        } < 0
                        {
                            std::io::Error::last_os_error().raw_os_error().unwrap_or(-2)
                        } else if index < CAPACITY
                            && shared.slots[index].generation.load(Ordering::Acquire) == generation
                        {
                            let cookie = generation * CAPACITY * 2 + index * 2;
                            if wake.contains_key(&cookie) {
                                0
                            } else {
                                identities
                                    .register(pid as i32, launcher as i32, cookie)
                                    .err()
                                    .map_or(0, |e| e.raw_os_error().unwrap_or(-2))
                            }
                        } else {
                            -1
                        };
                        unsafe {
                            libc::send(
                                reply.as_raw_fd(),
                                (&ack as *const i32).cast(),
                                std::mem::size_of_val(&ack),
                                libc::MSG_NOSIGNAL,
                            );
                        }
                        if ack == 0 {
                            changed = true;
                            wake.entry(generation * CAPACITY * 2 + index * 2)
                                .or_insert(reply);
                        }
                    }
                    identities.retain(|cookie| {
                        let slot = &shared.slots[(cookie / 2) % CAPACITY];
                        slot.state.load(Ordering::Acquire) != 0
                            && slot.generation.load(Ordering::Acquire) == cookie / (CAPACITY * 2)
                    });
                    wake.retain(|cookie, _| {
                        let slot = &shared.slots[(*cookie / 2) % CAPACITY];
                        slot.state.load(Ordering::Acquire) != 0
                            && slot.generation.load(Ordering::Acquire) == *cookie / (CAPACITY * 2)
                    });
                    identities.completed(|cookie, reaped| {
                        let index = (cookie / 2) % CAPACITY;
                        let generation = cookie / (CAPACITY * 2);
                        if shared.slots[index].generation.load(Ordering::Acquire) == generation {
                            changed = true;
                            if cookie % 2 == 0 && reaped {
                                shared.slots[index].reaped.store(true, Ordering::Release);
                            } else if cookie % 2 == 0 {
                                if let Some(observed) = monotonic_ns() {
                                    shared.slots[index]
                                        .terminal_observed_ns
                                        .store(observed, Ordering::Release);
                                }
                                shared.slots[index].terminal.store(true, Ordering::Release);
                            } else {
                                shared.slots[index]
                                    .launcher_terminal
                                    .store(true, Ordering::Release);
                            }
                        }
                    });
                    // This thread is the sole slot recycler. Complete the event
                    // batch before freeing any slot: a delayed event cannot pass
                    // a generation check and then write into a reused slot.
                    // Retire newly eligible ancestors in this event batch too:
                    // there may be no later kernel event to wake another pass.
                    for _ in 0..CAPACITY {
                        let mut released = false;
                        for (index, slot) in shared.slots.iter().enumerate() {
                            if slot.state.load(Ordering::Acquire) == 3 {
                                slot.state.store(0, Ordering::Release);
                                released = true;
                                continue;
                            }
                            if slot.state.load(Ordering::Acquire) == 2
                                && slot.terminal.load(Ordering::Acquire)
                                && slot.reaped.load(Ordering::Acquire)
                                && slot.launcher_terminal.load(Ordering::Acquire)
                                && !shared.slots.iter().enumerate().any(|(child, child_slot)| {
                                    child != index
                                        && child_slot.state.load(Ordering::Acquire) == 2
                                        && descendant(&shared.slots, child, index)
                                })
                            {
                                slot.state.store(0, Ordering::Release);
                                released = true;
                            }
                        }
                        if !released {
                            break;
                        }
                        changed = true;
                    }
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
                if !matches!(failure.errno, libc::EAGAIN | libc::EINTR | libc::ENOBUFS)
                    || handoff_clock()?.saturating_sub(start) >= 1_000_000_000
                {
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
            let polled = libc::poll(
                &mut poll,
                1,
                (1000u128.saturating_sub(handoff_clock()?.saturating_sub(start) / 1_000_000))
                    .min(10) as i32,
            );
            if polled < 0 {
                return Err(LaunchFailure::last_os(LaunchStage::HandoffPoll));
            }
            if polled != 1 {
                // Descriptor delivery can fail at the receiver after sendmsg succeeds.
                // Retry the same identity and reply endpoint within the original bound;
                // the observer acknowledges already registered identities idempotently.
                if handoff_clock()?.saturating_sub(start) < 1_000_000_000 {
                    continue;
                }
                return Err(LaunchFailure::owner(
                    LaunchStage::HandoffPoll,
                    LaunchReason::Unavailable,
                ));
            }
            let received = libc::read(
                acknowledgement,
                (&mut ack as *mut i32).cast(),
                std::mem::size_of_val(&ack),
            );
            if received < 0 {
                return Err(LaunchFailure::last_os(LaunchStage::HandoffRead));
            }
            if received != std::mem::size_of_val(&ack) as isize {
                return Err(LaunchFailure::owner(
                    LaunchStage::HandoffRead,
                    LaunchReason::Unavailable,
                ));
            }
            if ack == -1 {
                return Err(LaunchFailure::owner(
                    LaunchStage::Registration,
                    LaunchReason::IdentityRetired,
                ));
            }
            if ack == -2 {
                return Err(LaunchFailure::owner(
                    LaunchStage::Registration,
                    LaunchReason::MissingErrno,
                ));
            }
            if ack != 0 {
                return Err(LaunchFailure::os(LaunchStage::Registration, ack));
            }
            break;
        }
    }
    Ok(())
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
            flags: if cookie % 2 == 0 {
                libc::EV_ADD
            } else {
                libc::EV_ADD | libc::EV_ONESHOT
            },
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
                if event.flags & libc::EV_ERROR != 0 {
                    continue;
                }
                let (exited, reaped) = darwin_observation(event.fflags, libc::NOTE_EXIT);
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
    fn new() -> Result<Self, ProcessFailure> {
        Ok(Self(Vec::new()))
    }
    fn retain(&mut self, mut active: impl FnMut(usize) -> bool) {
        self.0.retain(|(_, cookie, _)| active(*cookie));
    }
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
            let terminal = events & libc::POLLIN != 0;
            let reaped = events & libc::POLLHUP != 0;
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
