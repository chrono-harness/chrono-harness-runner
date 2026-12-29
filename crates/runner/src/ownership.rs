//! Stable, identity-bound kernel capabilities for an opted-in enrollment.
#[cfg(verus_keep_ghost)]
use super::identifiers;
#[cfg(not(verus_keep_ghost))]
use crate::verified_identifiers as identifiers;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// A failed create may reopen a preexisting lease only for an unbound enrolment.
pub fn reopen_existing_lease(already_exists: bool, expected: Option<&str>) -> (reopen: bool)
    ensures reopen == (already_exists && expected.is_none()),
{
    already_exists && expected.is_none()
}

/// Metadata must describe the requested physical file or directory.
pub fn physical_lease_entry(expected_kind: bool, is_symlink: bool) -> (valid: bool)
    ensures valid == (expected_kind && !is_symlink),
{
    expected_kind && !is_symlink
}

/// Only the synchronous owner releases a local directory operation on return.
pub fn release_local_directory(local: bool, owner_pid: u32, current_pid: u32) -> (out: bool)
    ensures out == (local && owner_pid == current_pid),
{
    local && owner_pid == current_pid
}

/// Always try first, even at a zero deadline. No native call may block
/// before the caller's nonblocking or timed policy gets a chance to run.
fn lock_flags(exclusive: bool, shared: i32, unique: i32, nonblocking: i32) -> (flags: i32)
    ensures flags == (if exclusive { unique } else { shared }) | nonblocking,
{
    (if exclusive { unique } else { shared }) | nonblocking
}

enum LockStep { Held, Busy, Interrupted, Wait, TimedOut }

/// Only contention checks the waiting budget. An interrupt retries without
/// checking the clock. Progress still depends on the kernel returning.
fn lock_step<E,C>(failure: Option<(E,bool,bool)>, limit: Option<u128>, elapsed: C)
    -> (out: Result<LockStep,E>)
    where C: FnOnce() -> u128,
    requires failure is Some && !failure->Some_0.1 && failure->Some_0.2
        && limit is Some ==> elapsed.requires(()),
    ensures match failure {
        None => out == Ok::<LockStep,E>(LockStep::Held),
        Some((e, interrupted, busy)) =>
            if interrupted { out == Ok::<LockStep,E>(LockStep::Interrupted) }
            else if !busy { out == Err::<LockStep,E>(e) }
            else if limit is None { out == Ok::<LockStep,E>(LockStep::Busy) }
            else { exists|n:u128| #[trigger] elapsed.ensures((),n)
                && out == Ok::<LockStep,E>(if n < limit->Some_0 { LockStep::Wait }
                    else { LockStep::TimedOut }) },
    },
{
    let Some((error, interrupted, busy)) = failure else { return Ok(LockStep::Held); };
    if interrupted { return Ok(LockStep::Interrupted); }
    if !busy { return Err(error); }
    let Some(bound) = limit else { return Ok(LockStep::Busy); };
    if elapsed() >= bound { Ok(LockStep::TimedOut) } else { Ok(LockStep::Wait) }
}

/// Only a successful create may trigger the caller's creation callback.
fn open_lease<T,E,O>(created: Option<Result<T,(E,bool)>>, expected: Option<&str>,
    open: O) -> (out: Result<(T,bool),E>)
    where O: FnOnce() -> Result<T,E>,
    requires open.requires(()),
    ensures if created is Some && created->Some_0 is Ok {
        out == Ok::<(T,bool),E>((created->Some_0->Ok_0,true))
    } else if created is Some && (!created->Some_0->Err_0.1 || expected is Some) {
        out == Err::<(T,bool),E>(created->Some_0->Err_0.0)
    } else {
        match out {
            Ok((file, fresh)) => !fresh && open.ensures((),Ok(file)),
            Err(e) => open.ensures((),Err(e)),
        }
    },
{
    if let Some(attempt) = created {
        match attempt {
            Ok(file) => return Ok((file,true)),
            Err((e,exists)) => {
                if !reopen_existing_lease(exists,expected) { return Err(e); }
            }
        }
    }
    let reopened = open();
    assert(open.ensures((),reopened));
    Ok((reopened?,false))
}

/// Reject an expected-ID mismatch before touching a possibly replaced path.
fn check_binding<F>(id: &str, expected: bool, read: F, changed: &str) -> (out: Result<(),String>)
    where F: FnOnce() -> Result<String,String>,
    requires expected ==> read.requires(()),
    ensures if !expected {
        out is Err && out->Err_0@ == changed@
    } else {
        exists|seen:Result<String,String>| #[trigger] read.ensures((),seen) && match seen {
            Err(e) => out == Err::<(),String>(e),
            Ok(actual) => if actual@ == id@ { out == Ok::<(),String>(()) }
                else { out is Err && out->Err_0@ == changed@ },
        }
    },
{
    if !expected || !identifiers::equal_text(read()?.as_str(), id) {
        return Err(changed.to_string());
    }
    Ok(())
}
}

#[cfg(all(unix, not(verus_keep_ghost)))]
// verus-boundary d27a942409c40bc3b7dcff09ebf20ad2767824accd090ecb15f32d6fdf4b1ca7 Feed flock flags and errno, monotonic elapsed time and sleep to lock_flags and lock_step. Interrupts have no progress guarantee.
fn try_lock(
    file: &File,
    exclusive: bool,
    wait: Option<Duration>,
    timeout: impl FnOnce() -> String,
) -> Result<bool, String> {
    use std::os::fd::AsRawFd;
    let flags = lock_flags(exclusive, libc::LOCK_SH, libc::LOCK_EX, libc::LOCK_NB);
    let limit = wait.map(|d| d.as_nanos());
    let began = Instant::now();
    loop {
        let failure = (unsafe { libc::flock(file.as_raw_fd(), flags) } != 0).then(|| {
            let error = std::io::Error::last_os_error();
            let kind = error.kind();
            (
                error,
                kind == std::io::ErrorKind::Interrupted,
                kind == std::io::ErrorKind::WouldBlock,
            )
        });
        match lock_step(failure, limit, || began.elapsed().as_nanos()).map_err(|e| e.to_string())? {
            LockStep::Held => return Ok(true),
            LockStep::Busy => return Ok(false),
            LockStep::TimedOut => return Err(timeout()),
            LockStep::Interrupted => continue,
            LockStep::Wait => std::thread::sleep(Duration::from_millis(10)),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
use std::{
    fs::{self, File, OpenOptions},
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

verus! {
pub struct Lease {
    #[cfg(not(verus_keep_ghost))]
    file: File,
    #[cfg(not(verus_keep_ghost))]
    path: PathBuf,
    id: String,
    created: bool,
    #[cfg(all(unix, not(verus_keep_ghost)))]
    _scope: crate::process_fds::Scope,
}

impl Lease {
    pub closed spec fn binding(&self) -> (Seq<char>,bool) { (self.id@,self.created) }

    pub fn id(&self) -> (id: &str)
        ensures id@ == self.binding().0,
    { self.id.as_str() }

    pub fn newly_created(&self) -> (fresh: bool)
        ensures fresh == self.binding().1,
    { self.created }
}
}

/// Metadata exclusion on the addressed directory itself. Removing an empty
/// registration does not leave a separate lock file or authorize a detached
/// waiter to publish into a replacement directory.
#[cfg(not(verus_keep_ghost))]
pub struct DirectoryLease {
    file: File,
    path: PathBuf,
    id: String,
    local: bool,
    owner_pid: u32,
    #[cfg(unix)]
    _scope: Option<crate::process_fds::Scope>,
}
#[cfg(not(verus_keep_ghost))]
impl DirectoryLease {
    // verus-boundary ce09159d9da726901d768dc9802da1b076948796afa8973f5ffc882757de331a Pass the requested directory lock to acquire_for with descendant capability transfer.
    pub fn acquire(
        path: &Path,
        exclusive: bool,
        wait: Option<Duration>,
    ) -> Result<Option<Self>, String> {
        Self::acquire_for(path, exclusive, wait, false)
    }
    /// Synchronous metadata operations have no descendant owner. Explicitly
    /// release their lock on return, including when an unrelated fork still
    /// holds an incidental copy of this open description before exec.
    // verus-boundary db377299efaaa14740f984b8a90589cba04932633079299b663e62fde8c89c38 Pass the synchronous directory lock to acquire_for for release by the original PID.
    pub fn acquire_local(
        path: &Path,
        exclusive: bool,
        wait: Option<Duration>,
    ) -> Result<Option<Self>, String> {
        Self::acquire_for(path, exclusive, wait, true)
    }
    // verus-boundary c587147ca745d38548f2a82d1ef5a2c0153cb44d38e42ea11345df3f8f40167b Open a physical directory and hold its descriptor through try_lock, optional Scope registration and the final stable check.
    fn acquire_for(
        path: &Path,
        exclusive: bool,
        wait: Option<Duration>,
        local: bool,
    ) -> Result<Option<Self>, String> {
        #[cfg(not(unix))]
        {
            let _ = (path, exclusive, wait);
            Err("kernel ownership is unsupported on this platform".into())
        }
        #[cfg(unix)]
        {
            use std::os::{
                fd::AsFd,
                unix::fs::{MetadataExt, OpenOptionsExt},
            };
            let file = OpenOptions::new()
                .read(true)
                .custom_flags(libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC)
                .open(path)
                .map_err(|e| format!("directory ownership {}: {e}", path.display()))?;
            let m = file.metadata().map_err(|e| e.to_string())?;
            let id = format!("{}:{}", m.dev(), m.ino());
            if !try_lock(&file, exclusive, wait, || {
                format!(
                    "addressed directory remains busy at {}; ownership was not expired",
                    path.display()
                )
            })? {
                return Ok(None);
            }
            let scope = if local {
                None
            } else {
                Some(crate::process_fds::Scope::new(&[file.as_fd()])?)
            };
            let result = Self {
                file,
                path: path.into(),
                id,
                local,
                owner_pid: std::process::id(),
                _scope: scope,
            };
            result.stable()?;
            Ok(Some(result))
        }
    }
    // verus-boundary e1294b916e3fb585b38fcff84b50774735dbf06cacc307f47f102e2c329f4c36 Supply native directory kind and device/inode to physical_lease_entry and check_binding, then query the held descriptor.
    pub fn stable(&self) -> Result<(), String> {
        let m = fs::symlink_metadata(&self.path).map_err(|e| e.to_string())?;
        if !physical_lease_entry(m.is_dir(), m.file_type().is_symlink()) {
            return Err("held metadata directory changed".into());
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            check_binding(
                &self.id,
                true,
                || Ok(format!("{}:{}", m.dev(), m.ino())),
                "held metadata directory identity changed",
            )?;
        }
        self.file.metadata().map_err(|e| e.to_string())?;
        Ok(())
    }
}
#[cfg(not(verus_keep_ghost))]
impl Drop for DirectoryLease {
    // verus-boundary fc82d44852c59af551f368bd847cccd78bde58b006096c5e4cc26dbb347e2ab8 Request LOCK_UN only for the synchronous owner selected by release_local_directory.
    fn drop(&mut self) {
        #[cfg(unix)]
        if release_local_directory(self.local, self.owner_pid, std::process::id()) {
            use std::os::fd::AsRawFd;
            // A forked copy must never unlock its parent's live operation.
            unsafe { libc::flock(self.file.as_raw_fd(), libc::LOCK_UN) };
        }
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary f66435847243d4de29d8b540bd0e170d3e49c89242347b77261d0678ee12a39d Supply symlink metadata to physical_lease_entry and format the native device/inode identity.
pub fn identity(path: &Path) -> Result<String, String> {
    let metadata = fs::symlink_metadata(path)
        .map_err(|e| format!("ownership identity {}: {e}", path.display()))?;
    if !physical_lease_entry(metadata.is_file(), metadata.file_type().is_symlink()) {
        return Err("ownership lease must be a physical regular file".into());
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        Ok(format!("{}:{}", metadata.dev(), metadata.ino()))
    }
    #[cfg(not(unix))]
    {
        Err("kernel ownership is unsupported on this platform".into())
    }
}
#[cfg(not(verus_keep_ghost))]
impl Lease {
    // verus-boundary 42e504df9f587a6607f8c7e764c651df6110ab758cce84f5e9acc4a0fdfecc02 Use acquire_observed with no creation side effect beyond creating the lease file.
    pub fn acquire(
        path: &Path,
        expected: Option<&str>,
        create: bool,
        exclusive: bool,
        wait: Option<Duration>,
    ) -> Result<Option<Self>, String> {
        Self::acquire_observed(path, expected, create, exclusive, wait, || {})
    }

    // verus-boundary ce64e6eac413fdc5629fd365e5e662ac732aa7e4779f9bb086ca4e0421549413 Use open_lease for fresh vs reopened file, keep the unused callback alive and recheck identity across try_lock before transferring custody.
    pub fn acquire_observed(
        path: &Path,
        expected: Option<&str>,
        create: bool,
        exclusive: bool,
        wait: Option<Duration>,
        after_create: impl FnOnce(),
    ) -> Result<Option<Self>, String> {
        #[cfg(not(unix))]
        {
            let _ = (path, expected, create, exclusive, wait, after_create);
            return Err("kernel ownership is unsupported on this platform".into());
        }
        #[cfg(unix)]
        {
            use std::os::{
                fd::AsFd,
                unix::fs::{MetadataExt, OpenOptionsExt},
            };
            let mut options = OpenOptions::new();
            options
                .read(true)
                .write(true)
                .custom_flags(libc::O_NOFOLLOW | libc::O_CLOEXEC);
            let attempted = create.then(|| {
                options.create_new(true).open(path).map_err(|e| {
                    let exists = e.kind() == std::io::ErrorKind::AlreadyExists;
                    (e, exists)
                })
            });
            let (file, created) =
                open_lease(attempted, expected, || options.create_new(false).open(path)).map_err(
                    |e| {
                        if create {
                            e.to_string()
                        } else {
                            format!("ownership lease unavailable; preserve work: {e}")
                        }
                    },
                )?;
            // An unused callback can own a competing lease. Keep it alive
            // until acquisition returns, including when we reopen the file.
            if created {
                after_create();
            }
            let metadata = file.metadata().map_err(|e| e.to_string())?;
            if !physical_lease_entry(metadata.is_file(), metadata.file_type().is_symlink()) {
                return Err("ownership lease must be a regular file".into());
            }
            let id = format!("{}:{}", metadata.dev(), metadata.ino());
            check_binding(
                &id,
                crate::verified_git_binding::matches_expected(&id, expected),
                || identity(path),
                "ownership lease identity changed; preserve work",
            )?;
            if !try_lock(&file, exclusive, wait, || {
                format!(
                    "automatic cleanup admission remains busy at {}; kernel ownership was not expired",
                    path.display()
                )
            })? {
                return Ok(None);
            }
            check_binding(
                &id,
                true,
                || identity(path),
                "ownership lease replaced during acquisition",
            )?;
            let scope = crate::process_fds::Scope::new(&[file.as_fd()])?;
            Ok(Some(Self {
                file,
                path: path.into(),
                id,
                created,
                _scope: scope,
            }))
        }
    }
    // verus-boundary 60ddd4e4cccc40648343a29db17c146c0988125b1b8c480431e5c72225b34816 Use after_observation to clone the native descriptor only after stable succeeds.
    pub fn capability(&self) -> Result<File, String> {
        crate::verified_release::after_observation(self.stable(), |()| {
            self.file.try_clone().map_err(|e| e.to_string())
        })
    }
    // verus-boundary 279229f2782404deb8060d8fa8f98c40cc1912cbe4812ec1203e7589638a4f54 Query the held descriptor before check_binding compares the current physical file identity.
    pub fn stable(&self) -> Result<(), String> {
        self.file.metadata().map_err(|e| e.to_string())?;
        check_binding(
            &self.id,
            true,
            || identity(&self.path),
            "held ownership lease identity changed",
        )
    }
}
// Transferred leases release ownership at final close. Never LOCK_UN those:
// descendants retain protection after the original owner dies. Local directory
// operations above explicitly have no descendant owner.
