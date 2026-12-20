//! Explicit capability transfer through the existing process engine.
//! Owned copies stay CLOEXEC; inherited flags remain unchanged for native children.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn ownership_source(fd: i32) -> (usable: bool)
    ensures usable == (fd >= 3),
{
    fd >= 3
}

/// Keep the first copy alive while requesting a replacement for Bash's reserved slot.
pub fn select_private_copy<D, E, F>(slot: i32, copy: D, retry: F) -> (out: Result<D, E>)
    where F: FnOnce() -> Result<D, E>,
    requires slot == 255 ==> retry.requires(()),
    ensures if slot == 255 { retry.ensures((), out) } else { out == Ok::<D, E>(copy) },
{
    if slot == 255 { retry() } else { Ok(copy) }
}

/// Validate before inserting. Stdio must never enter the seen set.
pub fn admit_fd<F>(fd: i32, insert: F) -> (accepted: bool)
    where F: FnOnce(i32) -> bool,
    requires fd >= 3 ==> insert.requires((fd,)),
    ensures if fd < 3 { !accepted } else { insert.ensures((fd,), accepted) },
{
    ownership_source(fd) && insert(fd)
}

pub fn same_directory(device: u64, inode: u64, actual_device: u64, actual_inode: u64)
    -> (equal: bool)
    ensures equal == (device == actual_device && inode == actual_inode),
{
    device == actual_device && inode == actual_inode
}

pub open spec fn target_flags(flags: i32, mask: i32, retire: bool) -> i32 {
    if retire { flags | mask } else { flags & !mask }
}

/// Do not issue F_SETFD on failed F_GETFD. Preserve all unrelated bits.
pub fn transfer_flag<F>(flags: i32, mask: i32, retire: bool, set: F) -> (ok: bool)
    where F: FnOnce(i32) -> i32,
    requires flags >= 0 ==> set.requires((target_flags(flags, mask, retire),)),
    ensures if flags < 0 { !ok } else {
        exists|rc: i32| #[trigger] set.ensures((target_flags(flags, mask, retire),), rc)
            && ok == (rc >= 0)
    },
{
    if flags < 0 { return false; }
    let updated = if retire { flags | mask } else { flags & !mask };
    set(updated) >= 0
}

/// An error in the old group prevents all subsequent updates, including
/// every update to the new group. The first failure retains native errno.
pub fn transfer_group<F>(fds: &[i32], update: F) -> (ok: bool)
    where F: Fn(i32) -> bool,
    requires forall|i: int| 0 <= i < fds.len() ==> update.requires((#[trigger] fds@[i],)),
    ensures
        ok ==> forall|i: int| 0 <= i < fds.len() ==> update.ensures((#[trigger] fds@[i],), true),
        !ok ==> exists|i: int| 0 <= i < fds.len() && update.ensures((#[trigger] fds@[i],), false)
            && forall|j: int| 0 <= j < i ==> update.ensures((#[trigger] fds@[j],), true),
{
    let mut i = 0;
    while i < fds.len()
        invariant
            i <= fds.len(),
            forall|j: int| 0 <= j < fds.len() ==> update.requires((#[trigger] fds@[j],)),
            forall|j: int| 0 <= j < i ==> update.ensures((#[trigger] fds@[j],), true),
        decreases fds.len() - i,
    {
        if !update(fds[i]) { return false; }
        i += 1;
    }
    true
}

pub fn replace_carriers<E, R, S, F>(retire: R, share: S, error: F) -> (out: Result<(), E>)
    where R: FnOnce() -> bool, S: FnOnce() -> bool, F: FnOnce() -> E,
    requires retire.requires(()), retire.ensures((), true) ==> share.requires(()), error.requires(()),
    ensures
        out is Ok ==> retire.ensures((), true) && share.ensures((), true),
        out is Err ==> error.ensures((), out->Err_0) &&
            (retire.ensures((), false) || (retire.ensures((), true) && share.ensures((), false))),
{
    if retire() && share() { Ok(()) } else { Err(error()) }
}

pub fn bind_carriers<C, B, R>(count: usize, command: C, bind: B, remove: R) -> (value: Option<String>)
    where B: FnOnce(C) -> String, R: FnOnce(C),
    requires if count == 0 { remove.requires((command,)) } else { bind.requires((command,)) },
    ensures if count == 0 { value is None && remove.ensures((command,), ()) }
        else { value is Some && bind.ensures((command,), value->Some_0) },
{
    if count == 0 { remove(command); None } else { Some(bind(command)) }
}

pub fn forward_once<F>(bound: bool, prepare: F) -> (out: Result<(), String>)
    where F: FnOnce() -> Result<(), String>,
    requires !bound ==> prepare.requires(()),
    ensures if bound {
        out is Err && out->Err_0@ ==
            "native command already has an ownership binding; configure it before binding once"@
    } else { prepare.ensures((), out) },
{
    if bound {
        return Err("native command already has an ownership binding; configure it before binding once".to_string());
    }
    prepare()
}

pub fn directory_held<F>(fds: &[i32], device: u64, inode: u64, read: F)
    -> (out: Result<bool, String>)
    where F: Fn(i32) -> Result<(u64, u64), String>,
    requires forall|i: int| 0 <= i < fds.len() ==> read.requires((#[trigger] fds@[i],)),
    ensures
        out == Ok::<bool, String>(false) ==> forall|i: int| 0 <= i < fds.len() ==>
            different_directory(read, #[trigger] fds@[i], device, inode),
        out != Ok::<bool, String>(false) ==> exists|i: int| 0 <= i < fds.len()
            && read.ensures((#[trigger] fds@[i],), match out {
                Ok(_) => Ok((device, inode)),
                Err(e) => Err(e),
            })
            && forall|j: int| 0 <= j < i ==> different_directory(read, #[trigger] fds@[j], device, inode),
{
    let mut i = 0;
    while i < fds.len()
        invariant
            i <= fds.len(),
            forall|j: int| 0 <= j < fds.len() ==> read.requires((#[trigger] fds@[j],)),
            forall|j: int| 0 <= j < i ==> different_directory(read, #[trigger] fds@[j], device, inode),
        decreases fds.len() - i,
    {
        let pair = match read(fds[i]) { Ok(pair) => pair, Err(e) => return Err(e) };
        if same_directory(device, inode, pair.0, pair.1) { return Ok(true); }
        assert(different_directory(read, fds@[i as int], device, inode));
        i += 1;
    }
    Ok(false)
}

#[verifier::prophetic]
pub open spec fn different_directory<F: Fn(i32) -> Result<(u64, u64), String>>(
    read: F, fd: i32, device: u64, inode: u64,
) -> bool {
    exists|pair: (u64, u64)| #[trigger] read.ensures((fd,), Ok(pair)) && pair != (device, inode)
}

pub fn inherited_list<'a, T, F, E>(value: Option<&'a str>, parse: F, empty: E)
    -> (out: Result<Vec<i32>, T>)
    where F: FnOnce(&'a str) -> Result<Vec<i32>, T>, E: FnOnce() -> T,
    requires
        value is Some && value->Some_0@ != ""@ ==> parse.requires((value->Some_0,)),
        value is Some && value->Some_0@ == ""@ ==> empty.requires(()),
    ensures match value {
        None => out is Ok && out->Ok_0.len() == 0,
        Some(s) => if s@ == ""@ { out is Err && empty.ensures((), out->Err_0) }
                   else { parse.ensures((s,), out) },
    },
{
    match value {
        Some(s) if s == "" => Err(empty()),
        Some(s) => parse(s),
        None => Ok(Vec::new()),
    }
}

pub fn keep_scope(id: u64, released: u64) -> (keep: bool)
    ensures keep == (id != released),
{
    id != released
}

pub fn descriptors_present(fds: &[i32]) -> (available: bool)
    ensures available == (fds.len() > 0),
{
    !fds.is_empty()
}
}

#[cfg(not(verus_keep_ghost))]
use crate::ProcessFailure;
#[cfg(not(verus_keep_ghost))]
use std::{
    cell::RefCell,
    io,
    os::fd::{AsRawFd, BorrowedFd, FromRawFd, OwnedFd, RawFd},
    process::Command,
};

#[cfg(not(verus_keep_ghost))]
pub const ENV: &str = "CHRONO_PROCESS_FDS";
#[cfg(not(verus_keep_ghost))]
::std::thread_local! { static SCOPES: RefCell<Vec<(u64, Vec<OwnedFd>)>> = const { RefCell::new(Vec::new()) }; }
#[cfg(not(verus_keep_ghost))]
static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);

#[cfg(not(verus_keep_ghost))]
// verus-boundary 44bd5f8d5415514e343cd80535dc84010ee3fd7e6a566c0b309539e135b5976c Map fcntl ownership and errno into OwnedFd and ProcessFailure using ownership_source and select_private_copy.
fn duplicate(fd: RawFd) -> Result<OwnedFd, ProcessFailure> {
    if !ownership_source(fd) {
        return Err("ownership descriptor must not alias stdio".into());
    }
    let duplicate = || {
        let copy = unsafe {
            libc::fcntl(
                fd,
                libc::F_DUPFD_CLOEXEC,
                crate::process_ownership::PRIVATE_FD_MIN,
            )
        };
        if copy < 0 {
            let error = io::Error::last_os_error();
            return Err(ProcessFailure::native(
                "E_PROCESS_OWNERSHIP_DUPLICATE",
                format!("ownership descriptor: {error}"),
                error,
            ));
        }
        Ok(unsafe { OwnedFd::from_raw_fd(copy) })
    };
    let copy = duplicate()?;
    // Bash 3.2 不检查占用就把脚本输入复制到 255；能力载体须避开它。
    // 第二次复制期间持有该槽位，也保留描述符耗尽时的原生错误。
    let slot = copy.as_raw_fd();
    select_private_copy(slot, copy, duplicate)
}
#[cfg(not(verus_keep_ghost))]
/// A thread-local, owned set of opaque capabilities forwarded by every engine call.
/// Dropping closes copies; it never unlocks a shared inherited open description.
pub struct Scope {
    id: u64,
    _thread: std::marker::PhantomData<std::rc::Rc<()>>,
}
#[cfg(not(verus_keep_ghost))]
impl Scope {
    // verus-boundary 3d0709fedc3fa66faceed181a8220fe00a28de2afc7ddb43911cfb12531cfe44 Duplicate borrowed OS handles and insert the owned copies into thread-local storage.
    pub fn new(fds: &[BorrowedFd<'_>]) -> Result<Self, String> {
        let copies = fds
            .iter()
            .map(|fd| duplicate(fd.as_raw_fd()))
            .collect::<Result<_, _>>()
            .map_err(|error: ProcessFailure| error.message)?;
        let id = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        SCOPES.with(|s| s.borrow_mut().push((id, copies)));
        Ok(Self {
            id,
            _thread: std::marker::PhantomData,
        })
    }
}
#[cfg(not(verus_keep_ghost))]
impl Drop for Scope {
    // verus-boundary a1bc1f3c00ca6d98b6d86c69765cc63c8967afa001a99b3449657d390889ddca Retire this scope from thread-local storage with keep_scope, letting OwnedFd close the copies.
    fn drop(&mut self) {
        SCOPES.with(|s| s.borrow_mut().retain(|(id, _)| keep_scope(*id, self.id)));
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 011f64ae8db84bfe6db77ab8adedabdbbc10dfd57841f3e9f6cc25c245bcf425 Borrow the requested window from the live thread-local descriptor collection.
pub(crate) fn with_scoped_descriptors<T>(
    offset: usize,
    limit: usize,
    consume: impl FnOnce(Vec<BorrowedFd<'_>>) -> Result<T, String>,
) -> Result<T, String> {
    use std::os::fd::AsFd;
    SCOPES.with(|scopes| {
        let scopes = scopes.borrow();
        let descriptors = scopes
            .iter()
            .flat_map(|(_, fds)| fds)
            .skip(offset)
            .take(limit)
            .map(AsFd::as_fd)
            .collect();
        consume(descriptors)
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary f8d5cadc63c409ff4eaca9b713b1e4e11063bd2f44a2a99c78c21ea66b5c6bf9 Pass native file metadata and duplicate results to directory_held.
pub(crate) fn inherits_directory(directory: &std::fs::File) -> Result<bool, String> {
    use std::os::unix::fs::MetadataExt;

    let expected = directory.metadata().map_err(|e| e.to_string())?;
    let inherited = inherited().map_err(|e| e.message)?;
    directory_held(&inherited, expected.dev(), expected.ino(), |fd| {
        let copy = std::fs::File::from(duplicate(fd).map_err(|e| e.message)?);
        let actual = copy.metadata().map_err(|e| e.to_string())?;
        Ok((actual.dev(), actual.ino()))
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f4581960af13abb8d45063a418fd06c74ac2b3e6c598bd3181a374e3af7c40c4 Supply the OS environment, integer parser, seen set and fcntl results to inherited_list and admit_fd.
fn inherited() -> Result<Vec<RawFd>, ProcessFailure> {
    let value = std::env::var_os(ENV);
    let text = value
        .as_ref()
        .map(|s| s.to_str().ok_or("non UTF-8 ownership descriptors"))
        .transpose()?;
    inherited_list(
        text,
        |value| {
            let mut seen = std::collections::BTreeSet::new();
            value
                .split(',')
                .map(|v| {
                    let fd: RawFd = v.parse().map_err(|_| "invalid ownership descriptor")?;
                    if !admit_fd(fd, |id| seen.insert(id)) {
                        return Err("invalid or duplicate ownership descriptor".into());
                    }
                    let flags = unsafe { libc::fcntl(fd, libc::F_GETFD) };
                    if flags < 0 {
                        let error = io::Error::last_os_error();
                        return Err(ProcessFailure::native(
                            "E_PROCESS_OWNERSHIP_INHERITED",
                            format!("inherited ownership descriptor {fd}: {error}"),
                            error,
                        ));
                    }
                    Ok(fd)
                })
                .collect()
        },
        || "empty ownership descriptor list".into(),
    )
}
#[cfg(not(verus_keep_ghost))]
/// 查询原始继承能力是否存在；解析和 fd 有效性仍由同一个负责方维护。
// verus-boundary a209dfd3c5b54d7bb0dd37a3e6332de438acba937b7feada07ad470cfe7fc8fa Read the inherited OS descriptor list and pass it to descriptors_present.
pub fn inherited_available() -> Result<bool, String> {
    inherited()
        .map(|fds| descriptors_present(&fds))
        .map_err(|error| error.message)
}
#[cfg(not(verus_keep_ghost))]
pub(crate) struct Transfer {
    _copies: std::sync::Arc<Vec<OwnedFd>>,
    pub(crate) value: Option<String>,
}
#[cfg(not(verus_keep_ghost))]
impl Transfer {
    // verus-boundary 868ff0a7791dcc3b1e5058137b5a8c1e6ca0140ccaaf82d664e18145195c11ee Bind owned file handles and native command hooks to bind_carriers, replace_carriers and the verified flag operations.
    pub(crate) fn prepare(command: &mut Command) -> Result<Self, ProcessFailure> {
        let inherited = inherited()?;
        let mut copies = inherited
            .iter()
            .map(|fd| duplicate(*fd))
            .collect::<Result<Vec<_>, _>>()?;
        SCOPES.with(|s| -> Result<(), ProcessFailure> {
            s.borrow()
                .iter()
                .flat_map(|(_, fds)| fds)
                .try_for_each(|fd| {
                    copies.push(duplicate(fd.as_raw_fd())?);
                    Ok(())
                })
        })?;
        let copies = std::sync::Arc::new(copies);
        let value = bind_carriers(
            copies.len(),
            command,
            |command| {
                let fds: Vec<_> = copies.iter().map(AsRawFd::as_raw_fd).collect();
                let carrier = fds
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(",");
                command.env(ENV, &carrier);
                use std::os::unix::process::CommandExt;
                let held = copies.clone();
                unsafe {
                    command.pre_exec(move || {
                        // The command keeps private copies live even after a temporary
                        // scope drops. Change flags in this managed child only.
                        let _ = &held;
                        let update = |fd: RawFd, retire| {
                            let flags = libc::fcntl(fd, libc::F_GETFD);
                            transfer_flag(flags, libc::FD_CLOEXEC, retire, |bits| {
                                libc::fcntl(fd, libc::F_SETFD, bits)
                            })
                        };
                        replace_carriers(
                            || transfer_group(&inherited, |fd| update(fd, true)),
                            || transfer_group(&fds, |fd| update(fd, false)),
                            io::Error::last_os_error,
                        )
                    });
                }
                carrier
            },
            |command| {
                command.env_remove(ENV);
            },
        );
        Ok(Self {
            _copies: copies,
            value,
        })
    }
}

#[cfg(not(verus_keep_ghost))]
/// Forward the same opaque capabilities through a declared native Command route.
/// The command owns CLOEXEC copies until spawn/drop; only its child inherits them.
// verus-boundary 2663a0d7676c0ccb1f3d5fd1e91361a0c49238276b8228e36fdb777dc28ddf75 Pass the existing Command environment binding to forward_once with the scoped native adapter.
pub fn forward_command(command: &mut Command, fds: &[BorrowedFd<'_>]) -> Result<(), String> {
    let bound = command.get_envs().any(|(key, _)| key == ENV);
    forward_once(bound, || {
        let _scope = Scope::new(fds)?;
        Transfer::prepare(command).map_err(|failure| failure.to_string())?;
        Ok(())
    })
}
