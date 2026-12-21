//! Physical artifact effects shared by lifecycle and explicit output retention owners.
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::identifiers;
#[cfg(not(verus_keep_ghost))]
use crate::verified_identifiers as identifiers;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
verus! {
/// Socket observation does not authorize a strict footprint or any effect.
pub fn observable_socket(observe_sockets: bool, is_socket: bool) -> (allowed: bool)
    ensures allowed == (observe_sockets && is_socket),
{ observe_sockets && is_socket }
/// Any Git output byte identifies protected source. A staged deletion is checked
/// only after Git successfully reports that the index contains no matching path.
pub fn protected_git_source<S, E, F>(
    state: S, index: Result<Vec<u8>, E>, deleted: &F,
) -> (out: (S, Result<bool, E>))
    where F: Fn(S) -> (S, Result<Vec<u8>, E>),
    requires deleted.requires((state,)),
    ensures match index {
        Err(error) => out == (state, Err::<bool, E>(error)),
        Ok(paths) if paths.len() > 0 => out == (state, Ok::<bool, E>(true)),
        Ok(_) => exists|observed: (S, Result<Vec<u8>, E>)|
            #[trigger] deleted.ensures((state,), observed) && out.0 == observed.0 &&
            out.1 == match observed.1 {
                Ok(paths) => Ok(paths.len() > 0),
                Err(error) => Err(error),
            },
    },
{
    match index {
        Err(error) => (state, Err(error)),
        Ok(paths) if !paths.is_empty() => (state, Ok(true)),
        Ok(_) => {
            let observed = deleted(state);
            assert(deleted.ensures((state,), observed));
            match observed.1 {
                Ok(paths) => (observed.0, Ok(!paths.is_empty())),
                Err(error) => (observed.0, Err(error)),
            }
        }
    }
}

#[derive(Clone, Copy)]
pub enum Entry { Directory, File, Link, Special }

pub fn classify(directory: bool, file: bool, link: bool) -> (kind: Entry)
    ensures (kind is Directory) == directory,
        (kind is File) == (!directory && file),
        (kind is Link) == (!directory && !file && link),
        (kind is Special) == (!directory && !file && !link),
{
    if directory { Entry::Directory } else if file { Entry::File }
    else if link { Entry::Link } else { Entry::Special }
}

pub fn identity_kind(kind: Entry) -> (name: &'static str)
    ensures name@ == match kind {
        Entry::Directory => "directory"@, Entry::File => "file"@,
        Entry::Link => "link"@, Entry::Special => "special"@,
    },
{
    match kind {
        Entry::Directory => "directory", Entry::File => "file",
        Entry::Link => "link", Entry::Special => "special",
    }
}

#[verifier::prophetic]
pub open spec fn disposal_result<S, B, I, D, F>(state: S, kind: Entry, expected: &str,
    before: B, identity: I, rmdir: D, unlink: F, out: (S, Result<(), String>)) -> bool
    where B: FnOnce(S) -> (S, Result<(), String>),
        I: FnOnce(S) -> (S, Result<String, String>),
        D: FnOnce(S) -> (S, Result<(), String>),
        F: FnOnce(S) -> (S, Result<(), String>),
{
    if kind is Special {
        out.0 == state && out.1 is Err
            && out.1->Err_0@ == "artifact contains a special file; preserve it"@
    } else {
        exists|checked: (S, Result<(), String>)|
            #[trigger] before.ensures((state,), checked) && match checked.1 {
                Err(_) => out == checked,
                Ok(()) => exists|observed: (S, Result<String, String>)|
                    #[trigger] identity.ensures((checked.0,), observed) && match observed.1 {
                        Err(error) => out == (observed.0, Err::<(), String>(error)),
                        Ok(actual) => if actual@ != expected@ {
                            out.0 == observed.0 && out.1 is Err
                                && out.1->Err_0@ == "artifact identity changed before effect"@
                        } else if kind is Directory { rmdir.ensures((observed.0,), out) }
                        else { unlink.ensures((observed.0,), out) },
                    },
            }
    }
}

/// The owner check may change the path. Observe identity after it returns.
pub fn dispose_checked<S, B, I, D, F>(state: S, kind: Entry, expected: &str,
    before: B, identity: I, rmdir: D, unlink: F) -> (out: (S, Result<(), String>))
    where B: FnOnce(S) -> (S, Result<(), String>),
        I: FnOnce(S) -> (S, Result<String, String>),
        D: FnOnce(S) -> (S, Result<(), String>),
        F: FnOnce(S) -> (S, Result<(), String>),
    requires before.requires((state,)),
        forall|s: S| identity.requires((s,)),
        forall|s: S| rmdir.requires((s,)),
        forall|s: S| unlink.requires((s,)),
    ensures disposal_result(state, kind, expected, before, identity, rmdir, unlink, out),
{
    if matches!(kind, Entry::Special) {
        return (state, Err("artifact contains a special file; preserve it".to_string()));
    }
    let checked = before(state);
    assert(before.ensures((state,), checked));
    if checked.1.is_err() { return checked; }
    let observed = identity(checked.0);
    assert(identity.ensures((checked.0,), observed));
    match observed.1 {
        Err(error) => (observed.0, Err(error)),
        Ok(actual) => if !identifiers::equal_text(actual.as_str(), expected) {
            (observed.0, Err("artifact identity changed before effect".to_string()))
        } else if matches!(kind, Entry::Directory) {
            rmdir(observed.0)
        } else {
            unlink(observed.0)
        },
    }
}

pub fn physical_parent<P, R, N>(empty: bool, root: R, nested: N) -> (out: Result<P, String>)
    where R: FnOnce() -> P, N: FnOnce() -> Result<P, String>,
    requires root.requires(()), nested.requires(()),
    ensures if empty { out is Ok && root.ensures((), out->Ok_0) }
        else { nested.ensures((), out) },
{
    if empty { Ok(root()) } else { nested() }
}

pub fn publication<F>(code: i32, last_error: F) -> (out: Result<(), String>)
    where F: FnOnce() -> String,
    requires last_error.requires(()),
    ensures (out is Ok) == (code == 0), out is Err ==> last_error.ensures((), out->Err_0),
{
    if code == 0 { Ok(()) } else { Err(last_error()) }
}

/// Missing metadata is optional only for NotFound. Propagate every other error.
pub fn optional_read<T>(read: Result<T, (bool, String)>) -> (out: Result<Option<T>, String>)
    ensures out == match read {
        Ok(value) => Ok(Some(value)),
        Err((true, _)) => Ok(None),
        Err((false, error)) => Err(error),
    },
{
    match read {
        Ok(value) => Ok(Some(value)),
        Err((true, _)) => Ok(None),
        Err((false, error)) => Err(error),
    }
}

#[verifier::prophetic]
pub open spec fn selected_reader<R, L, A>(found: Option<()>, legacy: L, admitted: A,
    chosen: Result<R, String>) -> bool
    where L: FnOnce() -> R, A: FnOnce() -> Result<R, String>,
{
    if found is Some { admitted.ensures((), chosen) }
    else { chosen is Ok && legacy.ensures((), chosen->Ok_0) }
}

pub fn check_source<R, C, L, A, G, E>(repository: Result<Option<()>, String>,
    config: C, legacy: L, admitted: A, git: G, message: E) -> (out: Result<(), String>)
    where C: FnOnce() -> Result<Option<()>, String>,
        L: FnOnce() -> R, A: FnOnce() -> Result<R, String>,
        G: FnOnce(R) -> Result<bool, String>, E: FnOnce() -> String,
    requires config.requires(()), legacy.requires(()), admitted.requires(()),
        forall|reader: R| git.requires((reader,)), message.requires(()),
    ensures match repository {
        Err(e) => out == Err::<(), String>(e),
        Ok(None) => out == Ok::<(), String>(()),
        Ok(Some(())) => exists|present: Result<Option<()>, String>|
            #[trigger] config.ensures((), present) && match present {
                Err(e) => out == Err::<(), String>(e),
                Ok(found) => exists|chosen: Result<R, String>|
                    #[trigger] selected_reader(found, legacy, admitted, chosen)
                    && match chosen {
                        Err(e) => out == Err::<(), String>(e),
                        Ok(reader) => exists|protected: Result<bool, String>|
                            #[trigger] git.ensures((reader,), protected) && match protected {
                                Err(e) => out == Err::<(), String>(e),
                                Ok(false) => out == Ok::<(), String>(()),
                                Ok(true) => out is Err && message.ensures((), out->Err_0),
                            },
                    },
            },
    },
{
    match repository {
        Err(e) => return Err(e),
        Ok(None) => return Ok(()),
        Ok(Some(())) => (),
    }
    let present = config();
    assert(config.ensures((), present));
    let chosen = match present {
        Err(e) => return Err(e),
        Ok(None) => Ok(legacy()),
        Ok(Some(())) => admitted(),
    };
    assert(selected_reader(present->Ok_0, legacy, admitted, chosen));
    match chosen {
        Err(e) => Err(e),
        Ok(reader) => {
            let protected = git(reader);
            assert(git.ensures((reader,), protected));
            match protected {
                Err(e) => Err(e),
                Ok(false) => Ok(()),
                Ok(true) => Err(message()),
            }
        },
    }
}

#[cfg_attr(not(verus_keep_ghost), derive(Default, serde::Serialize))]
pub struct ArtifactFootprint {
    pub file_entries: u64,
    pub logical_bytes: u64,
    pub allocated_bytes: Option<u64>,
}

pub type Measurement = (ArtifactFootprint, u64);

pub fn add_child(total: Measurement, child: Measurement) -> (out: Result<Measurement, String>)
    ensures ({
        let sockets = total.1 as int + child.1;
        let bytes = total.0.logical_bytes as int + child.0.logical_bytes;
        let entries = total.0.file_entries as int + child.0.file_entries;
        let a = total.0.allocated_bytes;
        let b = child.0.allocated_bytes;
        if sockets > u64::MAX { out is Err && out->Err_0@ == "artifact socket count overflow"@ }
        else if bytes > u64::MAX { out is Err && out->Err_0@ == "artifact byte count overflow"@ }
        else if entries > u64::MAX { out is Err && out->Err_0@ == "artifact count overflow"@ }
        else if a is Some && b is Some && a.unwrap() as int + b.unwrap() > u64::MAX {
            out is Err && out->Err_0@ == "artifact allocation overflow"@
        } else {
            out is Ok && out->Ok_0.1 == sockets && out->Ok_0.0.logical_bytes == bytes
                && out->Ok_0.0.file_entries == entries && match (a, b) {
                    (Some(x), Some(y)) => out->Ok_0.0.allocated_bytes == Some((x + y) as u64),
                    _ => out->Ok_0.0.allocated_bytes is None,
                }
        }
    }),
{
    let sockets = match total.1.checked_add(child.1) {
        Some(n) => n, None => return Err("artifact socket count overflow".to_string()),
    };
    let logical_bytes = match total.0.logical_bytes.checked_add(child.0.logical_bytes) {
        Some(n) => n, None => return Err("artifact byte count overflow".to_string()),
    };
    let file_entries = match total.0.file_entries.checked_add(child.0.file_entries) {
        Some(n) => n, None => return Err("artifact count overflow".to_string()),
    };
    let allocated_bytes = match (total.0.allocated_bytes, child.0.allocated_bytes) {
        (Some(a), Some(b)) => match a.checked_add(b) {
            Some(n) => Some(n), None => return Err("artifact allocation overflow".to_string()),
        },
        _ => None,
    };
    Ok((ArtifactFootprint { file_entries, logical_bytes, allocated_bytes }, sockets))
}

pub struct Metadata {
    pub kind: Entry,
    pub socket: bool,
    pub len: u64,
    pub blocks: Option<u64>,
}

pub fn measure<D>(read: Result<Option<Metadata>, String>, unix: bool, observe: bool, directory: D)
    -> (out: Result<Measurement, String>)
    where D: FnOnce(Measurement) -> Result<Measurement, String>,
    requires forall|initial: Measurement| directory.requires((initial,)),
    ensures match read {
        Err(e) => out == Err::<Measurement, String>(e),
        Ok(None) => out == Ok::<Measurement, String>((ArtifactFootprint {
            file_entries: 0, logical_bytes: 0, allocated_bytes: if unix { Some(0) } else { None },
        }, 0)),
        Ok(Some(m)) => if m.blocks is Some && m.blocks.unwrap() as int * 512 > u64::MAX {
            out is Err && out->Err_0@ == "artifact allocation overflow"@
        } else {
            let allocated = match m.blocks { None => None, Some(n) => Some((n * 512) as u64) };
            if m.kind is Directory {
                directory.ensures(((ArtifactFootprint {
                    file_entries: 0, logical_bytes: 0, allocated_bytes: allocated,
                }, 0u64),), out)
            } else if m.kind is Special && !(observe && m.socket) {
                out is Err && out->Err_0@ == "artifact contains a special file; preserve it"@
            } else {
                out == Ok::<Measurement, String>((ArtifactFootprint {
                    file_entries: 1, logical_bytes: m.len, allocated_bytes: allocated,
                }, if m.kind is Special { 1 } else { 0 }))
            }
        },
    },
{
    let m = match read {
        Err(e) => return Err(e),
        Ok(None) => return Ok((ArtifactFootprint {
            file_entries: 0, logical_bytes: 0, allocated_bytes: if unix { Some(0) } else { None },
        }, 0)),
        Ok(Some(m)) => m,
    };
    let allocated_bytes = match m.blocks {
        None => None,
        Some(blocks) => match blocks.checked_mul(512) {
            Some(bytes) => Some(bytes),
            None => return Err("artifact allocation overflow".to_string()),
        },
    };
    let sockets = match m.kind {
        Entry::Directory => return directory((ArtifactFootprint {
            file_entries: 0, logical_bytes: 0, allocated_bytes,
        }, 0)),
        Entry::File | Entry::Link => 0,
        Entry::Special => if observable_socket(observe, m.socket) { 1 }
            else { return Err("artifact contains a special file; preserve it".to_string()); },
    };
    Ok((ArtifactFootprint { file_entries: 1, logical_bytes: m.len, allocated_bytes }, sockets))
}
}

#[cfg(not(verus_keep_ghost))]
use std::{
    fs,
    path::{Path, PathBuf},
};
/// Publish an identity already durably enrolled at an exact staging slot.
/// Both supported kernel operations refuse to replace an occupied destination.
#[cfg(not(verus_keep_ghost))]
// verus-boundary c59e75b2be4afc959a1125dc918c616fb2ad6f82895af62507d5e76a2220b847 Convert native paths and call the platform exclusive rename syscall, passing its code to publication.
pub fn publish_entry(staged: &Path, destination: &Path) -> Result<(), String> {
    use std::{ffi::CString, os::unix::ffi::OsStrExt};
    let source = CString::new(staged.as_os_str().as_bytes()).map_err(|e| e.to_string())?;
    let target = CString::new(destination.as_os_str().as_bytes()).map_err(|e| e.to_string())?;
    #[cfg(target_os = "macos")]
    let result = unsafe { libc::renamex_np(source.as_ptr(), target.as_ptr(), libc::RENAME_EXCL) };
    #[cfg(target_os = "linux")]
    let result = unsafe {
        libc::renameat2(
            libc::AT_FDCWD,
            source.as_ptr(),
            libc::AT_FDCWD,
            target.as_ptr(),
            libc::RENAME_NOREPLACE,
        )
    };
    #[cfg(not(any(target_os = "macos", target_os = "linux")))]
    return Err("identity publication is unsupported on this platform".into());
    #[cfg(any(target_os = "macos", target_os = "linux"))]
    publication(result, || std::io::Error::last_os_error().to_string())
}
/// Identity of an exact entry; links are identities of the link, never its target.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 34f4418fd310d45edfc441aa294ee457e0a2aeb3e9ec8311c80512a2656b6dc4 Read link metadata without following the target and format device, inode and the checked identity kind.
pub fn identity(path: &Path) -> Result<String, String> {
    let m = fs::symlink_metadata(path).map_err(|e| e.to_string())?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        Ok(format!(
            "{}:{}:{}",
            m.dev(),
            m.ino(),
            identity_kind(classify(
                m.is_dir(),
                m.is_file(),
                m.file_type().is_symlink()
            ))
        ))
    }
    #[cfg(not(unix))]
    {
        let _ = m;
        Err("artifact identity is unsupported on this platform".into())
    }
}
/// Parent resolution excludes links. A final internal link is unlinked without traversal.
#[cfg(not(verus_keep_ghost))]
// verus-boundary ccaa31932901368fa0ae64197218c142662f7f6122da14624daaa6760b068745 Resolve native path components with the host path validators and physical_parent.
pub fn entry_path(root: &Path, relative: &str) -> Result<PathBuf, String> {
    crate::relative_path(relative)?;
    let path = Path::new(relative);
    let parent = path.parent().ok_or("artifact parent")?;
    let physical = physical_parent(
        parent.as_os_str().is_empty(),
        || root.to_owned(),
        || crate::no_symlink_parents(root, parent.to_str().ok_or("artifact path UTF8")?),
    )?;
    Ok(physical.join(path.file_name().ok_or("artifact name")?))
}
/// Exactly one unlink/rmdir effect. The owner supplies live policy/reference/exclusion checks.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 365ce763fd76c708b0fadd0eca94419982b7943c85e751245130faa3b6c08371 Bind lstat and owner callbacks to dispose_checked with separate rmdir and unlink effects.
pub fn dispose_entry(
    root: &Path,
    relative: &str,
    expected: &str,
    mut before_effect: impl FnMut() -> Result<(), String>,
) -> Result<(), String> {
    let path = entry_path(root, relative)?;
    let m = fs::symlink_metadata(&path).map_err(|e| e.to_string())?;
    dispose_checked(
        (),
        classify(m.is_dir(), m.is_file(), m.file_type().is_symlink()),
        expected,
        |()| ((), before_effect()),
        |()| ((), identity(&path)),
        |()| ((), fs::remove_dir(&path).map_err(|e| e.to_string())),
        |()| ((), fs::remove_file(&path).map_err(|e| e.to_string())),
    )
    .1
}
/// Legacy all-at-once contract; output retention uses dispose_entry for resumable bounds.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 6ac408d99fa054e756da33f46bcc11796876ecc42a3089ab239036768d24040a Call the legacy recursive filesystem removal API and return its OS error.
pub fn dispose_directory(path: &Path) -> Result<(), String> {
    fs::remove_dir_all(path).map_err(|e| e.to_string())
}

/// Reuse the Git fact owner to protect both committed and staged source. A
/// directory policy is never permission to remove a newly staged descendant.
/// Standalone fixture hosts without a Git owner have no source/index to query.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 64b3f6ba9144037fce5a6cb3165025c5de018d1b221fdf8590a596c7c981b554 Bind host metadata, configured readers and literal Git arguments to check_source and protected_git_source.
pub fn source_safe(root: &Path, relative: &str) -> Result<(), String> {
    crate::relative_path(relative)?;
    let present = |name: &str| {
        optional_read(
            fs::symlink_metadata(root.join(name))
                .map(|_| ())
                .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string())),
        )
    };
    let config = ".chrono-harness/config.json";
    check_source(
        present(".git"),
        || present(config),
        crate::facts::Reader::legacy,
        || crate::facts::Reader::for_source_protection(root, config),
        |reader| {
            let index = reader.git(
                root,
                &["--literal-pathspecs", "ls-files", "-z", "--", relative],
            );
            // A staged deletion can still be committed in HEAD. Git also supports the
            // empty HEAD of an unborn repository with this form of diff.
            let (_, protected) = protected_git_source((), index, &|()| {
                let deleted = reader.git(
                    root,
                    &[
                        "--literal-pathspecs",
                        "diff",
                        "--cached",
                        "--name-only",
                        "-z",
                        "--no-renames",
                        "--ignore-submodules=none",
                        "--diff-filter=D",
                        "--",
                        relative,
                    ],
                );
                ((), deleted)
            });
            protected
        },
        || format!("retained output contains committed/index source: {relative}"),
    )
}

/// Measure only the caller's exact object. Block allocation is not physical savings.
#[cfg(not(verus_keep_ghost))]
// verus-boundary fc58c2f7be3d360a81a4a757a52c529593f7e04fb141cb97c4ca2b8a80431498 Project the strict filesystem measurement without the diagnostic socket count.
pub fn artifact_footprint(path: &Path) -> Result<ArtifactFootprint, String> {
    footprint(path, false).map(|(footprint, _)| footprint)
}

/// A diagnostic can lstat retained sockets without reading from or disposing
/// them. All effects keep the strict contract above and in dispose_entry.
/// The second value counts these observed socket entries explicitly.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 8db187b8388b1f32ed552b8495ecd7ac15984683ee1adf2ed4ca64fd8bd75819 Request the diagnostic filesystem measurement including observed sockets.
pub fn observed_artifact_footprint(path: &Path) -> Result<(ArtifactFootprint, u64), String> {
    footprint(path, true)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary e6ab1e57a62fbc829eb3715161267976282cadd769ef95024af0207f76975041 Read native metadata and recursively enumerate directory entries using measure and add_child.
fn footprint(path: &Path, observe_sockets: bool) -> Result<(ArtifactFootprint, u64), String> {
    let metadata = fs::symlink_metadata(path)
        .map(|m| {
            #[cfg(unix)]
            use std::os::unix::fs::{FileTypeExt, MetadataExt};
            Metadata {
                kind: classify(m.is_dir(), m.is_file(), m.file_type().is_symlink()),
                len: m.len(),
                #[cfg(unix)]
                socket: m.file_type().is_socket(),
                #[cfg(not(unix))]
                socket: false,
                #[cfg(unix)]
                blocks: Some(m.blocks()),
                #[cfg(not(unix))]
                blocks: None,
            }
        })
        .map_err(|e| (e.kind() == std::io::ErrorKind::NotFound, e.to_string()));
    measure(
        optional_read(metadata),
        cfg!(unix),
        observe_sockets,
        |initial| {
            fs::read_dir(path)
                .map_err(|e| e.to_string())?
                .try_fold(initial, |total, entry| {
                    let child =
                        footprint(&entry.map_err(|e| e.to_string())?.path(), observe_sockets)?;
                    add_child(total, child)
                })
        },
    )
}
