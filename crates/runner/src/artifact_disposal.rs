//! Physical artifact effects shared by lifecycle and explicit output retention owners.
#![allow(unexpected_cfgs)]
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

}

#[cfg(not(verus_keep_ghost))]
use serde::Serialize;
#[cfg(not(verus_keep_ghost))]
use std::{
    fs,
    path::{Path, PathBuf},
};
/// Publish an identity already durably enrolled at an exact staging slot.
/// Both supported kernel operations refuse to replace an occupied destination.
#[cfg(not(verus_keep_ghost))]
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
    if result == 0 {
        Ok(())
    } else {
        Err(std::io::Error::last_os_error().to_string())
    }
}
/// Identity of an exact entry; links are identities of the link, never its target.
#[cfg(not(verus_keep_ghost))]
pub fn identity(path: &Path) -> Result<String, String> {
    let m = fs::symlink_metadata(path).map_err(|e| e.to_string())?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        Ok(format!(
            "{}:{}:{}",
            m.dev(),
            m.ino(),
            if m.is_dir() {
                "directory"
            } else if m.is_file() {
                "file"
            } else if m.file_type().is_symlink() {
                "link"
            } else {
                "special"
            }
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
pub fn entry_path(root: &Path, relative: &str) -> Result<PathBuf, String> {
    crate::relative_path(relative)?;
    let path = Path::new(relative);
    let parent = path.parent().ok_or("artifact parent")?;
    let physical = if parent.as_os_str().is_empty() {
        root.to_owned()
    } else {
        crate::no_symlink_parents(root, parent.to_str().ok_or("artifact path UTF8")?)?
    };
    Ok(physical.join(path.file_name().ok_or("artifact name")?))
}
/// Exactly one unlink/rmdir effect. The owner supplies live policy/reference/exclusion checks.
#[cfg(not(verus_keep_ghost))]
pub fn dispose_entry(
    root: &Path,
    relative: &str,
    expected: &str,
    mut before_effect: impl FnMut() -> Result<(), String>,
) -> Result<(), String> {
    let path = entry_path(root, relative)?;
    let m = fs::symlink_metadata(&path).map_err(|e| e.to_string())?;
    if !m.is_dir() && !m.is_file() && !m.file_type().is_symlink() {
        return Err("artifact contains a special file; preserve it".into());
    }
    before_effect()?;
    if identity(&path)? != expected {
        return Err("artifact identity changed before effect".into());
    }
    if m.is_dir() {
        fs::remove_dir(path)
    } else {
        fs::remove_file(path)
    }
    .map_err(|e| e.to_string())
}
/// Legacy all-at-once contract; output retention uses dispose_entry for resumable bounds.
#[cfg(not(verus_keep_ghost))]
pub fn dispose_directory(path: &Path) -> Result<(), String> {
    fs::remove_dir_all(path).map_err(|e| e.to_string())
}

/// Reuse the Git fact owner to protect both committed and staged source. A
/// directory policy is never permission to remove a newly staged descendant.
/// Standalone fixture hosts without a Git owner have no source/index to query.
#[cfg(not(verus_keep_ghost))]
pub fn source_safe(root: &Path, relative: &str) -> Result<(), String> {
    crate::relative_path(relative)?;
    match fs::symlink_metadata(root.join(".git")) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(e.to_string()),
        Ok(_) => (),
    }
    let config = ".chrono-harness/config.json";
    let reader = match fs::symlink_metadata(root.join(config)) {
        Ok(_) => crate::facts::Reader::for_source_protection(root, config)?,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => crate::facts::Reader::legacy(),
        Err(e) => return Err(e.to_string()),
    };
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
    if protected? {
        return Err(format!(
            "retained output contains committed/index source: {relative}"
        ));
    }
    Ok(())
}

#[derive(Default, Serialize)]
#[cfg(not(verus_keep_ghost))]
pub struct ArtifactFootprint {
    pub file_entries: u64,
    pub logical_bytes: u64,
    pub allocated_bytes: Option<u64>,
}

/// Measure only the caller's exact object. Block allocation is not physical savings.
#[cfg(not(verus_keep_ghost))]
pub fn artifact_footprint(path: &Path) -> Result<ArtifactFootprint, String> {
    footprint(path, false).map(|(footprint, _)| footprint)
}

/// A diagnostic can lstat retained sockets without reading from or disposing
/// them. All effects keep the strict contract above and in dispose_entry.
/// The second value counts these observed socket entries explicitly.
#[cfg(not(verus_keep_ghost))]
pub fn observed_artifact_footprint(path: &Path) -> Result<(ArtifactFootprint, u64), String> {
    footprint(path, true)
}

#[cfg(not(verus_keep_ghost))]
fn footprint(path: &Path, observe_sockets: bool) -> Result<(ArtifactFootprint, u64), String> {
    match fs::symlink_metadata(path) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok((
            ArtifactFootprint {
                allocated_bytes: if cfg!(unix) { Some(0) } else { None },
                ..Default::default()
            },
            0,
        )),
        Err(e) => Err(e.to_string()),
        Ok(m) => {
            #[cfg(unix)]
            let allocated = {
                use std::os::unix::fs::MetadataExt;
                Some(
                    m.blocks()
                        .checked_mul(512)
                        .ok_or("artifact allocation overflow")?,
                )
            };
            #[cfg(not(unix))]
            let allocated = None;
            let mut result = ArtifactFootprint {
                allocated_bytes: allocated,
                ..Default::default()
            };
            let mut sockets = 0u64;
            if m.is_dir() {
                for entry in fs::read_dir(path).map_err(|e| e.to_string())? {
                    let (child, child_sockets) =
                        footprint(&entry.map_err(|e| e.to_string())?.path(), observe_sockets)?;
                    sockets = sockets
                        .checked_add(child_sockets)
                        .ok_or("artifact socket count overflow")?;
                    result.logical_bytes = result
                        .logical_bytes
                        .checked_add(child.logical_bytes)
                        .ok_or("artifact byte count overflow")?;
                    result.file_entries = result
                        .file_entries
                        .checked_add(child.file_entries)
                        .ok_or("artifact count overflow")?;
                    result.allocated_bytes = match (result.allocated_bytes, child.allocated_bytes) {
                        (Some(a), Some(b)) => {
                            Some(a.checked_add(b).ok_or("artifact allocation overflow")?)
                        }
                        _ => None,
                    };
                }
            } else if m.is_file() || m.file_type().is_symlink() {
                result.logical_bytes = m.len();
                result.file_entries = 1;
            } else {
                #[cfg(unix)]
                {
                    use std::os::unix::fs::FileTypeExt;
                    if observable_socket(observe_sockets, m.file_type().is_socket()) {
                        result.logical_bytes = m.len();
                        result.file_entries = 1;
                        return Ok((result, 1));
                    }
                }
                return Err("artifact contains a special file; preserve it".into());
            }
            Ok((result, sockets))
        }
    }
}
