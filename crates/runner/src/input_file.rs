//! Shared regular-file/absence observation for registered external inputs.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub enum PrefixError<E> { Invalid, Link, Io(E) }

/// None means that the component was rejected before a filesystem call.
pub fn admit_prefix<E>(probe: Option<Result<bool, (bool, E)>>)
    -> (out: Result<(), PrefixError<E>>)
    ensures match probe {
        None => out == Err::<(),_>(PrefixError::<E>::Invalid),
        Some(Ok(link)) => if link { out == Err::<(),_>(PrefixError::<E>::Link) }
            else { out == Ok::<(),PrefixError<E>>(()) },
        Some(Err((missing, error))) => if missing { out == Ok::<(),PrefixError<E>>(()) }
            else { out == Err::<(),_>(PrefixError::Io(error)) },
    },
{
    match probe {
        None => Err(PrefixError::Invalid),
        Some(Ok(true)) => Err(PrefixError::Link),
        Some(Err((false, error))) => Err(PrefixError::Io(error)),
        _ => Ok(()),
    }
}

/// Only the final observation can establish absence.
pub fn needs_identity<E>(probe: Result<(), (bool, E)>) -> (out: Result<bool, E>)
    ensures match probe {
        Ok(()) => out == Ok::<bool,E>(true),
        Err((missing, error)) => if missing { out == Ok::<bool,E>(false) }
            else { out == Err::<bool,E>(error) },
    },
{
    match probe {
        Ok(()) => Ok(true),
        Err((true, _)) => Ok(false),
        Err((false, error)) => Err(error),
    }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::file_identity;
#[cfg(not(verus_keep_ghost))]
use std::{
    fs, io,
    path::{Component, Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
fn classify(error: io::Error) -> (bool, io::Error) {
    (error.kind() == io::ErrorKind::NotFound, error)
}

/// Observe a regular file or explicit absence. Other errors and links are not absence.
/// This is a point-in-time observation, not protection against transient concurrent writes.
#[cfg(not(verus_keep_ghost))]
pub fn observe_file(path: &Path) -> Result<Option<(String, u64)>, String> {
    let mut prefix = PathBuf::new();
    for component in path.components() {
        let probe = matches!(
            component,
            Component::RootDir | Component::Prefix(_) | Component::Normal(_)
        )
        .then(|| {
            prefix.push(component);
            fs::symlink_metadata(&prefix)
                .map(|m| m.file_type().is_symlink())
                .map_err(classify)
        });
        admit_prefix(probe).map_err(|error| match error {
            PrefixError::Invalid => {
                format!("E_INPUT_PATH: non-normal input path: {}", path.display())
            }
            PrefixError::Link => format!("E_INPUT_PATH: symlink input: {}", prefix.display()),
            PrefixError::Io(e) => format!("E_INPUT_PATH: {}: {e}", prefix.display()),
        })?;
    }
    let probe = fs::symlink_metadata(path).map(|_| ()).map_err(classify);
    if needs_identity(probe).map_err(|e| format!("E_INPUT_PATH: {}: {e}", path.display()))? {
        file_identity(path).map(Some)
    } else {
        Ok(None)
    }
}
