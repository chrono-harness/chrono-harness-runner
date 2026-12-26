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

/// Translate one native component into the link flag expected by no_symlink_path.
/// Invalid components must not query the filesystem.
pub(crate) fn component<E,F>(valid: bool, inspect: F) -> (out: Result<bool,Option<E>>)
    where F: FnOnce() -> Result<bool,(bool,E)>,
    requires valid ==> inspect.requires(()),
    ensures if !valid { out == Err::<bool,Option<E>>(None) }
        else { exists|r: Result<bool,(bool,E)>| #[trigger] inspect.ensures((), r) &&
            match r {
                Ok(link) => out == Ok::<bool,Option<E>>(link),
                Err((missing, error)) => if missing { out == Ok::<bool,Option<E>>(false) }
                    else { out == Err::<bool,_>(Some(error)) },
            }
        },
{
    let probe = if valid {
        let r = inspect();
        assert(inspect.ensures((),r));
        Some(r)
    } else { None };
    match admit_prefix(probe) {
        Ok(()) => Ok(false),
        Err(PrefixError::Link) => Ok(true),
        Err(PrefixError::Invalid) => Err(None),
        Err(PrefixError::Io(e)) => Err(Some(e)),
    }
}

/// Only a successful walk may query the terminal path. Failure to read
/// the file identity is an error even when the file has since disappeared.
pub(crate) fn finish_observation<P,T,E,F,I>(walk: Result<P,E>, probe: F, identify: I)
    -> (out: Result<Option<T>,E>)
    where F: FnOnce() -> Result<(),(bool,E)>, I: FnOnce() -> Result<T,E>,
    requires walk is Ok ==> probe.requires(()),
        forall|r: Result<(),(bool,E)>| walk is Ok && #[trigger] probe.ensures((),r) && r is Ok
            ==> identify.requires(()),
    ensures match walk {
        Err(e) => out == Err::<Option<T>,E>(e),
        Ok(_) => exists|r:Result<(),(bool,E)>| #[trigger] probe.ensures((),r) && match r {
            Err((missing,e)) => if missing { out == Ok::<Option<T>,E>(None) }
                else { out == Err::<Option<T>,E>(e) },
            Ok(()) => match out {
                Ok(Some(t)) => identify.ensures((),Ok::<T,E>(t)),
                Err(e) => identify.ensures((),Err::<T,E>(e)),
                Ok(None) => false,
            },
        },
    },
{
    walk?;
    let r = probe();
    assert(probe.ensures((),r));
    if !needs_identity(r)? { return Ok(None); }
    assert(r is Ok);
    let result = identify();
    assert(identify.ensures((),result));
    Ok(Some(result?))
}
}

#[cfg(not(verus_keep_ghost))]
use crate::{file_identity, verified_paths::no_symlink_path};
#[cfg(not(verus_keep_ghost))]
use std::{
    fs, io,
    path::{Component, Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
// verus-boundary 96462fb8daf8cd314549e17457c8eff85b99a4aeef8ab3e8a2e0f9dd91b81c2c Project the OS NotFound flag and move the original io::Error to the observer.
fn classify(error: io::Error) -> (bool, io::Error) {
    (error.kind() == io::ErrorKind::NotFound, error)
}

/// Observe a regular file or explicit absence. Other errors and links are not absence.
/// This is a point-in-time observation, not protection against transient concurrent writes.
#[cfg(not(verus_keep_ghost))]
// verus-boundary ce8c026b58bc1609ef37af957a67737fac3e7598a9520ad399ccbbf855487033 Bind Path components, metadata, file_identity and native error rendering to no_symlink_path, component and finish_observation.
pub fn observe_file(path: &Path) -> Result<Option<(String, u64)>, String> {
    let walk = no_symlink_path(
        path.components(),
        (PathBuf::new(), true),
        |mut parts: std::path::Components<'_>| {
            let next = parts.next();
            (parts, next)
        },
        |(mut prefix, _): (PathBuf, bool), part: Component<'_>| {
            let valid = matches!(
                part,
                Component::RootDir | Component::Prefix(_) | Component::Normal(_)
            );
            prefix.push(part);
            (prefix, valid)
        },
        |(prefix, valid): (PathBuf, bool)| {
            let result = component(valid, || {
                fs::symlink_metadata(&prefix)
                    .map(|m| m.file_type().is_symlink())
                    .map_err(classify)
            })
            .map_err(|error| match error {
                None => {
                    format!("E_INPUT_PATH: non-normal input path: {}", path.display())
                }
                Some(e) => format!("E_INPUT_PATH: {}: {e}", prefix.display()),
            });
            ((prefix, valid), result)
        },
        // component has already accepted missing prefixes.
        |_| false,
    )
    .map_err(|failure| {
        failure.render(
            |(prefix, _)| format!("E_INPUT_PATH: symlink input: {}", prefix.display()),
            |error| error,
        )
    });
    finish_observation(
        walk,
        || {
            fs::symlink_metadata(path).map(|_| ()).map_err(|e| {
                let (missing, e) = classify(e);
                (missing, format!("E_INPUT_PATH: {}: {e}", path.display()))
            })
        },
        || file_identity(path),
    )
}
