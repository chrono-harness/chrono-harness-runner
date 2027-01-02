//! Versioned external originals. Logical addresses and original report bytes never change.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(verus_keep_ghost)]
use super::{commands as retention_command, identifiers, units};
#[cfg(not(verus_keep_ghost))]
use crate::verified_identifiers as identifiers;
verus! {
pub fn blob_matches(expected: &str, length: u64, observed: &str, measured: u64) -> (matches: bool)
    ensures matches == (expected@ == observed@ && length == measured),
{
    length == measured && identifiers::equal_text(expected, observed)
}
}

#[cfg(not(verus_keep_ghost))]
use crate::{
    copy_hashed, file_identity, no_symlink_parents,
    prepared::{ArtifactTransport, storage_path},
    units,
};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    fs,
    io::Write,
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
#[path = "retained_artifacts/retention.rs"]
pub mod retention;
#[cfg(not(verus_keep_ghost))]
#[path = "retained_artifacts/retention_command.rs"]
pub mod retention_command;
#[cfg(not(verus_keep_ghost))]
#[path = "retained_artifacts/session.rs"]
pub mod session;

verus! {
pub const SCHEMA: &'static str = "chrono-retained-blob/v1";

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Serialize, Deserialize), serde(deny_unknown_fields))]
pub(crate) struct Blob {
    pub schema: String,
    pub storage: String,
    pub sha256: String,
    pub length: u64,
}

/// Only entries without a schema are inline. Limit the materializing reader
/// before it resolves a path, but keep streaming consumers unrestricted.
pub(crate) fn select_blob<V, D>(entry: Option<(V, bool)>, address: Option<&str>,
    materialize: bool, decode: D) -> (out: Result<Option<Blob>, String>)
    where D: FnOnce(V) -> Result<Blob, String>,
    requires match entry { Some((v, true)) => decode.requires((v,)), _ => true },
    ensures match entry {
        None => out is Err && out->Err_0@ == "missing original artifact"@ +
            match address { None => Seq::empty(), Some(a) => " "@ + a@ },
        Some((v, false)) => out == Ok::<Option<Blob>, String>(None),
        Some((v, true)) => exists|decoded: Result<Blob, String>|
            #[trigger] decode.ensures((v,), decoded) && match decoded {
                Err(e) => out == Err::<Option<Blob>, String>(e),
                Ok(b) => if materialize && b.length > 67108864 {
                    out is Err && out->Err_0@ == "original JSON/process artifact bound"@
                } else { out == Ok::<Option<Blob>, String>(Some(b)) },
            },
    },
{
    let Some((value, external)) = entry else {
        let mut message = "missing original artifact".to_string();
        if let Some(key) = address { message.push_str(" "); message.push_str(key); }
        return Err(message);
    };
    if !external { return Ok(None); }
    let decoded = decode(value);
    assert(decode.ensures((value,), decoded));
    let b = decoded?;
    if materialize && !retention_command::within_bound(b.length, 67108864) {
        return Err("original JSON/process artifact bound".to_string());
    }
    Ok(Some(b))
}

/// Stream readers return the measured identity, including for an empty file.
pub(crate) fn stream_identity(b: &Blob, observed: (String, u64), address: Option<&str>)
    -> (out: Result<(String, u64), String>)
    ensures if b.sha256@ == observed.0@ && b.length == observed.1 {
        out == Ok::<(String, u64), String>(observed)
    } else {
        out is Err && out->Err_0@ == "original artifact digest/length"@ +
            match address { None => Seq::empty(), Some(a) => ": "@ + a@ }
    },
{
    if blob_matches(&b.sha256, b.length, &observed.0, observed.1) { return Ok(observed); }
    let mut error = "original artifact digest/length".to_string();
    if let Some(key) = address { error.push_str(": "); error.push_str(key); }
    Err(error)
}

/// A short or growing file fails before hashing. Only read the declared
/// length plus one byte, even when the physical file is much larger.
pub(crate) fn blob_bytes<F, H>(b: &Blob, regular: bool, read: F, hash: H)
    -> (out: Result<Vec<u8>, String>)
    where F: FnOnce(u64) -> Result<Vec<u8>, String>, H: FnOnce(&[u8]) -> String,
    requires regular ==> read.requires((retention_command::probe_limit(b.length),)),
        forall|raw: Vec<u8>, s: &[u8]| regular && raw.len() == b.length && s@ == raw@
            && #[trigger] read.ensures((retention_command::probe_limit(b.length),), Ok(raw))
            ==> #[trigger] hash.requires((s,)),
    ensures if !regular { out is Err && out->Err_0@ == "original artifact must be regular"@ }
        else {
            let max = retention_command::probe_limit(b.length);
            (out is Err && read.ensures((max,), Err(out->Err_0)))
            || exists|raw: Vec<u8>| #[trigger] read.ensures((max,), Ok(raw))
                && if raw.len() != b.length { out is Err && out->Err_0@ == "original artifact digest/length"@ }
                else { exists|s: &[u8], digest: String| s@ == raw@ && #[trigger] hash.ensures((s,), digest)
                    && if digest@ == b.sha256@ { out == Ok::<Vec<u8>, String>(raw) }
                    else { out is Err && out->Err_0@ == "original artifact digest/length"@ } }
        },
{
    if !regular { return Err("original artifact must be regular".to_string()); }
    let raw = read(retention_command::read_limit(b.length))?;
    assert(read.ensures((retention_command::probe_limit(b.length),), Ok(raw)));
    if raw.len() as u64 != b.length { return Err("original artifact digest/length".to_string()); }
    let slice = raw.as_slice();
    assert(slice.len() == b.length);
    let digest = hash(slice);
    assert(hash.ensures((slice,), digest));
    if !identifiers::equal_text(&digest, &b.sha256) {
        return Err("original artifact digest/length".to_string());
    }
    Ok(raw)
}

/// Decode errors precede the wire checks. Only a supported descriptor may supply a path.
pub(crate) fn admit_blob<R>(decoded: Result<Blob, String>, relative: R)
    -> (out: Result<Blob, String>)
    where R: FnOnce(&str) -> Result<(), String>,
    requires decoded is Ok && decoded->Ok_0.schema@ == "chrono-retained-blob/v1"@
        && identifiers::digest_format(vstd::utf8::encode_utf8(decoded->Ok_0.sha256@)) ==>
        (forall|path: &str| path@ == decoded->Ok_0.storage@ ==> relative.requires((path,))),
    ensures match decoded {
        Err(error) => out == Err::<Blob, String>(error),
        Ok(b) => if b.schema@ != "chrono-retained-blob/v1"@
            || !identifiers::digest_format(vstd::utf8::encode_utf8(b.sha256@))
        {
            out is Err && out->Err_0@ == "external artifact schema/digest"@
        } else {
            exists|path: &str, r: Result<(), String>, checked: Result<(), String>|
                path@ == b.storage@ && #[trigger] relative.ensures((path,), r)
                && #[trigger] units::artifact_result(path, r, checked)
                && match checked {
                    Ok(()) => out == Ok::<Blob, String>(b),
                    Err(error) => out == Err::<Blob, String>(error),
                }
        }
    },
{
    let b = decoded?;
    if !identifiers::equal_text(&b.schema, SCHEMA) || !identifiers::valid_digest_text(&b.sha256) {
        return Err("external artifact schema/digest".to_string());
    }
    let path = b.storage.as_str();
    let r = relative(path);
    assert(relative.ensures((path,), r));
    let checked = units::admit_artifact(path, r);
    checked?;
    Ok(b)
}

/// Return the original entry or the exact enclosing entry with the same byte identity.
pub(crate) fn resolve_entry<'a, V, D, L>(
    value: &'a V, external: bool, closure: Option<&'a V>, read: D, lookup: L,
) -> (out: Result<&'a V, String>)
    where D: Fn(&'a V) -> Result<Blob, String>, L: FnOnce(&'a V, &str) -> Option<&'a V>,
    requires external ==> read.requires((value,)),
        external && closure is Some ==> (forall|v: &'a V| read.requires((v,))),
        external && closure is Some ==> (forall|b: Blob, path: &str|
            #[trigger] read.ensures((value,), Ok(b)) && path@ == b.storage@ ==>
            #[trigger] lookup.requires((closure->Some_0, path))),
    ensures if !external { out == Ok::<&V, String>(value) }
        else { exists|source: Result<Blob, String>| #[trigger] read.ensures((value,), source)
            && match source {
                Err(error) => out == Err::<&V, String>(error),
                Ok(b) => match closure {
                    None => out == Ok::<&V, String>(value),
                    Some(map) => exists|path: &str, selected: Option<&'a V>|
                        path@ == b.storage@ && #[trigger] lookup.ensures((map, path), selected)
                        && match selected {
                            None => out is Err && out->Err_0@ ==
                                "missing nested original artifact "@ + b.storage@,
                            Some(mapped) => exists|next: Result<Blob, String>|
                                #[trigger] read.ensures((mapped,), next) && match next {
                                    Err(error) => out == Err::<&V, String>(error),
                                    Ok(replacement) => if replacement.length == b.length
                                        && replacement.sha256@ == b.sha256@
                                    { out == Ok::<&V, String>(mapped) }
                                    else { out is Err && out->Err_0@ ==
                                        "nested original artifact identity differs"@ }
                                },
                        },
                },
            }
        },
{
    if !external { return Ok(value); }
    let source = read(value);
    assert(read.ensures((value,), source));
    let b = source?;
    let Some(map) = closure else { return Ok(value); };
    let path = b.storage.as_str();
    let selected = lookup(map, path);
    assert(lookup.ensures((map, path), selected));
    let Some(mapped) = selected else {
        let mut message = "missing nested original artifact ".to_string();
        message.push_str(path);
        return Err(message);
    };
    let next = read(mapped);
    assert(read.ensures((mapped,), next));
    let replacement = next?;
    if !blob_matches(&b.sha256, b.length, &replacement.sha256, replacement.length) {
        return Err("nested original artifact identity differs".to_string());
    }
    Ok(mapped)
}

/// Directory admission precedes acquisition, and an existing scope is kept.
pub(crate) fn include_scope<S, A>(scope: &mut Option<S>, admitted: Result<(), String>, acquire: A)
    -> (out: Result<(), String>)
    where A: FnOnce() -> Result<S, String>,
    requires admitted is Ok && old(scope).is_none() ==> acquire.requires(()),
    ensures match admitted {
        Err(error) => out == Err::<(), String>(error) && *final(scope) == *old(scope),
        Ok(()) => match *old(scope) {
            Some(_) => out is Ok && *final(scope) == *old(scope),
            None => match out {
                Ok(()) => (*final(scope)) is Some && acquire.ensures((), Ok((*final(scope))->Some_0)),
                Err(error) => (*final(scope)) is None && acquire.ensures((), Err(error)),
            },
        },
    },
{
    admitted?;
    if scope.is_none() {
        let acquired = acquire();
        assert(acquire.ensures((), acquired));
        *scope = Some(acquired?);
    }
    Ok(())
}

/// A reusable member is a completed original in this upload directory with
/// the exact declared byte identity. Keep its actual address and identity.
pub(crate) fn include_member<C>(mut stored: Blob, member: Result<String, String>, directory: &str,
    completed: C) -> (out: Result<Option<((String, u64), Blob)>, String>)
    where C: FnOnce(&str) -> Result<Option<(String, u64)>, String>,
    requires forall|path: &str| member is Ok && path@ == member->Ok_0@
        && units::byte_prefix(path.spec_bytes(), directory.spec_bytes()) ==> #[trigger] completed.requires((path,)),
    ensures match member {
        Err(error) => out == Err::<Option<((String, u64), Blob)>, String>(error),
        Ok(name) => if !units::byte_prefix(vstd::utf8::encode_utf8(name@), directory.spec_bytes()) {
            out is Ok && out->Ok_0 is None
        } else {
            exists|path: &str, observed: Result<Option<(String,u64)>,String>|
                path@ == name@ && #[trigger] completed.ensures((path,), observed)
                && match observed {
                    Err(error) => out is Err && out->Err_0 == error,
                    Ok(None) => out is Ok && out->Ok_0 is None,
                    Ok(Some(actual)) => if actual.0@ == stored.sha256@ && actual.1 == stored.length {
                        out is Ok && out->Ok_0 is Some && out->Ok_0->Some_0.0 == actual
                            && out->Ok_0->Some_0.1.schema == stored.schema
                            && out->Ok_0->Some_0.1.storage == name
                            && out->Ok_0->Some_0.1.sha256 == stored.sha256
                            && out->Ok_0->Some_0.1.length == stored.length
                    } else {
                        out is Err && out->Err_0@ == "collected original digest/length: "@ + name@
                    },
                }
        },
    },
{
    let member = member?;
    let path = member.as_str();
    if !units::literal_prefix(path.as_bytes(), directory.as_bytes()) { return Ok(None); }
    let observed = completed(path);
    assert(completed.ensures((path,), observed));
    let Some(actual) = observed? else { return Ok(None); };
    if !blob_matches(&stored.sha256, stored.length, &actual.0, actual.1) {
        let mut error = "collected original digest/length: ".to_string();
        error.push_str(path);
        return Err(error);
    }
    stored.storage = member;
    Ok(Some((actual, stored)))
}

pub(crate) fn stage_address(directory: &str, digest: &str) -> (out: String)
    ensures out@ == directory@ + "blobs/"@ + digest@,
{
    let mut storage = directory.to_string();
    storage.push_str("blobs/");
    storage.push_str(digest);
    storage
}

fn staged_blob(storage: String, sha256: String, length: u64) -> (out: Blob)
    ensures out.schema@ == "chrono-retained-blob/v1"@ && out.storage == storage
        && out.sha256 == sha256 && out.length == length,
{
    Blob { schema: SCHEMA.to_string(), storage, sha256, length }
}

pub(crate) fn regular_stage(regular: bool) -> (out: Result<(), String>)
    ensures if regular { out is Ok } else {
        out is Err && out->Err_0@ == "original artifact must be a regular file"@
    },
{
    if regular { Ok(()) } else { Err("original artifact must be a regular file".to_string()) }
}

/// Prefer the completed imported member, then the registered publication.
/// Only a declined publication may proceed to the native copy.
pub(crate) fn stage_content<P, F>(directory: &str, identity: (String, u64), existing: Option<Blob>,
    pending: P, fallback: F) -> (out: Result<Blob, String>)
    where P: FnOnce(&str, &str, u64) -> Result<bool, String>, F: FnOnce() -> Result<Blob, String>,
    requires forall|storage: &str, digest: &str| existing is None
        && storage@ == directory@ + "blobs/"@ + identity.0@ && digest@ == identity.0@
        ==> #[trigger] pending.requires((storage, digest, identity.1)),
        forall|storage: &str, digest: &str| existing is None
        && #[trigger] pending.ensures((storage, digest, identity.1), Ok(false))
        && storage@ == directory@ + "blobs/"@ + identity.0@ && digest@ == identity.0@
        ==> fallback.requires(()),
    ensures match existing {
        Some(original) => out == Ok::<Blob,String>(original),
        None => exists|storage: &str, digest: &str, observed: Result<bool,String>|
            storage@ == directory@ + "blobs/"@ + identity.0@ && digest@ == identity.0@
            && #[trigger] pending.ensures((storage,digest,identity.1),observed)
            && match observed {
                Err(error) => out is Err && out->Err_0 == error,
                Ok(false) => fallback.ensures((),out),
                Ok(true) => out is Ok && out->Ok_0.schema@ == "chrono-retained-blob/v1"@
                    && out->Ok_0.storage@ == storage@ && out->Ok_0.sha256 == identity.0
                    && out->Ok_0.length == identity.1,
            },
    },
{
    if let Some(original) = existing { return Ok(original); }
    let (digest, length) = identity;
    let storage = stage_address(directory, digest.as_str());
    let path = storage.as_str();
    let hash = digest.as_str();
    let published = pending(path, hash, length);
    assert(pending.ensures((path, hash, length), published));
    if published? { Ok(staged_blob(storage, digest, length)) } else { fallback() }
}

/// The already-present target and a concurrent no-clobber race have distinct
/// original diagnostics. Only an actual installation creates a new member.
pub(crate) fn stage_placement<R, I, E, M>(exists: bool, hash: &str, length: u64,
    read: R, install: I, message: M) -> (out: Result<bool, String>)
    where R: FnOnce() -> Result<(String,u64), String>, I: FnOnce() -> Result<Option<E>, E>,
        M: FnOnce(E) -> String,
    requires exists ==> read.requires(()), !exists ==> install.requires(()),
        forall|error:E| !exists && #[trigger] install.ensures((),Ok(Some(error))) ==> read.requires(()),
        forall|error:E| !exists && #[trigger] install.ensures((),Err(error))
            ==> message.requires((error,)),
        forall|error:E, actual:(String,u64)| !exists
            && #[trigger] install.ensures((),Ok(Some(error))) && #[trigger] read.ensures((),Ok(actual))
            && (actual.0@ != hash@ || actual.1 != length) ==> message.requires((error,)),
    ensures if exists {
        exists|observed:Result<(String,u64),String>| #[trigger] read.ensures((),observed)
            && match observed {
                Err(error) => out == Err::<bool,String>(error),
                Ok(actual) => if actual.0@ == hash@ && actual.1 == length { out == Ok::<bool,String>(false) }
                    else { out is Err && out->Err_0@ == "retained artifact address collision"@ },
            }
    } else {
        exists|attempt:Result<Option<E>,E>| #[trigger] install.ensures((),attempt)
            && match attempt {
                Ok(None) => out == Ok::<bool,String>(true),
                Err(error) => out is Err && message.ensures((error,),out->Err_0),
                Ok(Some(error)) => exists|observed:Result<(String,u64),String>| #[trigger] read.ensures((),observed)
                    && match observed {
                        Err(read_error) => out == Err::<bool,String>(read_error),
                        Ok(actual) => if actual.0@ == hash@ && actual.1 == length { out == Ok::<bool,String>(false) }
                            else { out is Err && message.ensures((error,),out->Err_0) },
                    },
            }
    },
{
    if exists {
        let observed = read();
        assert(read.ensures((),observed));
        let actual = observed?;
        if !blob_matches(hash,length,&actual.0,actual.1) {
            return Err("retained artifact address collision".to_string());
        }
        return Ok(false);
    }
    let attempt = install();
    assert(install.ensures((),attempt));
    match attempt {
        Ok(None) => Ok(true),
        Err(error) => {
            assert(message.requires((error,)));
            Err(message(error))
        },
        Ok(Some(error)) => {
            let observed = read();
            assert(read.ensures((),observed));
            let actual = observed?;
            if blob_matches(hash,length,&actual.0,actual.1) { Ok(false) }
            else {
                assert(message.requires((error,)));
                Err(message(error))
            }
        },
    }
}

pub(crate) fn stage_enrollment<A, E>(created: bool, accepts: A, enrolled: E) -> (out: Result<bool,String>)
    where A: FnOnce() -> bool, E: FnOnce() -> Result<bool,String>,
    requires created ==> accepts.requires(()), created && accepts.ensures((),true) ==> enrolled.requires(()),
    ensures if !created { out == Ok::<bool,String>(false) }
        else { exists|accepted:bool| #[trigger] accepts.ensures((),accepted) && if !accepted {
            out == Ok::<bool,String>(false)
        } else { exists|registered:Result<bool,String>| #[trigger] enrolled.ensures((),registered)
            && match registered { Ok(value) => out == Ok::<bool,String>(!value), Err(error) => out is Err && out->Err_0 == error }
        } },
{
    if !created { return Ok(false); }
    let accepted = accepts();
    assert(accepts.ensures((),accepted));
    if !accepted { return Ok(false); }
    let registered = enrolled();
    assert(enrolled.ensures((),registered));
    Ok(!registered?)
}

/// Return the original storage key, never the enclosing logical key or the
/// new staging address. Inline entries do not invoke the staging adapter.
pub(crate) fn restage_member<S>(decoded: Result<Option<Blob>,String>, stage: S)
    -> (out: Result<Option<(String,Blob)>,String>)
    where S: FnOnce(&Blob) -> Result<Blob,String>,
    requires forall|b:&Blob| decoded is Ok && decoded->Ok_0 is Some && *b == decoded->Ok_0->Some_0
        ==> #[trigger] stage.requires((b,)),
    ensures match decoded {
        Err(error) => out is Err && out->Err_0 == error,
        Ok(None) => out == Ok::<Option<(String,Blob)>,String>(None),
        Ok(Some(original)) => exists|b:&Blob, staged:Result<Blob,String>| *b == original
            && #[trigger] stage.ensures((b,),staged) && match staged {
                Err(error) => out is Err && out->Err_0 == error,
                Ok(blob) => if blob.sha256@ == original.sha256@ && blob.length == original.length {
                    out == Ok::<Option<(String,Blob)>,String>(Some((original.storage,blob)))
                } else { out is Err && out->Err_0@ == "restaged original artifact identity differs"@ },
            },
    },
{
    let Some(original) = decoded? else { return Ok(None); };
    let staged = stage(&original);
    assert(stage.ensures((&original,),staged));
    let blob = staged?;
    if !blob_matches(&original.sha256,original.length,&blob.sha256,blob.length) {
        return Err("restaged original artifact identity differs".to_string());
    }
    Ok(Some((original.storage,blob)))
}

pub(crate) fn restage_conflict(previous: Option<bool>) -> (out: Result<(),String>)
    ensures if previous == Some(false) {
        out is Err && out->Err_0@ == "nested artifact storage conflict"@
    } else { out is Ok },
{
    if previous == Some(false) { Err("nested artifact storage conflict".to_string()) }
    else { Ok(()) }
}
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b9d4c1ef6e02b1945c20ba8aa208c8ae627ae8ece066e4a9ab35092f994b75fa Decode the JSON descriptor and supply the existing relative-path diagnostic to admit_blob.
fn descriptor(value: &Value) -> Result<Blob, String> {
    let decoded =
        Blob::deserialize(value).map_err(|e| format!("external artifact descriptor: {e}"));
    admit_blob(decoded, crate::relative_path)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ed70a4aecbbe0a3512d66e354f2f8666d5c37b5c9aa89a9999e1e63f8153bccc Supply JSON presence (including null schema) and the descriptor decoder to select_blob.
fn blob_entry(
    value: Option<&Value>,
    address: Option<&str>,
    materialize: bool,
) -> Result<Option<Blob>, String> {
    let entry = value.map(|v| (v, v.get("schema").is_some()));
    select_blob(entry, address, materialize, descriptor)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 803f271efc8a42d700bd9b2721134568dc8786617bcc885a7e08d788c3e3cee7 Bind the mapped descriptor path to the native symlink walk under the reader root.
fn target(root: &Path, b: &Blob, transport: Option<&ArtifactTransport>) -> Result<PathBuf, String> {
    no_symlink_parents(root, &storage_path(&b.storage, transport)?)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 6c47325bdb98400c74e5aa084787622014da3ba74b482f7e22a87ecb96b0b5c5 Acquire the native lease for the resolved relative path and return it with that same physical target.
fn leased_target(
    root: &Path,
    b: &Blob,
    transport: Option<&ArtifactTransport>,
) -> Result<(PathBuf, Option<crate::ownership::Lease>), String> {
    let physical = target(root, b, transport)?;
    let relative = physical
        .strip_prefix(root)
        .map_err(|e| e.to_string())?
        .to_str()
        .ok_or("original path UTF8")?;
    let lease = retention::read_guard(root, relative)?;
    Ok((physical, lease))
}

/// Originals kept in one portable upload. The read scope holds every enrolled
/// acquisition through this staging operation and forwards it to the caller.
#[cfg(not(verus_keep_ghost))]
pub struct ArtifactCollection<'a> {
    root: &'a Path,
    directory: &'a str,
    originals: std::collections::BTreeMap<(String, u64), Blob>,
    collection_scope: Option<retention::ReadScope>,
}

#[cfg(not(verus_keep_ghost))]
impl<'a> ArtifactCollection<'a> {
    pub fn new(root: &'a Path, directory: &'a str) -> Self {
        Self {
            root,
            directory,
            originals: Default::default(),
            collection_scope: None,
        }
    }

    // verus-boundary 7b33cf2a34da6dd022d82baab72d5473ead5070b34707400c9fee43aae7af781 Pass the collection directory and its path verdict to artifact_directory with the retained-file diagnostic.
    fn check_directory(&self) -> Result<(), String> {
        units::artifact_directory(
            self.directory,
            units::artifact_path(self.directory),
            "retained artifact directory must end /",
        )
    }

    // verus-boundary 5b8b265c0a8ee2385a47e3b0af5dfff078c0dd7141a2b1781f01aa3bbf00a35b Bind the held read scope, original JSON rows and completed physical member to include_scope and include_member. Keep the first admitted descriptor for each byte identity.
    pub fn include(
        &mut self,
        imported: &Value,
        transport: &ArtifactTransport,
    ) -> Result<(), String> {
        let admitted = self.check_directory();
        let root = self.root;
        include_scope(&mut self.collection_scope, admitted, || {
            retention::read_scope(root)
        })?;
        let originals = imported
            .as_object()
            .ok_or("original artifact map missing")?;
        for (source, value) in originals {
            let stored = descriptor(value)?;
            if let Some((identity, original)) = include_member(
                stored,
                storage_path(source, Some(transport)),
                self.directory,
                |path| retention::completed_member_identity(root, path),
            )? {
                self.originals.entry(identity).or_insert(original);
            }
        }
        Ok(())
    }
    /// Stream into the declared upload root, retaining content identity and deduplicating original bytes.
    // verus-boundary aa9eceebbd28142dee1713a17b2d320cdda01b48c6ddbe8f5a349ed6555ca901 Serialize the typed descriptor returned for the exact supplied input.
    pub fn stage(&self, input: &Path) -> Result<Value, String> {
        self.stage_blob(input).map(|blob| json!(blob))
    }

    // verus-boundary c0b1616454e18c2d41c46f65660d232ad183095174ba2cc00e262d449ac0fa97 Hold the read scope and source guard through stage_content. Bind the native no-clobber observation and enrollment to stage_placement and stage_enrollment.
    fn stage_blob(&self, input: &Path) -> Result<Blob, String> {
        self.check_directory()?;
        let root = self.root;
        let _activity = retention::read_scope(root)?;
        let directory = self.directory;
        let dir = no_symlink_parents(root, &format!("{directory}blobs"))?;
        fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
        regular_stage(
            fs::symlink_metadata(input)
                .map_err(|e| e.to_string())?
                .is_file(),
        )?;
        let relative = input.strip_prefix(root).ok().and_then(|p| p.to_str());
        let _input = relative
            .map(|p| retention::read_guard(root, p))
            .transpose()?
            .flatten();
        let identity = file_identity(input)?;
        let original = self.originals.get(&identity).cloned();
        stage_content(
            directory,
            identity,
            original,
            |storage, expected, length| {
                retention::publish_pending_file(
                    root,
                    "check-original",
                    storage,
                    input,
                    expected,
                    length,
                    json!({"kind":"retained-blob","sha256":expected,"length":length}),
                )
            },
            || {
                let mut tmp = tempfile::NamedTempFile::new_in(&dir).map_err(|e| e.to_string())?;
                let (sha256, length) =
                    copy_hashed(fs::File::open(input).map_err(|e| e.to_string())?, &mut tmp)?;
                let storage = stage_address(directory, &sha256);
                let output = no_symlink_parents(root, &storage)?;
                let exists = output.exists();
                let created = stage_placement(
                    exists,
                    &sha256,
                    length,
                    || file_identity(&output),
                    || match tmp.persist_noclobber(&output) {
                        Ok(_) => Ok(None),
                        Err(error) if error.error.kind() == std::io::ErrorKind::AlreadyExists => {
                            Ok(Some(error))
                        }
                        Err(error) => Err(error),
                    },
                    |error| error.to_string(),
                )?;
                if let Some(inventory) = retention::Inventory::adopted(root)? {
                    if stage_enrollment(
                        created,
                        || inventory.accepts("check-original", &storage),
                        || inventory.enrolled(&storage),
                    )? {
                        let publication = inventory.begin(
                            "check-original",
                            &storage,
                            json!({"publication":"staged","original_sha256":sha256,"length":length}),
                        )?;
                        publication.complete(
                            json!({"kind":"retained-blob","sha256":sha256,"length":length}),
                        )?;
                    }
                }
                Ok(staged_blob(storage, sha256, length))
            },
        )
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b2f95c0e68814ca4dd088e484ed4c1be93b53fa2bf2590f95b6174207a205287 Stage the exact input in a fresh collection for the supplied root and directory.
pub fn stage(root: &Path, input: &Path, directory: &str) -> Result<Value, String> {
    ArtifactCollection::new(root, directory).stage(input)
}
/// Resolve nested originals using the enclosing report's explicitly retained storage-address map.
/// This is a projection for reading, not a rewrite of the original report.
#[cfg(not(verus_keep_ghost))]
// verus-boundary f9ccbbb822a98e6a7cf885c67196e6bc848ad21382f8b5f6d72863fdbc271fac Adapt JSON map iteration, schema presence and storage lookup to resolve_entry, copying each selected value at its original key.
pub fn resolve_map(artifacts: &Value, closure: Option<&Value>) -> Result<Value, String> {
    artifacts
        .as_object()
        .ok_or("original artifact map missing")?
        .iter()
        .map(|(key, value)| {
            let selected = resolve_entry(
                value,
                value.get("schema").is_some(),
                closure,
                descriptor,
                |map, path| map.get(path),
            )?;
            Ok((key.clone(), selected.clone()))
        })
        .collect::<Result<_, _>>()
        .map(Value::Object)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 64ea7dce8dc3c6a5ec3037c0276bbde2cd5c2212cf8c5c9e04f1d1fc1f9ef61a Return the digest computed by checked_artifact or pass leased file_identity to stream_identity.
pub fn identity(
    root: &Path,
    artifacts: &Value,
    address: &str,
    transport: Option<&ArtifactTransport>,
) -> Result<(String, u64), String> {
    let Some(b) = blob_entry(artifacts.get(address), Some(address), false)? else {
        let (raw, digest) = crate::full::checked_artifact(artifacts, address)?;
        return Ok((digest, raw.len() as u64));
    };
    let (physical, _lease) = leased_target(root, &b, transport)?;
    stream_identity(&b, file_identity(&physical)?, Some(address))
}
/// JSON/process originals remain bounded. Business blobs use identity(), never this allocation path.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 6adc5f11fc03964bd63c6879e430e2daca90befbfe6f0767632f88855c32745e Supply JSON presence to select_blob and the leased metadata, bounded reader and SHA-256 to blob_bytes.
pub fn bytes(
    root: &Path,
    artifacts: &Value,
    address: &str,
    transport: Option<&ArtifactTransport>,
) -> Result<Vec<u8>, String> {
    let Some(b) = blob_entry(artifacts.get(address), Some(address), true)? else {
        return crate::full::artifact_bytes(artifacts, address);
    };
    let (path, _lease) = leased_target(root, &b, transport)?;
    blob_bytes(
        &b,
        fs::symlink_metadata(&path)
            .map_err(|e| e.to_string())?
            .is_file(),
        |max| retention_command::read_file(&path, max),
        crate::sha256,
    )
}
/// Retain every external reference under a new upload root, keyed by its original storage address.
#[cfg(not(verus_keep_ghost))]
// verus-boundary fcf0b9001b6e3091d6253e69d2fecbe203e2c35d0aa3dc9db2c9a4b16ee54766 Restage the supplied original map and transport in a fresh collection for the supplied root and directory.
pub fn restage(
    root: &Path,
    artifacts: &Value,
    transport: Option<&ArtifactTransport>,
    directory: &str,
) -> Result<Value, String> {
    ArtifactCollection::new(root, directory).restage(artifacts, transport)
}

#[cfg(not(verus_keep_ghost))]
impl ArtifactCollection<'_> {
    // verus-boundary 2ef35ee423fd89bb7fd1eac7e48448fa28e731cba2c65263eb7843943d4c5600 Walk original JSON rows in map order. Bind each descriptor to the staged source selected by target, then insert restage_member's original storage key and reject conflicts.
    pub fn restage(
        &self,
        artifacts: &Value,
        transport: Option<&ArtifactTransport>,
    ) -> Result<Value, String> {
        let mut closure = serde_json::Map::new();
        for a in artifacts
            .as_object()
            .ok_or("original artifact map missing")?
            .values()
        {
            let Some((storage, staged)) =
                restage_member(blob_entry(Some(a), None, false), |blob| {
                    self.stage_blob(&target(self.root, blob, transport)?)
                })?
            else {
                continue;
            };
            let staged = json!(staged);
            let previous = closure.insert(storage, staged.clone());
            restage_conflict(previous.map(|value| value == staged))?;
        }
        Ok(Value::Object(closure))
    }
}
/// Stream an original descriptor to an explicit destination without decoding business bytes.
#[cfg(not(verus_keep_ghost))]
// verus-boundary df13719f1c2fcfdb2d8afb9cb14bc20fb0ee42842717a5bd576b42c2c517c838 Bind select_blob to JSON and copy_hashed to the destination, checking external file observations through stream_identity.
pub fn copy_to(
    root: &Path,
    artifacts: &Value,
    address: &str,
    transport: Option<&ArtifactTransport>,
    output: &mut impl Write,
) -> Result<(String, u64), String> {
    let Some(b) = blob_entry(artifacts.get(address), None, false)? else {
        return copy_hashed(
            crate::full::artifact_bytes(artifacts, address)?.as_slice(),
            output,
        );
    };
    let (physical, _lease) = leased_target(root, &b, transport)?;
    let observed = copy_hashed(fs::File::open(physical).map_err(|e| e.to_string())?, output)?;
    stream_identity(&b, observed, None)
}

/// Project a declared outer transport for reading, preserving every original logical key.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 0c6c21bfd685bfd3a15129d34d5d0637df0ddf59d28c4ab72b8ab2fbf421e00b Preserve JSON keys and inline values, serializing each external descriptor with storage_path's mapped address.
pub fn transport_map(
    artifacts: &Value,
    transport: Option<&ArtifactTransport>,
) -> Result<Value, String> {
    artifacts
        .as_object()
        .ok_or("original artifact map missing")?
        .iter()
        .map(|(key, value)| {
            let moved = match blob_entry(Some(value), None, false)? {
                None => value.clone(),
                Some(mut b) => {
                    b.storage = storage_path(&b.storage, transport)?;
                    serde_json::to_value(b).map_err(|e| e.to_string())?
                }
            };
            Ok((key.clone(), moved))
        })
        .collect::<Result<_, _>>()
        .map(Value::Object)
}
