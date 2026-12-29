//! Versioned external originals. Logical addresses and original report bytes never change.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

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

#[cfg_attr(not(verus_keep_ghost), derive(Serialize, Deserialize), serde(deny_unknown_fields))]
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
    requires forall|v: V| entry == Some((v, true)) ==> decode.requires((v,)),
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
    originals: std::collections::BTreeMap<(String, u64), Value>,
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

    pub fn include(
        &mut self,
        imported: &Value,
        transport: &ArtifactTransport,
    ) -> Result<(), String> {
        self.check_directory()?;
        if self.collection_scope.is_none() {
            self.collection_scope = Some(retention::read_scope(self.root)?);
        }
        let originals = imported
            .as_object()
            .ok_or("original artifact map missing")?;
        for (source, value) in originals {
            let stored = descriptor(value)?;
            let member = storage_path(source, Some(transport))?;
            if !member.starts_with(self.directory) {
                continue;
            }
            let Some(actual) = retention::completed_member_identity(self.root, &member)? else {
                continue;
            };
            if !blob_matches(&stored.sha256, stored.length, &actual.0, actual.1) {
                return Err(format!("collected original digest/length: {member}"));
            }
            self.originals.entry(actual).or_insert_with(||
                json!({"schema":SCHEMA,"storage":member,"sha256":stored.sha256,"length":stored.length}));
        }
        Ok(())
    }
    /// Stream into the declared upload root, retaining content identity and deduplicating original bytes.
    pub fn stage(&self, input: &Path) -> Result<Value, String> {
        self.check_directory()?;
        let root = self.root;
        let _activity = retention::read_scope(root)?;
        let directory = self.directory;
        let dir = no_symlink_parents(root, &format!("{directory}blobs"))?;
        fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
        if !fs::symlink_metadata(input)
            .map_err(|e| e.to_string())?
            .is_file()
        {
            return Err("original artifact must be a regular file".into());
        }
        let relative = input.strip_prefix(root).ok().and_then(|p| p.to_str());
        let _input = relative
            .map(|p| retention::read_guard(root, p))
            .transpose()?
            .flatten();
        let identity = file_identity(input)?;
        if let Some(original) = self.originals.get(&identity) {
            return Ok(original.clone());
        }
        let (expected, length) = identity;
        let storage = format!("{directory}blobs/{expected}");
        if retention::publish_pending_file(
            root,
            "check-original",
            &storage,
            input,
            &expected,
            length,
            json!({"kind":"retained-blob","sha256":expected,"length":length}),
        )? {
            return Ok(
                json!({"schema":SCHEMA,"storage":storage,"sha256":expected,"length":length}),
            );
        }
        let mut tmp = tempfile::NamedTempFile::new_in(&dir).map_err(|e| e.to_string())?;
        let (sha256, length) =
            copy_hashed(fs::File::open(input).map_err(|e| e.to_string())?, &mut tmp)?;
        let storage = format!("{directory}blobs/{sha256}");
        let output = no_symlink_parents(root, &storage)?;
        let mut created = false;
        if output.exists() {
            if file_identity(&output)? != (sha256.clone(), length) {
                return Err("retained artifact address collision".into());
            }
        } else if let Err(e) = tmp.persist_noclobber(&output) {
            if e.error.kind() != std::io::ErrorKind::AlreadyExists
                || file_identity(&output)? != (sha256.clone(), length)
            {
                return Err(e.to_string());
            }
        } else {
            created = true;
        }
        if let Some(inventory) = retention::Inventory::adopted(root)? {
            if created
                && inventory.accepts("check-original", &storage)
                && !inventory.enrolled(&storage)?
            {
                let publication = inventory.begin(
                    "check-original",
                    &storage,
                    json!({"publication":"staged","original_sha256":sha256,"length":length}),
                )?;
                publication
                    .complete(json!({"kind":"retained-blob","sha256":sha256,"length":length}))?;
            }
        }
        Ok(json!({"schema":SCHEMA,"storage":storage,"sha256":sha256,"length":length}))
    }
}

#[cfg(not(verus_keep_ghost))]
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
            let Some(b) = blob_entry(Some(a), None, false)? else {
                continue;
            };
            let staged = self.stage(&target(self.root, &b, transport)?)?;
            if staged["sha256"] != b.sha256 || staged["length"] != b.length {
                return Err("restaged original artifact identity differs".into());
            }
            if closure
                .insert(b.storage, staged.clone())
                .is_some_and(|v| v != staged)
            {
                return Err("nested artifact storage conflict".into());
            }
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
