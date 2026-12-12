//! Versioned external originals. Logical addresses and original report bytes never change.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::identifiers;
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
    prepared::{ArtifactTransport, Original, original_path},
    units, wire,
};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    fs,
    io::{Read, Write},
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

#[cfg(not(verus_keep_ghost))]
pub const SCHEMA: &str = "chrono-retained-blob/v1";
#[cfg(not(verus_keep_ghost))]
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Blob {
    schema: String,
    storage: String,
    sha256: String,
    length: u64,
}
#[cfg(not(verus_keep_ghost))]
fn descriptor(value: &Value) -> Result<Blob, String> {
    let b: Blob = serde_json::from_value(value.clone())
        .map_err(|e| format!("external artifact descriptor: {e}"))?;
    if b.schema != SCHEMA || !wire::is_digest(&b.sha256) {
        return Err("external artifact schema/digest".into());
    }
    units::artifact_path(&b.storage)?;
    Ok(b)
}
#[cfg(not(verus_keep_ghost))]
fn target(root: &Path, b: &Blob, transport: Option<&ArtifactTransport>) -> Result<PathBuf, String> {
    no_symlink_parents(
        root,
        &original_path(
            &Original {
                path: b.storage.clone(),
                sha256: b.sha256.clone(),
            },
            transport,
        )?,
    )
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

    fn check_directory(&self) -> Result<(), String> {
        units::artifact_path(self.directory)?;
        if !self.directory.ends_with('/') {
            return Err("retained artifact directory must end /".into());
        }
        Ok(())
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
            let member = original_path(
                &Original {
                    path: source.clone(),
                    sha256: stored.sha256.clone(),
                },
                Some(transport),
            )?;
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
pub fn resolve_map(artifacts: &Value, closure: Option<&Value>) -> Result<Value, String> {
    let mut out = artifacts
        .as_object()
        .ok_or("original artifact map missing")?
        .clone();
    for value in out.values_mut() {
        if value.get("schema").is_none() {
            continue;
        }
        let b = descriptor(value)?;
        if let Some(closure) = closure {
            let mapped = closure
                .get(&b.storage)
                .ok_or_else(|| format!("missing nested original artifact {}", b.storage))?;
            let replacement = descriptor(mapped)?;
            if !blob_matches(&b.sha256, b.length, &replacement.sha256, replacement.length) {
                return Err("nested original artifact identity differs".into());
            }
            *value = mapped.clone();
        }
    }
    Ok(Value::Object(out))
}
#[cfg(not(verus_keep_ghost))]
pub fn identity(
    root: &Path,
    artifacts: &Value,
    address: &str,
    transport: Option<&ArtifactTransport>,
) -> Result<(String, u64), String> {
    let a = artifacts
        .get(address)
        .ok_or_else(|| format!("missing original artifact {address}"))?;
    if a.get("schema").is_none() {
        let raw = crate::full::artifact_bytes(artifacts, address)?;
        return Ok((crate::sha256(&raw), raw.len() as u64));
    }
    let b = descriptor(a)?;
    let physical = target(root, &b, transport)?;
    let relative = physical
        .strip_prefix(root)
        .map_err(|e| e.to_string())?
        .to_str()
        .ok_or("original path UTF8")?;
    let _use = retention::read_guard(root, relative)?;
    let observed = file_identity(&physical)?;
    if !blob_matches(&b.sha256, b.length, &observed.0, observed.1) {
        return Err(format!("original artifact digest/length: {address}"));
    }
    Ok(observed)
}
/// JSON/process originals remain bounded. Business blobs use identity(), never this allocation path.
#[cfg(not(verus_keep_ghost))]
pub fn bytes(
    root: &Path,
    artifacts: &Value,
    address: &str,
    transport: Option<&ArtifactTransport>,
) -> Result<Vec<u8>, String> {
    let a = artifacts
        .get(address)
        .ok_or_else(|| format!("missing original artifact {address}"))?;
    if a.get("schema").is_none() {
        return crate::full::artifact_bytes(artifacts, address);
    }
    let b = descriptor(a)?;
    if b.length > 64 * 1024 * 1024 {
        return Err("original JSON/process artifact bound".into());
    }
    let p = target(root, &b, transport)?;
    let relative = p
        .strip_prefix(root)
        .map_err(|e| e.to_string())?
        .to_str()
        .ok_or("original path UTF8")?;
    let _use = retention::read_guard(root, relative)?;
    if !fs::symlink_metadata(&p)
        .map_err(|e| e.to_string())?
        .is_file()
    {
        return Err("original artifact must be regular".into());
    }
    let mut raw = Vec::new();
    fs::File::open(p)
        .map_err(|e| e.to_string())?
        .take(64 * 1024 * 1024 + 1)
        .read_to_end(&mut raw)
        .map_err(|e| e.to_string())?;
    if raw.len() as u64 != b.length || crate::sha256(&raw) != b.sha256 {
        return Err("original artifact digest/length".into());
    }
    Ok(raw)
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
            if a.get("schema").is_none() {
                continue;
            }
            let b = descriptor(a)?;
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
pub fn copy_to(
    root: &Path,
    artifacts: &Value,
    address: &str,
    transport: Option<&ArtifactTransport>,
    output: &mut impl Write,
) -> Result<(String, u64), String> {
    let a = artifacts.get(address).ok_or("missing original artifact")?;
    if a.get("schema").is_none() {
        return copy_hashed(
            crate::full::artifact_bytes(artifacts, address)?.as_slice(),
            output,
        );
    }
    let b = descriptor(a)?;
    let physical = target(root, &b, transport)?;
    let relative = physical
        .strip_prefix(root)
        .map_err(|e| e.to_string())?
        .to_str()
        .ok_or("original path UTF8")?;
    let _use = retention::read_guard(root, relative)?;
    let observed = copy_hashed(fs::File::open(physical).map_err(|e| e.to_string())?, output)?;
    if !blob_matches(&b.sha256, b.length, &observed.0, observed.1) {
        return Err("original artifact digest/length".into());
    }
    Ok(observed)
}

/// Project a declared outer transport for reading, preserving every original logical key.
#[cfg(not(verus_keep_ghost))]
pub fn transport_map(
    artifacts: &Value,
    transport: Option<&ArtifactTransport>,
) -> Result<Value, String> {
    let mut out = artifacts
        .as_object()
        .ok_or("original artifact map missing")?
        .clone();
    for a in out.values_mut() {
        if a.get("schema").is_none() {
            continue;
        }
        let mut b = descriptor(a)?;
        b.storage = original_path(
            &Original {
                path: b.storage,
                sha256: b.sha256.clone(),
            },
            transport,
        )?;
        *a = serde_json::to_value(b).map_err(|e| e.to_string())?;
    }
    Ok(Value::Object(out))
}
