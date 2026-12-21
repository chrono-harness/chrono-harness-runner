//! Immutable Git facts. Admissibility belongs to the consuming judge.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// 只按实际端点资格选择一条读取路径，完整输入和原结果保持对应。
pub fn select_fixed_source_read<S, R, F, B>(reusable: bool, inputs: S, fallback: F, batch: B)
    -> (out: R)
    where F: FnOnce(S) -> R, B: FnOnce(S) -> R,
    requires reusable ==> batch.requires((inputs,)),
        !reusable ==> fallback.requires((inputs,)),
    ensures if reusable { batch.ensures((inputs,), out) }
        else { fallback.ensures((inputs,), out) },
{
    if reusable { batch(inputs) } else { fallback(inputs) }
}
}

#[cfg(not(verus_keep_ghost))]
pub use crate::facts_binding::{
    OpenFailure, Reader, RegistryBlob, acquire_immutable_input, acquire_registry_blobs,
    declaration as git_declaration,
};
#[cfg(not(verus_keep_ghost))]
pub use crate::facts_configs::Identity as ConfigIdentity;
#[cfg(not(verus_keep_ghost))]
pub use crate::verified_identifiers::full_oid;
#[cfg(not(verus_keep_ghost))]
pub use crate::verified_status::{Tree, TreeEntry as Entry, TreePath};
#[cfg(not(verus_keep_ghost))]
use crate::{checkout::checkout_reads, json, no_symlink_parents, relative_path};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json as value};
#[cfg(not(verus_keep_ghost))]
use std::{collections::BTreeMap, fs, path::Path};

#[cfg(all(not(verus_keep_ghost), feature = "retention-test"))]
#[doc(hidden)]
pub use crate::checkout::changes_with_gitlinks;
#[cfg(not(verus_keep_ghost))]
pub use crate::checkout::checkout_reads::{
    LITERAL_PATHSPEC_CONTROLS, artifact_directories, artifact_exclusions, blob, checkout,
    commit_parents, delta, git, parents, tree, utf8, verify_oid,
};
#[cfg(not(verus_keep_ghost))]
pub(crate) use crate::checkout::checkout_reads::{file_blob, git_inventory};
#[cfg(not(verus_keep_ghost))]
pub use crate::checkout::{changes as checkout_changes, tree as parse_tree};
#[cfg(not(verus_keep_ghost))]
pub fn registry_paths(config: &Value, path: &str) -> Result<Vec<String>, String> {
    let paths = [
        config["registries"]["judges"].as_str(),
        config["registries"]["projects"].as_str(),
        config["registries"]["filemap"].as_str(),
        config["registries"]["workflow"].as_str(),
    ];
    crate::verified_status::collect_registry_paths(path, &paths)
        .map_err(|error| error.render(|invalid| format!("invalid relative path: {invalid:?}")))
}
#[cfg(not(verus_keep_ghost))]
pub fn registry_values(
    root: &Path,
    oid: &str,
    path: &str,
) -> Result<BTreeMap<String, Value>, String> {
    Reader::legacy().registry_values(root, oid, path)
}
/// Original bytes and parsed values from one registry read, without a global cache.
#[cfg(not(verus_keep_ghost))]
pub type RegistrySnapshot = crate::verified_status::RegistrySnapshot<Value>;
#[cfg(not(verus_keep_ghost))]
pub fn registry_snapshot(root: &Path, oid: &str, path: &str) -> Result<RegistrySnapshot, String> {
    Reader::legacy().registry_snapshot(root, oid, path)
}
/// Discover the matching regular files in bytewise Git tree order.
#[cfg(not(verus_keep_ghost))]
pub fn filemap_sibling_paths(root: &str, tree: &Tree) -> Result<Vec<String>, String> {
    let directory = root.rsplit_once('/').map(|(dir, _)| dir);
    let mut matched = Vec::new();
    for (path, entry) in tree {
        let path = path.as_str();
        let (parent, name) = path
            .rsplit_once('/')
            .map_or((None, path), |(dir, name)| (Some(dir), name));
        if parent == directory
            && path != root
            && crate::verified_status::filemap_sibling_name(name.as_bytes())
        {
            if entry.kind != "blob" || !matches!(entry.mode.as_str(), "100644" | "100755") {
                return Err(format!("FILEMAP sibling is not a regular file: {path}"));
            }
            matched.push(path.to_owned());
        }
    }
    Ok(matched)
}

/// Resolve the effective configuration from the caller's fixed Git endpoint.
#[cfg(not(verus_keep_ghost))]
pub fn selected_config_with(
    path: &str,
    mut read: impl FnMut(&str) -> Result<Vec<u8>, String>,
) -> Result<Value, String> {
    let bytes = read(path)?;
    crate::facts_configs::resolve(path, bytes, read).map(|(_, _, config, _)| config)
}
/// Assemble one fixed registry snapshot through the caller's blob reader.
/// The caller binds acquisition to its immutable endpoint and retains any
/// process observations; this helper performs no disk or Git acquisition.
#[cfg(not(verus_keep_ghost))]
fn registry_snapshot_with_target<F>(
    path: &str,
    target: Option<crate::facts_configs::RegistryTarget<'_>>,
    mut read: F,
) -> Result<RegistrySnapshot, String>
where
    F: FnMut(&str) -> Result<Vec<u8>, String>,
{
    let (snapshot, paths) = registry_snapshot_start(path, target, &mut read)?;
    let pending = crate::verified_status::pending_registry_paths(
        paths,
        &snapshot.entry_path,
        &snapshot.effective_path,
    );
    let (_, result) = crate::verified_status::registry_read_sequence(
        pending,
        &mut read,
        snapshot.bytes,
        snapshot.values,
        |reader: &mut F, path: &str| {
            let result = reader(path);
            (reader, result)
        },
        json,
    );
    crate::verified_status::registry_snapshot_complete(
        snapshot.entry_path,
        snapshot.effective_path,
        snapshot.selection,
        result,
    )
}
/// Resolve the entry and selector before acquiring their explicit registry list.
/// The reader must return the requested paths in order with their original bytes.
#[cfg(not(verus_keep_ghost))]
pub fn registry_snapshot_with_batches(
    path: &str,
    read: impl FnMut(&[String]) -> Result<Vec<(String, Vec<u8>)>, String>,
) -> Result<RegistrySnapshot, String> {
    registry_snapshot_with_batches_target(path, None, read)
}
#[cfg(not(verus_keep_ghost))]
fn registry_snapshot_with_batches_target(
    path: &str,
    target: Option<crate::facts_configs::RegistryTarget<'_>>,
    mut read: impl FnMut(&[String]) -> Result<Vec<(String, Vec<u8>)>, String>,
) -> Result<RegistrySnapshot, String> {
    let (snapshot, paths) = registry_snapshot_start(path, target, |path| {
        let originals = read(&[path.to_owned()])?;
        crate::verified_status::single_registry_blob(path, originals)
    })?;
    let pending = crate::verified_status::pending_registry_paths(
        paths,
        &snapshot.entry_path,
        &snapshot.effective_path,
    );
    let originals = read(&pending)?;
    let result = crate::verified_status::registry_parse_batch(
        &pending,
        originals,
        snapshot.bytes,
        snapshot.values,
        json,
    );
    crate::verified_status::registry_snapshot_complete(
        snapshot.entry_path,
        snapshot.effective_path,
        snapshot.selection,
        result,
    )
}
#[cfg(not(verus_keep_ghost))]
fn registry_snapshot_start(
    path: &str,
    target: Option<crate::facts_configs::RegistryTarget<'_>>,
    mut read: impl FnMut(&str) -> Result<Vec<u8>, String>,
) -> Result<(RegistrySnapshot, Vec<String>), String> {
    let original = read(path)?;
    let (effective_path, effective_bytes, effective_config, selection) =
        crate::facts_configs::resolve_target(path, original.clone(), target, &mut read)?;
    let config = json(&original)?;
    let mut paths = registry_paths(&effective_config, &effective_path)?;
    if effective_config.get("execution_units").is_none()
        && let Some(profile) = effective_config["canonical_check"]["profile"].as_str()
    {
        relative_path(profile)?;
        paths.push(profile.to_owned());
    }
    let selection =
        selection.map(|s| crate::facts_configs::registry_selection_observation(s.observation));
    let snapshot = crate::verified_status::registry_snapshot_initial(
        path.into(),
        original,
        config,
        effective_path,
        effective_bytes,
        effective_config,
        selection,
    );
    Ok((snapshot, paths))
}
#[cfg(not(verus_keep_ghost))]
pub fn registry_digest(
    base: &BTreeMap<String, Value>,
    candidate: &BTreeMap<String, Value>,
) -> Result<String, String> {
    crate::wire::digest(&value!({"base":base,"candidate":candidate}))
}

/// Resolve the effective policy identity from a fixed registry map while
/// retaining the caller's entry path.  Consumers use this after snapshot
/// acquisition to bind views and provenance to the same selector decision.
#[cfg(not(verus_keep_ghost))]
pub fn registry_identity(
    values: &BTreeMap<String, Value>,
    path: &str,
) -> Result<ConfigIdentity, String> {
    crate::facts_configs::identity(values, path)
}

#[cfg(not(verus_keep_ghost))]
impl Reader {
    pub fn blob(&self, root: &Path, oid: &str, path: &str) -> Result<Vec<u8>, String> {
        relative_path(path)?;
        self.blob_with_reuse(root, oid, path)
    }
    /// 只读取显式输入。固定、已绑定端点复用原批量获取及回执；其他端点沿原逐项读取。
    pub fn blobs(&self, root: &Path, oid: &str, paths: &[String]) -> Result<Vec<Vec<u8>>, String> {
        select_fixed_source_read(
            self.can_reuse_oid(oid),
            (self, root, oid, paths),
            |(reader, root, oid, paths)| {
                paths
                    .iter()
                    .map(|path| reader.blob(root, oid, path))
                    .collect()
            },
            |(reader, root, oid, paths)| {
                reader
                    .immutable_blobs(root, oid, paths)
                    .map(|rows| rows.into_iter().map(|(_, bytes)| bytes).collect())
            },
        )
    }
    /// Preserve the exact source bytes while enforcing the output owner's reservation before writes.
    pub fn export_limited(
        &self,
        root: &Path,
        oid: &str,
        t: &Tree,
        dest: &Path,
        max_bytes: u64,
    ) -> Result<(), String> {
        use crate::verified_status::snapshot_export::{self, SnapshotExportIo};
        snapshot_export::snapshot(
            BTreeMap::<String, Vec<u8>>::new(),
            t,
            self.can_reuse_oid(oid),
            max_bytes,
            cfg!(unix),
            &SnapshotExportIo {
                prefetch: |checkout: BTreeMap<String, Vec<u8>>, paths: &Vec<String>| {
                    let fixed_tree = match self.tree(root, oid) {
                        Ok(tree) => tree,
                        Err(error) => return (checkout, Err(error)),
                    };
                    let (mut checkout, remaining, missing) = checkout_reads::prefetch(
                        checkout,
                        paths,
                        max_bytes,
                        |path, budget| {
                            fixed_tree
                                .get(&TreePath::from_text(path))
                                .and_then(|entry| {
                                    checkout_reads::checkout_blob(root, path, entry, budget)
                                })
                        },
                        |mut cache, path, bytes| {
                            cache.insert(path, bytes);
                            cache
                        },
                    );
                    let result = self.acquire_snapshot_blobs(
                        root,
                        oid,
                        &fixed_tree,
                        &missing,
                        remaining,
                        &mut checkout,
                    );
                    (checkout, result)
                },
                locate: |reader, path: &String| (reader, no_symlink_parents(dest, path)),
                parent: |reader, path: &std::path::PathBuf| {
                    (reader, path.parent().map(Path::to_path_buf))
                },
                create_parent: |reader, parent| {
                    (
                        reader,
                        fs::create_dir_all(parent).map_err(|error| error.to_string()),
                    )
                },
                read: |mut checkout: BTreeMap<String, Vec<u8>>, path: &String| {
                    let bytes = checkout_reads::cached_or_git(checkout.remove(path), || {
                        self.blob(root, oid, path)
                    });
                    (checkout, bytes)
                },
                decode: |reader, bytes| (reader, utf8(bytes)),
                symlink: |reader, path: &std::path::PathBuf, target: String| {
                    #[cfg(unix)]
                    let observed =
                        std::os::unix::fs::symlink(target, path).map_err(|error| error.to_string());
                    #[cfg(not(unix))]
                    let observed = Err("E_INPUT_UNSUPPORTED: symlink snapshot".to_owned());
                    (reader, observed)
                },
                write: |reader, path: &std::path::PathBuf, bytes: Vec<u8>| {
                    (
                        reader,
                        fs::write(path, bytes).map_err(|error| error.to_string()),
                    )
                },
                metadata: |reader, path: &std::path::PathBuf| {
                    (
                        reader,
                        fs::metadata(path)
                            .map(|metadata| metadata.permissions())
                            .map_err(|error| error.to_string()),
                    )
                },
                readonly: |reader, mut permissions: fs::Permissions, readonly| {
                    permissions.set_readonly(readonly);
                    (reader, permissions)
                },
                permissions: |reader, path: &std::path::PathBuf, permissions| {
                    (
                        reader,
                        fs::set_permissions(path, permissions).map_err(|error| error.to_string()),
                    )
                },
            },
        )
        .1
    }
    pub fn filemap_snapshot(
        &self,
        root: &Path,
        oid: &str,
        path: &str,
    ) -> Result<RegistrySnapshot, String> {
        relative_path(path)?;
        let bytes = self.blob(root, oid, path)?;
        let value = json(&bytes)?;
        let snapshot = RegistrySnapshot {
            bytes: BTreeMap::from([(path.to_owned(), bytes)]),
            values: BTreeMap::from([(path.to_owned(), value)]),
            entry_path: path.to_owned(),
            effective_path: path.to_owned(),
            selection: None,
        };
        self.read_filemap_siblings(root, oid, path, snapshot)
    }

    fn read_filemap_siblings(
        &self,
        root: &Path,
        oid: &str,
        path: &str,
        mut snapshot: RegistrySnapshot,
    ) -> Result<RegistrySnapshot, String> {
        let tree = self.tree(root, oid)?;
        let mut siblings = filemap_sibling_paths(path, &tree)?;
        siblings.retain(|p| !snapshot.bytes.contains_key(p));
        if !siblings.is_empty() {
            let contents = self.blobs(root, oid, &siblings)?;
            for (file, bytes) in siblings.into_iter().zip(contents) {
                let value = json(&bytes).map_err(|error| format!("{file}: {error}"))?;
                snapshot.bytes.insert(file.clone(), bytes);
                snapshot.values.insert(file, value);
            }
        }
        Ok(snapshot)
    }
    pub fn registry_values(
        &self,
        root: &Path,
        oid: &str,
        path: &str,
    ) -> Result<BTreeMap<String, Value>, String> {
        Ok(self.registry_snapshot(root, oid, path)?.values)
    }
    pub fn registry_snapshot(
        &self,
        root: &Path,
        oid: &str,
        path: &str,
    ) -> Result<RegistrySnapshot, String> {
        let target = self.registry_target(path);
        self.registry_snapshot_for(root, oid, path, target)
    }
    pub(crate) fn registry_snapshot_for(
        &self,
        root: &Path,
        oid: &str,
        path: &str,
        target: Option<crate::facts_configs::RegistryTarget<'_>>,
    ) -> Result<RegistrySnapshot, String> {
        if self.verify_registry_batches && full_oid(oid).is_ok() && !self.can_reuse_oid(oid) {
            self.verify_oid(root, oid)?;
        }
        let snapshot = if self.can_reuse_oid(oid) {
            registry_snapshot_with_batches_target(path, target, |paths| {
                self.immutable_blobs(root, oid, paths)
            })?
        } else {
            registry_snapshot_with_target(path, target, |path| self.blob(root, oid, path))?
        };
        let filemap = snapshot.values[&snapshot.effective_path]["registries"]["filemap"]
            .as_str()
            .ok_or("missing registry path filemap")?
            .to_owned();
        self.read_filemap_siblings(root, oid, &filemap, snapshot)
    }
}
