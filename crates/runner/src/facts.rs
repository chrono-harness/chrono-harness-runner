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
use crate::{checkout::checkout_reads, no_symlink_parents, relative_path};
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
pub use crate::checkout::registry_reads::{
    RegistrySnapshot, filemap_sibling_paths, registry_digest, registry_identity, registry_paths,
    registry_snapshot, registry_snapshot_with_batches, registry_values, selected_config_with,
};
#[cfg(not(verus_keep_ghost))]
pub use crate::checkout::{changes as checkout_changes, tree as parse_tree};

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
}
