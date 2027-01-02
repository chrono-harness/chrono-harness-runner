//! Immutable Git facts. Admissibility belongs to the consuming judge.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

verus! {
pub(crate) fn prefetch_fixed<S,T,F,B>(source:S, tree:Result<T,String>, paths:&[String], limit:u64,
    prefetch:F, acquire:B) -> (out:(S,Result<(),String>))
    where F:FnOnce(S,&T,&[String],u64)->(S,u64,Vec<String>),
        B:FnOnce(S,&T,u64,&Vec<String>)->(S,Result<(),String>),
    requires tree is Ok ==> prefetch.requires((source,&tree->Ok_0,paths,limit)),
        forall|state:S, remaining:u64, missing:Vec<String>|
            tree is Ok && #[trigger] prefetch.ensures((source,&tree->Ok_0,paths,limit),(state,remaining,missing))
            ==> acquire.requires((state,&tree->Ok_0,remaining,&missing)),
    ensures match tree {
        Err(error) => out == (source,Err(error)),
        Ok(fixed) => exists|step:(S,u64,Vec<String>)|
            #[trigger] prefetch.ensures((source,&fixed,paths,limit),step)
            && acquire.ensures((step.0,&fixed,step.1,&step.2),out),
    },
{
    let fixed = match tree { Ok(tree) => tree, Err(error) => return (source,Err(error)) };
    let step = prefetch(source,&fixed,paths,limit);
    let (state,remaining,missing) = step;
    let out = acquire(state,&fixed,remaining,&missing);
    assert(prefetch.ensures((source,&fixed,paths,limit),step));
    assert(acquire.ensures((state,&fixed,remaining,&missing),out));
    out
}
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

/// The native validator supplies the diagnostic. Never read a rejected path.
pub fn read_admitted<'a, F: FnOnce(&'a str) -> Result<Vec<u8>, String>>(
    path: &'a str, admitted: Result<(), String>, read: F,
) -> (out: Result<Vec<u8>, String>)
    requires admitted is Ok ==> read.requires((path,)),
    ensures match admitted {
        Err(e) => out == Err::<Vec<u8>, String>(e),
        Ok(()) => read.ensures((path,), out),
    },
{
    admitted?;
    read(path)
}

#[verifier::prophetic]
pub open spec fn first_read_error<'a, A: 'a, T, F: Fn(&'a A) -> Result<T, String>>(
    paths: &'a [A], read: F, prefix: Seq<T>, e: String,
) -> bool {
    let i = prefix.len() as int;
    0 <= i < paths.len() && read.ensures((&paths@[i],), Err::<T, String>(e))
        && (forall|j: int| 0 <= j < i ==>
            read.ensures((&paths@[j],), Ok::<T, String>(prefix[j])))
}

#[verifier::prophetic]
pub open spec fn ordered_read_result<'a, A: 'a, T, F: Fn(&'a A) -> Result<T, String>>(
    paths: &'a [A], read: F, out: Result<Vec<T>, String>,
) -> bool {
    match out {
        Ok(rows) => rows.len() == paths.len() && (forall|i: int| 0 <= i < paths.len()
            ==> read.ensures((&paths@[i],), Ok::<T, String>(rows@[i]))),
        Err(e) => exists|prefix: Seq<T>| #[trigger] first_read_error(paths, read, prefix, e),
    }
}

/// Without a verified commit even repeated paths require separate observations.
pub fn read_each<'a, F: Fn(&'a String) -> Result<Vec<u8>, String>>(
    paths: &'a [String], read: F,
) -> (out: Result<Vec<Vec<u8>>, String>)
    requires forall|i: int| 0 <= i < paths.len() ==> read.requires((&paths@[i],)),
    ensures ordered_read_result(paths, read, out),
{
    read_ordered(paths, read)
}

/// Blob paths, history records and declared predecessors all preserve duplicates
/// and stop at the first failed read, even if a later row would be valid.
pub(crate) fn read_ordered<'a, A: 'a, T, F: Fn(&'a A) -> Result<T, String>>(
    paths: &'a [A], read: F,
) -> (out: Result<Vec<T>, String>)
    requires forall|i: int| 0 <= i < paths.len() ==> read.requires((&paths@[i],)),
    ensures ordered_read_result(paths, read, out),
{
    let mut rows = Vec::with_capacity(paths.len());
    let mut i = 0;
    while i < paths.len()
        invariant
            i <= paths.len(), rows.len() == i,
            forall|j: int| 0 <= j < paths.len() ==> read.requires((&paths@[j],)),
            forall|j: int| 0 <= j < i ==> read.ensures((&paths@[j],), Ok::<T, String>(rows@[j])),
        decreases paths.len() - i,
    {
        match read(&paths[i]) {
            Ok(row) => rows.push(row),
            Err(e) => {
                let result = Err(e);
                assert(first_read_error(paths, read, rows@, result->Err_0));
                assert(exists|p: Seq<T>| #[trigger] first_read_error(paths, read, p, result->Err_0));
                assert(ordered_read_result(paths, read, result)) by { reveal(ordered_read_result); }
                return result;
            },
        }
        i += 1;
    }
    Ok(rows)
}

/// The protocol's byte array is positional, including duplicate requests.
pub fn blob_payloads(rows: Vec<(String, Vec<u8>)>) -> (out: Vec<Vec<u8>>)
    ensures out@ == rows@.map_values(|row: (String, Vec<u8>)| row.1),
{
    let ghost all = rows@;
    let mut payloads = Vec::with_capacity(rows.len());
    let mut source = rows.into_iter();
    loop
        invariant
            all == rows@, payloads.len() <= all.len(),
            source.remaining() == all.skip(payloads.len() as int),
            forall|i: int| 0 <= i < payloads.len() ==> payloads@[i] == all[i].1,
        decreases all.len() - payloads.len(),
    {
        match source.next() {
            Some((_, bytes)) => payloads.push(bytes),
            None => {
                assert(payloads@ =~= all.map_values(|row: (String, Vec<u8>)| row.1));
                return payloads;
            },
        }
    }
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
    // verus-boundary b5d0318e24e51228316ac6d92fad955fff7e58994244a401833a5f28961192e4 Supply the native path diagnostic and bound receipt reader for the same root and commit to read_admitted.
    pub fn blob(&self, root: &Path, oid: &str, path: &str) -> Result<Vec<u8>, String> {
        read_admitted(path, relative_path(path), |p| {
            self.blob_with_reuse(root, oid, p)
        })
    }
    /// 只读取显式输入。固定、已绑定端点复用原批量获取及回执；其他端点沿原逐项读取。
    // verus-boundary fcff22610d8ed4c042561d962eb41fdab1f64ceb67ac71fbfa68cd298fadfec7 Bind the native reader and verified OID observation to select_fixed_source_read, read_each and blob_payloads.
    pub fn blobs(&self, root: &Path, oid: &str, paths: &[String]) -> Result<Vec<Vec<u8>>, String> {
        select_fixed_source_read(
            self.can_reuse_oid(oid),
            (self, root, oid, paths),
            |(reader, root, oid, paths)| read_each(paths, |p| reader.blob(root, oid, p)),
            |(reader, root, oid, paths)| {
                reader.immutable_blobs(root, oid, paths).map(blob_payloads)
            },
        )
    }

    /// Preserve the exact source bytes while enforcing the output owner's reservation before writes.
    // verus-boundary d90232516daa56a1ad3ddb5b48167a9805add7cd58ef77dc02db48c40f99e8a9 Adapt the current tree, checkout cache and native file operations to snapshot and prefetch_fixed. Forward the reserved byte count and exact missing paths to acquire_snapshot_blobs.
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
                    prefetch_fixed(
                        checkout,
                        self.tree(root, oid),
                        paths,
                        max_bytes,
                        |checkout, fixed_tree, paths, max_bytes| {
                            checkout_reads::prefetch(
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
                            )
                        },
                        |mut checkout, fixed_tree, remaining, missing| {
                            let result = self.acquire_snapshot_blobs(
                                root,
                                oid,
                                fixed_tree,
                                missing,
                                remaining,
                                &mut checkout,
                            );
                            (checkout, result)
                        },
                    )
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
