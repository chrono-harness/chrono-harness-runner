//! Compare an explicit Git tree/index inventory with literal filesystem objects.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[path = "checkout_reads.rs"]
pub(crate) mod checkout_reads;
#[cfg(verus_keep_ghost)]
#[path = "git_facts_session.rs"]
pub(crate) mod git_facts_session;
#[path = "git_objects.rs"]
pub(crate) mod git_objects;
#[cfg(verus_keep_ghost)]
#[path = "../../proofs/identifiers/src/lib.rs"]
pub(crate) mod identifiers;
#[cfg(verus_keep_ghost)]
#[path = "initial.rs"]
pub(crate) mod initial;
#[cfg(verus_keep_ghost)]
#[path = "receipt_reuse.rs"]
pub(crate) mod receipt_reuse;
#[path = "registry_reads.rs"]
pub(crate) mod registry_reads;

verus! {
/// An index change already determines the result for a gitlink.
pub(crate) fn compare_target<E,G,F>(mode: &str, kind: &str, changed: bool, gitlink: G, file: F)
    -> (out: Result<bool,E>)
    where G: FnOnce() -> Result<bool,E>, F: FnOnce() -> Result<bool,E>,
    requires mode@ == "160000"@ && kind@ == "commit"@ && !changed ==> gitlink.requires(()),
        mode@ != "160000"@ || kind@ != "commit"@ ==> file.requires(()),
    ensures if mode@ == "160000"@ && kind@ == "commit"@ {
        if changed { out == Ok::<bool,E>(false) } else { gitlink.ensures((), out) }
    } else { file.ensures((), out) },
{
    if str::eq(mode, "160000") && str::eq(kind, "commit") {
        if changed { Ok(false) } else { gitlink() }
    } else { file() }
}

pub(crate) fn declared_link<E,F>(declared: bool, inspect: F) -> (out: Result<bool,E>)
    where F: FnOnce() -> Result<bool,E>,
    requires declared ==> inspect.requires(()),
    ensures if declared { inspect.ensures((), out) } else { out == Ok::<bool,E>(false) },
{
    if declared { inspect() } else { Ok(false) }
}

pub(crate) fn modules_blob(kind: &str, mode: &str) -> (read: bool)
    ensures read == (kind@ == "blob"@ && (mode@ == "100644"@ || mode@ == "100755"@)),
{
    str::eq(kind, "blob") && (str::eq(mode, "100644") || str::eq(mode, "100755"))
}

pub(crate) fn insert_declaration<F>(fresh_key: bool, insert_path: F) -> (accepted: bool)
    where F: FnOnce() -> bool,
    requires fresh_key ==> insert_path.requires(()),
    ensures if fresh_key { insert_path.ensures((), accepted) } else { !accepted },
{
    fresh_key && insert_path()
}

pub(crate) enum Child { Inspect, CheckEmpty, Reject }

pub(crate) fn child_metadata<E>(marker: bool, result: Result<(bool,bool),(bool,E)>)
    -> (out: Result<Child,E>)
    ensures match result {
        Ok((file,dir)) => out is Ok && (out->Ok_0 is Inspect) == (dir || (marker && file))
            && (out->Ok_0 is Reject) == (!dir && (!marker || !file)),
        Err((true,_)) => out is Ok && (out->Ok_0 is CheckEmpty) == marker
            && (out->Ok_0 is Reject) == !marker,
        Err((false,e)) => out == Err::<Child,E>(e),
    },
{
    match result {
        Ok((file,dir)) => Ok(if dir || (marker && file) { Child::Inspect } else { Child::Reject }),
        Err((true,_)) => Ok(if marker { Child::CheckEmpty } else { Child::Reject }),
        Err((false,e)) => Err(e),
    }
}

pub(crate) fn child_identity(head: &str, oid: &str, top: bool) -> (accepted: bool)
    ensures accepted == (head@ == oid@ && top),
{
    str::eq(head, oid) && top
}

pub(crate) fn child_clean<E,F>(changed: usize, untracked: F) -> (ok: Result<bool,E>)
    where F: FnOnce() -> Result<bool,E>,
    requires changed == 0 ==> untracked.requires(()),
    ensures if changed != 0 { ok == Ok::<bool,E>(false) } else {
        match ok {
            Ok(clean) => untracked.ensures((), Ok(!clean)),
            Err(e) => untracked.ensures((), Err(e)),
        }
    },
{
    Ok(changed == 0 && !untracked()?)
}

pub open spec fn hex_ascii(n: int) -> int {
    if n < 10 { 48 + n } else { 87 + n }
}

fn hex_digit(n: u8) -> (digit: u8)
    requires n < 16,
    ensures digit as int == hex_ascii(n as int),
{
    if n < 10 { 48 + n } else { 87 + n }
}

/// Encode each Git digest byte as two lowercase ASCII digits, including leading zeros.
pub fn object_id_ascii(bytes: &[u8]) -> (text: Vec<u8>)
    requires bytes.len() <= usize::MAX / 2,
    ensures text.len() == bytes.len() * 2,
        forall|i: int| 0 <= i < bytes.len() ==>
            text@[2 * i] as int == hex_ascii(#[trigger] bytes@[i] as int / 16)
            && text@[2 * i + 1] as int == hex_ascii(bytes@[i] as int % 16),
{
    let mut text = Vec::with_capacity(bytes.len() * 2);
    let mut i = 0usize;
    while i < bytes.len()
        invariant i <= bytes.len(), bytes.len() <= usize::MAX / 2,
            text.len() == i * 2,
            forall|j: int| 0 <= j < i ==>
                text@[2 * j] as int == hex_ascii(#[trigger] bytes@[j] as int / 16)
                && text@[2 * j + 1] as int == hex_ascii(bytes@[j] as int % 16),
        decreases bytes.len() - i,
    {
        let byte = bytes[i];
        text.push(hex_digit(byte / 16));
        text.push(hex_digit(byte % 16));
        i += 1;
    }
    text
}
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 064af38fc56e1769cc3b73819398abba41b9990fe53af706fe09b93508398364 Convert the verified object_id_ascii buffer to a native UTF-8 String.
pub(crate) fn object_id_text(bytes: &[u8]) -> String {
    String::from_utf8(object_id_ascii(bytes)).expect("hexadecimal digits are ASCII")
}

#[cfg(not(verus_keep_ghost))]
use crate::{
    facts::{Entry, Tree, full_oid},
    relative_path,
    verified_identifiers::{git_inventory_records, git_inventory_termination, git_inventory_text},
    verified_status::{
        CheckoutEntryIo, CheckoutEntryMetadata, CheckoutPhysicalObservation,
        checkout_changed_paths, checkout_entry_matches, checkout_hash_stream,
        checkout_index_changes, checkout_object_hash, checkout_physical_path,
        checkout_physical_targets, parse_git_index_rows, parse_git_tree_rows,
        record_checkout_physical_observations,
    },
};
#[cfg(not(verus_keep_ghost))]
use sha1::Sha1;
#[cfg(not(verus_keep_ghost))]
use sha2::Sha256;
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeSet,
    fs,
    io::{self, Read},
    os::unix::{
        ffi::OsStrExt,
        fs::{OpenOptionsExt, PermissionsExt},
    },
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
// verus-boundary b5043970d12c7b47c602a7d31d4b4f10bc823640b44fbc7d2bc742c2387cc606 Pass native UTF-8 decoding through git_inventory_termination, git_inventory_text and git_inventory_records.
fn rows(raw: &[u8]) -> Result<Vec<&str>, String> {
    git_inventory_termination(raw)?;
    Ok(git_inventory_records(git_inventory_text(
        std::str::from_utf8(raw).ok(),
    )?))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary f7c369780355ee244e1179246ce3714838d89e4cd00c60796847bdedc9cc6dcf Render parse_git_tree_rows diagnostics for the native tree.
pub fn tree(raw: &[u8]) -> Result<Tree, String> {
    parse_git_tree_rows(&rows(raw)?)
        .map_err(|error| error.render(|path| format!("invalid relative path: {path:?}")))
}

/// Index stages are compared as data; Git filters/configuration never decide equality.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 1fa9ac757d1fe985964e189edf692bcb6516c651a9363aaee2463e2558dfd18e Supply native paths and the no-gitlinks callback to changes_with.
pub fn changes(root: &Path, expected: &Tree, index: &[u8]) -> Result<Vec<String>, String> {
    changes_with(root, expected, &rows(index)?, |_, _| Ok(false))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary fad69f8232cb2a741f7ce57a90cdfeaa83880347d1d2c3e8436904162b78bb23 Project parsed index and physical observations through compare_target and checkout_index_changes.
fn changes_with(
    root: &Path,
    expected: &Tree,
    index: &[&str],
    mut gitlink_matches: impl FnMut(&str, &str) -> Result<bool, String>,
) -> Result<Vec<String>, String> {
    let inventory = parse_git_index_rows(index)
        .map_err(|error| error.render(|path| format!("invalid relative path: {path:?}")))?;
    let mut changed = checkout_index_changes(expected, inventory.rows.as_slice());
    let targets = checkout_physical_targets(expected, &inventory.stages, &mut changed);
    let observations = targets
        .into_iter()
        .map(|(path, entry)| -> Result<_, String> {
            let matches = compare_target(
                &entry.mode,
                &entry.kind,
                changed.contains_key(path),
                || gitlink_matches(path.as_str(), &entry.oid),
                || matches_entry(root, path.as_str(), entry),
            )?;
            Ok(CheckoutPhysicalObservation {
                path: path.as_str(),
                matches,
            })
        })
        .collect::<Result<Vec<_>, String>>()?;
    record_checkout_physical_observations(&mut changed, &observations);
    Ok(checkout_changed_paths(&changed))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5f02e11dcdfbe53da2fdc7320925fde396647a3bc1e744c2992468d55d2d4031 Cache Git configuration reads and pass membership to declared_link.
pub fn changes_with_gitlinks(
    root: &Path,
    expected: &Tree,
    index: &[u8],
    git: impl Fn(&[&str]) -> Result<Vec<u8>, String>,
) -> Result<Vec<String>, String> {
    let mut declarations = None;
    changes_with(root, expected, &rows(index)?, |name, oid| {
        let mut observe = || {
            if declarations.is_none() {
                declarations = Some(gitmodule_paths(expected, &git)?);
            }
            declared_link(
                declarations
                    .as_ref()
                    .is_some_and(|paths| paths.contains(name)),
                || gitlink_matches(root, name, oid, &git),
            )
        };
        observe().map_err(|error| format!("checkout gitlink {name:?}: {error}"))
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0a8af8994323f6ca03c97a31e8c98b6c3482bb051e02474b2f91a687e88b42af Read the modules_blob configuration and supply native set insertions to insert_declaration.
fn gitmodule_paths(
    expected: &Tree,
    git: impl Fn(&[&str]) -> Result<Vec<u8>, String>,
) -> Result<BTreeSet<String>, String> {
    let mut paths = BTreeSet::new();
    let Some(entry) = expected
        .get(".gitmodules")
        .filter(|entry| modules_blob(&entry.kind, &entry.mode))
    else {
        return Ok(paths);
    };
    let raw = git(&[
        "config",
        "--no-includes",
        "--null",
        "--blob",
        &entry.oid,
        "--list",
    ])?;
    git_inventory_termination(&raw)?;
    let mut keys = BTreeSet::new();
    for row in crate::verified_status::git_nul_records(&raw) {
        let mut fields = row.splitn(2, |byte| *byte == b'\n');
        let key = fields.next().unwrap_or_default();
        if key
            .strip_prefix(b"submodule.")
            .is_some_and(|name| name.ends_with(b".path"))
        {
            let path = fields.next().ok_or("missing .gitmodules path value")?;
            let path = std::str::from_utf8(path).map_err(|_| "non UTF-8 .gitmodules path")?;
            relative_path(path)?;
            if !insert_declaration(keys.insert(key.to_vec()), || paths.insert(path.to_owned())) {
                return Err("duplicate .gitmodules path declaration".into());
            }
        }
    }
    Ok(paths)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary eb164a4d9d3247d4a6fb8b0b5a6d4b944c9a2950286c2b7a7b7d425cef0bf214 Supply child metadata, Git output and directory reads to child_metadata, child_identity and child_clean.
fn gitlink_matches(
    root: &Path,
    name: &str,
    oid: &str,
    git: impl Fn(&[&str]) -> Result<Vec<u8>, String>,
) -> Result<bool, String> {
    let Some(child) = physical(root, name)? else {
        return Ok(false);
    };
    let inspect = |path: &Path, marker| {
        let observed = fs::symlink_metadata(path)
            .map(|m| (m.is_file(), m.is_dir()))
            .map_err(|e| (e.kind() == io::ErrorKind::NotFound, e));
        child_metadata(marker, observed).map_err(|e| e.to_string())
    };
    if !matches!(inspect(&child, false)?, Child::Inspect) {
        return Ok(false);
    }
    match inspect(&child.join(".git"), true)? {
        Child::Inspect => (),
        Child::Reject => return Ok(false),
        Child::CheckEmpty => {
            return fs::read_dir(&child)
                .and_then(|mut entries| entries.next().transpose())
                .map(|entry| entry.is_none())
                .map_err(|error| error.to_string());
        }
    }
    let canonical = child.canonicalize().map_err(|error| error.to_string())?;
    let child_git = |args: &[&str]| {
        // Keep the parent Reader binding and record the child location in argv.
        let mut command = vec!["-C", name];
        command.extend_from_slice(args);
        git(&command)
    };
    let identity = crate::facts::utf8(child_git(&[
        "rev-parse",
        "--show-toplevel",
        "HEAD^{commit}",
    ])?)?;
    let (top, head) = identity
        .strip_suffix('\n')
        .and_then(|text| text.rsplit_once('\n'))
        .ok_or("incomplete Git child checkout identity")?;
    full_oid(head)?;
    if !child_identity(head, oid, canonical == Path::new(top)) {
        return Ok(false);
    }
    let index = child_git(&["ls-files", "-v", "--stage", "-z"])?;
    let records = rows(&index)?;
    let Some(index) = records
        .iter()
        .map(|row| row.strip_prefix("H "))
        .collect::<Option<Vec<_>>>()
    else {
        return Ok(false);
    };
    // This child has its own tree and index. A nested gitlink needs another
    // declared checkout boundary before its contents can be checked.
    let expected = tree(&child_git(&["ls-tree", "-rz", "--full-tree", oid])?)?;
    let changed = changes_with(&child, &expected, &index, |_, _| Ok(false))?;
    child_clean(changed.len(), || {
        child_git(&["ls-files", "--others", "-z"]).map(|bytes| !bytes.is_empty())
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 940acffc3f86c8a35fc4d619b0215f6a5f7c00980b43360fa322a038c3847c11 Connect checkout_physical_path to native components and symlink metadata.
fn physical(root: &Path, path: &str) -> Result<Option<PathBuf>, String> {
    relative_path(path)?;
    checkout_physical_path(
        Path::new(path).components(),
        root.to_path_buf(),
        |mut parts: std::path::Components<'_>| {
            let part = parts.next();
            (parts, part)
        },
        |mut current: PathBuf, part: std::path::Component<'_>| {
            current.push(part);
            current
        },
        |current: PathBuf| {
            let observation = fs::symlink_metadata(&current).map(|metadata| metadata.is_dir());
            (current, observation)
        },
        |error: &io::Error| error.kind() == io::ErrorKind::NotFound,
    )
    .map_err(|error| format!("checkout path {path}: {error}"))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d1771d49a848bda69a14afc0b9bebcfa7ef25425e0b569d8f5e60754771a4f50 Supply buffered reads and the platform digest implementation to checkout_hash_stream.
fn hash<D: Default, O: AsRef<[u8]>>(
    size: u64,
    source: &mut impl Read,
    update: impl Fn(&mut D, &[u8]),
    finalize: impl Fn(D) -> O,
) -> Result<String, String> {
    let mut digest = D::default();
    update(&mut digest, format!("blob {size}\0").as_bytes());
    let mut buffer = [0u8; 65536];
    checkout_hash_stream(
        size,
        source,
        digest,
        &mut buffer,
        |source: &mut _, buffer: &mut [u8; 65536]| {
            let result = Read::read(source, buffer).map_err(|error| error.to_string());
            (source, buffer, result)
        },
        AsRef::<[u8]>::as_ref,
        |mut digest: D, bytes: &[u8]| {
            update(&mut digest, bytes);
            digest
        },
        |digest: D| object_id_text(finalize(digest).as_ref()),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary b5754bacd0bc8a12118082d1963d01706293599c6d8387e2fa066caf7ade06b0 Bind the two digest implementations to checkout_object_hash.
fn object_hash(oid: &str, size: u64, source: &mut impl Read) -> Result<String, String> {
    checkout_object_hash(
        oid,
        size,
        source,
        |size, source| {
            hash(
                size,
                source,
                |h: &mut Sha1, b| sha1::Digest::update(h, b),
                sha1::Digest::finalize,
            )
        },
        |size, source| {
            hash(
                size,
                source,
                |h: &mut Sha256, b| sha2::Digest::update(h, b),
                sha2::Digest::finalize,
            )
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary fbf59485084fef13ff85eab0343cf2ba98a10c7f6042e9d71d3ac94dbbd60001 Read Unix filesystem metadata into the entry observation.
fn entry_metadata(metadata: fs::Metadata) -> CheckoutEntryMetadata {
    CheckoutEntryMetadata {
        symbolic: metadata.is_symlink(),
        regular: metadata.is_file(),
        size: metadata.len(),
        permissions: metadata.permissions().mode(),
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ec9e53b6592e900895aef73215a882205509e204e71c249b9e65ccee5b515bfd Adapt symlink, descriptor and file operations to checkout_entry_matches.
fn matches_entry(root: &Path, name: &str, entry: &Entry) -> Result<bool, String> {
    checkout_entry_matches(
        entry.kind.as_str(),
        entry.mode.as_str(),
        entry.oid.as_str(),
        CheckoutEntryIo {
            locate: || physical(root, name),
            metadata: |path: &PathBuf| {
                fs::symlink_metadata(path)
                    .map(entry_metadata)
                    .map_err(|error| (error.kind() == io::ErrorKind::NotFound, error))
            },
            format_metadata_error: |error: io::Error| format!("checkout file {name}: {error}"),
            read_link: |path: PathBuf| fs::read_link(path).map_err(|error| error.to_string()),
            hash_link: |target: PathBuf| {
                let bytes = target.as_os_str().as_bytes();
                object_hash(&entry.oid, bytes.len() as u64, &mut &bytes[..])
            },
            open: |path: PathBuf| {
                // 不跟随在类型观察后替入的链接，也不阻塞在替入的 FIFO 上。
                fs::OpenOptions::new()
                    .read(true)
                    .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
                    .open(path)
                    .map_err(|error| format!("checkout file {name}: {error}"))
            },
            opened_metadata: |file: &fs::File| {
                file.metadata()
                    .map(entry_metadata)
                    .map_err(|error| error.to_string())
            },
            hash_file: |size: u64, mut file: fs::File| object_hash(&entry.oid, size, &mut file),
            changed_error: || format!("checkout file identity changed while opening: {name}"),
        },
    )
}
