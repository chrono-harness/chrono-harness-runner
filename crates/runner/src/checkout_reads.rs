//! Fixed-tree checkout reads and ordered fallback to the bound Git transport.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// Ghost history carries the cache, remaining byte budget and ordered misses.
#[cfg(verus_keep_ghost)]
pub(crate) type Step<S> = (S, u64, Seq<String>);

#[verifier::prophetic]
pub(crate) open spec fn prefetch_step<S,R,I>(
    path: &String, before: Step<S>, after: Step<S>, read: R, insert: I,
) -> bool
    where R: Fn(&String,u64) -> Option<Vec<u8>>, I: Fn(S,String,Vec<u8>) -> S,
{
    exists|observed: Option<Vec<u8>>| #[trigger] read.ensures((path,before.1),observed)
        && match observed {
            Some(bytes) if bytes.len() <= before.1 =>
                after.1 + bytes.len() == before.1 && after.2 == before.2
                && insert.ensures((before.0,*path,bytes),after.0),
            _ => after == (before.0,before.1,before.2.push(*path)),
        }
}

#[verifier::prophetic]
pub(crate) open spec fn prefetch_prefix<S,R,I>(
    paths: Seq<String>, history: Seq<Step<S>>, read: R, insert: I,
) -> bool
    where R: Fn(&String,u64) -> Option<Vec<u8>>, I: Fn(S,String,Vec<u8>) -> S,
{
    0 < history.len() <= paths.len() + 1
        && forall|j: int| 0 <= j < history.len()-1 ==>
            #[trigger] prefetch_step(&paths[j],history[j],history[j+1],read,insert)
}

pub(crate) fn prefetch<S,R,I>(initial: S, paths: &[String], limit: u64, read: R, insert: I)
    -> (out: (S,u64,Vec<String>))
    where R: Fn(&String,u64) -> Option<Vec<u8>>, I: Fn(S,String,Vec<u8>) -> S,
    requires forall|path: &String, n: u64| #[trigger] read.requires((path,n)),
        forall|s:S, path:String, b:Vec<u8>| #[trigger] insert.requires((s,path,b)),
    ensures out.1 <= limit, out.2.len() <= paths.len(),
        exists|history: Seq<Step<S>>| #[trigger] prefetch_prefix(paths@,history,read,insert)
            && history.len() == paths.len()+1 && history[0] == (initial,limit,Seq::empty())
            && history.last() == (out.0,out.1,out.2@),
{
    let mut state = initial;
    let mut remaining = limit;
    let mut missing = Vec::<String>::new();
    let mut i = 0;
    let ghost mut history = seq![(initial,limit,missing@)];
    while i < paths.len()
        invariant 0 <= i <= paths.len(), remaining <= limit, missing.len() <= i,
            history.len() == i + 1, history[0] == (initial,limit,Seq::empty()),
            history.last() == (state,remaining,missing@),
            prefetch_prefix(paths@,history,read,insert),
            forall|path: &String, n: u64| #[trigger] read.requires((path,n)),
            forall|s:S, path:String, b:Vec<u8>| #[trigger] insert.requires((s,path,b)),
        decreases paths.len()-i,
    {
        let path = &paths[i];
        let result = read(path,remaining);
        match result {
            Some(bytes) if bytes.len() as u64 <= remaining => {
                remaining -= bytes.len() as u64;
                state = insert(state,path.clone(),bytes);
            },
            _ => missing.push(path.clone()),
        }
        proof {
            let next = (state,remaining,missing@);
            assert(prefetch_step(path,history.last(),next,read,insert));
            let extended = history.push(next);
            assert forall|j:int| 0 <= j < extended.len()-1 implies
                #[trigger] prefetch_step(&paths@[j],extended[j],extended[j+1],read,insert) by {
                if j < i { assert(prefetch_step(&paths@[j],history[j],history[j+1],read,insert)); }
            }
            history = extended;
        }
        i += 1;
    }
    (state,remaining,missing)
}

/// Only regular Git blobs may reuse checkout bytes.
pub(crate) fn checkout_source<T,F>(kind: &str, mode: &str, read: F) -> (out: Option<T>)
    where F: FnOnce() -> Option<T>,
    requires kind@ == "blob"@ && (mode@ == "100644"@ || mode@ == "100755"@) ==> read.requires(()),
    ensures if kind@ == "blob"@ && (mode@ == "100644"@ || mode@ == "100755"@) {
        read.ensures((),out)
    } else { out is None },
{
    if super::modules_blob(kind,mode) { read() } else { None }
}

#[verifier::prophetic]
pub(crate) open spec fn file_result<H: FnOnce(&Vec<u8>) -> bool>(
    observed: Option<Vec<u8>>, length: u64, matches: H, out: Option<Vec<u8>>,
) -> bool {
    match observed {
        Some(bytes) if bytes.len() == length =>
            (out == Some(bytes) && matches.ensures((&bytes,),true))
            || (out is None && matches.ensures((&bytes,),false)),
        _ => out is None,
    }
}

pub(crate) fn checked_file<R,H>(regular: bool, length: u64, limit: u64, read: R, matches: H)
    -> (out: Option<Vec<u8>>)
    where R: FnOnce(u64) -> Option<Vec<u8>>, H: FnOnce(&Vec<u8>) -> bool,
    requires regular && length <= limit ==>
        read.requires((if length < u64::MAX { (length+1) as u64 } else { length },)),
        forall|b: &Vec<u8>| b.len() == length ==> #[trigger] matches.requires((b,)),
    ensures if !regular || length > limit { out is None } else {
        let cap = if length < u64::MAX { (length+1) as u64 } else { length };
        exists|observed: Option<Vec<u8>>| read.ensures((cap,),observed)
            && #[trigger] file_result(observed,length,matches,out)
    },
    out is Some ==> regular && out->Some_0.len() == length && length <= limit,
{
    if !regular || length > limit { return None; }
    let cap = length.saturating_add(1);
    let observed = read(cap);
    assert(read.ensures((cap,),observed));
    let out = match observed {
        Some(bytes) if bytes.len() as u64 == length => {
            if matches(&bytes) { Some(bytes) } else { None }
        },
        _ => None,
    };
    assert(file_result(observed,length,matches,out));
    out
}

pub(crate) fn cached_or_git<T,E,F>(cached: Option<T>, fetch: F) -> (out: Result<T,E>)
    where F: FnOnce() -> Result<T,E>,
    requires cached is None ==> fetch.requires(()),
    ensures match cached { Some(bytes) => out == Ok::<T,E>(bytes), None => fetch.ensures((),out) },
{
    match cached { Some(bytes) => Ok(bytes), None => fetch() }
}

pub(crate) fn tracked<T,I,O,E,Index,Compare>(
    tree: Result<T,E>, index: Index, compare: Compare,
) -> (out: Result<O,E>)
    where Index: FnOnce() -> Result<I,E>, Compare: FnOnce(T,I) -> Result<O,E>,
    requires tree is Ok ==> index.requires(()),
        forall|t:T, i:I| #[trigger] compare.requires((t,i)),
    ensures match tree {
        Err(e) => out == Err::<O,E>(e),
        Ok(t) => exists|observed: Result<I,E>| #[trigger] index.ensures((),observed)
            && match observed {
                Err(e) => out == Err::<O,E>(e),
                Ok(i) => compare.ensures((t,i),out),
            },
    },
{
    let tree = tree?;
    let index = index()?;
    compare(tree,index)
}

pub(crate) fn legacy_output<T,E,F>(success: bool, stdout: T, failure: F) -> (out: Result<T,E>)
    where F: FnOnce() -> E,
    requires !success ==> failure.requires(()),
    ensures if success { out == Ok::<T,E>(stdout) }
        else { out is Err && failure.ensures((),out->Err_0) },
{
    if success { Ok(stdout) } else { Err(failure()) }
}

pub(crate) fn pathspec_controls<'a>(literal: bool, keys: &'a [&'static str]) -> (out: &'a [&'static str])
    ensures if literal { out@ == keys@ } else { out.len() == 0 },
{
    if literal { keys } else { &[] }
}

pub(crate) fn check_parent_source<T,E,F>(
    admitted: Result<(),E>, obtain: F,
) -> (out: Result<T,E>)
    where F: FnOnce() -> Result<T,E>,
    requires admitted is Ok ==> obtain.requires(()),
    ensures match admitted { Err(e) => out == Err::<T,E>(e), Ok(()) => obtain.ensures((),out) },
{
    admitted?;
    obtain()
}
}

#[cfg(not(verus_keep_ghost))]
use crate::{
    facts::{Entry, Reader, Tree, full_oid},
    no_symlink_parents,
    wire::{Checkout, Delta, IndexFlag},
};
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use std::{fs, path::Path, process::Command};

/// Inventory uses literal, case-sensitive registered directory prefixes.
#[cfg(not(verus_keep_ghost))]
pub const LITERAL_PATHSPEC_CONTROLS: [&str; 4] = [
    "GIT_LITERAL_PATHSPECS",
    "GIT_GLOB_PATHSPECS",
    "GIT_NOGLOB_PATHSPECS",
    "GIT_ICASE_PATHSPECS",
];
/// Do not normalize a declaration into a broader exclusion. Callers retain
/// schema validation and classify any paths that the inventory returns.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 4dc8fb4d398070183fcfad4aa54dbbdbd621c41b5f49e48528d836553491d555 Render Git literal pathspecs from literal_artifact_directories.
pub fn artifact_exclusions(artifacts: &[&str]) -> Vec<String> {
    crate::verified_paths::literal_artifact_directories(artifacts)
        .into_iter()
        .map(|path| format!(":(top,exclude,literal){path}"))
        .collect()
}
/// Read explicit host declarations; ownership and schema admission stay with
/// registration. This never discovers output directories or dependency edges.
#[cfg(not(verus_keep_ghost))]
// verus-boundary a73a6c88ebbe475380c53b8068c72127fe304b04001e10db3f3782c6aff62a64 Project JSON fields into collect_artifact_declarations and render its error.
pub fn artifact_directories(config: &Value) -> Result<Vec<&str>, String> {
    let rows = config["artifacts"].as_array().map(Vec::as_slice);
    crate::verified_paths::collect_artifact_declarations(rows, |artifact| artifact["path"].as_str())
        .map_err(|error| error.message().to_owned())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 478dc6bebe72d74561172dbb162c1086f58bca374fc5f1fe45593b7d7478d5f3 Supply the non-inventory mode to the native git_inventory transport.
pub fn git(root: &Path, args: &[&str]) -> Result<Vec<u8>, String> {
    git_inventory(root, args, false)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 467d0984b851c81d94638895e6fabc261b60456caa61254cb36eaaca67468362 Bind Command argv, pathspec_controls and native exit observations to legacy_output.
pub(crate) fn git_inventory(
    root: &Path,
    args: &[&str],
    literal_inventory: bool,
) -> Result<Vec<u8>, String> {
    let mut command = Command::new("git");
    command
        .arg("--no-optional-locks")
        .arg("--no-replace-objects")
        .arg("-C")
        .arg(root)
        .args(args)
        .env_remove("GIT_DIR")
        .env_remove("GIT_WORK_TREE")
        .env_remove("GIT_INDEX_FILE");
    for key in pathspec_controls(literal_inventory, &LITERAL_PATHSPEC_CONTROLS) {
        command.env(key, "0");
    }
    let o = command.output().map_err(|e| e.to_string())?;
    legacy_output(o.status.success(), o.stdout, || {
        format!(
            "E_HISTORY_MISSING: git {}: {}",
            args.join(" "),
            String::from_utf8_lossy(&o.stderr)
        )
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary bb1e0ca45fd9691b79b124aa045018d997e51c91814709036d26b14f422dc303 Supply the UTF-8 decoder result to git_output_text.
pub fn utf8(b: Vec<u8>) -> Result<String, String> {
    crate::verified_status::git_output_text(String::from_utf8(b).ok())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 2a39ad17298e53a3f9a152051447a7591aa117aca496aa96f1e29e45157621a0 Provide the legacy reader to Reader::verify_oid.
pub fn verify_oid(root: &Path, oid: &str) -> Result<String, String> {
    Reader::legacy().verify_oid(root, oid)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 0ab47371e378f82dc40e78d1e71790df0f7b90eb7005dfebf87d6367fbe72f55 Provide the legacy reader to Reader::blob.
pub fn blob(root: &Path, oid: &str, path: &str) -> Result<Vec<u8>, String> {
    Reader::legacy().blob(root, oid, path)
}
/// Read original commit headers, including parents hidden by a shallow boundary.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 4b53bd7d7328eafc3d307a34f20d40e42027e6342b47bcff9c2bf2094506e060 Provide the legacy reader to Reader::parents.
pub fn parents(root: &Path, oid: &str) -> Result<Vec<String>, String> {
    Reader::legacy().parents(root, oid)
}
/// Parse physical commit headers, without revision-walk shallow semantics.
#[cfg(not(verus_keep_ghost))]
// verus-boundary c631dea6d35d30ab19d8677836a3593923f3ecac6fba817dd004304e297cd991 Supply native UTF-8 decoding to parse_commit_parents and render its error.
pub fn commit_parents(bytes: &[u8]) -> Result<Vec<String>, String> {
    crate::verified_identifiers::parse_commit_parents(bytes, |record| {
        std::str::from_utf8(record).ok()
    })
    .map_err(crate::verified_identifiers::CommitParentError::into_message)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary df444c43d77dcfb299454cee9403e8dff3ff3d606ff41feca5812baafe6b388b Provide the legacy reader to Reader::tree.
pub fn tree(root: &Path, oid: &str) -> Result<Tree, String> {
    Reader::legacy().tree(root, oid)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary b3006cec282a17ff0c08f159221071ad2158a517778443561e7a010c9cdc5ceb Pass native tree references through delta_for_trees.
pub fn delta(a: &Tree, b: &Tree) -> Vec<Delta> {
    crate::verified_status::delta_for_trees(a, b)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary c9fa49f9f18d13965328f47557c0f730266ac1bcf0484420502d566d6fbc0be7 Decode git_nul_records for parse_git_text_rows.
fn paths(raw: Vec<u8>) -> Result<Vec<String>, String> {
    let records = crate::verified_status::git_nul_records(&raw);
    let decoded = records
        .into_iter()
        .map(|record| String::from_utf8(record.to_vec()).ok())
        .collect();
    crate::verified_status::parse_git_text_rows(decoded)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 4ad738018947cad193ecdd9bd3a1fb598e5b729e57a41c88682de54182f4a981 Provide the legacy reader to Reader::checkout.
pub fn checkout(root: &Path, candidate: &str) -> Result<Checkout, String> {
    Reader::legacy().checkout(root, candidate)
}
/// Return exact fixed blob bytes from a regular checkout file when available.
/// An unreadable, changed or filtered checkout falls back to the bound Git reader.
#[cfg(not(verus_keep_ghost))]
// verus-boundary aadffa15da44c365dc69de9ca106d6f58dcb5522bd27d9144f543e4502b40f46 Project the tree entry and bind file_blob to checkout_source.
pub(crate) fn checkout_blob(root: &Path, path: &str, entry: &Entry, limit: u64) -> Option<Vec<u8>> {
    checkout_source(&entry.kind, &entry.mode, || {
        file_blob(root, path, &entry.oid, limit)
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ad681eff5af297df4f9d5a09c8bc16c259c8a4c9877015c31f0901d78646db0c Open the path without symlink traversal and supply descriptor reads and object comparison to checked_file.
pub(crate) fn file_blob(root: &Path, path: &str, oid: &str, limit: u64) -> Option<Vec<u8>> {
    use std::io::Read;
    let path = no_symlink_parents(root, path).ok()?;
    let mut options = fs::OpenOptions::new();
    options.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.custom_flags(libc::O_NONBLOCK | libc::O_NOFOLLOW);
    }
    let file = options.open(path).ok()?;
    let metadata = file.metadata().ok()?;
    checked_file(
        metadata.is_file(),
        metadata.len(),
        limit,
        |cap| {
            let mut bytes = Vec::new();
            file.take(cap).read_to_end(&mut bytes).ok()?;
            Some(bytes)
        },
        |bytes| crate::facts_binding::matches_blob_oid(oid, bytes),
    )
}

#[cfg(not(verus_keep_ghost))]
impl Reader {
    // verus-boundary a6f7f7704f5d2a88b5a3b84c5b3b4c6b53ed394ce64d34b504b30cebc4df1ea2 Supply native Git commit and tree observations and the recording callback to verified_status::verify_oid.
    pub fn verify_oid(&self, root: &Path, oid: &str) -> Result<String, String> {
        crate::verified_status::verify_oid(
            self,
            oid,
            |reader, oid| {
                let observed = reader
                    .git(
                        root,
                        &["rev-parse", "--verify", &format!("{oid}^{{commit}}")],
                    )
                    .and_then(utf8)
                    .map(|text| text.trim().to_owned());
                (reader, observed)
            },
            |reader, oid| {
                let observed = reader
                    .git(root, &["rev-parse", &format!("{oid}^{{tree}}")])
                    .and_then(utf8)
                    .map(|text| text.trim().to_owned());
                (reader, observed)
            },
            |reader, oid| {
                reader.record_verified_oid(oid);
                reader
            },
        )
        .1
    }
    // verus-boundary 9dd95ada9f69dcddf9682a5f60d995401378b039ce88e8ec7aaeddb8e2557f34 Supply the Git commit transport and decoder to check_parent_source.
    pub fn parents(&self, root: &Path, oid: &str) -> Result<Vec<String>, String> {
        check_parent_source(full_oid(oid), || {
            let bytes = self.git(root, &["cat-file", "commit", oid])?;
            commit_parents(&bytes)
        })
    }
    // verus-boundary 0b9c78c8ad9ff6941e15af353b3e09bda62d2a3f8362cf3272095d9270efa01e Forward the native root and revision to tree_with_reuse.
    pub fn tree(&self, root: &Path, oid: &str) -> Result<Tree, String> {
        self.tree_with_reuse(root, oid)
    }
    // verus-boundary e76a1ce5f234a6e1a64938304125840d1405b7e9ecb416b926e530da044dc4e4 Bind tree, Git index and changes_with_gitlinks callbacks to tracked.
    pub fn tracked_changes(&self, root: &Path, candidate: &str) -> Result<Vec<String>, String> {
        tracked(
            self.tree(root, candidate),
            || self.git(root, &["ls-files", "--stage", "-z"]),
            |tree, index| {
                crate::checkout::changes_with_gitlinks(root, &tree, &index, |args| {
                    self.git(root, args)
                })
            },
        )
    }
    // verus-boundary 2a888082b1c856fc5a0abe72f56e6dd240d43088002592b56f2b523350d82581 Project Git records and UTF-8 observations for parse_git_index_flag_rows.
    pub fn index_flags(&self, root: &Path) -> Result<Vec<IndexFlag>, String> {
        let raw = self.git(root, &["ls-files", "-v", "-z"])?;
        let records = crate::verified_status::git_nul_records(&raw);
        let observations: Vec<_> = records
            .into_iter()
            .map(|raw| crate::verified_status::GitIndexFlagObservation {
                raw,
                text: std::str::from_utf8(raw).ok(),
            })
            .collect();
        crate::verified_status::parse_git_index_flag_rows(&observations)
    }
    // verus-boundary 0b8eadea7798eaa7eba1cc5a3c523609a1d5bf4a0c6ded5f55202fd385295af8 Supply Git observations to collect_checkout and collect_checkout_untracked.
    pub fn checkout(&self, root: &Path, candidate: &str) -> Result<Checkout, String> {
        crate::verified_status::collect_checkout(
            self,
            |reader| {
                let head = reader
                    .git(root, &["rev-parse", "HEAD"])
                    .and_then(utf8)
                    .map(|text| text.trim().to_owned());
                (reader, head)
            },
            |reader| (reader, reader.tracked_changes(root, candidate)),
            |reader| {
                crate::verified_status::collect_checkout_untracked(
                    reader,
                    |reader| {
                        (
                            reader,
                            reader
                                .git(root, &["ls-files", "--others", "--exclude-standard", "-z"])
                                .and_then(paths),
                        )
                    },
                    |reader| {
                        (
                            reader,
                            reader
                                .git(
                                    root,
                                    &[
                                        "ls-files",
                                        "--others",
                                        "--ignored",
                                        "--exclude-standard",
                                        "-z",
                                    ],
                                )
                                .and_then(paths),
                        )
                    },
                )
            },
            |reader| (reader, reader.index_flags(root)),
        )
        .1
    }
    // verus-boundary ea242c9cc03d7da0fe2bcc76bc4195b8f8cdedb0aaaf6f6b7c4e8a141a22ced5 Format literal inventory argv and decode paths for normalize_checkout_paths.
    pub fn untracked_excluding(
        &self,
        root: &Path,
        artifacts: &[&str],
    ) -> Result<Vec<String>, String> {
        let exclusions = artifact_exclusions(artifacts);
        let mut args = vec!["ls-files", "--others", "-z", "--", "."];
        args.extend(exclusions.iter().map(String::as_str));
        let paths = paths(self.literal_inventory(root, &args)?)?;
        Ok(crate::verified_status::normalize_checkout_paths(
            paths,
            Vec::new(),
        ))
    }
    // verus-boundary e92f857b1a30e0cb83876a1d92253fb403f1fe66c856a93b92c28af2f50f217f Supply the exclusion-aware Git callbacks to collect_checkout.
    pub fn checkout_excluding(
        &self,
        root: &Path,
        candidate: &str,
        artifacts: &[&str],
    ) -> Result<Checkout, String> {
        crate::verified_status::collect_checkout(
            self,
            |reader| {
                let head = reader
                    .git(root, &["rev-parse", "HEAD"])
                    .and_then(utf8)
                    .map(|text| text.trim().to_owned());
                (reader, head)
            },
            |reader| (reader, reader.tracked_changes(root, candidate)),
            |reader| (reader, reader.untracked_excluding(root, artifacts)),
            |reader| (reader, reader.index_flags(root)),
        )
        .1
    }
}
