//! Candidate-owned Git binding. Does not infer Git's delegated input closure.
use std::collections::BTreeMap;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::{btree::btree_map_inv, iter::IteratorSpec};

verus! {
pub open spec fn acquired_rows_prefix(
    paths: Seq<String>, bytes: Map<Seq<char>, Seq<u8>>, rows: Seq<(String, Vec<u8>)>, count: int,
) -> bool {
    0 <= count <= paths.len() && rows.len() == count
        && (forall|j: int| 0 <= j < count ==>
            bytes.contains_key(#[trigger] paths[j]@)
            && rows[j].0@ == paths[j]@
            && rows[j].1@ == bytes[paths[j]@])
}

proof fn acquired_rows_append(
    paths: Seq<String>, bytes: Map<Seq<char>, Seq<u8>>, rows: Seq<(String, Vec<u8>)>,
    count: int, row: (String, Vec<u8>),
)
    requires acquired_rows_prefix(paths, bytes, rows, count), count < paths.len(),
        bytes.contains_key(paths[count]@), row.0@ == paths[count]@,
        row.1@ == bytes[paths[count]@],
    ensures acquired_rows_prefix(paths, bytes, rows.push(row), count + 1),
{
    let next = rows.push(row);
    assert(0 <= count + 1 <= paths.len());
    assert(next.len() == count + 1);
    assert forall|j: int| 0 <= j < count + 1 implies
        bytes.contains_key(#[trigger] paths[j]@)
        && next[j].0@ == paths[j]@
        && next[j].1@ == bytes[paths[j]@] by {
        if j < count { assert(next[j] == rows[j]); }
        else { assert(j == count); }
    }
    assert(acquired_rows_prefix(paths, bytes, next, count + 1));
}

/// 按原请求顺序重建实际取得的字节，保留重复路径；缺少任一条时拒绝。
pub fn ordered_acquired_blobs(paths: &[String], bytes: &BTreeMap<String, Vec<u8>>)
    -> (out: Option<Vec<(String, Vec<u8>)>>)
    requires vstd::laws_cmp::obeys_cmp::<String>(),
        vstd::std_specs::btree::btree_map_inv(bytes),
    ensures match out {
        Some(rows) => acquired_rows_prefix(paths@, bytes.deep_view(), rows@, paths.len() as int),
        None => exists|i: int| 0 <= i < paths.len() && !bytes.deep_view().contains_key(paths@[i]@),
    },
{
    broadcast use vstd::std_specs::btree::lemma_btree_map_get_ensures_if_obeys_cmp_deep_eq;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    let mut rows: Vec<(String, Vec<u8>)> = Vec::new();
    let mut i = 0;
    while i < paths.len()
        invariant vstd::laws_cmp::obeys_cmp::<String>(),
            vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
            vstd::std_specs::btree::btree_map_inv(bytes),
            0 <= i <= paths.len(), acquired_rows_prefix(paths@, bytes.deep_view(), rows@, i as int),
        decreases paths.len() - i,
    {
        let path = &paths[i];
        let content = match bytes.get::<String>(path) {
            Some(content) => content,
            None => { return None; },
        };
        let name = paths[i].clone();
        assert(content.deep_view() =~= content@);
        let copied = content.clone();
        let ghost before = rows@;
        proof { acquired_rows_append(paths@, bytes.deep_view(), before, i as int, (name, copied)); }
        rows.push((name, copied));
        i += 1;
    }
    Some(rows)
}

#[derive(Clone)]
struct BlobReceipt {
    process: usize,
    range: std::ops::Range<usize>,
}

/// One successful registered blob and its original acquisition coordinates.
/// Callers retain the processes. No synthetic process receipt is produced here.
pub struct RegistryBlob {
    pub path: String,
    pub bytes: Vec<u8>,
    receipt: BlobReceipt,
}

impl RegistryBlob {
    pub(crate) closed spec fn name(&self) -> Seq<char> { self.path@ }
    pub(crate) closed spec fn payload(&self) -> Seq<u8> { self.bytes@ }

    pub(crate) closed spec fn coordinates(&self) -> (usize,usize,usize) {
        (self.receipt.process,self.receipt.range.start,self.receipt.range.end)
    }
}

/// A whole show process can be reused without stripping framing bytes.
pub(crate) fn shown_blob(path: &String, process: usize, original: Vec<u8>) -> (row: RegistryBlob)
    ensures row.name() == path@, row.payload() == original@,
        row.coordinates() == (process,0usize,original.len()),
{
    RegistryBlob {
        path: path.clone(),
        receipt: BlobReceipt { process, range: 0..original.len() },
        bytes: original,
    }
}

#[verifier::prophetic]
pub(crate) open spec fn group_prefix<F:Fn(usize,usize)->Result<(usize,usize),&'static str>>(
    paths: Seq<String>, process: usize, stream: Seq<u8>, previous: Seq<RegistryBlob>,
    rows: Seq<RegistryBlob>, offsets: Seq<usize>, decode: F,
) -> bool {
    &&& previous.len() <= rows.len() <= paths.len()
    &&& rows.take(previous.len() as int) == previous
    &&& offsets.len() == rows.len() - previous.len() + 1
    &&& offsets[0] == 0
    &&& forall|j:int| previous.len() <= j < rows.len() ==> {
        let row = #[trigger] rows[j];
        let (owner,start,stop) = row.coordinates();
        let k = j - previous.len();
        &&& offsets[k] <= start <= stop < stream.len()
        &&& decode.ensures((j as usize,offsets[k]),Ok((start,stop)))
        &&& row.name() == paths[j]@
        &&& owner == process
        &&& row.payload() == stream.subrange(start as int,stop as int)
        &&& offsets[k+1] == stop + 1
    }
}

fn batch_complete(offset: usize, length: usize) -> (out: Result<(), &'static str>)
    ensures if offset == length { out == Ok::<(),&str>(()) }
        else { out == Err::<(),&str>("trailing batch blob output") },
{
    if offset == length { Ok(()) } else { Err("trailing batch blob output") }
}

/// Decode one ordered group from its own process. The next offset skips
/// exactly the frame terminator even when the payload is empty.
pub(crate) fn append_group<F>(paths: &[String], end: usize, process: usize, stream: &[u8],
    previous: Vec<RegistryBlob>, decode: F)
    -> (out: Result<Vec<RegistryBlob>,&'static str>)
    where F:Fn(usize,usize)->Result<(usize,usize),&'static str>,
    requires previous.len() <= end <= paths.len(),
        forall|i:usize,o:usize| previous.len() <= i < end && o <= stream.len()
            ==> #[trigger] decode.requires((i,o)),
        forall|i:usize,o:usize,a:usize,b:usize| previous.len() <= i < end && o <= stream.len()
            && #[trigger] decode.ensures((i,o),Ok((a,b))) ==> o <= a <= b < stream.len(),
    ensures match out {
        Ok(rows) => rows.len() == end && exists|offsets:Seq<usize>|
            #[trigger] group_prefix(paths@,process,stream@,previous@,rows@,offsets,decode)
            && offsets.last() == stream.len(),
        Err(e) => exists|rows:Seq<RegistryBlob>, offsets:Seq<usize>|
            #[trigger] group_prefix(paths@,process,stream@,previous@,rows,offsets,decode)
            && rows.len() <= end && (if rows.len() < end {
                decode.ensures((rows.len() as usize,offsets.last()),Err(e))
            } else { offsets.last() != stream.len() && e == "trailing batch blob output" }),
    },
{
    let mut rows = previous;
    let mut offset = 0usize;
    let ghost mut offsets = seq![0usize];
    assert(rows@.take(previous.len() as int) =~= previous@);
    while rows.len() < end
        invariant rows.len() <= end <= paths.len(), offset <= stream.len(), offsets.last() == offset,
            group_prefix(paths@,process,stream@,previous@,rows@,offsets,decode),
            forall|i:usize,o:usize| previous.len() <= i < end && o <= stream.len()
                ==> #[trigger] decode.requires((i,o)),
            forall|i:usize,o:usize,a:usize,b:usize| previous.len() <= i < end && o <= stream.len()
                && #[trigger] decode.ensures((i,o),Ok((a,b))) ==> o <= a <= b < stream.len(),
        decreases end - rows.len(),
    {
        let i = rows.len();
        let result = decode(i,offset);
        assert(decode.ensures((i,offset),result));
        let (start,stop) = result?;
        assert(offset <= start <= stop < stream.len());
        let (_, suffix) = stream.split_at(start);
        let (bytes, _) = suffix.split_at(stop - start);
        assert(bytes@ =~= stream@.subrange(start as int,stop as int));
        let mut copied = Vec::with_capacity(stop - start);
        copied.extend_from_slice(bytes);
        let row = RegistryBlob {
            path: paths[i].clone(),
            receipt: BlobReceipt { process, range: start..stop },
            bytes: copied,
        };
        let ghost before = rows@;
        rows.push(row);
        offset = stop + 1;
        proof {
            assert(rows@.take(previous.len() as int) =~= before.take(previous.len() as int));
            let next = offsets.push(offset);
            assert(rows@[i as int] == row);
            assert(next[(i - previous.len()) as int] == offsets.last());
            assert(row.bytes@ == stream@.subrange(start as int,stop as int));
            assert forall|j:int| previous.len() <= j < rows.len() implies {
                let r = #[trigger] rows@[j];
                let a = r.receipt.range.start;
                let b = r.receipt.range.end;
                let k = j - previous.len();
                &&& next[k] <= a <= b < stream.len()
                &&& decode.ensures((j as usize,next[k]),Ok((a,b)))
                &&& r.path@ == paths@[j]@
                &&& r.receipt.process == process
                &&& r.bytes@ == stream@.subrange(a as int,b as int)
                &&& next[k+1] == b + 1
            } by {
                if j < i {
                    assert(rows@[j] == before[j]);
                    assert(next[j-previous.len()+1] == offsets[j-previous.len()+1]);
                } else { assert(rows@[j] == row); }
            }
            assert(group_prefix(paths@,process,stream@,previous@,rows@,next,decode));
            offsets = next;
        }
    }
    batch_complete(offset,stream.len())?;
    assert(group_prefix(paths@,process,stream@,previous@,rows@,offsets,decode));
    assert(offsets.last() == stream.len());
    assert(exists|history:Seq<usize>|
        #[trigger] group_prefix(paths@,process,stream@,previous@,rows@,history,decode)
        && history.last() == stream.len());
    Ok(rows)
}

spec fn acquired_index(rows: Seq<RegistryBlob>) -> Map<Seq<char>, Seq<u8>>
    decreases rows.len(),
{
    if rows.len() == 0 { Map::empty() }
    else { acquired_index(rows.drop_last()).insert(rows.last().path@, rows.last().bytes@) }
}

fn index_acquired(rows: Vec<RegistryBlob>) -> (out: BTreeMap<String, Vec<u8>>)
    requires vstd::laws_cmp::obeys_cmp::<String>(),
    ensures btree_map_inv(&out), out.deep_view() == acquired_index(rows@),
{
    broadcast use vstd::std_specs::btree::lemma_btree_map_insert_ensures_if_obeys_cmp_deep_eq;
    let ghost all = rows@;
    let mut bytes = BTreeMap::<String, Vec<u8>>::new();
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
        vstd::std_specs::btree::lemma_btree_map_deepview_dom(bytes);
        assert(bytes.deep_view() =~= Map::empty());
    }
    let mut rows_left = rows.into_iter();
    let ghost i = 0int;
    loop
        invariant
            vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
            btree_map_inv(&bytes), all == rows@, 0 <= i <= all.len(),
            rows_left.remaining() == all.skip(i),
            bytes.deep_view() == acquired_index(all.take(i)),
        decreases all.len() - i,
    {
        let row = match rows_left.next() {
            None => {
                assert(all.take(i) =~= all);
                return bytes;
            },
            Some(row) => row,
        };
        let ghost next = all.take(i + 1);
        assert(next.drop_last() =~= all.take(i));
        assert(next.last() == row);
        assert(row.bytes.deep_view() =~= row.bytes@);
        bytes.insert(row.path, row.bytes);
        assert(bytes.deep_view() == acquired_index(next));
        proof { i = i + 1; }
    }
}

#[cfg(verus_keep_ghost)]
type BlobBytes = Map<Seq<char>, Seq<u8>>;

#[verifier::prophetic]
spec fn fill_step<'a, F: Fn(&'a String) -> Result<Vec<u8>, String>>(
    before: BlobBytes, after: BlobBytes, path: &'a String, read: F,
) -> bool {
    if before.contains_key(path@) {
        after == before
    } else {
        exists|v: Vec<u8>| #[trigger] read.ensures((path,), Ok::<Vec<u8>, String>(v))
            && after == before.insert(path@, v@)
    }
}

#[verifier::prophetic]
spec fn filled<'a, F: Fn(&'a String) -> Result<Vec<u8>, String>>(
    paths: &'a [String], initial: BlobBytes, states: Seq<BlobBytes>, read: F,
) -> bool {
    1 <= states.len() <= paths.len() + 1 && states[0] == initial
        && forall|j: int| 0 <= j < states.len() - 1 ==>
            #[trigger] fill_step(states[j], states[j + 1], &paths@[j], read)
}

#[verifier::prophetic]
spec fn completed<'a, F: Fn(&'a String) -> Result<Vec<u8>, String>>(
    paths: &'a [String], initial: BlobBytes, read: F,
    result: Result<Vec<(String, Vec<u8>)>, String>,
) -> bool {
    exists|states: Seq<BlobBytes>| #[trigger] filled(paths, initial, states, read) && {
        let i = states.len() - 1;
        match result {
            Ok(rows) => i == paths.len() && acquired_rows_prefix(paths@, states.last(), rows@, i),
            Err(e) => i < paths.len() && !states.last().contains_key(paths@[i]@)
                && read.ensures((&paths@[i],), Err::<Vec<u8>, String>(e)),
        }
    }
}

/// Newly acquired bytes take precedence. Only the first occurrence still
/// missing from the map needs the reader's original receipt.
fn complete_acquired<'a, F: Fn(&'a String) -> Result<Vec<u8>, String>>(
    paths: &'a [String], acquired: BTreeMap<String, Vec<u8>>, read: F,
) -> (out: Result<Vec<(String, Vec<u8>)>, String>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(&acquired),
        forall|i: int| 0 <= i < paths.len() ==> read.requires((&paths@[i],)),
    ensures completed(paths, acquired.deep_view(), read, out),
{
    broadcast use {
        vstd::std_specs::btree::lemma_btree_map_contains_key_ensures_if_obeys_cmp_deep_eq,
        vstd::std_specs::btree::lemma_btree_map_insert_ensures_if_obeys_cmp_deep_eq,
    };
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    let ghost initial = acquired.deep_view();
    let ghost states = seq![initial];
    let mut bytes = acquired;
    let mut i = 0;
    while i < paths.len()
        invariant
            vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
            i <= paths.len(), btree_map_inv(&bytes), initial == acquired.deep_view(),
            filled(paths, initial, states, read), states.len() == i + 1,
            states.last() == bytes.deep_view(),
            forall|j: int| 0 <= j < i ==> bytes.deep_view().contains_key(#[trigger] paths@[j]@),
            forall|j: int| 0 <= j < paths.len() ==> read.requires((&paths@[j],)),
        decreases paths.len() - i,
    {
        let path = &paths[i];
        let ghost before = bytes.deep_view();
        if !bytes.contains_key::<String>(path) {
            let value = match read(path) {
                Ok(value) => value,
                Err(e) => {
                    let out = Err(e);
                    assert(states.len() - 1 == i as int);
                    assert(read.ensures((&paths@[i as int],), Err::<Vec<u8>, String>(e)));
                    assert(completed(paths, initial, read, out)) by { reveal(completed); }
                    return out;
                },
            };
            assert(value.deep_view() =~= value@);
            bytes.insert(path.clone(), value);
            assert(bytes.deep_view() == before.insert(path@, value@));
            assert(read.ensures((path,), Ok::<Vec<u8>, String>(value)));
        }
        proof {
            let after = bytes.deep_view();
            assert(fill_step(before, after, path, read)) by { reveal(fill_step); }
            let prior = states;
            states = states.push(after);
            assert forall|j: int| 0 <= j < states.len() - 1 implies
                #[trigger] fill_step(states[j], states[j + 1], &paths@[j], read) by {
                if j < i {
                    assert(fill_step(prior[j], prior[j + 1], &paths@[j], read));
                } else { assert(j == i); }
            }
            assert(filled(paths, initial, states, read));
        }
        i += 1;
    }
    let ordered = ordered_acquired_blobs(paths, &bytes);
    assert(ordered is Some);
    let out = Ok(ordered.expect("acquired explicit registry"));
    assert(completed(paths, initial, read, out)) by { reveal(completed); }
    out
}


}

#[cfg(not(verus_keep_ghost))]
#[path = "receipt_reuse.rs"]
mod receipt_reuse;

#[cfg(not(verus_keep_ghost))]
type BlobBatch = receipt_reuse::Batch<RegistryBlob, Vec<(String, Vec<u8>)>>;

#[cfg(not(verus_keep_ghost))]
use crate::full::RequestGitSources;
#[cfg(not(verus_keep_ghost))]
use crate::{
    CommandSpec, ProcessResult, facts, no_symlink_parents, resolve_program, sha256,
    verified_git_binding, wire,
};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json as value};
#[cfg(not(verus_keep_ghost))]
use std::{
    cell::RefCell,
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
pub const OBSERVATION_SCHEMA: &str = "chrono-git-facts/v2";

#[cfg(not(verus_keep_ghost))]
pub struct Reader {
    bound: Option<Bound>,
    processes: RefCell<Vec<ProcessResult>>,
    request_sources: RequestGitSources,
    pub(crate) verify_registry_batches: bool,
    // Exact immutable endpoint/path -> range of an original successful process. The root,
    // tool and environment belong to this Reader's binding, never a global cache.
    blobs: RefCell<BTreeMap<(String, String), BlobReceipt>>,
    trees: RefCell<BTreeMap<String, usize>>,
    verified_oids: RefCell<BTreeSet<String>>,
}
#[cfg(not(verus_keep_ghost))]
struct CachedBlobs<'a> {
    reader: &'a Reader,
    oid: &'a str,
}

#[cfg(not(verus_keep_ghost))]
impl verified_git_binding::RegistryMembership for CachedBlobs<'_> {
    // verus-boundary 815c84de37fbe374cd5183cacfc37bbd79e2205c5f5df67f87eb76fbd8fb1fd1 Observe the exact commit and path key in this reader’s original-receipt map.
    fn contains_path(&self, path: &str) -> bool {
        self.reader
            .blobs
            .borrow()
            .contains_key(&(self.oid.into(), path.into()))
    }
}

#[cfg(not(verus_keep_ghost))]
pub use crate::checkout::git_objects::acquire_immutable_input;
#[cfg(not(verus_keep_ghost))]
pub(crate) use crate::checkout::git_objects::matches_blob_oid;
#[cfg(not(verus_keep_ghost))]
use crate::checkout::git_objects::{self, BlobObject};
#[cfg(not(verus_keep_ghost))]
// verus-boundary 385ef6708e07f2993012b26b74275285b350b4c39a03c5688afeb682abe74a17 Provide UTF-8 decoding, BlobObject parsing and native object and input digests to read_recorded_batch.
pub(crate) fn retained_batch_blob<'a>(
    stream: &'a [u8],
    wanted: &str,
    stdin_sha256: &str,
) -> Result<Option<&'a [u8]>, String> {
    git_objects::read_recorded_batch(
        stream,
        wanted,
        stdin_sha256,
        |header, width| {
            let text = std::str::from_utf8(header).map_err(|e| e.to_string())?;
            BlobObject::parse(text, width)
        },
        BlobObject::matches,
        |input| sha256(input.as_bytes()),
    )
}
/// Acquire only explicit immutable registry paths through the caller's bounded
/// Git transport. Metadata partitions requests under the same output limit.
/// The callback returns its retained process index and exact stdout bytes.
#[cfg(not(verus_keep_ghost))]
// verus-boundary a91b35a07e2c458f269deccffe57f73cbf5cb664af37ec27f03ac754390280f5 Project Git requests, UTF-8 lines, retained streams and native hash checks into registry_inputs, registry_groups, checked_show and append_group.
pub fn acquire_registry_blobs(
    oid: &str,
    paths: &[String],
    limit: usize,
    mut git: impl FnMut(&[&str], &[u8]) -> Result<(usize, Vec<u8>), String>,
    error: impl Fn(&str) -> String,
) -> Result<Vec<RegistryBlob>, String> {
    use git_objects::RegistryRead;
    let objects = git_objects::registry_inputs(
        oid,
        paths.len(),
        limit,
        || {
            verified_git_binding::registry_paths(
                paths,
                &mut crate::facts_configs::SeenSelectorText::default(),
            )
            .map_err(|failure| match failure {
                verified_git_binding::SelectorPathError::InvalidRelative(path) => {
                    format!("invalid relative path: {path:?}")
                }
                verified_git_binding::SelectorPathError::Message(message) => error(message),
            })
        },
        || {
            let input = paths
                .iter()
                .map(|path| format!("{oid}:{path}\n"))
                .collect::<String>();
            let (_, metadata) = git(&["cat-file", "--batch-check"], input.as_bytes())?;
            let decoded = std::str::from_utf8(&metadata).ok().map(|text| {
                text.strip_suffix('\n')
                    .map(|rows| rows.split('\n').collect())
            });
            git_objects::registry_metadata(decoded, paths.len(), oid.len(), BlobObject::parse)
                .map_err(|e| error(&e))
        },
    )?;
    let (_, acquired) = git_objects::registry_groups(
        objects.as_deref(),
        limit,
        paths.len(),
        (&mut git, Vec::new()),
        |(git, mut acquired), request| {
            match request {
                RegistryRead::Show(first, expected) => {
                    let path = &paths[first];
                    let (process, original) = git_objects::checked_show(
                        expected,
                        git(&["show", &format!("{oid}:{path}")], &[]),
                        BlobObject::matches,
                        &error,
                    )?;
                    acquired.push(shown_blob(path, process, original));
                }
                RegistryRead::Batch(first, end, objects) => {
                    let input = objects[first..end]
                        .iter()
                        .map(|(object, _)| format!("{}\n", object.oid))
                        .collect::<String>();
                    let (process, original) = git(&["cat-file", "--batch"], input.as_bytes())?;
                    acquired =
                        append_group(paths, end, process, &original, acquired, |i, offset| {
                            let object = &objects[i].0;
                            let header = object.header();
                            git_objects::checked_frame(
                                &original,
                                offset,
                                header.as_bytes(),
                                object.length,
                                |bytes| object.matches(bytes),
                            )
                        })
                        .map_err(&error)?;
                }
            }
            Ok((git, acquired))
        },
    )?;
    Ok(acquired)
}

/// Original binding observations when construction fails, without decoding diagnostics.
#[derive(Debug)]
#[cfg(not(verus_keep_ghost))]
pub struct OpenFailure {
    pub message: String,
    pub observation: Value,
}
#[cfg(not(verus_keep_ghost))]
struct Bound {
    root: PathBuf,
    config_path: String,
    config_bytes: Vec<u8>,
    binding: Value,
    spec: CommandSpec,
    environment: Value,
    guard: Option<crate::facts_inputs::Guard>,
    selection: Option<crate::facts_configs::Selection>,
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 5b49d2feda50e9d6d4b181b6c8429341995024006af98cad06517b2f2a8bf019 Project the named JSON string into required_binding_text and render its missing-field diagnostic.
fn text<'a>(v: &'a Value, key: &str) -> Result<&'a str, String> {
    verified_git_binding::required_binding_text(v[key].as_str(), key)
        .map_err(|missing| format!("{}{}", missing.prefix, missing.field))
}

/// Validate the new link without interpreting any historical config as v3.
#[cfg(not(verus_keep_ghost))]
pub struct BindingDeclaration<'a> {
    pub tool: &'a Value,
    pub input: Option<&'a Value>,
    guard: Option<Vec<Value>>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1116b7cd966981ef115ff78ba988a6871d2042bac96f226d1b15aac5f627332d Borrow JSON fields and selected original rows for binding_rows and admit_binding_tool. Supply the serde decoder and guard adapter to finish_binding.
pub fn declaration(config: &Value) -> Result<BindingDeclaration<'_>, String> {
    let current = crate::facts_configs::current(config);
    let schema = config["schema_version"].as_u64().unwrap_or_default();
    let link = config["facts_git"]
        .as_object()
        .map(|object| verified_git_binding::BindingLink {
            fields: object.len(),
            tool: object.get("tool").map(Value::as_str),
            input: object.get("input").map(Value::as_str),
            guard: object.contains_key("guard"),
        });
    let tools = config["tools"]
        .as_array()
        .map(|v| crate::facts_inputs::JsonBindingReferences(v));
    let inputs = config["environment"]["inputs"]
        .as_array()
        .map(|v| crate::facts_inputs::JsonBindingReferences(v));
    let (tool, input) =
        verified_git_binding::binding_rows(current, schema, link, tools.as_ref(), inputs.as_ref())?;
    let tool = &config["tools"][tool];
    let input = input.map(|index| &config["environment"]["inputs"][index]);
    let admitted = verified_git_binding::admit_binding_tool(
        schema,
        tool["program"].as_str(),
        (
            tool.get("expected_version").is_some(),
            tool["expected_version"].is_null(),
            tool["expected_version"].as_str(),
        ),
        tool["resolution"].as_str(),
        input.map(|input| {
            (
                input["location"].as_str(),
                input["presence"].as_str(),
                input["sha256"].as_str(),
            )
        }),
    );
    let guard = verified_git_binding::finish_binding(
        admitted,
        || {
            serde_json::from_value::<Vec<String>>(tool["version_argv"].clone())
                .map(|args| args.len())
                .map_err(|e| e.to_string())
        },
        || crate::facts_inputs::declaration(config),
    )?;
    Ok(BindingDeclaration { tool, input, guard })
}

#[cfg(not(verus_keep_ghost))]
impl Reader {
    pub fn legacy() -> Self {
        Self {
            bound: None,
            processes: RefCell::new(vec![]),
            request_sources: RequestGitSources::default(),
            verify_registry_batches: false,
            blobs: RefCell::new(BTreeMap::new()),
            trees: RefCell::new(BTreeMap::new()),
            verified_oids: RefCell::new(BTreeSet::new()),
        }
    }
    pub fn for_config(root: &Path, config: &str) -> Result<Self, String> {
        Self::open(root, config, None, None, None, false)
    }
    /// Only source protection can observe a historical coordinator's local index.
    pub(crate) fn for_source_protection(root: &Path, config: &str) -> Result<Self, String> {
        Self::open(root, config, None, None, None, true)
    }
    pub fn for_config_observed(root: &Path, config: &str) -> Result<Self, OpenFailure> {
        let mut observation = Value::Null;
        Self::open(root, config, None, None, Some(&mut observation), false).map_err(|message| {
            OpenFailure {
                message,
                observation,
            }
        })
    }
    // verus-boundary 59e47961ddae362f868ded512a30753b1c1a399a403d952b09bedeb63e9eb0fe Supply wire validation and the same request's fields to validated_request.
    pub fn for_request(req: &wire::Request) -> Result<Self, String> {
        verified_git_binding::validated_request(req.validate(), || {
            Self::from_observations(
                &req.candidate.root,
                &req.config_path,
                &req.candidate.commit,
                &req.observations,
            )
        })
    }
    // verus-boundary e35619af34fc49f5f760bf7e557282a1beee015fce6828658051eceaacf19bd0 Project JSON, binding presence, native source indexes and candidate reads into request_sources and checked_reader.
    pub fn from_observations(
        root: &Path,
        config: &str,
        candidate: &str,
        observations: &Value,
    ) -> Result<Self, String> {
        let opened = Self::open(
            root,
            config,
            Some(&observations["environment"]),
            Some(&observations["git_facts"]),
            None,
            false,
        );
        let plan = verified_git_binding::request_sources(
            observations["git_process_encoding"].as_str(),
            crate::full::REQUEST_GIT_PROCESS,
            opened.as_ref().is_ok_and(Self::is_bound),
            observations["verified_registry_batches"].as_bool(),
            observations["git_environment_from_request"].as_bool(),
        );
        verified_git_binding::checked_reader(
            opened,
            plan,
            |mut reader, batches, environment| {
                reader.verify_registry_batches = batches;
                reader.request_sources =
                    RequestGitSources::new(&observations["git_facts"], environment);
                reader
            },
            |reader| reader.verify_config(root, candidate),
        )
    }
    fn open(
        root: &Path,
        config: &str,
        observed_env: Option<&Value>,
        prior: Option<&Value>,
        opening_observation: Option<&mut Value>,
        source_protection: bool,
    ) -> Result<Self, String> {
        let result = (|| {
            let (config_path, bytes, cfg, selection) =
                crate::facts_configs::read_local(root, config)?;
            if verified_git_binding::historical_source_root(
                source_protection,
                cfg["schema_version"].as_u64(),
                cfg.get("schema").is_some(),
            ) {
                return Ok(Self::legacy());
            }
            crate::facts_configs::validate_local(config, &config_path, &cfg)?;
            let BindingDeclaration { tool, input, guard } = declaration(&cfg)?;
            let credentials = if cfg["schema_version"] == 5 {
                crate::prepared::credential_environment(&cfg)?
            } else {
                Default::default()
            };
            let mut inherited = BTreeMap::<String, Option<String>>::new();
            let mut effective = BTreeMap::<String, String>::new();
            for key in cfg["environment"]["inherit"]
                .as_array()
                .ok_or("environment.inherit")?
            {
                let key = key.as_str().ok_or("environment key")?;
                let val = if credentials.contains(key) {
                    None
                } else if let Some(env) = observed_env {
                    serde_json::from_value(
                        env["inherited"]
                            .get(key)
                            .ok_or("missing inherited observation")?
                            .clone(),
                    )
                    .map_err(|e| e.to_string())?
                } else {
                    match std::env::var(key) {
                        Ok(v) => Some(v),
                        Err(std::env::VarError::NotPresent) => None,
                        Err(_) => return Err(format!("non UTF-8 inherited variable {key}")),
                    }
                };
                if inherited.insert(key.into(), val.clone()).is_some() {
                    return Err("duplicate inherited variable".into());
                }
                if let Some(v) = val {
                    effective.insert(key.into(), v);
                }
            }
            for (k, v) in cfg["environment"]["values"]
                .as_object()
                .ok_or("environment.values")?
            {
                effective.insert(k.clone(), v.as_str().ok_or("environment value")?.into());
            }
            let mut environment = value!({"inherited":inherited,"effective":effective});
            if cfg["schema_version"] == 5 {
                environment["omitted_credentials"] = value!(credentials);
            }
            if observed_env.is_some_and(|v| *v != environment) {
                return Err("Git facts environment observation mismatch".into());
            }
            // These variables redirect the selected checkout. Reject rather than silently discard declarations.
            for key in ["GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE"] {
                if effective.contains_key(key) {
                    return Err(format!("Git facts environment redirects checkout: {key}"));
                }
            }
            let program = text(tool, "program")?;
            if !program.contains('/') && !effective.contains_key("PATH") {
                return Err("facts_git requires declared PATH for tool resolution".into());
            }
            let path = resolve_program(
                root,
                program,
                Some(effective.get("PATH").map(String::as_str).unwrap_or("")),
            )?;
            let location = match input {
                Some(input) => {
                    let location = Path::new(text(input, "location")?);
                    if location.is_absolute() {
                        location.to_path_buf()
                    } else {
                        no_symlink_parents(root, location.to_str().ok_or("input UTF-8")?)?
                    }
                }
                None => path.clone(),
            };
            if fs::canonicalize(&location).map_err(|e| e.to_string())?
                != fs::canonicalize(&path).map_err(|e| e.to_string())?
            {
                return Err(
                    "facts_git input location does not identify selected executable".into(),
                );
            }
            let hash = prior
                .map(|original| {
                    original["binding"]["sha256"]
                        .as_str()
                        .filter(|s| wire::is_digest(s))
                        .ok_or("missing/mismatched request Git facts binding")
                })
                .transpose()?;
            let timeout = cfg["protocol"]["timeout_seconds"]
                .as_u64()
                .filter(|n| *n > 0)
                .ok_or("invalid facts timeout")?;
            let limit = cfg["protocol"]["stdout_limit_bytes"]
                .as_u64()
                .filter(|n| *n > 0 && *n <= 64 * 1024 * 1024)
                .ok_or("invalid facts output bound")? as usize;
            let binding = value!({"tool":tool["id"],"input":input.map(|v| &v["id"]),"location":location,
                "program":program,"path":path,"sha256":hash,"version_argv":tool["version_argv"]});
            let spec = CommandSpec {
                program: path.to_str().ok_or("tool UTF-8")?.into(),
                args: vec![],
                env: effective,
                timeout_seconds: timeout,
                output_limit_bytes: limit,
            };
            let canonical_root = fs::canonicalize(root).map_err(|e| e.to_string())?;
            let guard = crate::facts_inputs::Guard::from_declaration(&canonical_root, guard)?;
            let mut reader = Self {
                bound: Some(Bound {
                    root: canonical_root,
                    config_path,
                    config_bytes: bytes,
                    binding,
                    spec,
                    environment,
                    guard,
                    selection,
                }),
                processes: RefCell::new(vec![]),
                request_sources: RequestGitSources::default(),
                verify_registry_batches: false,
                blobs: RefCell::new(BTreeMap::new()),
                trees: RefCell::new(BTreeMap::new()),
                verified_oids: RefCell::new(BTreeSet::new()),
            };
            if let Some(prior) = prior {
                if prior["schema"] != OBSERVATION_SCHEMA {
                    return Err(reader.error(
                        "unsupported request Git facts schema (requires chrono-git-facts/v2)",
                    ));
                }
                let current = reader.observation();
                for key in [
                    "config_path",
                    "config_sha256",
                    "binding",
                    "environment",
                    "inputs",
                    "selection",
                ] {
                    if prior.get(key) != current.get(key) {
                        return Err(
                            reader.error(&format!("missing/mismatched request Git facts {key}"))
                        );
                    }
                }
            }
            let argv: Vec<String> =
                serde_json::from_value(tool["version_argv"].clone()).map_err(|e| e.to_string())?;
            let result = reader.invoke(root, argv, &[], false);
            if let Some(first) = reader.processes.borrow().first() {
                reader.bound.as_mut().expect("bound Git reader").binding["sha256"] =
                    value!(first.sha256);
            }
            if let Some(observation) = opening_observation {
                *observation = reader.observation();
            }
            let bytes = result?;
            let version = std::str::from_utf8(&bytes)
                .map_err(|_| reader.error("non UTF-8 version"))?
                .trim_end();
            crate::tool_version::check(tool, "facts_git", version)
                .map_err(|error| reader.error(&error))?;
            Ok(reader)
        })();
        result.map_err(|e: String| {
            if e.starts_with("E_GIT_FACTS:") {
                e
            } else {
                format!("E_GIT_FACTS: {e}")
            }
        })
    }
    /// V2 uses explicitly encoded lossless process streams. Request-bound readers
    /// require v2 before invoking Git; v1 inline observations are historical data.
    pub fn observation(&self) -> Value {
        match &self.bound {
            None => Value::Null,
            Some(b) => {
                let processes: Vec<_> = self
                    .processes
                    .borrow()
                    .iter()
                    .map(|process| {
                        let mut receipt = crate::full::compact_process(&value!(process))
                            .expect("process engine preserves original stream identities");
                        self.request_sources.share(&mut receipt);
                        receipt
                    })
                    .collect();
                let mut observed = value!({"schema":OBSERVATION_SCHEMA,"config_path":b.config_path,
                "config_sha256":sha256(&b.config_bytes),"binding":b.binding,"environment":b.environment,
                "processes":processes,"input_closure_complete":false});
                if let Some(guard) = &b.guard {
                    observed["inputs"] = guard.observation.clone();
                }
                if let Some(selection) = &b.selection {
                    observed["selection"] = selection.observation.clone();
                }
                observed
            }
        }
    }
    // verus-boundary b3a2b3fc784901388961f71161a4d0830acbf6a447e3711cc08e789518804010 Expose only the presence of the native Git binding to request_sources and bound_read.
    pub fn is_bound(&self) -> bool {
        self.bound.is_some()
    }
    pub fn record(&self, response: &mut wire::Response) {
        if self.bound.is_some() {
            response
                .outputs
                .insert("git_facts".into(), self.observation());
        }
    }
    fn error(&self, message: &str) -> String {
        format!(
            "E_GIT_FACTS: {}",
            value!({"message":message,"observation":self.observation()})
        )
    }
    // verus-boundary 69123996d4474f1d1a6cac3be8d87f6eb52cfd43c6f2d1ac8cfbb240f3cb7ac8 Bind the native files, executable_unchanged observations and input guard to verify_live_binding.
    fn unchanged(&self, check_executable_bytes: bool) -> Result<(), String> {
        let binding = self
            .bound
            .as_ref()
            .map(|b| verified_git_binding::LiveBinding {
                selector: b
                    .selection
                    .as_ref()
                    .map(|s| (s.path.as_str(), s.bytes.as_slice())),
                config: (b.config_path.as_str(), b.config_bytes.as_slice()),
                read: move |path: &str| {
                    fs::read(no_symlink_parents(&b.root, path)?).map_err(|e| e.to_string())
                },
                executable: move |check_bytes| {
                    let path = resolve_program(
                        &b.root,
                        text(&b.binding, "program")?,
                        Some(b.spec.env.get("PATH").map(String::as_str).unwrap_or("")),
                    )?;
                    receipt_reuse::executable_unchanged(
                        path == Path::new(&b.spec.program),
                        check_bytes,
                        || {
                            let actual = sha256(&fs::read(&path).map_err(|e| e.to_string())?);
                            let expected = b.binding["sha256"]
                                .as_str()
                                .map(str::to_owned)
                                .unwrap_or_else(|| self.processes.borrow()[0].sha256.clone());
                            Ok::<_, String>(actual == expected)
                        },
                        || {
                            Ok(fs::canonicalize(text(&b.binding, "location")?)
                                .map_err(|e| e.to_string())?
                                == fs::canonicalize(&path).map_err(|e| e.to_string())?)
                        },
                    )
                },
                guard: b.guard.as_ref().map(|g| move || g.unchanged(&b.root)),
            });
        verified_git_binding::verify_live_binding(binding, check_executable_bytes)
    }
    /// Resolved registry or snapshot paths in an already verified immutable
    /// commit retain framing, guards and original process receipts.
    // verus-boundary 8fe057f7c776acd5f722a50363811b07268b5129e8f28cd9042dd4639a6b3699 Supply acquired Git originals and same-commit receipt reads to index_acquired and complete_acquired.
    pub(crate) fn immutable_blobs(
        &self,
        root: &Path,
        oid: &str,
        paths: &[String],
    ) -> Result<Vec<(String, Vec<u8>)>, String> {
        match self.acquire_blob_batch(root, oid, paths, true)? {
            receipt_reuse::Batch::Cached(rows) => Ok(rows),
            receipt_reuse::Batch::Acquired(blobs) => {
                complete_acquired(paths, index_acquired(blobs), |path| {
                    self.blob_with_reuse(root, oid, path)
                })
            }
        }
    }
    // verus-boundary b81c2aaa3e779c4e17915364bd31aaad7baf7933a67fa4d412702ff5989e716e Prefetch retains the original process entries without copying cached stdout ranges.
    fn acquire_missing_blobs(
        &self,
        root: &Path,
        oid: &str,
        paths: &[String],
    ) -> Result<BlobBatch, String> {
        self.acquire_blob_batch(root, oid, paths, false)
    }
    /// For ordered, entirely cached requests, check the binding before and
    /// after the whole in-memory copy. Prefetch never needs output rows.
    // verus-boundary 40682fefe95914b450d0e5cb47f5df92f121f6b1723b2a1c00a84b32ddc1d9a6 Supply native root, binding, cache and Git callbacks to guarded, missing_blob_paths, acquire_selected and finish_batch. Bind each receipt to the same reader, commit and path.
    fn acquire_blob_batch(
        &self,
        root: &Path,
        oid: &str,
        paths: &[String],
        ordered: bool,
    ) -> Result<BlobBatch, String> {
        receipt_reuse::guarded(
            || {
                receipt_reuse::check_binding(self.check_root(root), || {
                    self.unchanged(true).map_err(|e| self.error(&e))
                })
            },
            || {
                let pending = verified_git_binding::missing_blob_paths(
                    paths,
                    &CachedBlobs { reader: self, oid },
                    &mut crate::facts_configs::SeenSelectorText::default(),
                )
                .map_err(|invalid| format!("invalid relative path: {invalid:?}"))?;
                let missing = pending.len();
                let acquired = verified_git_binding::acquire_selected(
                    Ok(pending),
                    self.bound.as_ref().map(|b| b.spec.output_limit_bytes),
                    |paths, limit| {
                        acquire_registry_blobs(
                            oid,
                            &paths,
                            limit,
                            |args, input| {
                                let bytes = self.git_input(root, args, input, false)?;
                                Ok((
                                    receipt_reuse::last_process(self.processes.borrow().len())
                                        .map_err(|e| self.error(e))?,
                                    bytes,
                                ))
                            },
                            |message| self.error(message),
                        )
                    },
                    |_, blob| {
                        self.blobs
                            .borrow_mut()
                            .insert((oid.into(), blob.path.clone()), blob.receipt.clone());
                    },
                )?;
                receipt_reuse::finish_batch(
                    ordered,
                    self.can_reuse_oid(oid),
                    paths.len(),
                    missing,
                    acquired,
                    || {
                        let receipts = self.blobs.borrow();
                        complete_acquired(paths, BTreeMap::new(), |path| {
                            let receipt = receipts
                                .get(&(oid.into(), path.clone()))
                                .ok_or_else(|| self.error("missing original Git blob receipt"))?;
                            self.copy_receipt(receipt)
                        })
                    },
                )
            },
            || self.check_root(root),
            || self.unchanged(true).map_err(|e| self.error(&e)),
        )
    }
    /// Keep source bytes out of the judge request when the checkout cannot
    /// supply a large fixed blob. Git writes its unfiltered object into a
    /// private directory, and the normal snapshot writer checks and owns it.
    pub(crate) fn acquire_snapshot_blobs(
        &self,
        root: &Path,
        commit: &str,
        tree: &facts::Tree,
        missing: &[String],
        mut remaining: u64,
        bytes: &mut BTreeMap<String, Vec<u8>>,
    ) -> Result<(), String> {
        let pending: Vec<_> = missing
            .iter()
            .filter(|path| {
                !self
                    .blobs
                    .borrow()
                    .contains_key(&(commit.into(), (*path).clone()))
            })
            .collect();
        if pending.is_empty() {
            return self
                .acquire_missing_blobs(root, commit, missing)
                .map(|_| ());
        }
        let object_for = |path: &String| {
            tree.get(&facts::TreePath::from_text(path))
                .ok_or_else(|| self.error("missing fixed snapshot tree entry"))
        };
        let limit = self
            .bound
            .as_ref()
            .ok_or("missing binding")?
            .spec
            .output_limit_bytes;
        // Tiny Git limits can still read small objects directly with show.
        // The longest supported batch metadata row is 91 bytes.
        if limit < 91 {
            return self
                .acquire_missing_blobs(root, commit, missing)
                .map(|_| ());
        }
        let mut objects = Vec::new();
        for group in pending.chunks(limit / 91) {
            let mut input = String::new();
            for path in group {
                input.push_str(&object_for(path)?.oid);
                input.push('\n');
            }
            let raw = self.git_input(
                root,
                &["cat-file", "--batch-check"],
                input.as_bytes(),
                false,
            )?;
            let metadata = std::str::from_utf8(&raw).map_err(|e| self.error(&e.to_string()))?;
            let metadata = metadata
                .strip_suffix('\n')
                .ok_or_else(|| self.error("invalid snapshot object metadata terminator"))?;
            let previous = objects.len();
            for row in metadata.split('\n') {
                objects.push(BlobObject::parse(row, commit.len()).map_err(|e| self.error(&e))?);
            }
            if objects.len() - previous != group.len() {
                return Err(self.error("invalid snapshot object metadata count"));
            }
        }
        // Small objects share one Git batch. Cap their aggregate source data
        // so a large deletion of many small files stays bounded as well.
        let mut inline_bytes = 64 * 1024;
        let mut inline = Vec::new();
        let mut external = Vec::new();
        for (path, object) in pending.into_iter().zip(objects) {
            let entry = object_for(path)?;
            let (next, budget) = git_objects::snapshot_allocation(
                object.length,
                limit,
                &object.oid,
                &entry.oid,
                remaining,
                inline_bytes,
            )
            .map_err(|e| self.error(e))?;
            remaining = next;
            if let Some(left) = budget {
                inline_bytes = left;
                inline.push(path.clone());
            } else {
                external.push((path, entry, object.length));
            }
        }
        self.acquire_missing_blobs(root, commit, &inline)?;
        if external.is_empty() {
            return Ok(());
        }
        let scratch = tempfile::tempdir().map_err(|e| self.error(&e.to_string()))?;
        let directory = scratch
            .path()
            .to_str()
            .ok_or("snapshot scratch path UTF-8")?;
        let git_dir = self.git(root, &["rev-parse", "--absolute-git-dir"])?;
        let git_dir = std::str::from_utf8(&git_dir)
            .map_err(|e| self.error(&e.to_string()))?
            .strip_suffix('\n')
            .ok_or("invalid absolute Git directory")?;
        if !Path::new(git_dir).is_absolute() {
            return Err(self.error("invalid absolute Git directory"));
        }
        for (path, entry, length) in external {
            let name = self.git(
                root,
                &[
                    "-C",
                    directory,
                    "--git-dir",
                    git_dir,
                    "unpack-file",
                    &entry.oid,
                ],
            )?;
            let name = std::str::from_utf8(&name)
                .ok()
                .and_then(|s| s.strip_suffix('\n'))
                .filter(|s| {
                    s.strip_prefix(".merge_file_").is_some_and(|suffix| {
                        !suffix.is_empty() && suffix.bytes().all(|b| b.is_ascii_alphanumeric())
                    })
                })
                .ok_or_else(|| self.error("invalid Git unpack-file output"))?;
            let raw = facts::file_blob(scratch.path(), name, &entry.oid, length as u64)
                .filter(|raw| raw.len() == length)
                .ok_or_else(|| {
                    self.error("unpacked snapshot blob differs from fixed tree or length")
                })?;
            fs::remove_file(scratch.path().join(name)).map_err(|e| self.error(&e.to_string()))?;
            bytes.insert(path.clone(), raw);
        }
        Ok(())
    }
    // verus-boundary 23611cdf3ea1f779c53ec9ba0c8cd91d08859e8680ca50b33b96f3bf6d25ed5f Project bound paths and bytes into verify_fixed_config and supply native Git reads and diagnostic observations.
    pub fn verify_config(&self, root: &Path, candidate: &str) -> Result<(), String> {
        let binding = self.bound.as_ref().map(|bound| {
            let selector = bound
                .selection
                .as_ref()
                .map(|file| (file.path.as_str(), file.bytes.as_slice()));
            let config = (bound.config_path.as_str(), bound.config_bytes.as_slice());
            (selector, config)
        });
        verified_git_binding::verify_fixed_config(
            candidate,
            binding,
            |oid, path| self.blob(root, oid, path),
            |message| self.error(message),
        )
    }
    // verus-boundary f25fa880248c3a2a1ca8eaa8a33d289e6af33e87aa028af4aaf030f4f10b8184 Project the native selector and render the target selected by registry_path.
    pub(crate) fn registry_target(
        &self,
        entry: &str,
    ) -> Option<crate::facts_configs::RegistryTarget<'_>> {
        let selection = self
            .bound
            .as_ref()
            .and_then(|b| b.selection.as_ref())
            .map(|s| (s.path.as_str(), s.registry_path.as_str()));
        git_objects::registry_path(entry, selection).map(|path| {
            crate::facts_configs::RegistryTarget {
                path,
                platform: None,
            }
        })
    }
    // verus-boundary d64492305c2e5cd8680bb003a01baada6d7c11d6cc352e2e98152945a90b25d4 Supply legacy and observed Git transports to bound_read.
    pub fn git(&self, root: &Path, args: &[&str]) -> Result<Vec<u8>, String> {
        git_objects::bound_read(
            self.is_bound(),
            || facts::git(root, args),
            || self.git_input(root, args, &[], false),
        )
    }
    // verus-boundary 90d45dfb18e1ab2577f5677bd9407bd04594f7c6e4a5b2c1761a7c17e306deb4 Supply literal-path legacy and observed transports to bound_read.
    pub(crate) fn literal_inventory(&self, root: &Path, args: &[&str]) -> Result<Vec<u8>, String> {
        git_objects::bound_read(
            self.is_bound(),
            || facts::git_inventory(root, args, true),
            || self.git_input(root, args, &[], true),
        )
    }
    /// Only an exact successful batch response proves absence. Process errors,
    /// wrong types and malformed responses are never converted to missing history.
    // verus-boundary e1749fde25d5e59f71d69d77e146f399fc59f9fa977198f2b6eb65918931e08a Render the Git query and exact commit_response alternatives and attach native process diagnostics.
    pub fn commit_available(&self, root: &Path, oid: &str) -> Result<bool, String> {
        facts::full_oid(oid)?;
        let bytes = self.git_input(
            root,
            &["cat-file", "--batch-check=%(objectname) %(objecttype)"],
            format!("{oid}\n").as_bytes(),
            false,
        )?;
        git_objects::commit_response(
            &bytes,
            format!("{oid} commit\n").as_bytes(),
            format!("{oid} missing\n").as_bytes(),
        )
        .map_err(|e| self.error(e))
    }
    fn git_input(
        &self,
        root: &Path,
        args: &[&str],
        input: &[u8],
        literal_inventory: bool,
    ) -> Result<Vec<u8>, String> {
        let bound = self.bound.as_ref().ok_or("missing binding")?;
        let argv = [
            "--no-optional-locks",
            "--no-replace-objects",
            "-C",
            bound.root.to_str().ok_or("root UTF-8")?,
        ]
        .into_iter()
        .chain(args.iter().copied())
        .map(str::to_string)
        .collect();
        self.invoke(root, argv, input, literal_inventory)
    }
}
