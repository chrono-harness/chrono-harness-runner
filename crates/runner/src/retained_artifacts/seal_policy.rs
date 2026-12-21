//! Decisions before admitting an entry into a sealed tree.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use super::SealError;
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};

verus! {

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Serialize, Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct Entry {
    pub path: String,
    pub identity: String,
    pub stamp: String,
    pub bytes: u64,
    pub directory: bool,
    #[cfg_attr(not(verus_keep_ghost), serde(default))]
    pub allocated_bytes: Option<u64>,
}
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Serialize, Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct Cursor {
    pub entry: Entry,
    pub offset: usize,
    pub children: Option<Vec<String>>,
}
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Default, Serialize, Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct Manifest {
    pub entries: Vec<Entry>,
    pub pending: Vec<Cursor>,
    pub sealed: bool,
    pub bytes: u64,
}


pub fn entry_bytes(directory: bool, file: bool, symlink: bool, len: u64) -> (size: Option<u64>)
    ensures
        size.is_some() == (directory || file || symlink),
        size.is_some() ==> size.unwrap() == if directory { 0u64 } else { len },
{
    if directory { Some(0) } else if file || symlink { Some(len) } else { None }
}

pub enum Child { Skip, Full, Observe }

pub fn directory_slot(names: usize, limit: usize) -> (fits: bool)
    ensures fits == (names < limit),
{
    names < limit
}

/// Commit the byte total and cursor together only when the sum fits.
pub fn account_child(total: &mut u64, offset: &mut usize, next: usize, bytes: u64)
    -> (result: Result<(), String>)
    ensures
        if *old(total) as int + bytes <= u64::MAX {
            result is Ok && *final(total) == *old(total) as int + bytes && *final(offset) == next
        } else {
            result is Err && result->Err_0@ == "tree byte overflow"@
                && *final(total) == *old(total) && *final(offset) == *old(offset)
        },
{
    match total.checked_add(bytes) {
        Some(sum) => {
            *total = sum;
            *offset = next;
            Ok(())
        },
        None => Err("tree byte overflow".to_string()),
    }
}

pub fn child(name: &str, entries: usize, limit: usize) -> (action: Child)
    ensures
        (action is Skip) == (name@ == "."@ || name@ == ".."@),
        (action is Full) == (name@ != "."@ && name@ != ".."@ && entries >= limit),
        (action is Observe) == (name@ != "."@ && name@ != ".."@ && entries < limit),
{
    if name == "." || name == ".." { Child::Skip }
    else if entries >= limit { Child::Full }
    else { Child::Observe }
}


/// Keep the observed entry on the cursor stack as well as in the ordered manifest.
fn duplicate(entry: &Entry) -> (copy: Entry)
    ensures copy == *entry,
{
    Entry {
        path: entry.path.clone(), identity: entry.identity.clone(), stamp: entry.stamp.clone(),
        bytes: entry.bytes, directory: entry.directory, allocated_bytes: entry.allocated_bytes,
    }
}

pub open spec fn pushed(pending: Seq<Cursor>, entry: Entry) -> Seq<Cursor> {
    if entry.directory {
        pending.push(Cursor {entry, offset:0, children:None})
    } else { pending }
}

fn record(entries: &mut Vec<Entry>, pending: &mut Vec<Cursor>, entry: Entry)
    ensures final(entries)@ == old(entries)@.push(entry),
        final(pending)@ == pushed(old(pending)@,entry),
{
    if entry.directory {
        pending.push(Cursor { entry:duplicate(&entry), offset:0, children:None });
    }
    entries.push(entry);
}

pub(crate) fn validate_observed(entry:&Entry, current:Result<Entry,String>, batch:bool)
    -> (out:Result<(),String>)
    ensures match current {
        Err(e) => out == Err::<(),String>(e),
        Ok(now) => {
            let id = vstd::utf8::encode_utf8(entry.identity@);
            let stamp = vstd::utf8::encode_utf8(entry.stamp@);
            let seen = vstd::utf8::encode_utf8(now.stamp@);
            &&& out.is_ok() == (id == vstd::utf8::encode_utf8(now.identity@) && (entry.directory
                || stamp == seen || (batch && super::regular_file(id) && super::same_data(stamp,seen))))
            &&& out is Err ==> out->Err_0@ == "sealed descendant identity/content changed; preserve replacement"@
        },
    },
{
    let observed = current?;
    if !super::sealed_member_matches(entry.identity.as_str().as_bytes(),observed.identity.as_str().as_bytes(),
        entry.directory,entry.stamp.as_str().as_bytes(),observed.stamp.as_str().as_bytes(),batch) {
        return Err("sealed descendant identity/content changed; preserve replacement".to_string());
    }
    Ok(())
}

pub(crate) fn allocation(blocks:u64) -> (out:Option<u64>)
    ensures if blocks * 512 > u64::MAX { out is None }
        else { out == Some((blocks * 512) as u64) },
{
    blocks.checked_mul(512)
}

pub(crate) fn observed_bytes(directory:bool,file:bool,link:bool,length:u64) -> (out:Result<u64,String>)
    ensures if directory { out == Ok::<u64,String>(0) }
        else if file || link { out == Ok::<u64,String>(length) }
        else { out is Err && out->Err_0@ == "special tree entry; preserve original"@ },
{
    match entry_bytes(directory,file,link,length) {
        Some(bytes) => Ok(bytes),
        None => Err("special tree entry; preserve original".to_string()),
    }
}

/// Names returned in order by this directory handle.
#[verifier::prophetic]
pub open spec fn enumerated<S,T,N,D>(start:S, end:S, names:Seq<String>, next:N, decode:D) -> bool
    where N: Fn(S) -> (S,Option<T>), D: Fn(T) -> Result<String,String>,
    decreases names.len(),
{
    if names.len() == 0 { start == end }
    else {
        exists|previous:S, item:T| #[trigger] next.ensures((previous,),(end,Some(item)))
            && decode.ensures((item,),Ok(names.last()))
            && enumerated(start,previous,names.drop_last(),next,decode)
    }
}

/// Check the slot before decoding a directory item, even an unreadable one.
pub(crate) fn snapshot<S,T,N,D>(start:S, limit:usize, next:N, decode:D)
    -> (out:Result<Vec<String>,SealError>)
    where N: Fn(S) -> (S,Option<T>), D: Fn(T) -> Result<String,String>,
    requires forall|s:S| next.requires((s,)), forall|item:T| decode.requires((item,)),
    ensures match out {
        Ok(names) => names.len() <= limit && exists|before:S, end:S|
            #[trigger] next.ensures((before,),(end,None))
            && enumerated(start,before,names@,next,decode),
        Err(e) => exists|before:S, end:S, names:Seq<String>, item:T|
            #[trigger] next.ensures((before,),(end,Some(item)))
            && #[trigger] enumerated(start,before,names,next,decode)
            && if names.len() == limit { e is DirectoryCapacity }
                else { names.len() < limit && e is Observation && decode.ensures((item,),Err(e->Observation_0)) },
    },
{
    let mut state = start;
    let mut names = Vec::new();
    loop
        invariant names.len() <= limit, enumerated(start,state,names@,next,decode),
            forall|s:S| next.requires((s,)), forall|item:T| decode.requires((item,)),
        decreases limit - names.len(),
    {
        let read = next(state);
        assert(next.ensures((state,),read));
        let Some(item) = read.1 else { return Ok(names); };
        if !directory_slot(names.len(),limit) { return Err(SealError::DirectoryCapacity); }
        let decoded = decode(item);
        assert(decode.ensures((item,),decoded));
        match decoded {
            Err(e) => return Err(SealError::Observation(e)),
            Ok(name) => {
                let ghost previous = names@;
                names.push(name);
                assert(enumerated(start,read.0,names@,next,decode)) by {
                    reveal_with_fuel(enumerated,2);
                    assert(names@.drop_last() =~= previous);
                    assert(next.ensures((state,),(read.0,Some(item))));
                    assert(decode.ensures((item,),Ok(names@.last())));
                }
            }
        }
        state = read.0;
    }
}

pub open spec fn unchanged(entry: Entry, current: Entry) -> bool {
    entry.identity@ == current.identity@ && entry.stamp@ == current.stamp@
}

#[verifier::prophetic]
pub open spec fn prepared<F>(before:Cursor, current:Result<Entry,String>, limit:usize,
    load:F, after:Cursor, result:Result<(),SealError>) -> bool
    where F: FnOnce(&String,usize) -> Result<Vec<String>,SealError>,
{
    &&& before.entry == after.entry && before.offset == after.offset
    &&& result.is_err() ==> after == before
    &&& match current {
        Err(e) => result == Err::<(),SealError>(SealError::Observation(e)),
        Ok(now) => if !unchanged(before.entry,now) {
            result is Err && result->Err_0 is Observation
                && result->Err_0->Observation_0@ == "tree changed while sealing identities; preserve original"@
        } else if before.children is Some {
            result is Ok && after == before
        } else {
            match result {
                Err(e) => load.ensures((&before.entry.path,limit),Err(e)),
                Ok(()) => after.children is Some
                    && load.ensures((&before.entry.path,limit),Ok(after.children->Some_0)),
            }
        },
    }
}

pub(crate) fn prepare<F>(cursor: &mut Cursor, current:Result<Entry,String>, limit:usize, load:F)
    -> (result:Result<(),SealError>)
    where F: FnOnce(&String,usize) -> Result<Vec<String>,SealError>,
    requires current is Ok && unchanged(old(cursor).entry,current->Ok_0) && old(cursor).children is None
        ==> load.requires((&old(cursor).entry.path,limit)),
    ensures prepared(*old(cursor),current,limit,load,*final(cursor),result),
{
    let now = match current { Ok(e) => e, Err(e) => return Err(SealError::Observation(e)) };
    if now.identity.as_str() != cursor.entry.identity.as_str()
        || now.stamp.as_str() != cursor.entry.stamp.as_str() {
        return Err(SealError::Observation("tree changed while sealing identities; preserve original".to_string()));
    }
    if cursor.children.is_none() {
        cursor.children = Some(load(&cursor.entry.path,limit)?);
    }
    Ok(())
}

pub enum Visit { End, Skip, Add(Entry) }

pub open spec fn has_name(cursor:Cursor) -> bool {
    cursor.children is Some && cursor.offset < cursor.children->Some_0.len()
}

#[verifier::prophetic]
pub open spec fn visited<F>(before:Cursor, total:u64, count:usize, limit:usize, inspect:F,
    after:Cursor, bytes:u64, out:Result<Visit,SealError>) -> bool
    where F: FnOnce(&String,&String) -> Result<Entry,String>,
{
    &&& after.entry == before.entry && after.children == before.children
    &&& out is Err ==> (after == before && bytes == total)
    &&& if !has_name(before) {
        out == Ok::<Visit,SealError>(Visit::End) && after == before && bytes == total
    } else {
        let name = before.children->Some_0@[before.offset as int];
        if name@ == "."@ || name@ == ".."@ {
            out == Ok::<Visit,SealError>(Visit::Skip) && after.offset == before.offset + 1 && bytes == total
        } else if count >= limit {
            out == Err::<Visit,SealError>(SealError::TreeCapacity)
        } else {
            exists|value:Result<Entry,String>| #[trigger] inspect.ensures((&before.entry.path,&name),value)
                && match value {
                    Err(e) => out == Err::<Visit,SealError>(SealError::Observation(e)),
                    Ok(entry) => if total + entry.bytes > u64::MAX {
                        out is Err && out->Err_0 is Observation
                            && out->Err_0->Observation_0@ == "tree byte overflow"@
                    } else {
                        out == Ok::<Visit,SealError>(Visit::Add(entry))
                            && bytes == total + entry.bytes && after.offset == before.offset + 1
                    },
                }
        }
    }
}

pub(crate) fn visit<F>(cursor:&mut Cursor, total:&mut u64, count:usize, limit:usize, inspect:F)
    -> (out:Result<Visit,SealError>)
    where F: FnOnce(&String,&String) -> Result<Entry,String>,
    requires forall|p:&String, n:&String| inspect.requires((p,n)),
    ensures visited(*old(cursor),*old(total),count,limit,inspect,*final(cursor),*final(total),out),
{
    let Some(names) = &cursor.children else { return Ok(Visit::End); };
    if cursor.offset >= names.len() { return Ok(Visit::End); }
    let name = &names[cursor.offset];
    let next = cursor.offset + 1;
    match child(name.as_str(),count,limit) {
        Child::Skip => {
            cursor.offset = next;
            Ok(Visit::Skip)
        }
        Child::Full => Err(SealError::TreeCapacity),
        Child::Observe => {
            let read = inspect(&cursor.entry.path,name);
            assert(inspect.ensures((&cursor.entry.path,name),read));
            let entry = match read {
                Ok(entry) => entry,
                Err(e) => return Err(SealError::Observation(e)),
            };
            match account_child(total,&mut cursor.offset,next,entry.bytes) {
                Ok(()) => Ok(Visit::Add(entry)),
                Err(e) => Err(SealError::Observation(e)),
            }
        }
    }
}

pub open spec fn recorded(before: Manifest, after: Manifest, entry:Entry) -> bool {
    &&& after.entries@ == before.entries@.push(entry)
    &&& after.pending@ == pushed(before.pending@,entry)
    &&& after.sealed == !entry.directory
    &&& after.bytes == entry.bytes
}

/// A committed snapshot survives failure to inspect the selected child.
pub open spec fn applied(before:Manifest, after:Manifest, cursor:Cursor,
    selected:Result<Visit,SealError>, out:Result<(),SealError>) -> bool {
    let rest = before.pending@.drop_last();
    match selected {
        Err(e) => out == Err::<(),SealError>(e) && !after.sealed
            && after.entries == before.entries && after.pending@ == rest.push(cursor),
        Ok(Visit::End) => out is Ok && after.pending@ == rest
            && after.entries == before.entries && after.sealed == (rest.len() == 0),
        Ok(Visit::Skip) => out is Ok && after.pending@ == rest.push(cursor)
            && after.entries == before.entries && !after.sealed,
        Ok(Visit::Add(entry)) => out is Ok && !after.sealed
            && after.entries@ == before.entries@.push(entry)
            && after.pending@ == pushed(rest.push(cursor),entry),
    }
}

#[verifier::prophetic]
pub open spec fn continued<L,F>(before: Manifest, after: Manifest, current: Result<Entry,String>,
    limit: usize, load: L, inspect: F, out: Result<(),SealError>) -> bool
    where L: FnOnce(&String,usize) -> Result<Vec<String>,SealError>,
          F: FnOnce(&String,&String) -> Result<Entry,String>,
{
    let top = before.pending@.last();
    exists|ready:Cursor,status:Result<(),SealError>|
        #[trigger] prepared(top,current,limit,load,ready,status)
        && match status {
            Err(e) => out == Err::<(),SealError>(e) && after.pending@ == before.pending@
                && after.entries == before.entries && after.bytes == before.bytes && !after.sealed,
            Ok(()) => exists|last:Cursor, selected:Result<Visit,SealError>|
                #[trigger] visited(ready,before.bytes,before.entries.len(),limit,inspect,last,after.bytes,selected)
                && applied(before,after,last,selected,out),
        }
}

/// Use one observation and at most one child per step. No IO after sealing.
pub(crate) fn advance<O,L,F>(manifest:&mut Manifest, path:&str, limit:usize,
    observe:O, load:L, inspect:F) -> (out:Result<(),SealError>)
    where O: FnOnce(&str) -> Result<Entry,String>,
          L: FnOnce(&String,usize) -> Result<Vec<String>,SealError>,
          F: FnOnce(&String,&String) -> Result<Entry,String>,
    requires !old(manifest).sealed ==> (forall|p:&str| observe.requires((p,))),
        !old(manifest).sealed ==> (forall|p:&String| load.requires((p,limit))),
        !old(manifest).sealed ==> (forall|p:&String, n:&String| inspect.requires((p,n))),
    ensures ({
        let before = *old(manifest);
        let after = *final(manifest);
        if before.sealed { out is Ok && after == before }
        else if before.entries.len() == 0 {
            exists|root:Result<Entry,String>| #[trigger] observe.ensures((path,),root) && match root {
                Err(e) => after == before && out == Err::<(),SealError>(SealError::Observation(e)),
                Ok(entry) => out is Ok && recorded(before,after,entry),
            }
        } else if before.pending.len() == 0 {
            out is Ok && after.sealed && after.entries == before.entries
                && after.pending == before.pending && after.bytes == before.bytes
        } else {
            exists|dir:&str, current:Result<Entry,String>|
                #[trigger] observe.ensures((dir,),current) && dir@ == before.pending@.last().entry.path@
                && continued(before,after,current,limit,load,inspect,out)
        }
    }),
{
    if manifest.sealed { return Ok(()); }
    if manifest.entries.is_empty() {
        let root = observe(path);
        assert(observe.ensures((path,),root));
        let entry = match root {
            Ok(entry) => entry,
            Err(e) => return Err(SealError::Observation(e)),
        };
        manifest.bytes = entry.bytes;
        manifest.sealed = !entry.directory;
        record(&mut manifest.entries,&mut manifest.pending,entry);
        return Ok(());
    }
    if manifest.pending.is_empty() {
        manifest.sealed = true;
        return Ok(());
    }
    let mut cursor = manifest.pending.pop().unwrap();
    let dir = cursor.entry.path.as_str();
    let current = observe(dir);
    assert(observe.ensures((dir,),current));
    let status = prepare(&mut cursor,current,limit,load);
    if let Err(e) = status {
        manifest.pending.push(cursor);
        assert(manifest.pending@ =~= old(manifest).pending@);
        return Err(e);
    }
    let ghost ready = cursor;
    let selected = visit(&mut cursor,&mut manifest.bytes,manifest.entries.len(),limit,inspect);
    let ghost last = cursor;
    let result = match selected {
        Err(e) => { manifest.pending.push(cursor); Err(e) }
        Ok(Visit::End) => { manifest.sealed = manifest.pending.is_empty(); Ok(()) }
        Ok(Visit::Skip) => { manifest.pending.push(cursor); Ok(()) }
        Ok(Visit::Add(entry)) => {
            manifest.pending.push(cursor);
            record(&mut manifest.entries,&mut manifest.pending,entry);
            Ok(())
        }
    };
    assert(prepared(old(manifest).pending@.last(),current,limit,load,ready,status));
    assert(visited(ready,old(manifest).bytes,old(manifest).entries.len(),limit,inspect,last,manifest.bytes,selected));
    assert(applied(*old(manifest),*manifest,last,selected,result));
    assert(continued(*old(manifest),*manifest,current,limit,load,inspect,result));
    result
}
}

#[cfg(not(verus_keep_ghost))]
use crate::artifact_disposal::{entry_path, identity};
#[cfg(not(verus_keep_ghost))]
use std::{fs, path::Path};

#[cfg(not(verus_keep_ghost))]
// verus-boundary 69f0d3ac0edbd39630237bd9a547673e0de48ad593c5c9c9d996d5ca64e3135e Serializes Unix metadata fields into the existing on-disk timestamp format.
fn stamp(m: &fs::Metadata) -> String {
    use std::os::unix::fs::MetadataExt;
    format!(
        "{}:{}:{}:{}:{}",
        m.len(),
        m.mtime(),
        m.mtime_nsec(),
        m.ctime(),
        m.ctime_nsec()
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 94d2db420fc281b67f4cba64b52a2b59faab13447c8daa91035dd52d2aef4e35 Supplies OS metadata and physical identity to observed_bytes and allocation. File type and timestamps are external observations.
pub(crate) fn observe(root: &Path, path: &str) -> Result<Entry, String> {
    let physical = entry_path(root, path)?;
    let m = fs::symlink_metadata(&physical).map_err(|e| e.to_string())?;
    let bytes = observed_bytes(m.is_dir(), m.is_file(), m.file_type().is_symlink(), m.len())?;
    Ok(Entry {
        path: path.into(),
        identity: identity(&physical)?,
        stamp: stamp(&m),
        bytes,
        directory: m.is_dir(),
        allocated_bytes: {
            use std::os::unix::fs::MetadataExt;
            allocation(m.blocks())
        },
    })
}

#[cfg(not(verus_keep_ghost))]
impl Manifest {
    /// Observe the live directory, snapshot it once and consume at most one name.
    // verus-boundary f1d5959e38c4dea0ae71c1fa4fffa4e9b88b7f53685b5cc7e4252d8275b054cc Passes native entry lookup, ReadDir and name decoding to advance and snapshot. Cursor transitions, capacity and errors are verified there.
    pub fn step(&mut self, root: &Path, path: &str, limit: usize) -> Result<(), SealError> {
        advance(
            self,
            path,
            limit,
            |name| observe(root, name),
            |directory, cap| {
                let physical = entry_path(root, directory).map_err(SealError::Observation)?;
                let items =
                    fs::read_dir(physical).map_err(|e| SealError::Observation(e.to_string()))?;
                snapshot(
                    items,
                    cap,
                    |mut items| {
                        let item = items.next();
                        (items, item)
                    },
                    |item| {
                        item.map_err(|e| e.to_string())?
                            .file_name()
                            .into_string()
                            .map_err(|_| "tree path UTF8".to_owned())
                    },
                )
            },
            |parent, name| observe(root, &format!("{parent}/{name}")),
        )
    }

    // verus-boundary 0f49cbded308fdf6a57b631565b7dbcfd3b7c0323411dddd686a7088f1eae2b6 Binds the native root to validate_for_disposal without batch semantics.
    pub fn validate(entry: &Entry, root: &Path) -> Result<(), String> {
        Self::validate_for_disposal(entry, root, false)
    }

    // verus-boundary c3bf8734b6fb4f6dd1233d51de190cde39008e9d76100bf59c500f69a01a62f2 Connects the native entry observation to validate_observed and the sealed member comparison.
    pub fn validate_for_disposal(
        entry: &Entry,
        root: &Path,
        batch_directory: bool,
    ) -> Result<(), String> {
        validate_observed(entry, observe(root, &entry.path), batch_directory)
    }
}
