//! Read the effective registry and its FILEMAP siblings from one fixed endpoint.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::iter::IteratorSpec};

verus! {
/// Only a full, unverified revision in a batch-enabled request needs a probe.
pub(crate) fn prepare_registry<E,F,C,V>(
    request: bool, full: F, cached: C, verify: V,
) -> (out: Result<(),E>)
    where F: FnOnce() -> bool, C: FnOnce() -> bool, V: FnOnce() -> Result<(),E>,
    requires request ==> full.requires(()),
        request && full.ensures((),true) ==> cached.requires(()),
        request && full.ensures((),true) && cached.ensures((),false) ==> verify.requires(()),
    ensures if !request { out is Ok } else {
        (full.ensures((),false) && out is Ok) ||
        (full.ensures((),true) && ((cached.ensures((),true) && out is Ok)
            || (cached.ensures((),false) && verify.ensures((),out))))
    },
{
    if request && full() && !cached() { verify() } else { Ok(()) }
}

/// A successful verification can change eligibility. Consult the reader again.
pub(crate) fn registry_read<T,E,C,B,S>(
    prepared: Result<(),E>, reusable: C, batch: B, single: S,
) -> (out: Result<T,E>)
    where C: FnOnce() -> bool, B: FnOnce() -> Result<T,E>, S: FnOnce() -> Result<T,E>,
    requires prepared is Ok ==> reusable.requires(()),
        prepared is Ok && reusable.ensures((),true) ==> batch.requires(()),
        prepared is Ok && reusable.ensures((),false) ==> single.requires(()),
    ensures match prepared {
        Err(e) => out == Err::<T,E>(e),
        Ok(()) => (reusable.ensures((),true) && batch.ensures((),out))
            || (reusable.ensures((),false) && single.ensures((),out)),
    },
{
    prepared?;
    if reusable() { batch() } else { single() }
}

pub(crate) fn with_profile<'a,E,F>(mut paths: Vec<String>, units: bool, profile: Option<&'a str>, validate: F)
    -> (out: Result<Vec<String>,E>)
    where F: FnOnce(&'a str) -> Result<(),E>,
    requires !units && profile is Some ==> validate.requires((profile->Some_0,)),
    ensures if !units && profile is Some {
        let path = profile->Some_0;
        match out {
            Err(e) => validate.ensures((path,),Err::<(),E>(e)),
            Ok(rows) => validate.ensures((path,),Ok::<(),E>(()))
                && rows.len() == paths.len()+1 && rows@.drop_last() == paths@
                && rows@.last()@ == path@,
        }
    } else { out == Ok::<Vec<String>,E>(paths) },
{
    if !units {
        if let Some(path) = profile {
            validate(path)?;
            paths.push(path.to_string());
        }
    }
    Ok(paths)
}

pub(crate) open spec fn same_dir(a: Option<&str>, b: Option<&str>) -> bool {
    match (a,b) {
        (None,None) => true,
        (Some(x),Some(y)) => x@ == y@,
        _ => false,
    }
}

pub(crate) fn sibling<'a,F>(root: &str, path: &'a str, directory: Option<&str>, parent: Option<&str>,
    matches: F, kind: &str, mode: &str) -> (out: Result<Option<&'a str>,&'a str>)
    where F: FnOnce() -> bool,
    requires same_dir(directory,parent) && path@ != root@ ==> matches.requires(()),
    ensures if !same_dir(directory,parent) || path@ == root@ { out == Ok::<Option<&str>,&str>(None) }
        else { (matches.ensures((),false) && out == Ok::<Option<&str>,&str>(None)) ||
            (matches.ensures((),true) &&
                if kind@ == "blob"@ && (mode@ == "100644"@ || mode@ == "100755"@) {
                    out == Ok::<Option<&str>,&str>(Some(path))
                } else { out == Err::<Option<&str>,&str>(path) }) },
{
    let same = match (directory,parent) {
        (None,None) => true,
        (Some(d),Some(p)) => d == p,
        _ => false,
    };
    if !same || path == root || !matches() { return Ok(None); }
    if super::modules_blob(kind,mode) { Ok(Some(path)) } else { Err(path) }
}

/// Feed each original to the decoder in request order, stopping at its first error.
#[verifier::prophetic]
pub(crate) open spec fn documents_prefix<S,E,F>(
    paths: Seq<String>, bodies: Seq<Vec<u8>>, states: Seq<S>, insert: F,
) -> bool
    where F: Fn(S,String,Vec<u8>) -> Result<S,E>,
{
    0 < states.len() <= paths.len()+1 && states.len() <= bodies.len()+1
        && forall|i:int| 0 <= i < states.len()-1 ==>
            #[trigger] insert.ensures((states[i],paths[i],bodies[i]),Ok::<S,E>(states[i+1]))
}

pub(crate) fn documents<S,E,F>(
    initial: S, paths: Vec<String>, bodies: Vec<Vec<u8>>, insert: F,
) -> (out: Result<S,E>)
    where F: Fn(S,String,Vec<u8>) -> Result<S,E>,
    requires paths.len() == bodies.len(),
        forall|s:S,p:String,b:Vec<u8>| #[trigger] insert.requires((s,p,b)),
    ensures exists|states: Seq<S>| #[trigger] documents_prefix(paths@,bodies@,states,insert)
        && states[0] == initial && match out {
            Ok(state) => states.last() == state
                && states.len() == paths.len()+1,
            Err(e) => states.len() <= paths.len() && states.len() <= bodies.len()
                && insert.ensures((states.last(),paths@[states.len()-1],bodies@[states.len()-1]),Err::<S,E>(e)),
        },
{
    let mut names = paths.into_iter();
    let mut originals = bodies.into_iter();
    let mut state = initial;
    let ghost mut states = seq![initial];
    loop
        invariant
            paths.len() == bodies.len(), documents_prefix(paths@,bodies@,states,insert), states[0] == initial,
            states.last() == state,
            names.remaining() == paths@.skip(states.len()-1),
            originals.remaining() == bodies@.skip(states.len()-1),
            forall|s:S,p:String,b:Vec<u8>| #[trigger] insert.requires((s,p,b)),
        decreases names.remaining().len(),
    {
        let path = match names.next() { Some(p) => p, None => return Ok(state) };
        let body = match originals.next() { Some(b) => b, None => return Ok(state) };
        state = insert(state,path,body)?;
        proof {
            let next = states.push(state);
            assert forall|i:int| 0 <= i < next.len()-1 implies
                #[trigger] insert.ensures((next[i],paths@[i],bodies@[i]),Ok::<S,E>(next[i+1])) by {
                if i < states.len()-1 {
                    assert(insert.ensures((states[i],paths@[i],bodies@[i]),Ok::<S,E>(states[i+1])));
                }
            }
            paths@.lemma_seq_skip_skip(states.len()-1);
            bodies@.lemma_seq_skip_skip(states.len()-1);
            states = next;
        }
    }
}

pub(crate) fn read_pending<'a,E,F>(pending: &'a [String], fetch: F) -> (out: Result<Vec<Vec<u8>>,E>)
    where F: FnOnce(&'a [String]) -> Result<Vec<Vec<u8>>,E>,
    requires pending.len() > 0 ==> fetch.requires((pending,)),
    ensures if pending.len() == 0 { out is Ok && out->Ok_0.len() == 0 }
        else { fetch.ensures((pending,),out) },
{
    if pending.len() == 0 { Ok(Vec::new()) } else { fetch(pending) }
}

pub(crate) fn filemap_path(path: Option<&str>) -> (out: Result<&str,&'static str>)
    ensures match path {
        Some(p) => out == Ok::<&str,&str>(p),
        None => out == Err::<&str,&str>("missing registry path filemap"),
    },
{
    match path { Some(p) => Ok(p), None => Err("missing registry path filemap") }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::{
    facts::{ConfigIdentity, Reader, Tree, full_oid},
    json, relative_path,
};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json as value};
#[cfg(not(verus_keep_ghost))]
use std::{collections::BTreeMap, path::Path};

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2d9c727b747843241d5c5a2a2ada269004688ef4c0ef7fcde219afb4b26b956b Project four JSON path fields into collect_registry_paths and render native path errors.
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
// verus-boundary 066227d1c03e8965009a0687e9464f92d575c9bb472e32e5a9c4a4ede79547a3 Supply the legacy reader to Reader::registry_values.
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
// verus-boundary 872695edeb7f65b9e0eae6720abe52ee250ddac9bfa835e43f20e27ca3da33fb Supply the legacy reader to Reader::registry_snapshot.
pub fn registry_snapshot(root: &Path, oid: &str, path: &str) -> Result<RegistrySnapshot, String> {
    Reader::legacy().registry_snapshot(root, oid, path)
}
/// Discover the matching regular files in bytewise Git tree order.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 6db96c2a35deaea72872b95deea25c06b33226512bf79753b27738304bb9da43 Project native tree entries through sibling and collect its ordered results with path diagnostics.
pub fn filemap_sibling_paths(root: &str, tree: &Tree) -> Result<Vec<String>, String> {
    let directory = root.rsplit_once('/').map(|(dir, _)| dir);
    tree.iter()
        .filter_map(|(key, entry)| {
            let path = key.as_str();
            let (parent, name) = path
                .rsplit_once('/')
                .map_or((None, path), |(dir, name)| (Some(dir), name));
            sibling(
                root,
                path,
                directory,
                parent,
                || crate::verified_status::filemap_sibling_name(name.as_bytes()),
                &entry.kind,
                &entry.mode,
            )
            .transpose()
            .map(|row| {
                row.map(str::to_owned)
                    .map_err(|path| format!("FILEMAP sibling is not a regular file: {path}"))
            })
        })
        .collect()
}

/// Resolve the effective configuration from the caller's fixed Git endpoint.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 4487578bbce654ef9d1ca71a2ee903fee7ecd2d35ef6b03c78092aa8b14676d4 Supply original bytes and the native reader to the configuration resolver.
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
// verus-boundary e95d3cb527263340105f7bd88bd50d282692094427d7587bf02f063fa7f5ab79 Bind the single-blob transport and JSON decoder to pending_registry_paths, registry_read_sequence and registry_snapshot_complete.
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
// verus-boundary e57a438a5a931d244fac6e0483a0238216d70db74853e5a6dc4426e1ca616c35 Supply the default target and caller's batch transport.
pub fn registry_snapshot_with_batches(
    path: &str,
    read: impl FnMut(&[String]) -> Result<Vec<(String, Vec<u8>)>, String>,
) -> Result<RegistrySnapshot, String> {
    registry_snapshot_with_batches_target(path, None, read)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 6a626b0509f825142d67a950bb68868dd921972f2198074d5b3c00fb26bd6c03 Connect batch transport to single_registry_blob, pending_registry_paths, registry_parse_batch and registry_snapshot_complete.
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
// verus-boundary 929655b79747ca5be201370eaa9f4a8bbac4b78dfc3a5ed83d7ab109418cc483 Decode original and selected JSON and bind path validation to with_profile and registry_snapshot_initial.
fn registry_snapshot_start(
    path: &str,
    target: Option<crate::facts_configs::RegistryTarget<'_>>,
    mut read: impl FnMut(&str) -> Result<Vec<u8>, String>,
) -> Result<(RegistrySnapshot, Vec<String>), String> {
    let original = read(path)?;
    let (effective_path, effective_bytes, effective_config, selection) =
        crate::facts_configs::resolve_target(path, original.clone(), target, &mut read)?;
    let config = json(&original)?;
    let paths = with_profile(
        registry_paths(&effective_config, &effective_path)?,
        effective_config.get("execution_units").is_some(),
        effective_config["canonical_check"]["profile"].as_str(),
        relative_path,
    )?;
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
// verus-boundary 815b982b797453878190acf49eab4cb4577232da5cd0a96e92e665881c24f3b0 Serialize the two endpoint maps for the wire digest.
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
// verus-boundary b4472e0d0d6972e1452c43d2b6bef263eaa873c24a7f7a969001902bc999fd8a Pass captured native JSON values to the configuration identity resolver.
pub fn registry_identity(
    values: &BTreeMap<String, Value>,
    path: &str,
) -> Result<ConfigIdentity, String> {
    crate::facts_configs::identity(values, path)
}

#[cfg(not(verus_keep_ghost))]
impl Reader {
    // verus-boundary 31045d3cc006e6087dba33ec6cfc22a836b65f04b6579944bc7af4ef55d5c255 Read and decode the root document into the native snapshot for read_filemap_siblings.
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

    // verus-boundary 47e91b9a4087ae91511c1863d454a39c8211761fb8c5d9119887dcc0ea4943c1 Project uncaptured paths, bind read_pending and registry_acquisition_count, then supply JSON decoding and map insertion to documents.
    fn read_filemap_siblings(
        &self,
        root: &Path,
        oid: &str,
        path: &str,
        snapshot: RegistrySnapshot,
    ) -> Result<RegistrySnapshot, String> {
        let tree = self.tree(root, oid)?;
        let mut siblings = filemap_sibling_paths(path, &tree)?;
        siblings.retain(|p| !snapshot.bytes.contains_key(p));
        let contents = read_pending(&siblings, |paths| self.blobs(root, oid, paths))?;
        crate::verified_status::registry_acquisition_count(siblings.len(), contents.len())?;
        documents(snapshot, siblings, contents, |mut snapshot, file, bytes| {
            let value = json(&bytes).map_err(|error| format!("{file}: {error}"))?;
            snapshot.bytes.insert(file.clone(), bytes);
            snapshot.values.insert(file, value);
            Ok(snapshot)
        })
    }
    // verus-boundary fd712708821f74129b2f88f1bba0fdeb4269ca8ebf0e71b729e4ad0ac64fe067 Project the native value map from the fixed snapshot.
    pub fn registry_values(
        &self,
        root: &Path,
        oid: &str,
        path: &str,
    ) -> Result<BTreeMap<String, Value>, String> {
        Ok(self.registry_snapshot(root, oid, path)?.values)
    }
    // verus-boundary 41dfb6bd42b2f5e3917c1bb7df026b3b797e9229f539f9f902a5e944cab6fc72 Bind the reader's selected registry target to registry_snapshot_for.
    pub fn registry_snapshot(
        &self,
        root: &Path,
        oid: &str,
        path: &str,
    ) -> Result<RegistrySnapshot, String> {
        let target = self.registry_target(path);
        self.registry_snapshot_for(root, oid, path, target)
    }
    // verus-boundary 3b529117c7bd5f5ea81d43506f691cb6b30f4bfcc9bdef34edc3a3165aa3a42e Bind Git authentication, cache observations and transports to prepare_registry, registry_read and filemap_path.
    pub(crate) fn registry_snapshot_for(
        &self,
        root: &Path,
        oid: &str,
        path: &str,
        target: Option<crate::facts_configs::RegistryTarget<'_>>,
    ) -> Result<RegistrySnapshot, String> {
        let prepared = prepare_registry(
            self.verify_registry_batches,
            || full_oid(oid).is_ok(),
            || self.can_reuse_oid(oid),
            || self.verify_oid(root, oid).map(|_| ()),
        );
        let snapshot = registry_read(
            prepared,
            || self.can_reuse_oid(oid),
            || {
                registry_snapshot_with_batches_target(path, target, |paths| {
                    self.immutable_blobs(root, oid, paths)
                })
            },
            || registry_snapshot_with_target(path, target, |path| self.blob(root, oid, path)),
        )?;
        let filemap = filemap_path(
            snapshot.values[&snapshot.effective_path]["registries"]["filemap"].as_str(),
        )?
        .to_owned();
        self.read_filemap_siblings(root, oid, &filemap, snapshot)
    }
}
