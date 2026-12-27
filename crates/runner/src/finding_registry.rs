//! Registered finding records belong to fixed Git endpoints already retained in the request.
#[cfg(verus_keep_ghost)]
use super::identifiers;
#[cfg(not(verus_keep_ghost))]
use crate::verified_identifiers as identifiers;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(verus_keep_ghost)]
use super::GuardObserver;
#[cfg(not(verus_keep_ghost))]
use crate::verified_git_binding::GuardObserver;

verus! {
pub struct BoundGitCommand<'a> {
    pub executable: &'a str,
    pub sha256: &'a str,
    pub cwd: &'a str,
    /// A batch binds its input when the requested object is read.
    pub stdin_sha256: Option<&'a str>,
}

pub struct RecordedGitCommand<'a> {
    pub executable: Option<&'a str>,
    pub sha256: Option<&'a str>,
    pub cwd: Option<&'a str>,
    pub stdin_sha256: Option<&'a str>,
    pub successful_exit: bool,
    pub failure_is_null: bool,
    pub stdout_complete: bool,
}

fn recorded_text_is(actual: Option<&str>, expected: &str) -> (ok: bool)
    ensures ok == (actual matches Some(text) && text@ == expected@),
{
    match actual {
        Some(text) => identifiers::equal_text(text, expected),
        None => false,
    }
}

impl<'a> BoundGitCommand<'a> {
    pub fn accepts(&self, argv_matches: bool, record: &RecordedGitCommand) -> (ok: bool)
        ensures ok == (argv_matches && record.successful_exit && record.failure_is_null
            && record.stdout_complete
            && (record.executable matches Some(path) && path@ == self.executable@)
            && (record.sha256 matches Some(hash) && hash@ == self.sha256@)
            && (record.cwd matches Some(dir) && dir@ == self.cwd@)
            && match self.stdin_sha256 {
                None => true,
                Some(expected) => record.stdin_sha256 matches Some(hash) && hash@ == expected@,
            }),
    {
        argv_matches && record.successful_exit && record.failure_is_null && record.stdout_complete
            && recorded_text_is(record.executable, self.executable)
            && recorded_text_is(record.sha256, self.sha256)
            && recorded_text_is(record.cwd, self.cwd)
            && match self.stdin_sha256 {
                None => true,
                Some(expected) => recorded_text_is(record.stdin_sha256, expected),
            }
    }
}

// Borrow argv and each argument from the same process. No materialized
// copy of the process inventory is needed for individual registry lookups.
pub(crate) trait ProcessField: Sized {
    spec fn text(&self) -> Option<&str>;
    spec fn fields(&self) -> (RecordedGitCommand<'_>, bool, Option<&[Self]>);

    fn argument(&self) -> (out: Option<&str>)
        ensures out == self.text();

    fn process(&self) -> (out: (RecordedGitCommand<'_>, bool, Option<&[Self]>))
        ensures out == self.fields();
}

pub(crate) open spec fn text_is(actual: Option<&str>, expected: &str) -> bool {
    actual matches Some(s) && s@ == expected@
}

pub(crate) open spec fn exact_arguments<T: ProcessField>(
    argv: Option<&[T]>, command: &BoundGitCommand, args: &[&str],
) -> bool {
    argv matches Some(a) && a.len() == args.len() + 5
        && text_is(a[0].text(),command.executable)
        && text_is(a[1].text(),"--no-optional-locks")
        && text_is(a[2].text(),"--no-replace-objects")
        && text_is(a[3].text(),"-C")
        && text_is(a[4].text(),command.cwd)
        && forall|i:int| 0 <= i < args.len() ==> text_is(a[5+i].text(),#[trigger] args[i])
}

fn arguments_match<T: ProcessField>(
    argv: Option<&[T]>, command: &BoundGitCommand, args: &[&str],
) -> (same: bool)
    ensures same == exact_arguments(argv,command,args),
{
    let Some(a) = argv else { return false; };
    if a.len() < 5 || a.len()-5 != args.len()
        || !recorded_text_is(a[0].argument(), command.executable)
        || !recorded_text_is(a[1].argument(), "--no-optional-locks")
        || !recorded_text_is(a[2].argument(), "--no-replace-objects")
        || !recorded_text_is(a[3].argument(), "-C")
        || !recorded_text_is(a[4].argument(), command.cwd) {
        return false;
    }
    let mut i = 0;
    while i < args.len()
        invariant i <= args.len(), a.len() == args.len()+5, argv == Some(a),
            forall|j:int| 0 <= j < i ==> text_is(#[trigger] a[5+j].text(),args[j]),
        decreases args.len()-i,
    {
        if !recorded_text_is(a[5+i].argument(),args[i]) {
            assert(!text_is(a[5+i as int].text(),args[i as int]));
            assert(!exact_arguments(argv,command,args));
            return false;
        }
        i += 1;
    }
    true
}

pub(crate) open spec fn eligible<T: ProcessField>(row: &T, cmd: &BoundGitCommand, args: &[&str]) -> bool {
    let (r, stderr, argv) = row.fields();
    stderr && exact_arguments(argv,cmd,args) && r.successful_exit && r.failure_is_null
        && r.stdout_complete && text_is(r.executable,cmd.executable)
        && text_is(r.sha256,cmd.sha256) && text_is(r.cwd,cmd.cwd)
        && (cmd.stdin_sha256 is Some ==> text_is(r.stdin_sha256,cmd.stdin_sha256.unwrap()))
}

pub(crate) open spec fn selection<T: ProcessField>(
    rows: &[T], cmd: &BoundGitCommand, args: &[&str], n: int, ids: Seq<usize>,
) -> bool {
    &&& forall|j:int| 0 <= j < ids.len() ==>
        #[trigger] ids[j] < n && eligible(&rows[ids[j] as int],cmd,args)
    &&& forall|j:int,k:int| 0 <= j < k < ids.len() ==> ids[j] < ids[k]
    &&& forall|j:int| 0 <= j < n && #[trigger] eligible(&rows[j],cmd,args)
        ==> ids.contains(j as usize)
}

fn matching_processes<T: ProcessField>(
    rows: &[T], cmd: &BoundGitCommand, args: &[&str],
) -> (ids: Vec<usize>)
    ensures selection(rows,cmd,args,rows.len() as int,ids@),
{
    let mut ids = Vec::new();
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(), selection(rows,cmd,args,i as int,ids@),
        decreases rows.len()-i,
    {
        let (record, stderr, argv) = rows[i].process();
        let keep = stderr && cmd.accepts(arguments_match(argv,cmd,args),&record);
        assert(keep == eligible(&rows[i as int],cmd,args));
        if keep {
            let ghost prev = ids@;
            ids.push(i);
            assert forall|j:int,k:int| 0 <= j < k < ids.len() implies ids@[j] < ids@[k] by {
                assert(prev[j] == ids@[j]);
                if k < prev.len() { assert(prev[k] == ids@[k]); }
            }
            assert forall|j:int| 0 <= j <= i && #[trigger] eligible(&rows[j],cmd,args)
                implies ids@.contains(j as usize) by {
                if j < i {
                    assert(prev.contains(j as usize));
                    let k = choose|k:int| 0 <= k < prev.len() && prev[k] == j as usize;
                    assert(ids@[k] == j as usize);
                } else { assert(ids@[prev.len() as int] == i); }
            }
        }
        i += 1;
    }
    ids
}

pub(crate) open spec fn batch(args: &[&str]) -> bool {
    args.len() == 2 && args[0]@ == "cat-file"@ && args[1]@ == "--batch"@
}

pub(crate) fn registry_processes<T: ProcessField>(
    tool: Option<&str>, digest: Option<&str>, root: Option<&str>, records: Option<&[T]>,
    args: &[&str], empty_input: &str,
) -> (out: Result<Vec<usize>,&'static str>)
    ensures
        if tool is None { out == Err::<Vec<usize>,&str>("retained Git executable unavailable") }
        else if digest is None || !identifiers::digest_format(digest.unwrap().spec_bytes()) {
            out == Err::<Vec<usize>,&str>("bound Git digest unavailable")
        } else if root is None { out == Err::<Vec<usize>,&str>("checkout root unavailable") }
        else if records is None { out == Err::<Vec<usize>,&str>("Git process originals unavailable") }
        else {
            let rows = records.unwrap();
            let cmd = BoundGitCommand {
                executable: tool.unwrap(), sha256: digest.unwrap(), cwd: root.unwrap(),
                stdin_sha256: if batch(args) { None } else { Some(empty_input) },
            };
            out matches Ok(ids) && selection(rows,&cmd,args,rows.len() as int,ids@)
        },
{
    let Some(executable) = tool else { return Err("retained Git executable unavailable"); };
    let Some(sha256) = digest else { return Err("bound Git digest unavailable"); };
    if !identifiers::valid_digest_text(sha256) { return Err("bound Git digest unavailable"); }
    let Some(cwd) = root else { return Err("checkout root unavailable"); };
    let Some(rows) = records else { return Err("Git process originals unavailable"); };
    let is_batch = args.len() == 2 && identifiers::equal_text(args[0],"cat-file")
        && identifiers::equal_text(args[1],"--batch");
    let cmd = BoundGitCommand { executable, sha256, cwd,
        stdin_sha256: if is_batch { None } else { Some(empty_input) } };
    Ok(matching_processes(rows,&cmd,args))
}

// A cached tree was parsed under this commit. For a new tree the first
// matching command is the only source, including when parsing fails.
pub(crate) fn tree_original<S,T,F>(
    source:S, rows:Result<Vec<usize>,String>, parse:F,
) -> (out:Result<T,String>)
    where F:FnOnce(S,usize)->Result<T,String>,
    requires rows is Ok && rows.unwrap().len() > 0 ==> parse.requires((source,rows.unwrap()[0])),
    ensures match rows {
        Err(e) => out == Err::<T,String>(e),
        Ok(ids) => if ids.len() == 0 {
            out matches Err(e) && e@ == "fixed Git tree original unavailable"@
        } else { parse.ensures((source,ids[0]),out) },
    },
{
    let ids = rows?;
    if ids.is_empty() { return Err("fixed Git tree original unavailable".to_string()); }
    parse(source,ids[0])
}

pub(crate) fn blob_entry<'a>(entry:Option<(&str,&'a str)>)
    -> (out:Result<&'a str,String>)
    ensures match entry {
        None => out matches Err(e) && e@ == "registry file absent from fixed Git tree"@,
        Some((kind,id)) => if kind@ == "blob"@ { out == Ok::<&str,String>(id) }
            else { out matches Err(e) && e@ == "registry file is not a blob"@ },
    },
{
    let Some((kind,id)) = entry else {
        return Err("registry file absent from fixed Git tree".to_string());
    };
    if identifiers::equal_text(kind,"blob") { Ok(id) }
    else { Err("registry file is not a blob".to_string()) }
}

pub(crate) fn checked_output<T,V,B>(
    decoded:Result<T,String>, validate:V, bytes:B,
) -> (out:Result<Vec<u8>,String>)
    where V:FnOnce(&T)->Result<(),String>, B:FnOnce(T)->Vec<u8>,
    requires decoded is Ok ==> validate.requires((&decoded.unwrap(),)) && bytes.requires((decoded.unwrap(),)),
    ensures match decoded {
        Err(e) => out == Err::<Vec<u8>,String>(e),
        Ok(p) => match out {
            Err(e) => validate.ensures((&p,),Err(e)),
            Ok(v) => validate.ensures((&p,),Ok(())) && bytes.ensures((p,),v),
        },
    },
{
    let process = decoded?;
    validate(&process)?;
    Ok(bytes(process))
}

// Selection happens after matching commands, before touching any stream.
// Never use a batch to repair a selected but damaged direct original.
pub(crate) fn select_original<'a,S,T,D,B>(
    source:S, object:&'a str, show:&[usize], direct:D, batches:B,
) -> (out:Result<T,String>)
    where D: FnOnce(S,usize,&'a str)->Result<T,String>,
          B: FnOnce(S,&'a str)->Result<T,String>,
    requires show.len() > 0 ==> direct.requires((source,show[0],object)),
        show.len() == 0 ==> batches.requires((source,object)),
    ensures if show.len() == 0 { batches.ensures((source,object),out) }
        else { direct.ensures((source,show[0],object),out) },
{
    if show.is_empty() { batches(source,object) }
    else { direct(source,show[0],object) }
}

pub(crate) fn direct_blob<'a,'b,V>(
    object:&'a str, stream:Result<&'b [u8],String>, valid:V,
) -> (out:Result<&'b [u8],String>)
    where V:FnOnce(&'a str,&'b [u8])->bool,
    requires stream is Ok ==> valid.requires((object,stream.unwrap())),
    ensures match stream {
        Err(e) => out == Err::<&[u8],String>(e),
        Ok(bytes) => (out == stream && valid.ensures((object,bytes),true))
            || (out matches Err(e) && e@ == "registry blob differs from fixed Git tree"@
                && valid.ensures((object,bytes),false)),
    },
{
    let bytes = stream?;
    if valid(object,bytes) { Ok(bytes) }
    else { Err("registry blob differs from fixed Git tree".to_string()) }
}

pub(crate) fn batch_input<'a,'b,S,T,F>(
    source:S, index:usize, object:&'a str, input:Option<&'b str>, read:F,
) -> (out:Result<Option<T>,String>)
    where F:FnOnce(S,usize,&'a str,&'b str)->Result<Option<T>,String>,
    requires input is Some ==> read.requires((source,index,object,input.unwrap())),
    ensures match input {
        None => out matches Err(e) && e@ == "Git batch input unavailable"@,
        Some(hash) => read.ensures((source,index,object,hash),out),
    },
{
    let Some(hash) = input else { return Err("Git batch input unavailable".to_string()); };
    read(source,index,object,hash)
}

pub(crate) type BatchRead<'a,T> = ((usize,&'a str),Result<Option<T>,String>);

pub(crate) open spec fn skipped<'a,T>(
    ids:Seq<usize>, object:&'a str, prior:Seq<BatchRead<'a,T>>,
    log:Seq<BatchRead<'a,T>>, n:int,
) -> bool {
    &&& 0 <= n <= ids.len()
    &&& log.len() == prior.len() + n
    &&& log.take(prior.len() as int) == prior
    &&& forall|j:int| prior.len() <= j < log.len() ==> #[trigger] log[j]
        == ((ids[j-prior.len()],object),Ok::<Option<T>,String>(None))
}

pub(crate) open spec fn batch_reply<'a,T>(
    ids:Seq<usize>, object:&'a str, prior:Seq<BatchRead<'a,T>>,
    log:Seq<BatchRead<'a,T>>, out:Result<T,String>,
) -> bool {
    let i = log.len() - prior.len() - 1;
    (skipped(ids,object,prior,log,ids.len() as int)
        && (out matches Err(e) && e@ == "fixed registry blob original unavailable"@))
    || (0 <= i < ids.len() && skipped(ids,object,prior,log.drop_last(),i)
        && log.last() == ((ids[i],object), match out {
            Ok(bytes) => Ok::<Option<T>,String>(Some(bytes)),
            Err(e) => Err::<Option<T>,String>(e),
        }))
}

pub(crate) fn first_batch<'a,T,O: GuardObserver<(usize,&'a str),Option<T>,String>>(
    source:&mut O, ids:&[usize], object:&'a str,
) -> (out:Result<T,String>)
    ensures batch_reply(ids@,object,old(source).observations(),final(source).observations(),out),
{
    let ghost prior = source.observations();
    let mut i = 0;
    assert(prior.take(prior.len() as int) =~= prior);
    while i < ids.len()
        invariant i <= ids.len(), prior == old(source).observations(),
            skipped(ids@,object,prior,source.observations(),i as int),
        decreases ids.len()-i,
    {
        let ghost before = source.observations();
        let result = source.observe((ids[i],object));
        let ghost log = source.observations();
        assert(log.drop_last() =~= before);
        match result {
            Err(e) => return Err(e),
            Ok(Some(bytes)) => return Ok(bytes),
            Ok(None) => {},
        }
        assert(log.take(prior.len() as int) =~= prior);
        assert forall|j:int| prior.len() <= j < log.len() implies #[trigger] log[j]
            == ((ids@[j-prior.len()],object),Ok::<Option<T>,String>(None)) by {
            if j < before.len() { assert(log[j] == before[j]); }
        }
        i += 1;
    }
    Err("fixed registry blob original unavailable".to_string())
}

#[verifier::prophetic]
pub(crate) open spec fn cache_published<S,K,T,L,P>(
    state:S, key:K, load:L, publish:P, result:S,
) -> bool
    where L:FnOnce(S,&K)->(S,Result<T,String>), P:FnOnce(S,K,T)->S,
{
    exists|s:S,t:T| #[trigger] load.ensures((state,&key),(s,Ok(t)))
        && #[trigger] publish.ensures((s,key,t),result)
}

// Use the original key for publication and preserve the reader's state.
// A failed read never produces a value to insert.
pub(crate) fn fill_cache<S,K,T,L,P>(
    state:S, key:K, present:bool, load:L, publish:P,
) -> (out:(S,Result<(),String>))
    where L:FnOnce(S,&K)->(S,Result<T,String>), P:FnOnce(S,K,T)->S,
    requires !present ==> load.requires((state,&key)),
        forall|s:S,t:T| publish.requires((s,key,t)),
    ensures if present { out == (state,Ok::<(),String>(())) }
        else { match out.1 {
            Err(e) => load.ensures((state,&key),(out.0,Err(e))),
            Ok(()) => cache_published(state,key,load,publish,out.0),
        } },
{
    if present { return (state,Ok(())); }
    let (s,loaded) = load(state,&key);
    assert(load.ensures((state,&key),(s,loaded)));
    match loaded {
        Err(e) => {
            assert(load.ensures((state,&key),(s,Err::<T,String>(e))));
            return (s,Err(e));
        },
        Ok(value) => {
            let next = publish(s,key,value);
            assert(publish.ensures((s,key,value),next));
            assert(load.ensures((state,&key),(s,Ok::<T,String>(value))));
            assert(cache_published(state,key,load,publish,next));
            (next,Ok(()))
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
impl ProcessField for Value {
    // verus-boundary 4317fc374249b2c0cbe98a4b47947a801a9b6ce946953c16effa2296dd95cf3f Borrow a JSON string for arguments_match without coercing non-string arguments.
    fn argument(&self) -> Option<&str> {
        self.as_str()
    }

    // verus-boundary ac5e7029088b066cefbe6d4bf409cdec583cc129b9f716966d607b3fd8e2ce22 Project one JSON process, explicit null, both completion flags and the original argv into matching_processes.
    fn process(&self) -> (RecordedGitCommand<'_>, bool, Option<&[Self]>) {
        (
            RecordedGitCommand {
                executable: self["executable"].as_str(),
                sha256: self["sha256"].as_str(),
                cwd: self["cwd"].as_str(),
                stdin_sha256: self["stdin_sha256"].as_str(),
                successful_exit: self["exit_code"] == 0,
                failure_is_null: self.get("failure") == Some(&Value::Null),
                stdout_complete: self["stdout_complete"] == true,
            },
            self["stderr_complete"] == true,
            self["argv"].as_array().map(Vec::as_slice),
        )
    }
}

#[cfg(not(verus_keep_ghost))]
use crate::{facts, full};
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use std::collections::BTreeMap;

#[cfg(not(verus_keep_ghost))]
fn component(path: &str) -> (&str, &str) {
    path.split_once('/')
        .map_or((path, ""), |(head, _)| (head, &path[head.len()..]))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) struct Resolver<'a> {
    request: &'a Value,
    streams: BTreeMap<usize, Vec<u8>>,
    trees: BTreeMap<String, facts::Tree>,
    documents: BTreeMap<(String, String), Value>,
}

#[cfg(not(verus_keep_ghost))]
impl<'a> Resolver<'a> {
    pub(crate) fn new(request: &'a Value) -> Self {
        Self {
            request,
            streams: BTreeMap::new(),
            trees: BTreeMap::new(),
            documents: BTreeMap::new(),
        }
    }

    pub(crate) fn check(&mut self, reference: &str) -> Result<(), String> {
        use crate::verified_status::{FindingOwner, finding_owner};
        let root = component(reference.strip_prefix('/').ok_or("record root")?);
        let child = component(root.1.strip_prefix('/').unwrap_or(""));
        let record = component(child.1.strip_prefix('/').unwrap_or(""));
        let initial = self.request["protocol"] == crate::initial::PROTOCOL;
        let direct_member = self.request.pointer(reference).is_some();
        let (end, role, pointer) =
            match finding_owner(reference, root, child, record, initial, direct_member) {
                FindingOwner::Request(pointer) => {
                    return self
                        .request
                        .pointer(pointer)
                        .map(|_| ())
                        .ok_or_else(|| "request field unavailable".into());
                }
                FindingOwner::RegistryIdentity => {
                    return if self.request["registries"].is_object()
                        || self.request["registry_digest"].is_string()
                    {
                        Ok(())
                    } else {
                        Err("registry identity unavailable".into())
                    };
                }
                FindingOwner::Document {
                    endpoint,
                    role,
                    pointer,
                } => (endpoint, role, pointer),
                FindingOwner::Unknown => return Err("finding reference has no owner".into()),
            };
        let request = self.request;
        let oid = request[end]["commit"]
            .as_str()
            .ok_or("registry endpoint unavailable")?;
        let obs = &request["observations"];
        let binding = if initial {
            &obs["registry_binding"]
        } else {
            &obs["registry_bindings"][end]
        };
        let config = binding["effective_path"]
            .as_str()
            .ok_or("effective registry configuration unavailable")?;
        let path = if role == "config" {
            config.to_owned()
        } else {
            self.document(oid, config)?["registries"][role]
                .as_str()
                .ok_or("role absent from effective registry configuration")?
                .to_owned()
        };
        self.document(oid, &path)?
            .pointer(pointer)
            .ok_or("record absent from fixed registry")?;
        Ok(())
    }

    // verus-boundary fd6d3fa3254aa25de99b9f32829046f95f5cfd4080683641cad29c995d111056 Supply BTreeMap membership, insertion and borrowed lookup to fill_cache, and format rejected paths for checked_relative.
    fn document(&mut self, oid: &str, path: &str) -> Result<&Value, String> {
        let key = (oid.to_owned(), path.to_owned());
        let present = self.documents.contains_key(&key);
        let (resolver, result) = fill_cache(
            self,
            &key,
            present,
            |resolver, key| {
                let loaded = crate::verified_paths::checked_relative(
                    &key.1,
                    |invalid| format!("invalid relative path: {invalid:?}"),
                    || resolver.load_document(&key.0, &key.1),
                );
                (resolver, loaded)
            },
            |resolver, key, value| {
                resolver.documents.insert(key.clone(), value);
                resolver
            },
        );
        result?;
        Ok(&resolver.documents[&key])
    }

    // verus-boundary 3e7c89de0b75074f60a5ab5523419c4417c8061873a6561c3cdabca939a2d9af Project the tree map, Git arguments and object hash callback for tree_original, blob_entry and select_original. Decode the selected JSON.
    fn load_document(&mut self, oid: &str, path: &str) -> Result<Value, String> {
        let present = self.trees.contains_key(oid);
        let (resolver, loaded) = fill_cache(
            self,
            oid,
            present,
            |resolver, commit| {
                let rows = facts::full_oid(commit).and_then(|_| {
                    resolver.processes_for(&["ls-tree", "-rz", "--full-tree", commit])
                });
                let tree = tree_original(&mut *resolver, rows, |reader, i| {
                    facts::parse_tree(reader.stream(i)?)
                });
                (resolver, tree)
            },
            |resolver, commit, tree| {
                resolver.trees.insert(commit.into(), tree);
                resolver
            },
        );
        loaded?;
        let entry = resolver.trees[oid]
            .get(&facts::TreePath::from_text(path))
            .map(|row| (row.kind.as_str(), row.oid.as_str()));
        let object = blob_entry(entry)?.to_owned();
        let show = resolver.processes_for(&["show", &format!("{oid}:{path}")])?;
        let bytes = select_original(
            resolver,
            &object,
            &show,
            |reader, i, oid| {
                direct_blob(
                    oid,
                    reader.stream(i),
                    crate::facts_binding::matches_blob_oid,
                )
                .map(<[u8]>::to_vec)
            },
            |reader, oid| {
                let ids = reader.processes_for(&["cat-file", "--batch"])?;
                first_batch(reader, &ids, oid)
            },
        )?;
        crate::json(&bytes)
    }

    // verus-boundary 794c29c829a13e4d51af3546b4f1411c29ab9a1fbd6e1a8ecf27864ea45ac1c0 Supply request JSON fields and the empty-input digest to registry_processes, preserving its original indices or error.
    fn processes_for(&self, args: &[&str]) -> Result<Vec<usize>, String> {
        let git = &self.request["observations"]["git_facts"];
        registry_processes(
            git["binding"]["path"].as_str(),
            git["binding"]["sha256"].as_str(),
            self.request["candidate"]["root"].as_str(),
            git["processes"].as_array().map(Vec::as_slice),
            args,
            &crate::sha256(&[]),
        )
        .map_err(String::from)
    }

    // verus-boundary bf2775453923627b250a62ea487f9f253d17615f5be3072493c5d6e9fdd2a58f Supply indexed JSON expansion, receipt validation and the stdout field to checked_output. Borrow the entry published by fill_cache.
    fn stream(&mut self, index: usize) -> Result<&[u8], String> {
        let present = self.streams.contains_key(&index);
        let (resolver, result) = fill_cache(
            self,
            index,
            present,
            |resolver, index| {
                let record = &resolver.request["observations"]["git_facts"]["processes"][*index];
                let decoded = full::expand_process(record).and_then(|record| {
                    serde_json::from_value::<crate::ProcessResult>(record)
                        .map_err(|error| error.to_string())
                });
                let bytes = checked_output(
                    decoded,
                    |process| full::validate_process_receipt(process, "registry Git"),
                    |process| process.stdout_bytes,
                );
                (resolver, bytes)
            },
            |resolver, index, bytes| {
                resolver.streams.insert(index, bytes);
                resolver
            },
        );
        result?;
        Ok(&resolver.streams[&index])
    }
}

#[cfg(not(verus_keep_ghost))]
impl<'a> GuardObserver<(usize, &'a str), Option<Vec<u8>>, String> for Resolver<'_> {
    // verus-boundary 41c98eaf43114fbcf2419d5db1d14a617c9368f5e970c46ffa10026f736e371c Project stdin_sha256 into batch_input and copy the matching slice from the retained batch reader.
    fn observe(&mut self, (i, object): (usize, &'a str)) -> Result<Option<Vec<u8>>, String> {
        let input =
            self.request["observations"]["git_facts"]["processes"][i]["stdin_sha256"].as_str();
        batch_input(self, i, object, input, |reader, index, oid, hash| {
            let bytes =
                crate::facts_binding::retained_batch_blob(reader.stream(index)?, oid, hash)?;
            Ok(bytes.map(<[u8]>::to_vec))
        })
    }
}
