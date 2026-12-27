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

    fn document(&mut self, oid: &str, path: &str) -> Result<&Value, String> {
        let key = (oid.to_owned(), path.to_owned());
        if !self.documents.contains_key(&key) {
            crate::relative_path(path)?;
            if !self.trees.contains_key(oid) {
                facts::full_oid(oid)?;
                let i = self
                    .processes_for(&["ls-tree", "-rz", "--full-tree", oid])?
                    .into_iter()
                    .next()
                    .ok_or("fixed Git tree original unavailable")?;
                let tree = facts::parse_tree(self.stream(i)?)?;
                self.trees.insert(oid.into(), tree);
            }
            let entry = self.trees[oid]
                .get(&facts::TreePath::from_text(path))
                .ok_or("registry file absent from fixed Git tree")?;
            if entry.kind != "blob" {
                return Err("registry file is not a blob".into());
            }
            let object = entry.oid.clone();
            let show = self.processes_for(&["show", &format!("{oid}:{path}")])?;
            let direct = show.first().copied();
            let mut contents = None;
            if let Some(i) = direct {
                let bytes = self.stream(i)?;
                if !crate::facts_binding::matches_blob_oid(&object, bytes) {
                    return Err("registry blob differs from fixed Git tree".into());
                }
                contents = Some(bytes.to_vec());
            } else {
                for i in self.processes_for(&["cat-file", "--batch"])? {
                    let stdin =
                        self.request["observations"]["git_facts"]["processes"][i]["stdin_sha256"]
                            .as_str()
                            .ok_or("Git batch input unavailable")?;
                    if let Some(bytes) =
                        crate::facts_binding::retained_batch_blob(self.stream(i)?, &object, stdin)?
                    {
                        contents = Some(bytes.to_vec());
                        break;
                    }
                }
            }
            let bytes = contents.ok_or("fixed registry blob original unavailable")?;
            self.documents.insert(key.clone(), crate::json(&bytes)?);
        }
        Ok(&self.documents[&key])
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

    fn stream(&mut self, index: usize) -> Result<&[u8], String> {
        if !self.streams.contains_key(&index) {
            let record = &self.request["observations"]["git_facts"]["processes"][index];
            let process: crate::ProcessResult =
                serde_json::from_value(full::expand_process(record)?)
                    .map_err(|error| error.to_string())?;
            full::validate_process_receipt(&process, "registry Git")?;
            self.streams.insert(index, process.stdout_bytes);
        }
        Ok(&self.streams[&index])
    }
}
