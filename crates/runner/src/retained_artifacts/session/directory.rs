//! An external producer keeps this native publication open until its process and writes finish.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::blob_matches;
#[cfg(not(verus_keep_ghost))]
use crate::retained_artifacts::blob_matches;
verus! {
pub enum DirectoryExecution { WrongMember, AlreadyAttempted, Run }

/// Record the attempt only after checking that it belongs to this directory.
pub fn directory_execution<F>(rooted: bool, member: bool, mark: F) -> (decision: DirectoryExecution)
    where F: FnOnce() -> bool,
    requires rooted == member ==> mark.requires(()),
    ensures if rooted != member { decision == DirectoryExecution::WrongMember } else {
        exists|first: bool| #[trigger] mark.ensures((), first) &&
            decision == if first { DirectoryExecution::Run } else { DirectoryExecution::AlreadyAttempted }
    },
{
    if rooted != member { DirectoryExecution::WrongMember }
    else if mark() { DirectoryExecution::Run }
    else { DirectoryExecution::AlreadyAttempted }
}

pub(crate) fn require_execution(decision: DirectoryExecution) -> (out: Result<(), String>)
    ensures match decision {
        DirectoryExecution::WrongMember => out is Err &&
            out->Err_0@ == "a rooted publication runs one command per member"@,
        DirectoryExecution::AlreadyAttempted => out is Err &&
            out->Err_0@ == "retained operation has already been attempted"@,
        DirectoryExecution::Run => out == Ok::<(), String>(()),
    },
{
    match decision {
        DirectoryExecution::WrongMember =>
            Err("a rooted publication runs one command per member".to_string()),
        DirectoryExecution::AlreadyAttempted =>
            Err("retained operation has already been attempted".to_string()),
        DirectoryExecution::Run => Ok(()),
    }
}

/// Preserve the difference between an unregistered host and a producer
/// outside its registered scope. A rooted directory never falls back.
pub(crate) fn open_directory<I, V, P, R, A, L>(owner: Option<(I, bool)>,
    rooted: bool, intent: V, root: R, ordinary: A, local: L) -> (out: Result<Option<P>, String>)
    where R: FnOnce(I, V) -> Result<P, String>, A: FnOnce(I, V) -> Result<P, String>,
        L: FnOnce() -> Result<(), String>,
    requires
        owner is None && !rooted ==> local.requires(()),
        forall|i: I| owner == Some((i, true)) && rooted ==> root.requires((i, intent)),
        forall|i: I| owner == Some((i, true)) && !rooted ==> ordinary.requires((i, intent)),
    ensures match owner {
        None => if rooted { out is Err && out->Err_0@ == "adopted original inventory unavailable"@ }
            else { exists|made: Result<(), String>| #[trigger] local.ensures((), made)
                && out == match made { Ok(()) => Ok(None), Err(e) => Err(e) } },
        Some((_, false)) => out is Err &&
            out->Err_0@ == "original directory is outside the registered producer scope"@,
        Some((i, true)) => if rooted {
            exists|created: Result<P, String>| #[trigger] root.ensures((i, intent), created)
                && out == match created { Ok(p) => Ok(Some(p)), Err(e) => Err(e) }
        } else {
            exists|created: Result<P, String>| #[trigger] ordinary.ensures((i, intent), created)
                && out == match created { Ok(p) => Ok(Some(p)), Err(e) => Err(e) }
        },
    },
{
    let Some((inventory, accepts)) = owner else {
        if rooted { return Err("adopted original inventory unavailable".to_string()); }
        let made = local();
        assert(local.ensures((), made));
        made?;
        return Ok(None);
    };
    if !accepts {
        return Err("original directory is outside the registered producer scope".to_string());
    }
    let created = if rooted { root(inventory, intent) } else { ordinary(inventory, intent) };
    assert(if rooted { root.ensures((inventory, intent), created) }
           else { ordinary.ensures((inventory, intent), created) });
    Ok(Some(created?))
}

pub(crate) fn directory_owner<T>(publication: Option<T>) -> (out: Result<T, String>)
    ensures match publication {
        Some(p) => out == Ok::<T, String>(p),
        None => out is Err && out->Err_0@ == "adopted original inventory unavailable"@,
    },
{
    match publication {
        Some(p) => Ok(p),
        None => Err("adopted original inventory unavailable".to_string()),
    }
}

/// An error must survive the remainder of the handoff. Do not drop the
/// recovery reference on a partial handoff or on a nonterminal reply.
pub(crate) fn finish_directory<S, K, R>(dependencies: Result<(), String>,
    terminal: bool, seal: S, keep: K, release: R) -> (out: Result<(), String>)
    where S: FnOnce() -> Result<(), String>, K: FnOnce() -> Result<(), String>,
        R: FnOnce() -> Result<(), String>,
    requires
        dependencies is Ok ==> seal.requires(()),
        dependencies is Ok && seal.ensures((), Ok(())) ==> keep.requires(()),
        dependencies is Ok && seal.ensures((), Ok(())) && keep.ensures((), Ok(()))
            && terminal ==> release.requires(()),
    ensures match dependencies {
        Err(_) => out == dependencies,
        Ok(()) => exists|sealed: Result<(), String>| #[trigger] seal.ensures((), sealed) &&
            if sealed is Err { out == sealed }
            else { exists|kept: Result<(), String>| #[trigger] keep.ensures((), kept)
                && if kept is Err || !terminal { out == kept } else { release.ensures((), out) } },
    },
{
    dependencies?;
    let sealed = seal();
    assert(seal.ensures((), sealed));
    sealed?;
    let kept = keep();
    assert(keep.ensures((), kept));
    kept?;
    if terminal { release() } else { Ok(()) }
}

pub(crate) fn directory_member<T, F>(leaf: Option<&str>, name: &str, resolve: F)
    -> (out: Result<T, String>)
    where F: FnOnce() -> Result<T, String>,
    requires (leaf is Some && leaf->Some_0@ == name@) ==> resolve.requires(()),
    ensures if leaf is Some && leaf->Some_0@ == name@ { resolve.ensures((), out) }
        else { out is Err && out->Err_0@ == "original must name one file within its publication"@ },
{
    if let Some(s) = leaf {
        if s == name { return resolve(); }
    }
    Err("original must name one file within its publication".to_string())
}

/// The verifier's canonical argument predicate fixes the argument count.
/// Only inspect the extension of the output in that same argument vector.
pub(crate) fn returned_library<'a, F, G>(member: bool, exit: i32, failed: bool, joined: bool,
    args: &'a Vec<String>, canonical: F, extension: G) -> (out: Option<&'a String>)
    where F: FnOnce(&'a Vec<String>) -> bool, G: FnOnce(&'a String) -> Option<&'a str>,
    requires
        !member && exit == 0 && !failed && joined ==> canonical.requires((args,)),
        !member && exit == 0 && !failed && joined && canonical.ensures((args,), true)
            ==> args@.len() == 12 && extension.requires((&args@[10],)),
    ensures if member || exit != 0 || failed || !joined { out is None }
        else { exists|valid: bool| #[trigger] canonical.ensures((args,), valid) &&
            if !valid { out is None } else {
                args@.len() == 12 && exists|suffix: Option<&str>|
                    #[trigger] extension.ensures((&args@[10],), suffix) &&
                    out == match suffix {
                        Some(ext) => if args@[0]@ == "--crate-type=lib"@ && ext@ == "rlib"@
                            || args@[0]@ == "--crate-type=cdylib"@ && (ext@ == "so"@ || ext@ == "dylib"@) {
                                Some(&args@[10])
                            } else { None },
                        None => None,
                    }
            } },
{
    if member || exit != 0 || failed || !joined { return None; }
    let valid = canonical(args);
    assert(canonical.ensures((args,), valid));
    if !valid { return None; }
    let kind = args[0].as_str();
    let output = &args[10];
    let suffix = extension(output);
    assert(extension.ensures((output,), suffix));
    if let Some(ext) = suffix {
        if kind == "--crate-type=lib" && ext == "rlib"
            || kind == "--crate-type=cdylib" && (ext == "so" || ext == "dylib") {
            return Some(output);
        }
    }
    None
}

pub(crate) fn directory_record<T,F>(executed: bool, retain: F) -> (out: Result<T, String>)
    where F: FnOnce() -> Result<T, String>,
    requires executed ==> retain.requires(()),
    ensures if executed { retain.ensures((), out) }
        else { out is Err && out->Err_0@ == "original directory has no executed process"@ },
{
    if !executed { return Err("original directory has no executed process".to_string()); }
    retain()
}

/// Preserve path validation errors before interpreting the native operation
/// suffix and comparing the actual parent of this compiler's output.
pub(crate) fn compiler_path<'a, F>(output: Option<&'a String>, inspect: F)
    -> (out: Result<&'a String, String>)
    where F: FnOnce(&'a String) -> Result<Option<(bool, bool)>, String>,
    requires output is Some ==> inspect.requires((output->Some_0,)),
    ensures match output {
        None => out is Err && out->Err_0@ == "no returned compiler output in this execution"@,
        Some(path) => exists|scope: Result<Option<(bool, bool)>, String>|
            #[trigger] inspect.ensures((path,), scope) && match scope {
                Err(e) => out == Err::<&String, String>(e),
                Ok(None) => out is Err && out->Err_0@ == "compiler original requires an operation directory"@,
                Ok(Some((index, parent))) => if index && parent {
                    out == Ok::<&String, String>(path)
                } else { out is Err && out->Err_0@ == "compiler output is outside its execution directory"@ },
            },
    },
{
    let Some(path) = output else {
        return Err("no returned compiler output in this execution".to_string());
    };
    let scope = inspect(path);
    assert(inspect.ensures((path,), scope));
    match scope? {
        None => Err("compiler original requires an operation directory".to_string()),
        Some((true, true)) => Ok(path),
        _ => Err("compiler output is outside its execution directory".to_string()),
    }
}

/// Only a regular operation result may be synchronized before disposal.
pub(crate) fn durable_result<F>(regular: Result<bool, String>, sync: F) -> (out: Result<(), String>)
    where F: FnOnce() -> Result<(), String>,
    requires regular == Ok::<bool, String>(true) ==> sync.requires(()),
    ensures match regular {
        Err(e) => out == Err::<(), String>(e),
        Ok(false) => out is Err && out->Err_0@ == "missing durable operation result"@,
        Ok(true) => sync.ensures((), out),
    },
{
    if !regular? { return Err("missing durable operation result".to_string()); }
    sync()
}

/// The second file may make the pair unusable even when the library
/// matched. Pass the two physical identities together or preserve both.
pub(crate) fn compiler_pair<D,F>(library: Result<String, String>, dependency: D, retire: F)
    -> (out: Result<(), String>)
    where D: FnOnce() -> Result<String, String>, F: FnOnce(String, String) -> Result<(), String>,
    requires library is Ok ==> dependency.requires(()),
        forall|id: String| library is Ok && #[trigger] dependency.ensures((), Ok::<String,String>(id))
            ==> retire.requires((library->Ok_0, id)),
    ensures match library {
        Err(e) => out == Err::<(), String>(e),
        Ok(lib) => exists|second: Result<String, String>| #[trigger] dependency.ensures((), second)
            && match second {
                Err(e) => out == Err::<(), String>(e),
                Ok(dep) => retire.ensures((lib, dep), out),
            },
    },
{
    let lib = library?;
    let second = dependency();
    assert(dependency.ensures((), second));
    retire(lib, second?)
}

/// The first deletion can persist when the second fails.
/// Synchronize the parent only after both removals succeed.
pub(crate) fn retire_files<'a, F, S>(protected: Result<(), String>, library: (&'a str, &'a str),
    dependency: (&'a str, &'a str), remove: F, sync: S) -> (out: Result<(), String>)
    where F: Fn(&'a str, &'a str) -> Result<(), String>, S: FnOnce() -> Result<(), String>,
    requires
        protected is Ok ==> remove.requires(library),
        protected is Ok && remove.ensures(library, Ok(())) ==> remove.requires(dependency),
        protected is Ok && remove.ensures(library, Ok(())) && remove.ensures(dependency, Ok(()))
            ==> sync.requires(()),
    ensures if protected is Err { out == protected } else {
        exists|first: Result<(), String>| #[trigger] remove.ensures(library, first) &&
            if first is Err { out == first } else {
                exists|second: Result<(), String>| #[trigger] remove.ensures(dependency, second) &&
                    if second is Err { out == second } else { sync.ensures((), out) }
            }
    },
{
    protected?;
    let first = remove(library.0, library.1);
    assert(remove.ensures(library, first));
    first?;
    let second = remove(dependency.0, dependency.1);
    assert(remove.ensures(dependency, second));
    second?;
    sync()
}

pub(crate) fn compiler_identity(expected: (&str, u64), identity: String, observed: (String, u64))
    -> (out: Result<String, String>)
    ensures if expected.0@ == observed.0@ && expected.1 == observed.1 {
        out == Ok::<String, String>(identity)
    } else {
        out is Err && out->Err_0@ == "operation original differs from the actual process result"@
    },
{
    if blob_matches(expected.0, expected.1, observed.0.as_str(), observed.1) {
        Ok(identity)
    } else { Err("operation original differs from the actual process result".to_string()) }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::retained_artifacts::retention::{self, Inventory, Publication};
#[cfg(not(verus_keep_ghost))]
use crate::{CommandSpec, ProcessEvidence, ProcessResult, no_symlink_parents, sha256};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    fs,
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
pub(super) struct Directory {
    path: String,
    reference: String,
    publication: Option<Publication>,
    executed: std::collections::BTreeSet<Option<String>>,
    rooted: bool,
    compiler_output: Option<String>,
}

#[cfg(not(verus_keep_ghost))]
impl Directory {
    // verus-boundary fe836d1b4fbe28d7b2bb8ef761e2470b4c554f9e4a6935b06868a7e1c83f97cc Supply open_directory with the adopted inventory and its scope. Materialize the chosen publication or create the unmanaged directory using the checked native path.
    pub(super) fn begin(
        root: &Path,
        producer: &str,
        path: String,
        reference: String,
        intent: Value,
        rooted: bool,
    ) -> Result<Self, String> {
        crate::units::artifact_path(&path)?;
        let absolute = no_symlink_parents(root, &path)?;
        fs::create_dir_all(
            absolute
                .parent()
                .ok_or("original directory has no parent")?,
        )
        .map_err(|e| e.to_string())?;
        no_symlink_parents(root, &path)?;
        let owner = Inventory::adopted(root)?.map(|inventory| {
            let accepts = inventory.accepts(producer, &path);
            (inventory, accepts)
        });
        let publication = open_directory(
            owner,
            rooted,
            intent,
            |inventory, intent| {
                let p = inventory.plan_rooted(producer, &path, intent, &reference)?;
                p.materialize()?;
                Ok(p)
            },
            |inventory, intent| {
                let p = inventory.plan(producer, &path, true, intent)?;
                p.materialize_for_reference(&reference)?;
                Ok(p)
            },
            || {
                fs::create_dir(&absolute).map_err(|e| {
                    format!("operation state {path}: {e}; preserve originals, do not redispatch")
                })
            },
        )?;
        Ok(Self {
            path,
            reference,
            publication,
            executed: Default::default(),
            rooted,
            compiler_output: None,
        })
    }

    // verus-boundary f54bc19a146d1bc74bca6fb40f9591dbe8236f0b449695849c175fe422e7c794 Borrow the live publication ID only after directory_owner accepts the capability.
    pub(super) fn identity(&self) -> Result<&str, String> {
        directory_owner(self.publication.as_ref()).map(Publication::id)
    }
    // verus-boundary a18d0e01672dba2b3391713e73274fa559d840e092cf901b858507c28ff70be3 Resolve the one admitted member on disk and pass its path to the owning publication.
    pub(super) fn create_member(&self, root: &Path, name: &str) -> Result<(), String> {
        let p = self.file(root, name)?;
        directory_owner(self.publication.as_ref())?.create_directory(&p)
    }
    // verus-boundary 236a2ec2109ab9a871981e907288bcb4a30449ffd8e5adc83828ecf79c23a149 Validate the relative path and its native parents before charging this publication for the requested file length.
    pub(super) fn reserve_file(
        &self,
        root: &Path,
        name: &str,
        length: u64,
    ) -> Result<PathBuf, String> {
        crate::relative_path(name)?;
        let p = no_symlink_parents(root, &format!("{}/{}", self.path, name))?;
        directory_owner(self.publication.as_ref())?.reserve_external_file(&p, length)?;
        Ok(p)
    }
    // verus-boundary ceed5355f3b75c60d8496fee6f847c0447e44a8bb6bb4b4d6208423a22ac677f Consume the publication returned by directory_owner and submit its JSON outcome to complete_sealed.
    pub(super) fn seal(self, outcome: Value) -> Result<(), String> {
        directory_owner(self.publication)?.complete_sealed(outcome)
    }
    // verus-boundary dba05f3e0b5d9f602b11092b184f709277e583a50c0774977df2badd2c9e108b Supply the OS basename and resolve parents only for a single component accepted by directory_member.
    fn file(&self, root: &Path, name: &str) -> Result<PathBuf, String> {
        directory_member(
            Path::new(name).file_name().and_then(|p| p.to_str()),
            name,
            || no_symlink_parents(root, &format!("{}/{name}", self.path)),
        )
    }

    // verus-boundary 093608a06cb4d56c236772ee2e89c413638ebddd87a16a223fffc230ad1b20d0 Encode JSON once, write the adopted bytes, and bind sync_after to the open directory before returning path, digest and length.
    pub(super) fn write(&self, root: &Path, name: &str, value: &Value) -> Result<Value, String> {
        let path = self.file(root, name)?;
        let bytes = serde_json::to_vec(value).map_err(|e| e.to_string())?;
        retention::sync_after(
            retention::write_adopted(self.publication.as_ref(), &path, &bytes),
            || {
                fs::File::open(root.join(&self.path))
                    .and_then(|dir| dir.sync_all())
                    .map_err(|e| e.to_string())
            },
        )?;
        Ok(
            json!({"path":format!("{}/{name}", self.path), "sha256":sha256(&bytes), "length":bytes.len()}),
        )
    }

    // verus-boundary c14d9f1432cbec1e25b91507bf8d8be1e583cd48e675e7284dbe468fb0fd1cf6 Bind admission to the attempt set, run the retained process, and supply its receipt, verifier arguments and native extension to returned_library.
    pub(super) fn execute(
        &mut self,
        root: &Path,
        command: &CommandSpec,
        digest: &str,
        member: Option<&str>,
    ) -> Result<ProcessResult, String> {
        require_execution(directory_execution(self.rooted, member.is_some(), || {
            self.executed.insert(member.map(str::to_owned))
        }))?;
        let directory = match member {
            None => no_symlink_parents(root, &self.path)?,
            Some(name) => self.file(root, name)?,
        };
        let file = |name: &str| {
            let relative = directory.join(name);
            no_symlink_parents(
                root,
                relative
                    .strip_prefix(root)
                    .map_err(|e| e.to_string())?
                    .to_str()
                    .ok_or("non UTF-8 original path")?,
            )
        };
        let stdout = file("stdout")?;
        let stderr = file("stderr")?;
        let launch = file("launch.json")?;
        let evidence = ProcessEvidence {
            root,
            stdout: &stdout,
            stderr: &stderr,
            launch: &launch,
            publication: self.publication.as_ref(),
        };
        let process = crate::run_process_observed_retained(root, command, &[], digest, &evidence)?;
        if let Some(output) = returned_library(
            member.is_some(),
            process.exit_code,
            process.failure.is_some(),
            process.owned_work_joined,
            &command.args,
            crate::verified_verifier::canonical_verifier_arguments,
            |output| Path::new(output).extension().and_then(|s| s.to_str()),
        ) {
            self.compiler_output = Some(output.clone());
        }
        Ok(process)
    }

    // verus-boundary 268798b1133e17edf9e227a876a036425646e12a188dd86771ee7debaf8fea3c Bind directory_record to the actual execution set, retained process receipt and observed stream lengths.
    pub(super) fn evidence(&self, root: &Path, process: &ProcessResult) -> Result<Value, String> {
        directory_record(self.executed.contains(&None), || {
            let names =
                ["stdout", "stderr", "launch.json"].map(|name| format!("{}/{name}", self.path));
            let record = crate::scoped_report::retain_process_evidence(
                root, process, &names[0], &names[1], &names[2],
            )?;
            let length = |name| {
                fs::symlink_metadata(self.file(root, name)?)
                    .map(|m| m.len())
                    .map_err(|e| e.to_string())
            };
            Ok(
                json!({"record":record,"stdout_length":length("stdout")?, "stderr_length":length("stderr")?}),
            )
        })
    }

    /// The original process chose these two compiler outputs and has joined. Verify both before retiring either.
    // verus-boundary 2bcc7a9e7bc54acb359ef811dc73a584b66907d82b87bdb3dd2d43b57276d0ef Supply compiler_path, durable_result, compiler_pair and retire_files with live paths, identities, lease checks, removals and directory sync.
    pub(super) fn dispose_compiler(
        &self,
        root: &Path,
        library: (&str, u64),
        dependency: (&str, u64),
    ) -> Result<(), String> {
        let output = compiler_path(self.compiler_output.as_ref(), |path| {
            crate::units::artifact_path(path)?;
            Ok(self.path.rsplit_once(".operation-").map(|(run, index)| {
                (
                    index.parse::<usize>().is_ok(),
                    Path::new(path).parent() == Some(Path::new(run)),
                )
            }))
        })?;
        // A compiler return is durable before the two replaceable outputs may be removed.
        durable_result(
            fs::symlink_metadata(self.file(root, "result.json")?)
                .map(|result| result.is_file())
                .map_err(|e| e.to_string()),
            || {
                fs::File::open(self.file(root, "result.json")?)
                    .and_then(|file| file.sync_all())
                    .map_err(|e| e.to_string())
            },
        )?;
        let dep = format!("{output}.d");
        let inspect = |relative: &str, expected: (&str, u64)| {
            let path = no_symlink_parents(root, relative)?;
            let identity = crate::artifact_disposal::identity(&path)?;
            compiler_identity(expected, identity, crate::file_identity(&path)?)
        };
        compiler_pair(
            inspect(output, library),
            || inspect(&dep, dependency),
            |lib_id, dep_id| {
                let parent = Path::new(output)
                    .parent()
                    .and_then(Path::to_str)
                    .ok_or("compiler output parent")?;
                retire_files(
                    crate::artifact_disposal::source_safe(root, parent),
                    (output.as_str(), lib_id.as_str()),
                    (dep.as_str(), dep_id.as_str()),
                    |relative, identity| {
                        crate::artifact_disposal::dispose_entry(root, relative, identity, || {
                            self.check_write()
                        })
                    },
                    || {
                        fs::File::open(no_symlink_parents(root, parent)?)
                            .and_then(|f| f.sync_all())
                            .map_err(|e| e.to_string())
                    },
                )
            },
        )
    }

    // verus-boundary 9be19f2cb7213a3d2a0c9ce7765905ba49643d2fe6331984016db7bb1c9f6a1f Lend the optional publication to optional_effect for a live lease and zero-byte budget check.
    pub(super) fn check_write(&self) -> Result<(), String> {
        super::protocol::optional_effect(self.publication.as_ref(), |p| p.check_length(0))
    }

    // verus-boundary 69c1f7511f5234da48bbd9b417036699a363f66565fb96ea474a2d5a90f3a324 Supply finish_directory with this session's dependency, sealing, diagnostic and reference operations on live inventory handles.
    pub(super) fn finish(
        self,
        inventory: Option<&Inventory>,
        terminal: bool,
        outcome: Value,
        inputs: &[String],
    ) -> Result<(), String> {
        use super::protocol::optional_effect;

        finish_directory(
            optional_effect(inventory, |i| i.dependencies_paths(&self.path, inputs)),
            terminal,
            || optional_effect(self.publication, |p| p.complete_sealed(outcome)),
            || optional_effect(inventory, |i| i.retain_diagnostic_path(&self.path)),
            || optional_effect(inventory, |i| i.reference_paths(&self.reference, &[])),
        )
    }
}
