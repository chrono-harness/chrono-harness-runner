//! A serial Verus operation with compiler-managed imports from fixed Git inputs.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// A selected producer is the first matching crate strictly before the consumer.
pub fn prior_producer(names: &[String], name: &str, end: usize) -> (result: Option<usize>)
    requires end <= names.len(),
    ensures
        match result {
            Some(index) => index < end && names@[index as int]@ == name@
                && forall|i: int| 0 <= i < index ==> (#[trigger] names@[i])@ != name@,
            None => forall|i: int| 0 <= i < end ==> (#[trigger] names@[i])@ != name@,
        },
{
    let requested = name.to_owned();
    let mut index = 0;
    while index < end
        invariant index <= end <= names.len(),
            requested@ == name@,
            forall|i: int| 0 <= i < index ==> (#[trigger] names@[i])@ != name@,
        decreases end - index,
    {
        if names[index] == requested { return Some(index); }
        index += 1;
    }
    None
}
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use runtime::run;

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use crate::{
        CommandSpec, ProcessResult, facts, file_identity, no_symlink_parents,
        route_evidence::CompilerReportReader, run_process_observed, sha256,
    };
    use chrono_verifier::{
        CompilerReportRead, OutputContract, accepts_report,
        sources::{
            SourceBinding, canonical_source_name, compiler_dependency_paths,
            matches_dependency_content, normalize_relative_path,
        },
    };
    use serde::{Deserialize, Serialize};
    use std::{
        collections::{BTreeMap, BTreeSet},
        fs::{self, File},
        io::{Read, Write},
        path::{Path, PathBuf},
    };

    const REQUEST_LIMIT: u64 = 1 << 20;
    const DIAGNOSTIC_LIMIT: usize = 1 << 20;

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Request {
        compiler: String,
        compiler_sha256: String,
        version: String,
        commit: String,
        units: Vec<Unit>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Unit {
        name: String,
        repository: PathBuf,
        commit: String,
        root: String,
        sources: Vec<String>,
        imports: Vec<String>,
    }

    #[derive(Serialize)]
    struct Identity {
        sha256: String,
        length: u64,
    }

    #[derive(Serialize)]
    struct Artifact {
        path: PathBuf,
        identity: Identity,
    }

    impl Artifact {
        fn observe(directory: &Path, name: &str) -> Result<Self, String> {
            let path = no_symlink_parents(directory, name)?;
            let (sha256, length) = file_identity(&path)?;
            if length == 0 {
                return Err(format!("empty compiler artifact: {name}"));
            }
            Ok(Self {
                path,
                identity: Identity { sha256, length },
            })
        }

        fn check(&self) -> Result<(), String> {
            let parent = self.path.parent().ok_or("missing artifact directory")?;
            let name = self
                .path
                .file_name()
                .and_then(|name| name.to_str())
                .ok_or("missing artifact name")?;
            let path = no_symlink_parents(parent, name)?;
            let (digest, length) = file_identity(&path)?;
            if self.identity.sha256 != digest || self.identity.length != length {
                return Err(format!(
                    "changed compiler artifact: {}",
                    self.path.display()
                ));
            }
            Ok(())
        }
    }

    #[derive(Serialize)]
    struct CrateOutput {
        library: Artifact,
        vir: Artifact,
    }

    #[derive(Serialize)]
    struct Original<'a> {
        manifest_sha256: &'a str,
        crate_name: &'a str,
        revision: &'a str,
        tree: &'a str,
        root: &'a str,
        argv: &'a [String],
        cwd: &'a Path,
        compiler_sha256: &'a str,
        exit: i32,
        signal: Option<i32>,
        stdout: &'a [u8],
        stderr: &'a [u8],
        dependency: Option<&'a [u8]>,
        output: Option<&'a CrateOutput>,
        error: Option<&'a str>,
    }

    fn crate_name(name: &str) -> bool {
        let mut bytes = name.bytes();
        bytes
            .next()
            .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
            && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
            && !matches!(
                name,
                "_" | "builtin" | "builtin_macros" | "vstd" | "core" | "alloc" | "std"
            )
    }

    fn source_path(path: &str) -> bool {
        canonical_source_name(path)
            && path
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b"/._-".contains(&b))
            && !path.starts_with('-')
    }

    fn plan(request: &Request) -> Result<Vec<Vec<usize>>, String> {
        if request.units.len() < 2 || request.units.len() > 16 {
            return Err("expected 2 to 16 explicitly ordered proof crates".into());
        }
        let names: Vec<_> = request.units.iter().map(|unit| unit.name.clone()).collect();
        let mut imports = Vec::new();
        for (index, unit) in request.units.iter().enumerate() {
            if !crate_name(&unit.name) {
                return Err(format!("invalid crate name {}", unit.name));
            }
            if super::prior_producer(&names, &unit.name, index).is_some() {
                return Err(format!("duplicate crate name {}", unit.name));
            }
            crate::facts::full_oid(&unit.commit)?;
            let files: BTreeSet<_> = unit.sources.iter().collect();
            if !unit.root.ends_with(".rs")
                || !files.contains(&unit.root)
                || files.len() != unit.sources.len()
                || !files.iter().all(|path| source_path(path))
            {
                return Err(format!("invalid declared sources for {}", unit.name));
            }
            let mut selected = Vec::new();
            for name in &unit.imports {
                let producer = super::prior_producer(&names, name, index)
                    .ok_or_else(|| format!("unavailable prior producer {name}"))?;
                if selected.contains(&producer) {
                    return Err(format!("duplicate import {name}"));
                }
                selected.push(producer);
            }
            imports.push(selected);
        }
        let mut used = BTreeSet::from([imports.len() - 1]);
        for (unit, dependencies) in imports.iter().enumerate().rev() {
            if !used.contains(&unit) {
                return Err(format!("unused producer {}", names[unit]));
            }
            used.extend(dependencies);
        }
        Ok(imports)
    }

    fn reachable_producers(plan: &[Vec<usize>], target: usize) -> BTreeSet<usize> {
        let mut reachable: BTreeSet<_> = plan[target].iter().copied().collect();
        for producer in (0..target).rev() {
            if reachable.contains(&producer) {
                reachable.extend(&plan[producer]);
            }
        }
        reachable
    }

    fn stage(
        unit: &Unit,
        repository: &Path,
        directory: &Path,
    ) -> Result<(String, BTreeMap<String, Identity>), String> {
        let reader = facts::Reader::legacy();
        let tree = reader.verify_oid(repository, &unit.commit)?;
        let entries = reader.tree(repository, &unit.commit)?;
        for path in &unit.sources {
            if !entries
                .get(path)
                .is_some_and(|item| matches!(item.mode.as_str(), "100644" | "100755"))
            {
                return Err(format!("not a regular file in {}: {path}", unit.commit));
            }
        }
        let inputs = reader.blobs(repository, &unit.commit, &unit.sources)?;
        if inputs.len() != unit.sources.len() {
            return Err("incomplete fixed source inputs".into());
        }
        let mut sources = BTreeMap::new();
        for (path, bytes) in unit.sources.iter().zip(inputs) {
            let file = directory.join(path);
            fs::create_dir_all(file.parent().unwrap()).map_err(|e| e.to_string())?;
            fs::write(file, &bytes).map_err(|e| e.to_string())?;
            sources.insert(
                path.clone(),
                Identity {
                    sha256: sha256(&bytes),
                    length: bytes.len() as u64,
                },
            );
        }
        Ok((tree, sources))
    }

    fn check_dependency(
        raw: &[u8],
        output: &str,
        sources: &BTreeMap<String, Identity>,
    ) -> Result<(), String> {
        let paths = compiler_dependency_paths(raw, output.as_bytes())
            .ok_or("invalid compiler dep-info root")?;
        let mut seen = BTreeSet::new();
        let mut bindings = Vec::new();
        for path in paths {
            let normalized =
                normalize_relative_path(&path).ok_or("compiler input escapes declared root")?;
            let text = std::str::from_utf8(&normalized).map_err(|e| e.to_string())?;
            let identity = sources
                .get(text)
                .ok_or_else(|| format!("undeclared compiler input: {text}"))?;
            if !seen.insert(text.to_owned()) {
                return Err(format!("repeated compiler input: {text}"));
            }
            bindings.push(SourceBinding {
                sha256: identity.sha256.as_bytes().to_vec(),
                length: identity.length,
                path,
            });
        }
        if seen.len() != sources.len()
            || !matches_dependency_content(raw, output.as_bytes(), &bindings)
        {
            return Err("compiler dep-info disagrees with fixed sources".into());
        }
        Ok(())
    }

    fn check_report(
        process: &ProcessResult,
        contract: &OutputContract,
        compiler: &str,
    ) -> Result<(), String> {
        if !crate::native_source::complete_execution(
            process.exit_code,
            process.failure.is_some(),
            process.owned_work_joined,
            process.stdout_complete,
            process.stderr_complete,
        ) {
            return Err(format!("Verus exited {}", process.exit_code));
        }
        if process.sha256 != compiler {
            return Err("executed compiler digest differs".into());
        }
        let report = CompilerReportReader
            .decode(&process.stdout_bytes)
            .ok_or("missing original Verus report")?;
        if !accepts_report(&report, contract) {
            return Err("Verus version, revision or whole-crate result rejected".into());
        }
        Ok(())
    }

    pub(crate) fn run(root: &Path, manifest: &Path, mut output: impl Write) -> Result<u8, String> {
        let mut raw = Vec::new();
        File::open(manifest)
            .and_then(|file| file.take(REQUEST_LIMIT + 1).read_to_end(&mut raw))
            .map_err(|e| e.to_string())?;
        if raw.len() as u64 > REQUEST_LIMIT {
            return Err("oversized cross-crate proof request".into());
        }
        let manifest_sha256 = sha256(&raw);
        let request: Request = serde_json::from_slice(&raw).map_err(|e| e.to_string())?;
        let dependencies = plan(&request)?;
        let compiler = crate::resolve_program(root, &request.compiler, None)?;
        let compiler_name = compiler.to_str().ok_or("non-UTF-8 compiler path")?;
        if file_identity(&compiler)?.0 != request.compiler_sha256 {
            return Err("configured Verus compiler digest differs".into());
        }
        let contract = OutputContract {
            version: request.version,
            commit: request.commit,
        };
        chrono_verifier::validate_contract(&Some(contract.clone()))?;
        let scratch = tempfile::tempdir().map_err(|e| e.to_string())?;
        let mut finished: Vec<CrateOutput> = Vec::new();
        for (index, unit) in request.units.iter().enumerate() {
            let source = scratch.path().join(format!("source-{index}"));
            let artifacts = scratch.path().join(format!("artifacts-{index}"));
            fs::create_dir(&artifacts).map_err(|e| e.to_string())?;
            let (tree, inputs) = stage(unit, &root.join(&unit.repository), &source)?;
            let library = format!("lib{}.rlib", unit.name);
            let vir = format!("{}.vir", unit.name);
            let destination = artifacts.join(&library);
            let destination = destination.to_str().ok_or("non-UTF-8 library path")?;
            let mut args = vec![
                "--crate-type=lib".into(),
                "--no-cheating".into(),
                "--no-external-by-default".into(),
                "--num-threads".into(),
                "2".into(),
                "--output-json".into(),
                "--compile".into(),
                String::from_utf8(chrono_verifier::compiler_outputs(destination))
                    .map_err(|e| e.to_string())?,
                unit.root.clone(),
                "-o".into(),
                destination.into(),
                "-Zchecksum-hash-algorithm=sha256".into(),
                "--edition=2021".into(),
                "--crate-name".into(),
                unit.name.clone(),
                "--export".into(),
                artifacts
                    .join(&vir)
                    .to_str()
                    .ok_or("non-UTF-8 VIR path")?
                    .into(),
            ];
            let imports = &dependencies[index];
            let reachable = reachable_producers(&dependencies, index);
            for index in &reachable {
                finished[*index].vir.check()?;
                finished[*index].library.check()?;
                if !imports.contains(index) {
                    let path = finished[*index].library.path.parent().unwrap();
                    args.extend(["-L".into(), format!("dependency={}", path.display())]);
                }
            }
            for index in imports {
                let producer = &finished[*index];
                let name = &request.units[*index].name;
                args.extend([
                    "--import".into(),
                    format!("{name}={}", producer.vir.path.display()),
                    "--extern".into(),
                    format!("{name}={}", producer.library.path.display()),
                ]);
            }
            let env = ["HOME", "PATH", "RUSTUP_HOME", "RUSTUP_TOOLCHAIN"]
                .into_iter()
                .filter_map(|key| std::env::var(key).ok().map(|value| (key.into(), value)))
                .collect();
            let process = run_process_observed(
                &source,
                &CommandSpec {
                    program: compiler_name.into(),
                    args,
                    env,
                    timeout_seconds: 120,
                    output_limit_bytes: DIAGNOSTIC_LIMIT,
                },
                &[],
                &request.compiler_sha256,
            )?;
            let dependency =
                no_symlink_parents(&artifacts, &format!("{library}.d")).and_then(|path| {
                    let mut contents = Vec::new();
                    File::open(&path)
                        .and_then(|file| file.take(REQUEST_LIMIT + 1).read_to_end(&mut contents))
                        .map_err(|e| e.to_string())?;
                    if contents.len() as u64 > REQUEST_LIMIT {
                        return Err("oversized compiler dep-info".into());
                    }
                    Ok(contents)
                });
            let admitted = check_report(&process, &contract, &request.compiler_sha256)
                .and_then(|()| {
                    check_dependency(
                        dependency.as_deref().map_err(String::as_str)?,
                        destination,
                        &inputs,
                    )
                })
                .and_then(|()| {
                    for index in reachable {
                        finished[index].vir.check()?;
                        finished[index].library.check()?;
                    }
                    Ok(CrateOutput {
                        library: Artifact::observe(&artifacts, &library)?,
                        vir: Artifact::observe(&artifacts, &vir)?,
                    })
                });
            let original = Original {
                manifest_sha256: &manifest_sha256,
                crate_name: &unit.name,
                revision: &unit.commit,
                tree: &tree,
                root: &unit.root,
                argv: &process.argv,
                cwd: &process.cwd,
                compiler_sha256: &process.sha256,
                exit: process.exit_code,
                signal: process.exit_signal,
                stdout: &process.stdout_bytes,
                stderr: &process.stderr_bytes,
                dependency: dependency.as_deref().ok(),
                output: admitted.as_ref().ok(),
                error: admitted.as_ref().err().map(String::as_str),
            };
            serde_json::to_writer(&mut output, &original).map_err(|e| e.to_string())?;
            output
                .write_all(b"\n")
                .and_then(|()| output.flush())
                .map_err(|e| e.to_string())?;
            match admitted {
                Ok(artifacts) => finished.push(artifacts),
                Err(_) => {
                    return Ok(u8::try_from(process.exit_code)
                        .ok()
                        .filter(|c| *c != 0)
                        .unwrap_or(1));
                }
            }
        }
        Ok(0)
    }
}
