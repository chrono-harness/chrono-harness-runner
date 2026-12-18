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
pub(crate) use runtime::{Scheduled, head, replay, replay_file, run, run_scheduled};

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
    const ARTIFACT_LIMIT: usize = 32 << 20;
    const ARCHIVE_HEADER: &[u8] = b"chrono-verus-cross-zlib-v1\n";
    const ARCHIVE_LIMIT: usize = crate::verified_limits::MAX_OUTPUT_BYTES;

    #[derive(Default)]
    struct ArchiveBuffer(Vec<u8>);

    impl Write for ArchiveBuffer {
        fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
            if bytes.len() > ARCHIVE_LIMIT - self.0.len() {
                return Err(std::io::Error::other(
                    "scheduled archive exceeds its decoded limit",
                ));
            }
            self.0.extend_from_slice(bytes);
            Ok(bytes.len())
        }

        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }

    impl ArchiveBuffer {
        fn publish(self, mut output: impl Write) -> Result<(), String> {
            if self.0.is_empty() {
                return Ok(());
            }
            let packed = miniz_oxide::deflate::compress_to_vec_zlib(&self.0, 6);
            if packed.len() > ARCHIVE_LIMIT - ARCHIVE_HEADER.len() - 8 {
                return Err("scheduled archive exceeds its encoded limit".into());
            }
            output
                .write_all(ARCHIVE_HEADER)
                .and_then(|()| output.write_all(&(self.0.len() as u64).to_be_bytes()))
                .and_then(|()| output.write_all(&packed))
                .and_then(|()| output.flush())
                .map_err(|e| e.to_string())
        }
    }

    fn unpack_archive(archive: &[u8]) -> Result<Vec<u8>, String> {
        use miniz_oxide::{
            DataFormat, MZFlush, MZStatus,
            inflate::stream::{InflateState, inflate},
        };

        let payload = archive
            .strip_prefix(ARCHIVE_HEADER)
            .ok_or("missing scheduled archive header")?;
        let (length, packed) = payload
            .split_at_checked(8)
            .ok_or("missing scheduled archive length")?;
        let length = usize::try_from(u64::from_be_bytes(length.try_into().unwrap()))
            .ok()
            .filter(|n| (1..=ARCHIVE_LIMIT).contains(n))
            .ok_or("invalid scheduled archive length")?;
        if archive.len() > ARCHIVE_LIMIT {
            return Err("scheduled archive exceeds its encoded limit".into());
        }
        let mut decoded = vec![0; length];
        let result = inflate(
            &mut InflateState::new_boxed(DataFormat::Zlib),
            packed,
            &mut decoded,
            MZFlush::Finish,
        );
        if result.status != Ok(MZStatus::StreamEnd)
            || result.bytes_consumed != packed.len()
            || result.bytes_written != length
        {
            return Err("invalid scheduled archive stream or length".into());
        }
        Ok(decoded)
    }

    pub(crate) struct Scheduled<'a> {
        pub(crate) manifest: &'a str,
        pub(crate) compiler: &'a str,
        pub(crate) roots: &'a [String],
    }

    impl<'a> Scheduled<'a> {
        pub(crate) fn parse(argv: &'a [String]) -> Result<Option<Self>, String> {
            if argv.first().is_none_or(|a| a != "verus-cross-v1") {
                return Ok(None);
            }
            match argv {
                [_, mode, manifest, compiler, roots @ ..]
                    if mode == "--scheduled"
                        && source_path(manifest)
                        && crate::verified_identifiers::valid_digest_text(compiler)
                        && !roots.is_empty()
                        && roots.len() <= 16
                        && roots.iter().all(|r| source_path(r) && r.ends_with(".rs"))
                        && roots.iter().collect::<BTreeSet<_>>().len() == roots.len() =>
                {
                    Ok(Some(Self {
                        manifest,
                        compiler,
                        roots,
                    }))
                }
                _ => Err("invalid scheduled cross-crate method".into()),
            }
        }

        pub(crate) fn manifest_at(
            &self,
            root: &Path,
            candidate: &str,
            reader: &facts::Reader,
        ) -> Result<Vec<u8>, String> {
            let tree = reader.tree(root, candidate)?;
            if !tree
                .get(self.manifest)
                .is_some_and(|entry| matches!(entry.mode.as_str(), "100644" | "100755"))
            {
                return Err("scheduled manifest is not a fixed regular Git file".into());
            }
            reader.blob(root, candidate, self.manifest)
        }
    }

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
        repository: String,
        commit: String,
        root: String,
        sources: Vec<String>,
        imports: Vec<String>,
    }

    #[derive(Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    struct Identity {
        sha256: String,
        length: u64,
    }

    #[derive(Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    struct Artifact {
        path: PathBuf,
        identity: Identity,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        compressed: Option<String>,
    }

    impl Artifact {
        fn observe(directory: &Path, name: &str, archive: bool) -> Result<Self, String> {
            let path = no_symlink_parents(directory, name)?;
            let (sha256, length) = file_identity(&path)?;
            if length == 0 {
                return Err(format!("empty compiler artifact: {name}"));
            }
            let compressed = if archive {
                let bytes = bounded(
                    File::open(&path).map_err(|e| e.to_string())?,
                    ARTIFACT_LIMIT,
                )?;
                if length != bytes.len() as u64 || crate::sha256(&bytes) != sha256 {
                    return Err("compiler artifact changed while archiving".into());
                }
                let packed = miniz_oxide::deflate::compress_to_vec_zlib(&bytes, 6);
                Some(crate::checkout::object_id_text(&packed))
            } else {
                None
            };
            Ok(Self {
                path,
                identity: Identity { sha256, length },
                compressed,
            })
        }

        fn replay(&self, path: &Path) -> Result<(), String> {
            if self.path != path {
                return Err("compiler artifact path differs from paired output".into());
            }
            let raw = self
                .compressed
                .as_ref()
                .ok_or("missing paired artifact bytes")?;
            let compressed = crate::full::decode_hex(raw)?;
            let length = usize::try_from(self.identity.length)
                .ok()
                .filter(|n| (1..=ARTIFACT_LIMIT).contains(n))
                .ok_or("invalid paired artifact size")?;
            let decoded =
                miniz_oxide::inflate::decompress_to_vec_zlib_with_limit(&compressed, length)
                    .map_err(|_| "invalid compressed paired artifact")?;
            if decoded.len() != length || sha256(&decoded) != self.identity.sha256 {
                return Err(format!("paired artifact bytes differ: {}", path.display()));
            }
            Ok(())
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

    #[derive(Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    struct CrateOutput {
        library: Artifact,
        vir: Artifact,
    }

    #[derive(Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    struct Original {
        manifest_sha256: String,
        crate_name: String,
        revision: String,
        tree: String,
        root: String,
        argv: Vec<String>,
        cwd: PathBuf,
        compiler_sha256: String,
        exit: i32,
        signal: Option<i32>,
        stdout: Vec<u8>,
        stderr: Vec<u8>,
        dependency: Option<Vec<u8>>,
        output: Option<CrateOutput>,
        error: Option<String>,
    }

    fn bounded(input: impl Read, limit: usize) -> Result<Vec<u8>, String> {
        let mut bytes = Vec::new();
        input
            .take(limit as u64 + 1)
            .read_to_end(&mut bytes)
            .map_err(|e| e.to_string())?;
        if bytes.len() > limit {
            return Err("cross-crate input exceeds its byte limit".into());
        }
        Ok(bytes)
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
        directory: Option<&Path>,
        reader: &facts::Reader,
    ) -> Result<(String, BTreeMap<String, Identity>), String> {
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
            if let Some(directory) = directory {
                let file = directory.join(path);
                fs::create_dir_all(file.parent().unwrap()).map_err(|e| e.to_string())?;
                fs::write(file, &bytes).map_err(|e| e.to_string())?;
            }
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

    fn fixed_sources(
        root: &Path,
        unit: &Unit,
        directory: Option<&Path>,
        candidate_reader: &facts::Reader,
        scheduled: bool,
    ) -> Result<(String, BTreeMap<String, Identity>), String> {
        if unit.repository == "." {
            stage(unit, root, directory, candidate_reader)
        } else {
            // The host reader is bound to its candidate checkout. An external
            // pin is resolved in its own explicitly selected object database.
            let repository = if scheduled {
                no_symlink_parents(root, &unit.repository)?
            } else {
                root.join(&unit.repository)
            };
            let reader = if scheduled {
                facts::Reader::local()
            } else {
                facts::Reader::legacy()
            };
            if scheduled {
                check_checkout_root(&repository, &reader)?;
            }
            stage(unit, &repository, directory, &reader)
        }
    }

    fn check_checkout_root(root: &Path, reader: &facts::Reader) -> Result<(), String> {
        let canonical = root.canonicalize().map_err(|e| e.to_string())?;
        if !fs::symlink_metadata(root.join(".git"))
            .is_ok_and(|metadata| metadata.is_file() || metadata.is_dir())
        {
            return Err("scheduled proof requires an explicit Git checkout root".into());
        }
        let top = reader.git(root, &["rev-parse", "--show-toplevel"])?;
        let top = std::str::from_utf8(&top).map_err(|e| e.to_string())?;
        if top.strip_suffix('\n').map(Path::new) != Some(canonical.as_path()) {
            return Err("scheduled proof requires an explicit Git checkout root".into());
        }
        Ok(())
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

    pub(crate) fn head(root: &Path, reader: &facts::Reader) -> Result<String, String> {
        let result = reader.git(root, &["rev-parse", "--verify", "HEAD^{commit}"])?;
        let oid = std::str::from_utf8(&result)
            .map_err(|e| e.to_string())?
            .trim();
        facts::full_oid(oid)?;
        Ok(oid.to_owned())
    }

    fn request(raw: &[u8], fixed: Option<(&Scheduled<'_>, &str)>) -> Result<Request, String> {
        if raw.len() > REQUEST_LIMIT as usize {
            return Err("oversized cross-crate proof request".into());
        }
        let mut request: Request = serde_json::from_slice(raw).map_err(|e| e.to_string())?;
        if let Some((method, candidate)) = fixed {
            facts::full_oid(candidate)?;
            if request.compiler != "verus" || request.compiler_sha256 != method.compiler {
                return Err("cross-crate compiler differs from the scheduled method".into());
            }
            if !request
                .units
                .last()
                .is_some_and(|unit| unit.commit == "candidate")
            {
                return Err("the final proof root must use the scheduled candidate".into());
            }
            let mut roots = Vec::new();
            for unit in &mut request.units {
                if unit.commit == "candidate" && unit.repository == "." {
                    unit.commit = candidate.to_owned();
                    roots.push(&unit.root);
                } else if !source_path(&unit.repository) {
                    return Err(
                        "external proof repository must be a canonical host-relative path".into(),
                    );
                }
            }
            if !roots.into_iter().eq(method.roots) {
                return Err("manifest roots differ from scheduled candidate roots".into());
            }
        }
        Ok(request)
    }

    fn output_paths(scratch: &Path, index: usize, name: &str) -> (PathBuf, PathBuf) {
        let dir = scratch.join(format!("artifacts-{index}"));
        (
            dir.join(format!("lib{name}.rlib")),
            dir.join(format!("{name}.vir")),
        )
    }

    fn arguments(
        request: &Request,
        plan: &[Vec<usize>],
        scratch: &Path,
        index: usize,
    ) -> Result<Vec<String>, String> {
        let unit = &request.units[index];
        let (library, vir) = output_paths(scratch, index, &unit.name);
        let destination = library.to_str().ok_or("non-UTF-8 library path")?;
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
            vir.to_str().ok_or("non-UTF-8 VIR path")?.into(),
        ];
        let direct = &plan[index];
        for producer in reachable_producers(plan, index) {
            if !direct.contains(&producer) {
                let directory = scratch.join(format!("artifacts-{producer}"));
                args.extend(["-L".into(), format!("dependency={}", directory.display())]);
            }
        }
        for producer in direct {
            let name = &request.units[*producer].name;
            let (library, vir) = output_paths(scratch, *producer, name);
            args.extend([
                "--import".into(),
                format!("{name}={}", vir.display()),
                "--extern".into(),
                format!("{name}={}", library.display()),
            ]);
        }
        Ok(args)
    }

    fn contract(request: &Request) -> Result<OutputContract, String> {
        let expected = OutputContract {
            version: request.version.clone(),
            commit: request.commit.clone(),
        };
        chrono_verifier::validate_contract(&Some(expected.clone()))?;
        Ok(expected)
    }

    pub(crate) fn run(root: &Path, manifest: &Path, output: impl Write) -> Result<u8, String> {
        let raw = bounded(
            File::open(manifest).map_err(|e| e.to_string())?,
            REQUEST_LIMIT as usize,
        )?;
        let request = request(&raw, None)?;
        execute(
            root,
            &raw,
            &request,
            false,
            &facts::Reader::legacy(),
            output,
        )
    }

    pub(crate) fn run_scheduled(
        root: &Path,
        method: Scheduled<'_>,
        output: impl Write,
    ) -> Result<u8, String> {
        let reader = facts::Reader::local();
        check_checkout_root(root, &reader)?;
        let candidate = head(root, &reader)?;
        let raw = method.manifest_at(root, &candidate, &reader)?;
        let request = request(&raw, Some((&method, &candidate)))?;
        let mut archive = ArchiveBuffer::default();
        let result = execute(root, &raw, &request, true, &reader, &mut archive);
        archive.publish(output)?;
        result
    }

    fn execute(
        root: &Path,
        raw: &[u8],
        request: &Request,
        archive: bool,
        reader: &facts::Reader,
        mut output: impl Write,
    ) -> Result<u8, String> {
        let dependencies = plan(request)?;
        let compiler = crate::resolve_program(root, &request.compiler, None)?;
        let compiler_name = compiler.to_str().ok_or("non-UTF-8 compiler path")?;
        if file_identity(&compiler)?.0 != request.compiler_sha256 {
            return Err("configured Verus compiler digest differs".into());
        }
        let contract = contract(request)?;
        let scratch = tempfile::tempdir().map_err(|e| e.to_string())?;
        let mut finished: Vec<CrateOutput> = Vec::new();
        let manifest_sha256 = sha256(raw);
        let env: BTreeMap<String, String> = ["HOME", "PATH", "RUSTUP_HOME", "RUSTUP_TOOLCHAIN"]
            .into_iter()
            .filter_map(|key| std::env::var(key).ok().map(|value| (key.into(), value)))
            .collect();
        for (index, unit) in request.units.iter().enumerate() {
            let source = scratch.path().join(format!("source-{index}"));
            let artifacts = scratch.path().join(format!("artifacts-{index}"));
            fs::create_dir(&artifacts).map_err(|e| e.to_string())?;
            let (tree, inputs) = fixed_sources(root, unit, Some(&source), reader, archive)?;
            let (library, _) = output_paths(scratch.path(), index, &unit.name);
            let destination = library.to_str().ok_or("non-UTF-8 library path")?;
            let reachable = reachable_producers(&dependencies, index);
            for producer in &reachable {
                finished[*producer].vir.check()?;
                finished[*producer].library.check()?;
            }
            let process = run_process_observed(
                &source,
                &CommandSpec {
                    program: compiler_name.into(),
                    args: arguments(request, &dependencies, scratch.path(), index)?,
                    env: env.clone(),
                    timeout_seconds: 120,
                    output_limit_bytes: DIAGNOSTIC_LIMIT,
                },
                &[],
                &request.compiler_sha256,
            )?;
            let dependency = no_symlink_parents(&artifacts, &format!("lib{}.rlib.d", unit.name))
                .and_then(|path| {
                    bounded(
                        File::open(path).map_err(|e| e.to_string())?,
                        REQUEST_LIMIT as usize,
                    )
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
                    for producer in reachable {
                        finished[producer].vir.check()?;
                        finished[producer].library.check()?;
                    }
                    Ok(CrateOutput {
                        library: Artifact::observe(
                            &artifacts,
                            &format!("lib{}.rlib", unit.name),
                            archive,
                        )?,
                        vir: Artifact::observe(&artifacts, &format!("{}.vir", unit.name), archive)?,
                    })
                });
            let (pair, error) = match admitted {
                Ok(value) => (Some(value), None),
                Err(error) => (None, Some(error)),
            };
            let original = Original {
                manifest_sha256: manifest_sha256.clone(),
                crate_name: unit.name.clone(),
                revision: unit.commit.clone(),
                tree,
                root: unit.root.clone(),
                argv: process.argv,
                cwd: process.cwd,
                compiler_sha256: process.sha256,
                exit: process.exit_code,
                signal: process.exit_signal,
                stdout: process.stdout_bytes,
                stderr: process.stderr_bytes,
                dependency: dependency.ok(),
                output: pair,
                error,
            };
            serde_json::to_writer(&mut output, &original).map_err(|e| e.to_string())?;
            output
                .write_all(b"\n")
                .and_then(|()| output.flush())
                .map_err(|e| e.to_string())?;
            if let Some(mut pair) = original.output {
                pair.library.compressed = None;
                pair.vir.compressed = None;
                finished.push(pair);
            } else {
                return Ok(u8::try_from(original.exit)
                    .ok()
                    .filter(|c| *c != 0)
                    .unwrap_or(1));
            }
        }
        Ok(0)
    }

    pub(crate) fn replay_file(
        root: &Path,
        candidate: &str,
        method: Scheduled<'_>,
        archive: &Path,
        digest: &str,
    ) -> Result<(), String> {
        let raw = bounded(
            File::open(archive).map_err(|e| e.to_string())?,
            crate::verified_limits::MAX_OUTPUT_BYTES,
        )?;
        if sha256(&raw) != digest {
            return Err("cross-crate archive differs from the recorded original digest".into());
        }
        replay(
            root,
            candidate,
            &facts::Reader::local(),
            &method,
            None,
            None,
            &raw,
        )
    }

    // The scheduled caller supplies authenticated stdout. Offline CLI first requires
    // the archive digest from that original, independently retained process receipt.
    pub(crate) fn replay(
        root: &Path,
        candidate: &str,
        reader: &facts::Reader,
        method: &Scheduled<'_>,
        expected: Option<&OutputContract>,
        registration: Option<(&chrono_verifier::sources::SourceRegistry, &str)>,
        archive: &[u8],
    ) -> Result<(), String> {
        check_checkout_root(root, reader)?;
        let raw = method.manifest_at(root, candidate, reader)?;
        let manifest_sha256 = sha256(&raw);
        let request = request(&raw, Some((method, candidate)))?;
        let plan = plan(&request)?;
        let contract = contract(&request)?;
        if expected.is_some_and(|e| e.version != contract.version || e.commit != contract.commit) {
            return Err("manifest differs from scheduled Verus output contract".into());
        }
        if let Some((registry, operation)) = registration {
            check_registration(registry, operation, &request, candidate, method)?;
        }
        let decoded = unpack_archive(archive)?;
        let lines = decoded
            .strip_suffix(b"\n")
            .ok_or("incomplete cross-crate archive")?;
        let mut rows = lines.split(|&byte| byte == b'\n');
        let mut scratch = None;
        let mut compiler_location = None;
        for (index, unit) in request.units.iter().enumerate() {
            let raw = rows.next().ok_or("missing cross-crate original")?;
            let original: Original = serde_json::from_slice(raw).map_err(|e| e.to_string())?;
            if original.manifest_sha256 != manifest_sha256
                || original.crate_name != unit.name
                || original.revision != unit.commit
                || original.root != unit.root
                || original.compiler_sha256 != method.compiler
                || original.exit != 0
                || original.signal.is_some()
                || original.error.is_some()
            {
                return Err(
                    "cross-crate original disagrees with selected successful producer".into(),
                );
            }
            let parent = original
                .cwd
                .parent()
                .ok_or("missing compiler scratch root")?;
            let scratch = scratch.get_or_insert_with(|| parent.to_owned());
            if !scratch.is_absolute() || original.cwd != scratch.join(format!("source-{index}")) {
                return Err("cross-crate originals use different scratch roots".into());
            }
            let (compiler, argv) = original
                .argv
                .split_first()
                .ok_or("missing compiler command")?;
            if !Path::new(compiler).is_absolute()
                || !Path::new(compiler).ends_with("verus")
                || compiler_location.get_or_insert_with(|| compiler.clone()) != compiler
                || argv != arguments(&request, &plan, scratch, index)?.as_slice()
            {
                return Err("cross-crate argv differs from registered pairing".into());
            }
            let report = CompilerReportReader
                .decode(&original.stdout)
                .ok_or("missing original Verus report")?;
            if !accepts_report(&report, &contract) {
                return Err("Verus version, revision or whole-crate result rejected".into());
            }
            let (tree, inputs) = fixed_sources(root, unit, None, reader, true)?;
            if tree != original.tree {
                return Err("original compiler tree differs from the fixed sources".into());
            }
            let (library, vir) = output_paths(scratch, index, &unit.name);
            check_dependency(
                original
                    .dependency
                    .as_deref()
                    .ok_or("missing compiler dep-info")?,
                library.to_str().ok_or("non-UTF-8 library path")?,
                &inputs,
            )?;
            let pair = original.output.ok_or("missing compiler output pair")?;
            pair.library.replay(&library)?;
            pair.vir.replay(&vir)?;
        }
        if rows.next().is_some() {
            return Err("extra cross-crate original".into());
        }
        Ok(())
    }

    fn check_registration(
        registry: &chrono_verifier::sources::SourceRegistry,
        operation: &str,
        request: &Request,
        candidate: &str,
        method: &Scheduled<'_>,
    ) -> Result<(), String> {
        let entries = &registry.files.entries;
        if !entries.iter().any(|file| file.path == method.manifest) {
            return Err("cross-crate manifest is absent from the candidate FILEMAP".into());
        }
        let by_root: BTreeMap<_, _> = request
            .units
            .iter()
            .filter(|unit| unit.repository == "." && unit.commit == candidate)
            .map(|unit| {
                (
                    unit.root.as_str(),
                    unit.sources
                        .iter()
                        .map(String::as_str)
                        .collect::<BTreeSet<_>>(),
                )
            })
            .collect();
        let mut covered: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
        for file in entries {
            if let Some(declaration) = &file.verification {
                for root in declaration
                    .roots
                    .iter()
                    .filter(|root| root.operation == operation)
                {
                    covered.entry(&root.path).or_default().insert(&file.path);
                }
            }
        }
        if covered != by_root {
            return Err("fixed FILEMAP cross-crate sources differ from scheduled roots".into());
        }
        Ok(())
    }
}
