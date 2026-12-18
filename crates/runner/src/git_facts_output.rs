//! Bind CI operation receipts to the registered plan and this reader's fixed candidate.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn complete_candidate(paths: usize, contents: usize) -> (accepted: bool)
    ensures accepted == (paths > 0 && paths == contents),
{
    paths > 0 && paths == contents
}
}

#[cfg(not(verus_keep_ghost))]
use crate::{facts, verified_verifier as verifier};
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use std::{collections::BTreeMap, path::Path};
#[cfg(not(verus_keep_ghost))]
use verifier::sources::{CandidateSourceRead, SourceRegistry};

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Method {
    operation: String,
    argv: Vec<String>,
    output_contract: Option<verifier::OutputContract>,
    output_limit_bytes: usize,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Original {
    operation: String,
    argv: Vec<String>,
    stdout: Vec<u8>,
    exit: i32,
    failed: bool,
    dependency: Option<Result<Vec<u8>, String>>,
    artifact: Option<Result<verifier::CompiledArtifact, String>>,
}

#[cfg(not(verus_keep_ghost))]
pub(super) struct Binding {
    methods: Vec<Method>,
    registry: Result<SourceRegistry, String>,
}

#[cfg(not(verus_keep_ghost))]
impl Binding {
    pub fn new(methods: Vec<Method>, registry: Value) -> Self {
        Self {
            methods,
            registry: serde_json::from_value(registry).map_err(|e| e.to_string()),
        }
    }

    pub fn check(
        &self,
        state: &str,
        operation: &str,
        original: Option<Original>,
        input: &Candidate<'_>,
    ) -> Result<(), String> {
        let methods = self
            .methods
            .iter()
            .map(|m| verifier::ProofInvocation {
                operation: &m.operation,
                argv: &m.argv,
                output_contract: &m.output_contract,
                output_limit_bytes: m.output_limit_bytes,
            })
            .collect();
        if state == "passed" {
            let native_required = self.registry.as_ref().is_ok_and(|registry| {
                registry.files.entries.iter().any(|file| {
                    file.verification.as_ref().is_some_and(|d| {
                        matches!(
                            d.role,
                            verifier::sources::SourceRole::NativeProgram
                                | verifier::sources::SourceRole::NativeTest
                        ) && d.roots.iter().any(|root| root.operation == operation)
                    })
                })
            });
            let mut matching = self
                .methods
                .iter()
                .filter(|method| method.operation == operation);
            let selected = match (matching.next(), matching.next()) {
                (Some(m), None) => Some(m),
                _ => None,
            };
            if native_required
                && !selected
                    .is_some_and(|m| m.argv.first().is_some_and(|a| a == "native-source-v1"))
            {
                return Err("native source requires its uniquely registered method".into());
            }
            if let Some(method) = selected {
                if let Some(cross) = crate::cross_verus::Scheduled::parse(&method.argv)? {
                    let receipt = original
                        .as_ref()
                        .ok_or("missing cross-crate operation original")?;
                    let contract = method
                        .output_contract
                        .as_ref()
                        .ok_or("missing cross-crate output contract")?;
                    if receipt.operation != operation
                        || receipt.argv.get(1..) != Some(method.argv.as_slice())
                        || !receipt.argv.first().is_some_and(|path| {
                            Path::new(path).is_absolute()
                                && Path::new(path).ends_with("chrono-harness")
                        })
                        || !crate::route_evidence::successful_group(
                            receipt.exit,
                            receipt.failed,
                            receipt.dependency.is_some(),
                            receipt.artifact.is_some(),
                        )
                        || receipt.stdout.len() > method.output_limit_bytes
                    {
                        return Err("cross-crate proof operation does not match its registered runner and plan".into());
                    }
                    return crate::cross_verus::replay(
                        input.root,
                        input.commit,
                        input.reader,
                        &cross,
                        Some(contract),
                        Some((self.registry.as_ref().map_err(|e| e.clone())?, operation)),
                        &receipt.stdout,
                    );
                }
                if method
                    .argv
                    .first()
                    .is_some_and(|arg| arg == "native-source-v1")
                {
                    let receipt = original
                        .as_ref()
                        .ok_or("missing native operation original")?;
                    let request = crate::native_source::Invocation::parse(&method.argv[1..])?;
                    let (source, consumer) = (request.source, request.consumer);
                    let runner = receipt.argv.first().map(Path::new);
                    if method.output_contract.is_some()
                        || receipt.operation != operation
                        || receipt.argv.get(1..) != Some(method.argv.as_slice())
                        || !runner.is_some_and(|p| {
                            p.is_absolute()
                                && p.file_name().and_then(|s| s.to_str()) == Some("chrono-harness")
                        })
                        || !crate::route_evidence::successful_group(
                            receipt.exit,
                            receipt.failed,
                            receipt.dependency.is_some(),
                            receipt.artifact.is_some(),
                        )
                    {
                        return Err(
                            "native operation does not match its registered runner and plan".into(),
                        );
                    }
                    let files = &self.registry.as_ref().map_err(|e| e.clone())?.files.entries;
                    let mut found_source = false;
                    let mut found_test = false;
                    for file in files {
                        let Some(declaration) = &file.verification else {
                            continue;
                        };
                        for root in declaration
                            .roots
                            .iter()
                            .filter(|r| r.operation == operation)
                        {
                            use verifier::sources::SourceRole;
                            match declaration.role {
                                SourceRole::NativeProgram if !found_source && file.path == source && root.path == consumer => {
                                    found_source = true;
                                }
                                SourceRole::NativeTest if !found_test && file.path == consumer && root.path == source => {
                                    found_test = true;
                                }
                                _ => return Err("native operation must cover its one registered source and check".into()),
                            }
                        }
                    }
                    let paths = vec![source.to_owned(), consumer.to_owned()];
                    if !found_source
                        || paths
                            .iter()
                            .any(|p| !matches!(input.mode(p).as_deref(), Some("100644" | "100755")))
                    {
                        return Err(
                            "native execution lacks regular candidate source and consumer".into(),
                        );
                    }
                    let bytes = input.blobs(&paths)?;
                    let [code, test] = bytes.as_slice() else {
                        return Err("missing native candidate inputs".into());
                    };
                    return crate::native_source::bind(
                        input.commit,
                        &method.argv,
                        code,
                        test,
                        &receipt.stdout,
                        method.output_limit_bytes,
                    );
                }
                if let Some(roots) = crate::route_evidence::cargo_roots(&method.argv) {
                    let receipt = original.as_ref().ok_or("missing Cargo proof operation")?;
                    let contract = method
                        .output_contract
                        .as_ref()
                        .ok_or("missing Cargo proof contract")?;
                    if receipt.operation != operation
                        || !crate::route_evidence::successful_group(
                            receipt.exit,
                            receipt.failed,
                            receipt.dependency.is_some(),
                            receipt.artifact.is_some(),
                        )
                        || receipt.argv.get(1..) != Some(method.argv.as_slice())
                    {
                        return Err("Cargo proof operation does not match its plan".into());
                    }
                    let files = &self.registry.as_ref().map_err(|e| e.clone())?.files.entries;
                    let mut paths_by_root: BTreeMap<&String, std::collections::BTreeSet<String>> =
                        roots
                            .iter()
                            .map(|root| (root, Default::default()))
                            .collect();
                    for file in files {
                        if let Some(declaration) = &file.verification {
                            for root in declaration
                                .roots
                                .iter()
                                .filter(|root| root.operation == operation)
                            {
                                paths_by_root
                                    .get_mut(&root.path)
                                    .ok_or(
                                        "FILEMAP Cargo proof root absent from the planned method",
                                    )?
                                    .insert(file.path.clone());
                            }
                        }
                    }
                    let mut declared = BTreeMap::new();
                    for (root, mut paths) in paths_by_root {
                        if paths.is_empty() {
                            return Err("planned Cargo proof root absent from FILEMAP".into());
                        }
                        paths.insert(root.clone());
                        let paths: Vec<_> = paths.into_iter().collect();
                        if paths
                            .iter()
                            .any(|p| !matches!(input.mode(p).as_deref(), Some("100644" | "100755")))
                        {
                            return Err("Cargo proof source is not a fixed regular Git file".into());
                        }
                        let contents = input.blobs(&paths)?;
                        if !complete_candidate(paths.len(), contents.len()) {
                            return Err("Cargo proof candidate Git inputs are incomplete".into());
                        }
                        let bindings = paths
                            .into_iter()
                            .zip(contents)
                            .map(|(path, bytes)| (path, (crate::sha256(&bytes), bytes.len())))
                            .collect();
                        declared.insert(root.clone(), bindings);
                    }
                    return crate::route_evidence::validate_cargo(
                        &receipt.stdout,
                        roots,
                        contract,
                        method.output_limit_bytes,
                        Some(&declared),
                        input.root,
                    );
                }
            }
        }
        let process = original.as_ref().map(|r| verifier::ProofProcess {
            operation: &r.operation,
            argv: &r.argv,
            stdout: &r.stdout,
            exit: r.exit,
            failed: r.failed,
            dependency: &r.dependency,
            artifact: &r.artifact,
        });
        verifier::bind_operation_output(
            state,
            operation,
            &methods,
            process,
            &self.registry,
            input,
            |message, path| format!("{message}{path}"),
        )
        .map(|_| ())
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) struct Candidate<'a> {
    pub reader: &'a facts::Reader,
    pub root: &'a Path,
    pub commit: &'a str,
    pub modes: &'a BTreeMap<String, String>,
}
#[cfg(not(verus_keep_ghost))]
impl CandidateSourceRead for Candidate<'_> {
    fn text(&self, bytes: &[u8]) -> Result<String, String> {
        std::str::from_utf8(bytes)
            .map(str::to_owned)
            .map_err(|e| e.to_string())
    }
    fn mode(&self, path: &str) -> Option<String> {
        self.modes.get(path).cloned()
    }
    fn blobs(&self, paths: &Vec<String>) -> Result<Vec<Vec<u8>>, String> {
        self.reader.blobs(self.root, self.commit, paths)
    }
    fn digest(&self, bytes: &[u8]) -> Vec<u8> {
        crate::sha256(bytes).into_bytes()
    }
}
#[cfg(not(verus_keep_ghost))]
impl verifier::CompilerReportRead for Candidate<'_> {
    fn decode(&self, bytes: &[u8]) -> Option<verifier::CompilerReport> {
        verifier::CompilerReportRead::decode(&crate::route_evidence::CompilerReportReader, bytes)
    }
}
