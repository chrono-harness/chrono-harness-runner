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
use crate::{facts, route_evidence::linked, verified_verifier as verifier};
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
    linked: Option<linked::Plan>,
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
    admitted_libraries: BTreeMap<String, (verifier::CompiledArtifact, String)>,
}

#[cfg(not(verus_keep_ghost))]
impl Binding {
    pub fn new(methods: Vec<Method>, registry: Value) -> Self {
        Self {
            methods,
            registry: serde_json::from_value(registry).map_err(|e| e.to_string()),
            admitted_libraries: BTreeMap::new(),
        }
    }

    pub fn check(
        &mut self,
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
        // A failed or superseded proof cannot supply the current link input.
        self.admitted_libraries.remove(operation);
        if state == "passed" {
            let mut matching = self
                .methods
                .iter()
                .filter(|method| method.operation == operation);
            if let (Some(method), None) = (matching.next(), matching.next()) {
                if let Some(plan) = &method.linked {
                    if method.output_contract.is_some() || method.argv != plan.method_args() {
                        return Err(
                            "E_LINKED_ARTIFACT: linked operation must have its own method".into(),
                        );
                    }
                    let receipt = original
                        .as_ref()
                        .ok_or("E_LINKED_ARTIFACT: missing original caller receipt")?;
                    if receipt.operation != operation
                        || receipt.argv.get(1..) != Some(method.argv.as_slice())
                        || !crate::route_evidence::successful_group(
                            receipt.exit,
                            receipt.failed,
                            receipt.dependency.is_some(),
                            receipt.artifact.is_some(),
                        )
                    {
                        return Err(
                            "E_LINKED_ARTIFACT: caller receipt differs from registered method"
                                .into(),
                        );
                    }
                    let (library, verus) = self.admitted_libraries.get(&plan.proof).ok_or(
                        "E_LINKED_ARTIFACT: no admitted library for the registered proof operation",
                    )?;
                    if !plan.matches_verus(Path::new(verus)) {
                        return Err("E_LINKED_ARTIFACT: linker support is outside the admitted verifier installation".into());
                    }
                    let paths = plan.sources().map(str::to_owned).collect::<Vec<_>>();
                    if paths
                        .iter()
                        .any(|p| !matches!(input.mode(p).as_deref(), Some("100644" | "100755")))
                    {
                        return Err(
                            "E_LINKED_ARTIFACT: link and caller must be fixed regular Git files"
                                .into(),
                        );
                    }
                    let contents = input.blobs(&paths)?;
                    if paths.len() != contents.len() {
                        return Err(
                            "E_LINKED_ARTIFACT: candidate link and caller inputs are incomplete"
                                .into(),
                        );
                    }
                    return linked::admit(
                        &receipt.stdout,
                        plan,
                        input.commit,
                        library,
                        &contents,
                        method.output_limit_bytes,
                    )
                    .map_err(|e| format!("E_LINKED_ARTIFACT: {e}"));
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
        let admitted = verifier::bind_operation_output(
            state,
            operation,
            &methods,
            process,
            &self.registry,
            input,
            |message, path| format!("{message}{path}"),
        )?;
        if admitted.is_none()
            || !self
                .methods
                .iter()
                .any(|m| m.linked.as_ref().is_some_and(|p| p.proof == operation))
        {
            return Ok(());
        }
        let Some(Original {
            artifact: Some(Ok(artifact)),
            argv,
            ..
        }) = original
        else {
            return Err("E_LINKED_ARTIFACT: missing admitted proof library".into());
        };
        let mut argv = argv.into_iter();
        let verus = argv
            .next()
            .ok_or("E_LINKED_ARTIFACT: missing original verifier")?;
        self.admitted_libraries
            .insert(operation.to_owned(), (artifact, verus));
        Ok(())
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
