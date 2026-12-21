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
pub enum Replay<M> { Ordinary, Native(M), Cargo(M) }

pub fn select_replay<M>(state: &str, required: bool, first: Option<M>, duplicate: bool,
    native: bool, cargo: bool) -> (out: Result<Replay<M>, String>)
    ensures ({
        let unique = first is Some && !duplicate;
        if state@ != "passed"@ { out == Ok::<Replay<M>, String>(Replay::Ordinary) }
        else if required && !(unique && native) {
            out is Err && out->Err_0@ == "native source requires its uniquely registered method"@
        } else if unique && native {
            out == Ok::<Replay<M>, String>(Replay::Native(first.unwrap()))
        } else if unique && cargo {
            out == Ok::<Replay<M>, String>(Replay::Cargo(first.unwrap()))
        } else { out == Ok::<Replay<M>, String>(Replay::Ordinary) }
    }),
{
    if !str::eq(state, "passed") { return Ok(Replay::Ordinary); }
    if !duplicate {
        if let Some(method) = first {
            if native { return Ok(Replay::Native(method)); }
            if !required && cargo { return Ok(Replay::Cargo(method)); }
        }
    }
    if required { Err("native source requires its uniquely registered method".to_string()) }
    else { Ok(Replay::Ordinary) }
}

/// No other declaration for this operation may consume either slot.
pub fn bind_pair(found: (bool, bool), program: bool, test: bool, forward: bool, reverse: bool)
    -> (out: Result<(bool, bool), String>)
    ensures if program && forward && !found.0 {
        out == Ok::<(bool, bool), String>((true, found.1))
    } else if test && reverse && !found.1 {
        out == Ok::<(bool, bool), String>((found.0, true))
    } else { out is Err && out->Err_0@ == "native operation must cover its one registered source and check"@ },
{
    if program && !found.0 && forward { Ok((true, found.1)) }
    else if test && !found.1 && reverse { Ok((found.0, true)) }
    else { Err("native operation must cover its one registered source and check".to_string()) }
}

pub fn regular(mode: Option<&str>) -> (ok: bool)
    ensures ok == (mode is Some && (mode.unwrap()@ == "100644"@ || mode.unwrap()@ == "100755"@)),
{
    match mode { Some(m) => str::eq(m, "100644") || str::eq(m, "100755"), None => false }
}

pub fn require_inputs(native: bool, declared: bool, regular_files: bool) -> (out: Result<(), String>)
    ensures (out is Ok) == (declared && regular_files),
        out is Err ==> out->Err_0@ == if native {
            "native execution lacks regular candidate source and consumer"@
        } else if !declared { "planned Cargo proof root absent from FILEMAP"@ }
        else { "Cargo proof source is not a fixed regular Git file"@ },
{
    if declared && regular_files { Ok(()) }
    else if native { Err("native execution lacks regular candidate source and consumer".to_string()) }
    else if !declared { Err("planned Cargo proof root absent from FILEMAP".to_string()) }
    else { Err("Cargo proof source is not a fixed regular Git file".to_string()) }
}

pub fn receipt_matches(native: bool, contract: bool, runner: bool, operation: &str, recorded: &str,
    exact_args: bool, success: bool) -> (out: Result<(), String>)
    ensures (out is Ok) == (operation@ == recorded@ && exact_args && success
        && if native { !contract && runner } else { contract }),
        out is Err ==> out->Err_0@ == if native {
            "native operation does not match its registered runner and plan"@
        } else { "Cargo proof operation does not match its plan"@ },
{
    if str::eq(operation, recorded) && exact_args && success
        && if native { !contract && runner } else { contract } { Ok(()) }
    else if native { Err("native operation does not match its registered runner and plan".to_string()) }
    else { Err("Cargo proof operation does not match its plan".to_string()) }
}


pub fn planned_args(recorded: &[String], planned: &[String]) -> (same: bool)
    ensures same == (recorded.len() == planned.len() + 1
        && forall|i: int| 0 <= i < planned.len() ==> #[trigger] recorded@[i + 1]@ == planned@[i]@),
{
    if recorded.is_empty() || recorded.len() - 1 != planned.len() { return false; }
    let mut i = 0usize;
    while i < planned.len()
        invariant recorded.len() == planned.len() + 1, i <= planned.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] recorded@[j + 1]@ == planned@[j]@,
        decreases planned.len() - i,
    {
        if recorded[i + 1] != planned[i] { return false; }
        i += 1;
    }
    true
}

pub fn native_inputs<'a>(inputs: &'a [Vec<u8>]) -> (out: Result<(&'a Vec<u8>, &'a Vec<u8>), String>)
    ensures if inputs.len() == 2 {
        out is Ok && *out->Ok_0.0 == inputs@[0] && *out->Ok_0.1 == inputs@[1]
    } else { out is Err && out->Err_0@ == "missing native candidate inputs"@ },
{
    if inputs.len() == 2 { Ok((&inputs[0], &inputs[1])) }
    else { Err("missing native candidate inputs".to_string()) }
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
    // verus-boundary ab4cfe1ffe66f05cbfb5d2ac5ea1dd7c001cae24df5c0c040804520a4d9c6b94 Deserialize the registered source inventory and retain its decoding error for replay.
    pub fn new(methods: Vec<Method>, registry: Value) -> Self {
        Self {
            methods,
            registry: serde_json::from_value(registry).map_err(|e| e.to_string()),
        }
    }

    // verus-boundary 2fe87a5170d7d33a53af17288a0648935ce32fe7db6fcf78d3ecc78fa50a2fe5 Project registry rows, filesystem paths and Git blobs into select_replay, bind_pair, receipt_matches and the compiler verifiers.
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
        let native_required = state == "passed"
            && self.registry.as_ref().is_ok_and(|registry| {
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
        let first = matching.next();
        let native = first.is_some_and(|m| m.argv.first().is_some_and(|a| a == "native-source-v1"));
        let roots = first.and_then(|m| crate::route_evidence::cargo_roots(&m.argv));
        match select_replay(
            state,
            native_required,
            first,
            matching.next().is_some(),
            native,
            roots.is_some(),
        )? {
            Replay::Ordinary => (),
            Replay::Native(method) => {
                let receipt = original
                    .as_ref()
                    .ok_or("missing native operation original")?;
                let request = crate::native_source::Invocation::parse(&method.argv[1..])?;
                let (source, consumer) = (request.source, request.consumer);
                let runner = receipt.argv.first().map(Path::new);
                receipt_matches(
                    true,
                    method.output_contract.is_some(),
                    runner.is_some_and(|p| {
                        p.is_absolute()
                            && p.file_name().and_then(|s| s.to_str()) == Some("chrono-harness")
                    }),
                    operation,
                    &receipt.operation,
                    planned_args(&receipt.argv, &method.argv),
                    crate::route_evidence::successful_group(
                        receipt.exit,
                        receipt.failed,
                        receipt.dependency.is_some(),
                        receipt.artifact.is_some(),
                    ),
                )?;
                let files = &self.registry.as_ref().map_err(|e| e.clone())?.files.entries;
                let mut found = (false, false);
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
                        found = bind_pair(
                            found,
                            matches!(declaration.role, SourceRole::NativeProgram),
                            matches!(declaration.role, SourceRole::NativeTest),
                            file.path == source && root.path == consumer,
                            file.path == consumer && root.path == source,
                        )?;
                    }
                }
                let paths = vec![source.to_owned(), consumer.to_owned()];
                require_inputs(
                    true,
                    found.0,
                    paths.iter().all(|p| regular(input.mode(p).as_deref())),
                )?;
                let bytes = input.blobs(&paths)?;
                let (code, test) = native_inputs(&bytes)?;
                return crate::native_source::bind(
                    input.commit,
                    &method.argv,
                    code,
                    test,
                    &receipt.stdout,
                    method.output_limit_bytes,
                );
            }
            Replay::Cargo(method) => {
                let roots = roots.ok_or("missing Cargo proof roots")?;
                let receipt = original.as_ref().ok_or("missing Cargo proof operation")?;
                let contract = method
                    .output_contract
                    .as_ref()
                    .ok_or("missing Cargo proof contract")?;
                receipt_matches(
                    false,
                    method.output_contract.is_some(),
                    false,
                    operation,
                    &receipt.operation,
                    planned_args(&receipt.argv, &method.argv),
                    crate::route_evidence::successful_group(
                        receipt.exit,
                        receipt.failed,
                        receipt.dependency.is_some(),
                        receipt.artifact.is_some(),
                    ),
                )?;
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
                                .ok_or("FILEMAP Cargo proof root absent from the planned method")?
                                .insert(file.path.clone());
                        }
                    }
                }
                let mut declared = BTreeMap::new();
                for (root, mut paths) in paths_by_root {
                    let declared_root = !paths.is_empty();
                    paths.insert(root.clone());
                    let paths: Vec<_> = paths.into_iter().collect();
                    require_inputs(
                        false,
                        declared_root,
                        paths.iter().all(|p| regular(input.mode(p).as_deref())),
                    )?;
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
    // verus-boundary 01491ba06231c359d43aa64532c9fd6222bb36e149b5ff170f6b921f1e58f38c Decode candidate bytes with the standard UTF-8 decoder.
    fn text(&self, bytes: &[u8]) -> Result<String, String> {
        std::str::from_utf8(bytes)
            .map(str::to_owned)
            .map_err(|e| e.to_string())
    }
    // verus-boundary c8b6ec345ebada94a372017fbe120bec4dd1082b452060927c2a1d41306f11c1 Read the path mode from the Git tree map.
    fn mode(&self, path: &str) -> Option<String> {
        self.modes.get(path).cloned()
    }
    // verus-boundary 24a8079d883e83b4c3423f3686c2cb161b1f768cf50b67a8c9cfb0478d0c9360 Fetch blobs through the bound Git reader at the recorded candidate.
    fn blobs(&self, paths: &Vec<String>) -> Result<Vec<Vec<u8>>, String> {
        self.reader.blobs(self.root, self.commit, paths)
    }
    // verus-boundary c966c4b1660c77b1ccad752c3a7bea9bdc80029b2c5c0c93c649b287f304759d Use the host SHA-256 provider for the observed bytes.
    fn digest(&self, bytes: &[u8]) -> Vec<u8> {
        crate::sha256(bytes).into_bytes()
    }
}
#[cfg(not(verus_keep_ghost))]
impl verifier::CompilerReportRead for Candidate<'_> {
    // verus-boundary 932d6608c4bd395e9f1c046fe196ba6e7cf481917020b7f187c3b4d6eb6c8551 Delegate decoding of the original report bytes to the registered compiler reader.
    fn decode(&self, bytes: &[u8]) -> Option<verifier::CompilerReport> {
        verifier::CompilerReportRead::decode(&crate::route_evidence::CompilerReportReader, bytes)
    }
}
