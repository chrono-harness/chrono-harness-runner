//! Original tool observation and compiler output admission for installed route planners.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn successful_group(exit: i32, failed: bool, direct_dependency: bool, direct_artifact: bool)
    -> (accepted: bool)
    ensures accepted == (exit == 0 && !failed && !direct_dependency && !direct_artifact),
{
    exit == 0 && !failed && !direct_dependency && !direct_artifact
}
#[derive(Clone, Copy)]
pub struct CargoBinRow<'a> {
    pub reason: &'a str,
    pub manifest: Option<&'a str>,
    pub singleton_kind: &'a str,
    pub source: Option<&'a str>,
    pub executable: Option<&'a str>,
}

pub enum CargoBinSelection {
    Missing,
    Unique(usize),
    Duplicate,
}

/// Reject missing, repeated and extra originals. On success return exactly the selected order.
pub fn collect_in_plan_order<'a, T>(originals: &'a [T], positions: &[usize])
    -> (result: Option<Vec<&'a T>>)
    ensures
        result.is_some() == (
            positions.len() == originals.len()
            && forall|i:int| 0 <= i < positions.len() ==> {
                let slot = #[trigger] positions@[i] as int;
                &&& slot < originals.len()
                &&& forall|j:int| 0 <= j < i ==> positions@[j] != slot
            }),
        result.is_some() ==> result.unwrap().len() == positions.len(),
        result.is_some() ==> forall|i:int| 0 <= i < positions.len()
            ==> *#[trigger] result.unwrap()@[i] == originals@[positions@[i] as int],
{
    if positions.len() != originals.len() { return None; }
    let mut seen: Vec<bool> = Vec::new();
    while seen.len() < originals.len()
        invariant seen.len() <= originals.len(), forall|j:int| 0 <= j < seen.len() ==> !seen@[j],
        decreases originals.len() - seen.len(),
    { seen.push(false); }
    let mut ordered: Vec<&T> = Vec::new();
    let mut i = 0;
    while i < positions.len()
        invariant
            seen.len() == originals.len() == positions.len(), ordered.len() == i <= positions.len(),
            forall|j:int| 0 <= j < i ==> {
                let slot = #[trigger] positions@[j] as int;
                &&& slot < originals.len()
                &&& *ordered@[j] == originals@[slot]
                &&& forall|k:int| 0 <= k < j ==> positions@[k] != slot
            },
            forall|s:int| 0 <= s < seen.len() ==> (#[trigger] seen@[s])
                == (exists|j:int| 0 <= j < i && positions@[j] == s),
        decreases positions.len() - i,
    {
        let slot = positions[i];
        if slot >= originals.len() || seen[slot] { return None; }
        seen[slot] = true;
        ordered.push(&originals[slot]);
        i += 1;
    }
    Some(ordered)
}


pub open spec fn cargo_bin_match(row: &CargoBinRow, manifest: &str, source: Option<&str>) -> bool {
    row.reason@ == "compiler-artifact"@
        && row.manifest.is_some() && row.manifest.unwrap()@ == manifest@
        && row.singleton_kind@ == "bin"@
        && (source.is_none() || (row.source.is_some() && row.source.unwrap()@ == source.unwrap()@))
}

broadcast use {vstd::string::axiom_str_literal_len, vstd::string::axiom_str_literal_get_char};

pub fn cargo_bin_selection(rows: &[CargoBinRow], manifest: &str, source: Option<&str>)
    -> (selection: CargoBinSelection)
    ensures
        match selection {
            CargoBinSelection::Missing =>
                forall|i: int| 0 <= i < rows@.len() ==> !#[trigger] cargo_bin_match(&rows@[i], manifest, source),
            CargoBinSelection::Unique(index) =>
                index < rows@.len() && cargo_bin_match(&rows@[index as int], manifest, source)
                    && forall|i: int| 0 <= i < rows@.len()
                        && #[trigger] cargo_bin_match(&rows@[i], manifest, source) ==> i == index as int,
            CargoBinSelection::Duplicate =>
                exists|i: int, j: int| 0 <= i < j < rows@.len()
                    && #[trigger] cargo_bin_match(&rows@[i], manifest, source)
                    && #[trigger] cargo_bin_match(&rows@[j], manifest, source),
        },
{
    let mut selected: Option<usize> = None;
    let mut index = 0;
    while index < rows.len()
        invariant
            index <= rows@.len(),
            selected.is_none() || (selected.unwrap() < index
                && cargo_bin_match(&rows@[selected.unwrap() as int], manifest, source)),
            forall|i: int| 0 <= i < index && #[trigger] cargo_bin_match(&rows@[i], manifest, source)
                ==> selected.is_some() && selected.unwrap() as int == i,
        decreases rows@.len() - index,
    {
        let row = &rows[index];
        let source_matches = match (source, row.source) {
            (None, _) => true,
            (Some(expected), Some(actual)) => expected.to_owned() == actual.to_owned(),
            (Some(_), None) => false,
        };
        let manifest_matches = match row.manifest {
            Some(actual) => actual.to_owned() == manifest.to_owned(),
            None => false,
        };
        let matches = row.reason.to_owned() == "compiler-artifact".to_owned()
            && manifest_matches
            && row.singleton_kind.to_owned() == "bin".to_owned()
            && source_matches;
        assert(matches == cargo_bin_match(row, manifest, source));
        if matches {
            if let Some(previous) = selected {
                assert(cargo_bin_match(&rows@[previous as int], manifest, source));
                return CargoBinSelection::Duplicate;
            }
            selected = Some(index);
        }
        index += 1;
    }
    match selected {
        None => CargoBinSelection::Missing,
        Some(index) => CargoBinSelection::Unique(index),
    }
}

pub enum CargoBin<'a> {
    Missing,
    Duplicate,
    NoExecutable,
    Executable(&'a str),
}

pub fn cargo_bin<'a>(rows: &[CargoBinRow<'a>], manifest: &str, source: Option<&str>)
    -> (result: CargoBin<'a>)
    ensures
        match result {
            CargoBin::Missing =>
                forall|i: int| 0 <= i < rows@.len() ==> !#[trigger] cargo_bin_match(&rows@[i], manifest, source),
            CargoBin::Duplicate =>
                exists|i: int, j: int| 0 <= i < j < rows@.len()
                    && #[trigger] cargo_bin_match(&rows@[i], manifest, source)
                    && #[trigger] cargo_bin_match(&rows@[j], manifest, source),
            _ =>
                exists|i: int| 0 <= i < rows@.len() && #[trigger] cargo_bin_match(&rows@[i], manifest, source)
                    && (forall|j: int| 0 <= j < rows@.len()
                        && #[trigger] cargo_bin_match(&rows@[j], manifest, source) ==> j == i)
                    && match result {
                        CargoBin::Executable(path) => rows@[i].executable == Some(path),
                        _ => rows@[i].executable.is_none(),
                    },
        },
{
    match cargo_bin_selection(rows, manifest, source) {
        CargoBinSelection::Missing => CargoBin::Missing,
        CargoBinSelection::Duplicate => CargoBin::Duplicate,
        CargoBinSelection::Unique(index) => match rows[index].executable {
            Some(path) => CargoBin::Executable(path),
            None => CargoBin::NoExecutable,
        },
    }
}

}

#[cfg(not(verus_keep_ghost))]
use crate::{observation, verified_verifier as verifier};
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeMap,
    io::{Read, Write},
    path::PathBuf,
};

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Observe {
    root: PathBuf,
    program: String,
    version_argv: Vec<String>,
    environment: BTreeMap<String, String>,
    timeout_seconds: u64,
    output_limit_bytes: usize,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields, tag = "operation", rename_all = "kebab-case")]
enum Compiler {
    ValidateContract {
        contract: verifier::OutputContract,
    },
    SourceDeclarations {
        files: Vec<verifier::sources::SourceFile>,
        operations: Vec<String>,
        reference_paths: Vec<String>,
    },
    ProofRows {
        contract: verifier::OutputContract,
        rows: Vec<String>,
    },
    DependencyHeader {
        dependency: Vec<u8>,
    },
    DependencyPaths {
        dependency: Vec<u8>,
        stem: Vec<u8>,
    },
    DependencyMatches {
        dependency: Vec<u8>,
        targets: Vec<Vec<u8>>,
        sources: Vec<verifier::sources::SourceBinding>,
    },
    Bind {
        argv: Vec<String>,
        directory: String,
    },
    Observe {
        contract: verifier::OutputContract,
        argv: Vec<String>,
        exit: i32,
        process_failed: bool,
        limit: usize,
    },
    Canonical {
        argv: Vec<String>,
    },
    CrossRoot {
        argv: Vec<String>,
        root: String,
    },
    Check {
        contract: Option<verifier::OutputContract>,
        stdout: Vec<u8>,
        argv: Vec<String>,
        exit: i32,
        process_failed: bool,
        dependency: Option<Result<Vec<u8>, String>>,
        limit: usize,
        artifact: Option<Result<verifier::CompiledArtifact, String>>,
    },
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn cargo_roots(args: &[String]) -> Option<&[String]> {
    args.get(1)
        .filter(|arg| arg.as_str() == "--cargo-verus-roots")
        .map(|_| &args[2..])
}

#[cfg(not(verus_keep_ghost))]
type Bindings = BTreeMap<String, BTreeMap<String, (String, usize)>>;

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct CargoArchive {
    receipt: serde_json::Value,
    cargo_stdout_zlib_hex: serde_json::Value,
    roots: Vec<ArchiveRoot>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize, serde::Serialize)]
#[serde(deny_unknown_fields)]
struct ArchiveRoot<T = serde_json::Value> {
    path: String,
    original: T,
}

// Python's compact JSON protocol escapes every code point outside printable ASCII.
// Serde handles control characters below 0x20 and quote/backslash escapes.
#[cfg(not(verus_keep_ghost))]
struct CargoArchiveFormatter;

#[cfg(not(verus_keep_ghost))]
impl serde_json::ser::Formatter for CargoArchiveFormatter {
    fn write_string_fragment<W: Write + ?Sized>(
        &mut self,
        writer: &mut W,
        fragment: &str,
    ) -> std::io::Result<()> {
        let mut start = 0;
        for (offset, c) in fragment.char_indices() {
            if c >= '\u{007f}' {
                writer.write_all(&fragment.as_bytes()[start..offset])?;
                for unit in c.encode_utf16(&mut [0; 2]) {
                    write!(writer, "\\u{unit:04x}")?;
                }
                start = offset + c.len_utf8();
            }
        }
        writer.write_all(&fragment.as_bytes()[start..])
    }
}

#[cfg(not(verus_keep_ghost))]
pub fn pack_cargo_roots(
    records: &std::path::Path,
    requested: &[String],
    output: impl Write,
) -> Result<(), String> {
    pack_cargo_roots_with_path_error(records, requested, output, |_, _, error| error.to_string())
}

/// The original Python command attaches both observed paths to relative_to failures.
#[cfg(not(verus_keep_ghost))]
pub fn pack_cargo_roots_with_path_error(
    records: &std::path::Path,
    requested: &[String],
    mut output: impl Write,
    path_error: impl Fn(&std::path::Path, &std::path::Path, std::path::StripPrefixError) -> String,
) -> Result<(), String> {
    use serde::Serialize;
    use serde_content::Value as Ordered;
    use serde_json::Value;
    use std::fs;

    // The collector writes one JSON object per LF, before the registered command publishes stdout.
    let read =
        |path: &std::path::Path| fs::read(path).map_err(|e| format!("{}: {e}", path.display()));
    let field = |value: &Value, name: &str| -> Result<String, String> {
        value[name]
            .as_str()
            .map(str::to_owned)
            .ok_or_else(|| format!("invalid Cargo {name}"))
    };
    let matches = |bytes: &[u8], value: &Value, length: &str| {
        value[length].as_u64() == Some(bytes.len() as u64)
            && value["sha256"].as_str() == Some(crate::sha256(bytes).as_str())
    };
    let selection_error = "Cargo proof root selection differs from its registration";
    let mut receipt = None;
    let mut rows = Vec::new();
    let mut indices = BTreeMap::new();
    let lines = read(records)?;
    let text = std::str::from_utf8(&lines).map_err(|e| e.to_string())?;
    let normalized;
    let text = if text.contains('\r') {
        normalized = text.replace("\r\n", "\n").replace('\r', "\n");
        normalized.as_str()
    } else {
        text
    };
    for line in text.split_terminator('\n') {
        let Ordered::Map(mut fields) =
            serde_json::from_str::<Ordered<'static>>(line).map_err(|e| e.to_string())?
        else {
            return Err("expected Cargo original object".into());
        };
        let position = fields
            .iter()
            .position(|(key, _)| matches!(key, Ordered::String(s) if s == "receipt"))
            .ok_or("missing Cargo receipt")?;
        let (_, binding) = fields.remove(position);
        let observed = serde_json::to_value(binding).map_err(|e| e.to_string())?;
        if receipt.is_none() {
            let raw = read(std::path::Path::new(&field(&observed, "path")?))?;
            if !matches(&raw, &observed, "length") {
                return Err("Cargo build receipt changed after collection".into());
            }
            let original: Ordered<'static> =
                serde_json::from_slice(&raw).map_err(|e| e.to_string())?;
            #[derive(Deserialize)]
            struct BuildReceipt {
                process: BuildProcess,
            }
            #[derive(Deserialize)]
            struct BuildProcess {
                cwd: PathBuf,
                stdout: Value,
            }
            let build: BuildReceipt = serde_json::from_slice(&raw).map_err(|e| e.to_string())?;
            receipt = Some((
                observed.clone(),
                original,
                build.process.cwd,
                build.process.stdout,
            ));
        }
        let (first, _, cwd, _) = receipt.as_ref().ok_or(selection_error)?;
        if first != &observed {
            return Err("Cargo proof roots were collected from different builds".into());
        }
        let target = fields
            .iter()
            .find_map(|(key, value)| match key {
                Ordered::String(s) if s == "target" => Some(value),
                _ => None,
            })
            .ok_or("missing Cargo target")?;
        let source = soft_canonicalize::soft_canonicalize(field(
            &serde_json::to_value(target).map_err(|e| e.to_string())?,
            "source",
        )?)
        .map_err(|e| e.to_string())?;
        let path = source
            .strip_prefix(cwd)
            .map_err(|e| path_error(&source, cwd, e))?;
        let path = path.to_str().ok_or("non-UTF-8 Cargo root")?.to_owned();
        if indices.insert(path.clone(), rows.len()).is_some() {
            return Err("duplicate collected Cargo source root".into());
        }
        rows.push(ArchiveRoot {
            path,
            original: Ordered::Map(fields),
        });
    }
    let (_, receipt, cwd, stdout) = receipt.ok_or(selection_error)?;
    let positions: Option<Vec<usize>> = requested
        .iter()
        .map(|key| indices.get(key).copied())
        .collect();
    let ordered =
        collect_in_plan_order(&rows, &positions.ok_or(selection_error)?).ok_or(selection_error)?;
    let raw = read(&cwd.join(field(&stdout, "path")?))?;
    if !matches(&raw, &stdout, "size") {
        return Err("Cargo compiler stdout changed after collection".into());
    }
    // Python's zlib.compress uses the platform zlib's default compression level.
    let mut encoder = flate2::write::ZlibEncoder::new(Vec::new(), flate2::Compression::default());
    encoder.write_all(&raw).map_err(|e| e.to_string())?;
    let packed = encoder.finish().map_err(|e| e.to_string())?;
    #[derive(serde::Serialize)]
    struct Stream {
        hex: String,
        length: usize,
        sha256: String,
    }
    #[derive(serde::Serialize)]
    struct Archive<'a> {
        receipt: Ordered<'static>,
        cargo_stdout_zlib_hex: Stream,
        roots: Vec<&'a ArchiveRoot<Ordered<'static>>>,
    }
    let archive = Archive {
        receipt,
        cargo_stdout_zlib_hex: Stream {
            hex: crate::full::hex_bytes(&packed),
            length: packed.len(),
            sha256: crate::sha256(&packed),
        },
        roots: ordered,
    };
    archive
        .serialize(&mut serde_json::Serializer::with_formatter(
            &mut output,
            CargoArchiveFormatter,
        ))
        .map_err(|e| e.to_string())?;
    output.write_all(b"\n").map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn validate_cargo(
    stdout: &[u8],
    roots: &[String],
    contract: &verifier::OutputContract,
    limit: usize,
    candidate: Option<&Bindings>,
    root: &std::path::Path,
) -> Result<(), String> {
    if roots.is_empty()
        || stdout.len() > limit
        || roots
            .iter()
            .collect::<std::collections::BTreeSet<_>>()
            .len()
            != roots.len()
        || !roots
            .iter()
            .all(|r| verifier::sources::canonical_source_name(r))
    {
        return Err("invalid registered Cargo proof roots or output bound".into());
    }
    let archive: CargoArchive = serde_json::from_slice(stdout).map_err(|e| e.to_string())?;
    if !archive
        .roots
        .iter()
        .map(|row| row.path.as_str())
        .eq(roots.iter().map(String::as_str))
    {
        return Err("Cargo proof roots differ from the registered method".into());
    }
    let size = archive.receipt["process"]["stdout"]["size"]
        .as_u64()
        .filter(|n| *n <= 8_388_608)
        .ok_or("Cargo original exceeds the collector bound")? as usize;
    let compressed = crate::full::artifact_bytes(
        &serde_json::json!({"cargo": archive.cargo_stdout_zlib_hex}),
        "cargo",
    )?;
    let raw = miniz_oxide::inflate::decompress_to_vec_zlib_with_limit(&compressed, size)
        .map_err(|_| "invalid compressed Cargo original")?;
    if raw.len() != size {
        return Err("Cargo original length differs".into());
    }
    let mut selected = Vec::new();
    let mut expected = BTreeMap::new();
    for row in archive.roots {
        let path = &row.path;
        let report = row.original["report_sha256"]
            .as_str()
            .ok_or("missing original Verus result")?;
        expected.insert(path.clone(), report.to_owned());
        let sources = if let Some(all) = candidate {
            serde_json::to_value(
                all.get(path)
                    .ok_or("Cargo root missing candidate source selection")?,
            )
            .map_err(|e| e.to_string())?
        } else {
            let source = row.original["target"]["source"]
                .as_str()
                .ok_or("missing original Cargo root")?;
            let id = archive.receipt["files"]
                .get(source)
                .ok_or("missing compiled Cargo root identity")?;
            serde_json::json!({path:id})
        };
        selected.push(serde_json::json!({"path":path,"original":row.original,"sources":sources}));
    }
    let input = serde_json::json!({"receipt":archive.receipt,"stdout":std::str::from_utf8(&raw).map_err(|e|e.to_string())?,"contract":contract,"roots":selected});
    let result = crate::installed_query::host_tool(
        root,
        "chrono-host-bootstrap",
        "validate-cargo-proof-originals",
        &input,
    )?;
    let verified: BTreeMap<String, String> =
        serde_json::from_slice(&result).map_err(|e| e.to_string())?;
    if expected != verified {
        return Err("Cargo collector reply differs from requested root reports".into());
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
pub(crate) struct CompilerReportReader;

#[cfg(not(verus_keep_ghost))]
impl verifier::CompilerReportRead for CompilerReportReader {
    fn decode(&self, bytes: &[u8]) -> Option<verifier::CompilerReport> {
        serde_json::from_slice(bytes).ok()
    }
}

#[cfg(not(verus_keep_ghost))]
impl verifier::CompilerRowRead for CompilerReportReader {
    fn decode(&self, text: &str) -> Option<verifier::CompilerReport> {
        verifier::CompilerReportRead::decode(self, text.as_bytes())
    }
}

// Cargo stdout and JSON decoding are the wire boundary. Decode the entire stream before
// reporting selection errors, including when a matching record precedes malformed input.
#[cfg(not(verus_keep_ghost))]
pub fn select_cargo_bin(
    input: impl Read,
    mut output: impl Write,
    manifest: &str,
    source: Option<&str>,
) -> Result<(), (u8, String)> {
    let values = serde_json::Deserializer::from_reader(std::io::BufReader::new(input))
        .into_iter::<serde_json::Value>()
        .collect::<Result<Vec<_>, _>>()
        .map_err(|error| (5, format!("invalid Cargo output: {error}")))?;
    let rows = values
        .iter()
        .map(|value| {
            let target = &value["target"];
            let singleton_kind = match target["kind"].as_array().map(Vec::as_slice) {
                Some([kind]) => kind.as_str().unwrap_or_default(),
                _ => "",
            };
            CargoBinRow {
                reason: value["reason"].as_str().unwrap_or_default(),
                manifest: value["manifest_path"].as_str(),
                singleton_kind,
                source: target["src_path"].as_str(),
                executable: value["executable"].as_str(),
            }
        })
        .collect::<Vec<_>>();
    match cargo_bin(&rows, manifest, source) {
        CargoBin::Missing => Err((5, "expected one Cargo bin artifact, found none".into())),
        CargoBin::Duplicate => Err((
            5,
            "expected one Cargo bin artifact, found duplicates".into(),
        )),
        CargoBin::NoExecutable => Err((1, "Cargo bin artifact has no executable".into())),
        CargoBin::Executable(path) => output
            .write_all(path.as_bytes())
            .map_err(|error| (2, error.to_string())),
    }
}

#[cfg(not(verus_keep_ghost))]
pub fn serve(operation: &str, input: impl Read, output: impl Write) -> Result<(), String> {
    match operation {
        "observed-tool-v1" => {
            let q: Observe = serde_json::from_reader(input).map_err(|e| e.to_string())?;
            let original = observation::tool(
                &q.root,
                &q.program,
                &q.version_argv,
                &q.environment,
                q.timeout_seconds,
                q.output_limit_bytes,
            )?;
            serde_json::to_writer(output, &original).map_err(|e| e.to_string())
        }
        "compiler-output-v1" => {
            let q: Compiler = serde_json::from_reader(input).map_err(|e| e.to_string())?;
            match q {
                Compiler::ValidateContract { contract } => {
                    verifier::validate_contract(&Some(contract))?;
                    serde_json::to_writer(output, &()).map_err(|e| e.to_string())
                }
                Compiler::SourceDeclarations {
                    files,
                    operations,
                    reference_paths,
                } => {
                    let canonical = verifier::sources::source_declarations(
                        &files,
                        &operations,
                        &reference_paths,
                    )
                    .map_err(|(path, error)| format!("{path}: {error}"))?;
                    serde_json::to_writer(output, &canonical).map_err(|error| error.to_string())
                }
                Compiler::ProofRows { contract, rows } => {
                    let normalized = verifier::proof_rows(&rows, &contract, &CompilerReportReader);
                    serde_json::to_writer(output, &normalized).map_err(|e| e.to_string())
                }
                Compiler::DependencyHeader { dependency } => {
                    let header = verifier::sources::compiler_dependency_header(&dependency);
                    serde_json::to_writer(output, &header).map_err(|e| e.to_string())
                }
                Compiler::DependencyPaths { dependency, stem } => {
                    let target = verifier::sources::encode_path(&stem);
                    let paths = verifier::sources::compiler_dependency_paths(&dependency, &target);
                    serde_json::to_writer(output, &paths).map_err(|e| e.to_string())
                }
                Compiler::DependencyMatches {
                    dependency,
                    targets,
                    sources,
                } => {
                    let matched = verifier::sources::matches_cargo_dependency(
                        &dependency,
                        &targets,
                        &sources,
                    );
                    serde_json::to_writer(output, &matched).map_err(|e| e.to_string())
                }
                Compiler::Bind {
                    mut argv,
                    directory,
                } => {
                    verifier::bind_compiler_directory(&mut argv, &directory);
                    serde_json::to_writer(output, &argv).map_err(|e| e.to_string())
                }
                Compiler::Observe {
                    contract,
                    argv,
                    exit,
                    process_failed,
                    limit,
                } => {
                    let root = std::env::current_dir().map_err(|e| e.to_string())?;
                    if cargo_roots(&argv).is_some()
                        || crate::cross_verus::Scheduled::parse(&argv)?.is_some()
                    {
                        return serde_json::to_writer(
                            output,
                            &serde_json::json!({"dependency":null,"artifact":null}),
                        )
                        .map_err(|e| e.to_string());
                    }
                    let files = CompilerFiles(&root);
                    let contract = Some(contract);
                    let dependency = verifier::sources::observe_dependency(
                        &contract,
                        &argv,
                        exit,
                        process_failed,
                        limit,
                        &files,
                    );
                    let artifact =
                        verifier::observe_artifact(&contract, &argv, exit, process_failed, &files);
                    serde_json::to_writer(
                        output,
                        &serde_json::json!({"dependency":dependency,"artifact":artifact}),
                    )
                    .map_err(|e| e.to_string())
                }
                Compiler::Canonical { argv } => {
                    serde_json::to_writer(output, &verifier::canonical_verifier_arguments(&argv))
                        .map_err(|e| e.to_string())
                }
                Compiler::CrossRoot { argv, root } => {
                    let matches = crate::cross_verus::Scheduled::parse(&argv)
                        .ok()
                        .flatten()
                        .is_some_and(|method| method.roots.contains(&root));
                    serde_json::to_writer(output, &matches).map_err(|e| e.to_string())
                }
                Compiler::Check {
                    contract,
                    stdout,
                    argv,
                    exit,
                    process_failed,
                    dependency,
                    limit,
                    artifact,
                } => {
                    if let Some(method) = crate::cross_verus::Scheduled::parse(&argv)? {
                        if !successful_group(
                            exit,
                            process_failed,
                            dependency.is_some(),
                            artifact.is_some(),
                        ) || stdout.len() > limit
                        {
                            return Err("cross-crate proof operation did not return a bounded successful group".into());
                        }
                        let expected = contract
                            .as_ref()
                            .ok_or("missing cross-crate output contract")?;
                        let root = std::env::current_dir().map_err(|e| e.to_string())?;
                        let reader = crate::facts::Reader::legacy();
                        let candidate = crate::cross_verus::head(&root, &reader)?;
                        crate::cross_verus::replay(
                            &root,
                            &candidate,
                            &reader,
                            &method,
                            Some(expected),
                            None,
                            &stdout,
                        )?;
                        return serde_json::to_writer(output, &()).map_err(|e| e.to_string());
                    }
                    if let Some(roots) = cargo_roots(&argv) {
                        if !successful_group(
                            exit,
                            process_failed,
                            dependency.is_some(),
                            artifact.is_some(),
                        ) {
                            return Err(
                                "Cargo proof operation did not return a successful group".into()
                            );
                        }
                        let root = std::env::current_dir().map_err(|e| e.to_string())?;
                        validate_cargo(
                            &stdout,
                            roots,
                            contract.as_ref().ok_or("missing Cargo proof contract")?,
                            limit,
                            None,
                            &root,
                        )?;
                        return serde_json::to_writer(output, &()).map_err(|e| e.to_string());
                    }
                    verifier::admit_original_output(
                        &contract,
                        &stdout,
                        &CompilerReportReader,
                        &argv,
                        exit,
                        process_failed,
                        &dependency,
                        limit,
                        &artifact,
                    )?;
                    serde_json::to_writer(output, &()).map_err(|e| e.to_string())
                }
            }
        }
        _ => Err("unsupported route evidence operation".into()),
    }
}

#[cfg(not(verus_keep_ghost))]
struct CompilerFiles<'a>(&'a std::path::Path);
#[cfg(not(verus_keep_ghost))]
impl verifier::sources::DependencyRead for CompilerFiles<'_> {
    fn read(&self, path: &[u8], limit: u64) -> Result<Vec<u8>, String> {
        std::str::from_utf8(path)
            .map_err(|e| e.to_string())
            .and_then(|path| std::fs::File::open(self.0.join(path)).map_err(|e| e.to_string()))
            .and_then(|file| {
                let mut bytes = Vec::new();
                file.take(limit)
                    .read_to_end(&mut bytes)
                    .map(|_| bytes)
                    .map_err(|e| e.to_string())
            })
    }
}

#[cfg(not(verus_keep_ghost))]
impl verifier::ArtifactRead for CompilerFiles<'_> {
    fn identity(&self, path: &[u8]) -> Result<(Vec<u8>, u64), String> {
        std::str::from_utf8(path)
            .map_err(|e| e.to_string())
            .and_then(|path| crate::no_symlink_parents(self.0, path))
            .and_then(|path| crate::file_identity(&path))
            .map(|(digest, length)| (digest.into_bytes(), length))
    }
}
