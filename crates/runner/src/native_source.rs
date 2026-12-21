//! Run an authored Lean check or Python unittest against two fixed Git blobs.
//! This receipt describes the interpreter execution, separately from Verus output.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub(crate) fn lean_completion(last: Option<&str>, marker: Option<&str>) -> (ok: bool)
    ensures ok == (last is Some && marker is Some && last->Some_0@ == marker->Some_0@),
{
    match (last, marker) {
        (Some(line), Some(expected)) => str::eq(line, expected),
        _ => false,
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Module { Import, None, Json, Declaration }

pub(crate) fn selected_module(imported: bool, kind: &str, json: bool) -> (out: Module)
    ensures (out is Import) == imported,
        (out is None) == (!imported && kind@ != "lean-check"@),
        (out is Json) == (!imported && kind@ == "lean-check"@ && json),
        (out is Declaration) == (!imported && kind@ == "lean-check"@ && !json),
{
    if imported { Module::Import }
    else if !str::eq(kind, "lean-check") { Module::None }
    else if json { Module::Json } else { Module::Declaration }
}

pub(crate) fn lake_required(kind: &str) -> (required: bool)
    ensures required == (kind@ == "lake-config"@),
{
    str::eq(kind, "lake-config")
}

pub(crate) fn plugin_binding<E,F>(cwd: bool, executable: bool, digest: bool, check: F)
    -> (out: Result<bool,E>)
    where F: FnOnce() -> Result<bool,E>,
    requires cwd && executable && digest ==> check.requires(()),
    ensures if cwd && executable && digest { check.ensures((), out) }
        else { out == Ok::<bool,E>(false) },
{
    if !cwd || !executable || !digest { return Ok(false); }
    check()
}

pub(crate) fn compilation<T>(lang: Language, build: Option<T>, imported: bool, deps: bool)
    -> (out: Result<Option<T>, &'static str>)
    ensures out.is_ok() == (imported == deps && match lang {
        Language::Python => build is None,
        Language::Unknown => false,
        _ => build is Some,
    }),
        out is Ok ==> out->Ok_0 == build,
        out is Err ==> out->Err_0@ == (if imported != deps {
            "wrong Lean dependency evidence"@
        } else { "wrong native evidence type"@ }),
{
    if imported != deps { return Err("wrong Lean dependency evidence"); }
    match (lang, build) {
        (Language::Python, None) => Ok(None),
        (Language::Lean | Language::Lake | Language::Import, Some(b)) => Ok(Some(b)),
        _ => Err("wrong native evidence type"),
    }
}

pub(crate) fn source_mode(mode: &str) -> (regular: bool)
    ensures regular == (mode@ == "100644"@ || mode@ == "100755"@),
{
    str::eq(mode, "100644") || str::eq(mode, "100755")
}

pub(crate) fn python_case(kind: &str, class: bool, method: bool, nested: bool) -> (ok: bool)
    ensures ok == (kind@ == "python-case"@ && class && method && !nested),
{
    str::eq(kind, "python-case") && class && method && !nested
}

pub(crate) fn receipt_size(mode: &str, size: usize, limit: usize) -> (ok: bool)
    ensures ok == (mode@ == "native-source-v1"@ && size > 0 && size <= limit),
{
    str::eq(mode, "native-source-v1") && size != 0 && size <= limit
}

pub(crate) fn receipt_header(schema: &str, revision: &str, expected: &str, kind: &str,
    requested: &str, source: &str, path: &str, consumer: &str, test: &str, environment: &str)
    -> (ok: bool)
    ensures ok == (schema@ == "chrono-native-source-execution/v1"@ && revision@ == expected@
        && kind@ == requested@ && source@ == path@ && consumer@ == test@ && environment@ == "sha256"@),
{
    str::eq(schema, "chrono-native-source-execution/v1") && str::eq(revision, expected)
        && str::eq(kind, requested) && str::eq(source, path) && str::eq(consumer, test)
        && str::eq(environment, "sha256")
}

pub(crate) fn command_bound(cwd: bool, executable: bool, name: bool, first: bool,
    rest: bool, digest: bool) -> (ok: bool)
    ensures ok == (cwd && executable && name && first && rest && digest),
{
    if !cwd || !executable || !name { return false; }
    first && rest && digest
}

pub(crate) fn streams_bound(input: bool, stdout: bool, stderr: bool, out_text: bool,
    err_text: bool) -> (ok: bool)
    ensures ok == (input && stdout && stderr && out_text && err_text),
{
    input && stdout && stderr && out_text && err_text
}

pub(crate) fn execution_bounds(timeout: Option<u64>, expected: u64, bound: Option<usize>,
    limit: usize, stdout: usize, stderr: usize, signal: bool, failure: bool) -> (ok: bool)
    ensures ok == (timeout == Some(expected) && bound == Some(limit) && stdout <= limit
        && stderr <= limit && !signal && !failure),
{
    matches!(timeout, Some(t) if t == expected) && matches!(bound, Some(n) if n == limit)
        && stdout <= limit && stderr <= limit && !signal && !failure
}

pub(crate) fn lake_installation(absolute: bool, extra: bool, suffix: &str) -> (ok: bool)
    ensures ok == (absolute && !extra && (suffix@ == "dylib"@ || suffix@ == "so"@)),
{
    absolute && !extra && (str::eq(suffix, "dylib") || str::eq(suffix, "so"))
}

pub(crate) fn import_bound(cwd: bool, executable: bool, digest: bool, lean_path: bool,
    environment: bool, fingerprint: bool) -> (ok: bool)
    ensures ok == (cwd && executable && digest && lean_path && environment && fingerprint),
{
    cwd && executable && digest && lean_path && environment && fingerprint
}

pub(crate) fn object_size(regular: bool, bytes: u64) -> (ok: bool)
    ensures ok == (regular && 1 <= bytes <= 33554432),
{
    regular && bytes != 0 && bytes <= 32 * 1024 * 1024
}

pub(crate) fn compiler_binding(flag: &str, output_flag: &str, absolute: bool,
    object: bool, source: bool, cwd: bool, executable: bool, digest: bool, bytes: usize)
    -> (ok: bool)
    ensures ok == (flag@ == "-R"@ && output_flag@ == "-o"@ && absolute && object
        && source && cwd && executable && digest && 1 <= bytes <= 33554432),
{
    str::eq(flag, "-R") && str::eq(output_flag, "-o") && absolute && object
        && source && cwd && executable && digest && object_size(true, bytes as u64)
}

pub(crate) fn object_matches<F>(size: usize, expected: usize, digest: F) -> (ok: bool)
    where F: FnOnce() -> bool,
    requires size == expected ==> digest.requires(()),
    ensures if size != expected { !ok } else { digest.ensures((), ok) },
{
    size == expected && digest()
}

pub(crate) fn visible_dependency(index: usize, stem: bool, artifact: bool) -> (consider: bool)
    ensures consider == (index > 0 || stem || artifact),
{
    !(index == 0 && !stem && !artifact)
}

pub(crate) open spec fn letter(b: u8) -> bool {
    65 <= b <= 90 || 97 <= b <= 122
}

pub(crate) open spec fn valid_part(b: u8, first: bool) -> bool {
    letter(b) || (!first && (48 <= b <= 57 || b == 95 || b == 46))
}

/// A dot separates two nonempty identifiers. The first byte of each is a letter.
pub(crate) fn qualified_bytes(bytes: &[u8]) -> (ok: bool)
    ensures ok == (bytes.len() > 0 && bytes@[bytes.len() - 1] != 46 &&
        forall|i: int| 0 <= i < bytes.len() ==>
            valid_part(#[trigger] bytes@[i], i == 0 || bytes@[i-1] == 46)),
{
    let mut i = 0;
    let mut first = true;
    while i < bytes.len()
        invariant i <= bytes.len(),
            first == (i == 0 || bytes@[i-1] == 46),
            forall|j: int| 0 <= j < i ==> valid_part(#[trigger] bytes@[j], j == 0 || bytes@[j-1] == 46),
        decreases bytes.len() - i,
    {
        let c = bytes[i];
        let alpha = (65 <= c && c <= 90) || (97 <= c && c <= 122);
        if !alpha && (first || (!(48 <= c && c <= 57) && c != 95 && c != 46)) {
            assert(!valid_part(bytes@[i as int], first));
            return false;
        }
        first = c == 46;
        i += 1;
    }
    !first
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Language { Python, Import, Lake, Lean, Unknown }
pub(crate) fn language(kind: &str) -> (out: Language)
    ensures out == (if kind@ == "python-case"@ || kind@ == "python-unittest"@ { Language::Python }
        else if kind@ == "lean-import"@ { Language::Import }
        else if kind@ == "lake-config"@ { Language::Lake }
        else if kind@ == "lean-check"@ { Language::Lean } else { Language::Unknown }),
{
    if str::eq(kind, "python-case") || str::eq(kind, "python-unittest") { Language::Python }
    else if str::eq(kind, "lean-import") { Language::Import }
    else if str::eq(kind, "lake-config") { Language::Lake }
    else if str::eq(kind, "lean-check") { Language::Lean } else { Language::Unknown }
}

pub(crate) fn plain_args(kind: &str) -> (ok: bool)
    ensures ok == (kind@ != "lean-import"@ && kind@ != "lake-config"@ && kind@ != "python-case"@),
{
    !str::eq(kind, "lean-import") && !str::eq(kind, "lake-config") && !str::eq(kind, "python-case")
}

pub(crate) fn named_module(source_ok: bool, valid: bool, distinct: bool, suffix: bool)
    -> (ok: bool)
    ensures ok == (source_ok && valid && distinct && suffix),
{
    valid && distinct && suffix && source_ok
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Command { Python, Lean, Fixture, Reject }

pub(crate) fn command_kind(lang: Language, python: bool, lean: bool, distinct: bool,
    fixture: bool) -> (out: Command)
    ensures match lang {
        Language::Python => out == (if python { Command::Python } else { Command::Reject }),
        Language::Unknown => out == Command::Reject,
        _ => out == (if lean && distinct { Command::Lean }
            else if lang == Language::Lean && fixture { Command::Fixture } else { Command::Reject }),
    },
{
    match lang {
        Language::Python => if python { Command::Python } else { Command::Reject },
        Language::Unknown => Command::Reject,
        _ => if lean && distinct { Command::Lean }
            else if matches!(lang, Language::Lean) && fixture { Command::Fixture } else { Command::Reject },
    }
}

pub(crate) fn python_report(tests: usize, calls: usize, expected: bool, same: bool) -> (ok: bool)
    ensures ok == (tests > 0 && calls > 0 && same && (!expected || tests == 1)),
{
    if expected && tests != 1 { return false; }
    tests != 0 && calls != 0 && same
}

pub fn complete_execution(exit: i32, failure: bool, joined: bool, stdout: bool, stderr: bool)
    -> (complete: bool)
    ensures complete == (exit == 0 && !failure && joined && stdout && stderr),
{
    exit == 0 && !failure && joined && stdout && stderr
}
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use runtime::*;
#[cfg(not(verus_keep_ghost))]
mod runtime {
    use super::{
        Command, command_kind, complete_execution, language, named_module, plain_args,
        python_report, qualified_bytes,
    };
    use crate::{CommandSpec, ProcessResult, facts, run_process, sha256};
    use serde::{Deserialize, Serialize};
    use std::fs;
    use std::path::{Path, PathBuf};

    const PYTHON_HEADER: &str = "import json, pathlib, sys, types, unittest\n";
    const PYTHON_INPUT: &str = r#"source, check = (pathlib.Path(name).resolve() for name in sys.argv[1:])
"#;
    const PYTHON_PATH: &str = r#"program, tests = json.load(sys.stdin)
sys.path[:0] = [str(source.parent), str(check.parent)]
"#;
    const PYTHON_MODULE: &str =
        "def load(path, content):\n    module = types.ModuleType(path.stem)\n";
    const PYTHON_LOADER: &str = r#"    module.__file__ = str(path)
    sys.modules[module.__name__] = module
    code = compile(content, str(path), "exec", dont_inherit=True)
    exec(code, module.__dict__)
    return module, code
module, original = load(source, bytes(program))
exercised = set()
def functions(code):
    yield code
    for child in code.co_consts:
        if isinstance(child, types.CodeType):
            yield from functions(child)
codes = {id(code) for code in functions(original) if code is not original}
def observe(frame, event, arg):
    if event == "call" and id(frame.f_code) in codes:
        exercised.add(frame.f_code.co_name)
"#;
    const PYTHON_SUITE: &str = "fixture, _ = load(check, bytes(tests))\nsuite = unittest.defaultTestLoader.loadTestsFromModule(fixture)\n";
    const PYTHON_RUN: &str = r#"sys.setprofile(observe)
try:
    result = unittest.TextTestRunner(stream=sys.stderr).run(suite)
finally:
    sys.setprofile(None)
if not result.wasSuccessful() or not exercised or result.testsRun <= len(result.skipped):
    raise SystemExit("native source or its registered test was not exercised successfully")
"#;
    const PYTHON_RESULT: &str =
        "print(json.dumps({\"tests\": result.testsRun, \"calls\": sorted(exercised)}))\n";

    // verus-boundary a1ad3e1ae9dc122cb0a369fc7fc18d32e67597aa872594aca853d656a60e3848 Assemble the embedded unittest driver strings for the selected invocation.
    fn python_test(case: Option<&str>) -> String {
        if case.is_some() {
            let input =
                "source, check = (pathlib.Path(name).resolve() for name in sys.argv[1:3])\n";
            let module = r#"def load(path, content):
    name = path.stem
    if path.is_relative_to(check.parent):
        name = ".".join(path.relative_to(check.parent).with_suffix("").parts)
    module = types.ModuleType(name)
    module.__package__ = name.rpartition(".")[0]
"#;
            let suite = r#"fixture, _ = load(check, bytes(tests))
case = sys.argv[3]
class_name, method = case.split(".")
owner = getattr(fixture, class_name)
if not isinstance(owner, type) or not issubclass(owner, unittest.TestCase):
    raise SystemExit("expected a registered unittest.TestCase")
suite = unittest.TestSuite([owner(method)])
if suite.countTestCases() != 1:
    raise SystemExit("expected one registered unittest method")
"#;
            let report = r#"print(json.dumps({"case": case, "tests": result.testsRun, "calls": sorted(exercised)}))
"#;
            [
                PYTHON_HEADER,
                input,
                PYTHON_PATH,
                module,
                PYTHON_LOADER,
                suite,
                PYTHON_RUN,
                report,
            ]
            .concat()
        } else {
            [
                PYTHON_HEADER,
                PYTHON_INPUT,
                PYTHON_PATH,
                PYTHON_MODULE,
                PYTHON_LOADER,
                PYTHON_SUITE,
                PYTHON_RUN,
                PYTHON_RESULT,
            ]
            .concat()
        }
    }

    #[derive(Debug, Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    pub(crate) struct Receipt {
        pub schema: String,
        pub revision: String,
        pub kind: String,
        pub source: String,
        pub consumer: String,
        pub source_sha256: String,
        pub consumer_sha256: String,
        pub environment_representation: String,
        #[serde(skip_serializing_if = "Option::is_none")]
        pub compilation: Option<LeanCompilation>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        pub direct_imports: Option<ProcessResult>,
        pub process: ProcessResult,
    }

    #[derive(Debug, Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    pub(crate) struct LeanCompilation {
        process: ProcessResult,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        lake_prefix: Option<ProcessResult>,
        olean_sha256: String,
        olean_bytes: usize,
        olean_zlib: Vec<u8>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct PythonResult {
        tests: usize,
        calls: Vec<String>,
        #[serde(default)]
        case: Option<String>,
    }

    pub(crate) struct Invocation<'a> {
        pub kind: &'a str,
        pub source: &'a str,
        pub consumer: &'a str,
        case: Option<&'a str>,
        module: Option<&'a str>,
        consumer_module: Option<&'a str>,
    }

    impl<'a> Invocation<'a> {
        // verus-boundary bc82a5c46404aa3d8be2147c4b1f5cf10d5fda952dbabac761bc7042c3e0b26c Borrow argv slices and supply Path and split results to plain_args, python_case and named_module.
        pub(crate) fn parse(args: &'a [String]) -> Result<Self, String> {
            match args {
                [kind, source, consumer] if plain_args(kind) => Ok(Self {
                    kind,
                    source,
                    consumer,
                    module: None,
                    consumer_module: None,
                    case: None,
                }),
                [kind, source, consumer, case]
                    if case.split_once('.').is_some_and(|(class, method)| {
                        super::python_case(
                            kind,
                            qualified(class),
                            qualified(method),
                            method.contains('.'),
                        )
                    }) =>
                {
                    Ok(Self {
                        kind,
                        source,
                        consumer,
                        case: Some(case),
                        module: None,
                        consumer_module: None,
                    })
                }
                [kind, source, consumer, name]
                    if kind == "lake-config"
                        && named_module(
                            Path::new(source).ends_with("lakefile.lean"),
                            qualified(name),
                            name != "lakefile",
                            Path::new(consumer).ends_with(module_source(name)),
                        ) =>
                {
                    Ok(Self {
                        kind,
                        source,
                        consumer,
                        case: None,
                        module: Some("lakefile"),
                        consumer_module: Some(name),
                    })
                }
                [kind, source, consumer, module, name]
                    if kind == "lean-import"
                        && named_module(
                            qualified(module),
                            qualified(name),
                            module != name,
                            Path::new(consumer).ends_with(module_source(name)),
                        ) =>
                {
                    Ok(Self {
                        kind,
                        source,
                        consumer,
                        case: None,
                        module: Some(module),
                        consumer_module: Some(name),
                    })
                }
                _ => Err("unsupported native invocation or missing registration arguments".into()),
            }
        }
    }

    // verus-boundary 0bff25df4878e2892de3f6f66703540c5a62655823fc96f2b6959d9a39af8e43 Convert a dotted module name to a native Lean path.
    fn module_source(name: &str) -> PathBuf {
        PathBuf::from(name.replace('.', "/")).with_extension("lean")
    }

    // verus-boundary 9b895b32595aca226a05c25e2ac2abe9e2a12351de9ea9e6f4e20ea78c5a85ca Format command_kind arguments with native paths and the embedded interpreter driver.
    fn command(root: &Path, invocation: &Invocation<'_>) -> Result<CommandSpec, String> {
        let Invocation {
            kind,
            source,
            consumer,
            consumer_module,
            ..
        } = *invocation;
        let python = python_test(invocation.case);
        let (program, args) = match command_kind(
            language(kind),
            source.ends_with(".py") && consumer.ends_with(".py"),
            source.ends_with(".lean") && consumer.ends_with(".lean"),
            source != consumer,
            source.ends_with(".lean") && consumer.ends_with(".json"),
        ) {
            Command::Python => ("python3", vec!["-I", "-B", "-c", &python, source, consumer]),
            Command::Lean => ("lean", vec!["-DwarningAsError=true", "--stdin"]),
            Command::Fixture => ("lean", vec!["--stdin"]),
            Command::Reject => return Err("unsupported native source/check pair".into()),
        };
        let mut args: Vec<_> = args.into_iter().map(str::to_owned).collect();
        if let Some(case) = invocation.case {
            args.push(case.to_string());
        }
        if let Some(name) = consumer_module {
            let file = root.join(consumer);
            let base = file
                .ancestors()
                .nth(name.split('.').count())
                .ok_or("missing Lean source root")?;
            args.extend([
                "-R".into(),
                base.to_str().ok_or("non-UTF-8 source root")?.into(),
                file.to_str().ok_or("non-UTF-8 Lean consumer")?.into(),
            ]);
        }
        Ok(CommandSpec {
            program: program.into(),
            args,
            env: Default::default(),
            timeout_seconds: 600,
            output_limit_bytes: 2 * 1024 * 1024,
        })
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct LeanCheck {
        symbol: String,
        input: Vec<u8>,
        expected_utf8: String,
    }

    struct LeanModule<'a> {
        name: &'a str,
        declaration: Option<&'a str>,
    }

    // verus-boundary 2bce76bea8c0c75f8a00f35652ca83c4dbe38b26708fdf10692808dcee4a8785 Borrow the UTF-8 bytes for qualified_bytes.
    fn qualified(name: &str) -> bool {
        qualified_bytes(name.as_bytes())
    }

    impl<'a> LeanModule<'a> {
        // verus-boundary 383dc404dcc72e90160654661485cc40ded42a9382becf53a1335964cd8141d4 Read fixture lines and path suffixes for selected_module and qualified_bytes.
        fn selected(
            kind: &str,
            source: &str,
            consumer: &str,
            test: &'a [u8],
            imported: Option<&'a str>,
        ) -> Result<Option<Self>, String> {
            match super::selected_module(imported.is_some(), kind, consumer.ends_with(".json")) {
                super::Module::Import => {
                    let name = imported.ok_or("missing registered Lean module")?;
                    let module = Self {
                        name,
                        declaration: None,
                    };
                    if !Path::new(source).ends_with(module.relative_source()) {
                        return Err("Lean import name disagrees with its registered source".into());
                    }
                    return Ok(Some(module));
                }
                super::Module::None => return Ok(None),
                super::Module::Json => {
                    return Ok(Some(Self {
                        name: "ChronoNativeInput",
                        declaration: None,
                    }));
                }
                super::Module::Declaration => {}
            }
            let fixture = std::str::from_utf8(test).map_err(|e| e.to_string())?;
            let mut lines = fixture
                .lines()
                .map(str::trim)
                .filter(|line| !line.is_empty());
            let name = lines
                .next()
                .and_then(|line| line.strip_prefix("import "))
                .filter(|name| qualified(name))
                .ok_or("expected the tested Lean module import")?;
            let declaration = lines
                .next()
                .and_then(|line| line.strip_prefix("#check "))
                .filter(|name| qualified(name))
                .ok_or("expected a qualified declaration check")?;
            let module = Self {
                name,
                declaration: Some(declaration),
            };
            if !Path::new(source).ends_with(module.relative_source()) {
                return Err("Lean module import disagrees with its registered source path".into());
            }
            Ok(Some(module))
        }

        // verus-boundary bf390f1005b1746fdb8284eb57fd3ab4bfda6fea4b933186d89cd323e8bf39a2 Borrow the selected module name for module_source.
        fn relative_source(&self) -> PathBuf {
            module_source(self.name)
        }
    }

    // verus-boundary ab2c2c1c5260c36157851ca11bc01a81195b94356e2e92aebbd208472316c5e1 Format a byte slice into Lean fixture syntax.
    fn lean_bytes(bytes: &[u8]) -> String {
        let items = bytes.iter().map(u8::to_string).collect::<Vec<_>>();
        format!("(ByteArray.mk #[{}])", items.join(", "))
    }

    // verus-boundary 9aad1f96753a9bbf43527c0077955b64c201ae36d592833b34b0ad28aae1f006 Decode the fixture and render Lean code using valid_digest_text and qualified_bytes.
    fn lean_input(fixture: &[u8], object_sha: &str) -> Result<Vec<u8>, String> {
        if !crate::verified_identifiers::valid_digest_text(object_sha) {
            return Err("invalid compiled Lean object digest".into());
        }
        let test: LeanCheck = serde_json::from_slice(fixture).map_err(|e| e.to_string())?;
        if !qualified(&test.symbol) {
            return Err("invalid qualified Lean declaration".into());
        }
        let symbol = test.symbol;
        let input = lean_bytes(&test.input);
        let expected = lean_bytes(test.expected_utf8.as_bytes());
        // Import the new compiled module from a separate invocation. The check
        // also asks Lean which module actually introduced the tested declaration.
        Ok(format!(
            r#"import Lean
import ChronoNativeInput
open Lean in
run_cmd do
  let env ← getEnv
  let id := ``{symbol}
  let some idx := env.getModuleIdxFor? id | throwError "expected an imported declaration"
  unless env.header.moduleNames[idx.toNat]! == `ChronoNativeInput do
    throwError "wrong definition module"
#guard ({symbol} {input}).toUTF8 == {expected}
#eval IO.println "chrono:lean-check:{object_sha}"
"#
        )
        .into_bytes())
    }

    // verus-boundary 7b9117afc069ea55ff273ca67fa789db08631b2a3deb41ff8403962d9a5a9898 Serialize source bytes or render a Lean script according to language and the compiler receipt.
    fn interpreter_input(
        kind: &str,
        source: &[u8],
        consumer: &[u8],
        compilation: Option<&LeanCompilation>,
        module: Option<&LeanModule<'_>>,
    ) -> Result<Vec<u8>, String> {
        match language(kind) {
            super::Language::Python => {
                serde_json::to_vec(&(source, consumer)).map_err(|e| e.to_string())
            }
            super::Language::Import | super::Language::Lake => {
                let build = compilation.ok_or("missing compiled Lean module")?;
                if !crate::verified_identifiers::valid_digest_text(&build.olean_sha256) {
                    return Err("invalid compiled Lean object digest".into());
                }
                // Elaborate the candidate consumer with its original imports, options and body.
                let mut input = consumer.to_vec();
                input.extend_from_slice(
                    format!(
                        "\n#eval IO.println \"chrono:lean-check:{}\"\n",
                        build.olean_sha256
                    )
                    .as_bytes(),
                );
                Ok(input)
            }
            super::Language::Lean => {
                let build = compilation.ok_or("missing compiled Lean module")?;
                let module = module.ok_or("missing registered Lean module")?;
                let Some(declaration) = module.declaration else {
                    return lean_input(consumer, &build.olean_sha256);
                };
                if !crate::verified_identifiers::valid_digest_text(&build.olean_sha256) {
                    return Err("invalid compiled Lean object digest".into());
                }
                let object = build
                    .process
                    .argv
                    .get(4)
                    .ok_or("missing compiler object path")?;
                let path = lean_bytes(object.as_bytes());
                let fixture = std::str::from_utf8(consumer).map_err(|e| e.to_string())?;
                let name = module.name;
                let digest = &build.olean_sha256;
                Ok(format!(r#"import Lean
{fixture}
open Lean in
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? ``{declaration} | throwError "expected an imported declaration"
  unless env.header.moduleNames[idx.toNat]! == `{name} do throwError "wrong definition module"
  let used ← IO.FS.realPath (← Lean.findOLean `{name})
  let expected ← IO.FS.realPath (String.fromUTF8! {path})
  unless used == expected do throwError "wrong compiled object"
#eval IO.println "chrono:lean-check:{digest}"
"#).into_bytes())
            }
            _ => Err("unsupported native source language".into()),
        }
    }

    // verus-boundary 760f040fc28f98cf8db8254b0242c950e37857d9edc8f89b9009dd41888871d9 Project ProcessResult fields into complete_execution and render native failures.
    fn complete(p: &ProcessResult) -> Result<(), String> {
        if !complete_execution(
            p.exit_code,
            p.failure.is_some(),
            p.owned_work_joined,
            p.stdout_complete,
            p.stderr_complete,
        ) {
            return Err(format!(
                "native source check exited {}: {}",
                p.exit_code,
                p.stdout.to_owned() + &p.stderr
            ));
        }
        Ok(())
    }

    // verus-boundary 6ac2109d9d8d044c4b2d88d77ad99039422061f86599ee9c0fa83efba36177e3 Decode process output and apply complete_execution, lean_completion and python_report.
    fn successful(
        request: &Invocation<'_>,
        p: &ProcessResult,
        compilation: Option<&LeanCompilation>,
    ) -> Result<(), String> {
        complete(p)?;
        match language(request.kind) {
            super::Language::Lean | super::Language::Import | super::Language::Lake
                if super::lean_completion(
                    p.stdout.lines().last(),
                    compilation
                        .map(|build| format!("chrono:lean-check:{}", build.olean_sha256))
                        .as_deref(),
                ) =>
            {
                Ok(())
            }
            super::Language::Python => {
                let last = p.stdout.lines().last().unwrap_or("");
                let report: PythonResult = serde_json::from_str(last).map_err(|e| e.to_string())?;
                if python_report(
                    report.tests,
                    report.calls.len(),
                    request.case.is_some(),
                    report.case.as_deref() == request.case,
                ) {
                    Ok(())
                } else {
                    Err("native Python test did not exercise the declared source".into())
                }
            }
            _ => Err("missing native check completion".into()),
        }
    }

    // Lean chooses the first search root owning a package, even for a sibling
    // absent there. Reuse the active Lake package along the chosen module path.
    // verus-boundary 20e5e6063d2c49e72bcdf1f49218162e0b6ca85e2132ff56a4dd85bf76a5b6a9 Read the Lake package directories and symlink entries admitted by visible_dependency and reuse_lean_dependency.
    fn link_lean_dependencies(
        root: &Path,
        private: &Path,
        module: &LeanModule<'_>,
        search: &[PathBuf],
    ) -> Result<(), String> {
        let parts: Vec<_> = module.name.split('.').collect();
        let package = parts[0];
        let Some(base) = search.iter().map(|path| root.join(path)).find(|path| {
            path.join(package).is_dir() || path.join(package).with_extension("olean").exists()
        }) else {
            return Ok(());
        };

        let mut original = base;
        let mut overlay = private.to_path_buf();
        for (index, part) in parts.iter().enumerate() {
            if !original.is_dir() {
                break;
            }
            let prefix = format!("{part}.");
            let is_module = index + 1 == parts.len();
            for entry in fs::read_dir(&original).map_err(|e| e.to_string())? {
                let entry = entry.map_err(|e| e.to_string())?;
                let name = entry.file_name();
                let is_stem = name == *part;
                let same_artifact = name.as_encoded_bytes().starts_with(prefix.as_bytes());
                // Other top-level packages already retain their original search order.
                if !super::visible_dependency(index, is_stem, same_artifact) {
                    continue;
                }
                let dest = overlay.join(&name);
                if crate::verified_verifier::sources::reuse_lean_dependency(
                    dest.symlink_metadata().is_ok(),
                    is_module && same_artifact,
                ) {
                    std::os::unix::fs::symlink(entry.path(), dest).map_err(|e| e.to_string())?;
                }
            }
            original.push(part);
            overlay.push(part);
        }
        Ok(())
    }

    // verus-boundary 001b5971b5ba1cdbbbf0f045c55cb90cbdbf4b13f24b559b3a48f8de9bbbfa2c Write the module, run the compiler and compress the object admitted by complete_execution and object_size.
    fn compile_lean(
        root: &Path,
        directory: &Path,
        source: &[u8],
        spec: &mut CommandSpec,
        module: &LeanModule<'_>,
        named_import: bool,
        lake_prefix: Option<ProcessResult>,
    ) -> Result<LeanCompilation, String> {
        let unit = directory.join(module.relative_source());
        fs::create_dir_all(unit.parent().ok_or("missing Lean module directory")?)
            .map_err(|e| e.to_string())?;
        let object = unit.with_extension("olean");
        fs::write(&unit, source).map_err(|e| e.to_string())?;
        let to_arg = |path: &Path| {
            path.to_str()
                .map(str::to_owned)
                .ok_or("non-UTF-8 compiler path")
        };
        let mut compiler = spec.clone();
        compiler.args = vec![
            "-R".into(),
            to_arg(directory)?,
            "-o".into(),
            to_arg(&object)?,
            to_arg(&unit)?,
        ];
        if let Some(prefix) = &lake_prefix {
            let flag = lake_plugin(prefix, std::env::consts::DLL_EXTENSION)?;
            compiler.args.push(flag.clone());
            spec.args.push(flag);
        }
        let process = run_process(root, &compiler, &[])?;
        complete(&process)?;
        let metadata = fs::symlink_metadata(&object).map_err(|e| e.to_string())?;
        if !super::object_size(metadata.is_file(), metadata.len()) {
            return Err("Lean produced no regular compiled module".into());
        }
        let bytes = fs::read(&object).map_err(|e| e.to_string())?;
        let mut paths = vec![directory.to_path_buf()];
        if let Some(env) = std::env::var_os("LEAN_PATH") {
            let search: Vec<_> = std::env::split_paths(&env).collect();
            if named_import {
                link_lean_dependencies(root, directory, module, &search)?;
            }
            paths.extend(search);
        }
        let search = std::env::join_paths(paths).map_err(|e| e.to_string())?;
        spec.env.insert(
            "LEAN_PATH".into(),
            search
                .to_str()
                .ok_or("non-UTF-8 Lean search path")?
                .to_string(),
        );
        Ok(LeanCompilation {
            process: crate::prepared::process_identities(process),
            lake_prefix: lake_prefix.map(crate::prepared::process_identities),
            olean_sha256: sha256(&bytes),
            olean_bytes: bytes.len(),
            olean_zlib: miniz_oxide::deflate::compress_to_vec_zlib(&bytes, 1),
        })
    }

    // verus-boundary 57b01c0bee470f8e87e76e95f4a6326c6f6c05f2aefefeee43b136f44f3ccffa Read ProcessResult paths and streams for command_bound, streams_bound and execution_bounds.
    fn original_process(p: &ProcessResult, spec: &CommandSpec, input: &[u8]) -> Result<(), String> {
        complete(p)?;
        let exe = p.executable.as_path();
        if !super::command_bound(
            p.cwd.is_absolute(),
            exe.is_absolute(),
            exe.file_name().and_then(|s| s.to_str()) == Some(spec.program.as_str()),
            p.argv.first().map(String::as_str) == exe.to_str(),
            p.argv.get(1..) == Some(spec.args.as_slice()),
            crate::verified_identifiers::valid_digest_text(&p.sha256),
        ) || !super::streams_bound(
            p.stdin_sha256 == sha256(input),
            p.stdout_sha256 == sha256(&p.stdout_bytes),
            p.stderr_sha256 == sha256(&p.stderr_bytes),
            p.stdout == String::from_utf8_lossy(&p.stdout_bytes),
            p.stderr == String::from_utf8_lossy(&p.stderr_bytes),
        ) || !super::execution_bounds(
            p.timeout_seconds,
            spec.timeout_seconds,
            p.output_limit_bytes,
            spec.output_limit_bytes,
            p.stdout_bytes.len(),
            p.stderr_bytes.len(),
            p.exit_signal.is_some(),
            p.failure_record.is_some(),
        ) {
            return Err("native interpreter process disagrees with its registered command or original streams".into());
        }
        Ok(())
    }

    // verus-boundary 5d9c22a3168a0a7bcc36fd234e60708e40467ed246224193e7e9c106f367fd19 Clone the native command environment for the compiler prefix query.
    fn prefix_command(spec: &CommandSpec) -> CommandSpec {
        let mut prefix = spec.clone();
        prefix.args = vec!["--print-prefix".into()];
        prefix
    }

    // verus-boundary b81bed3fb3053a28731954d507fda186663f1120028feb0511aa3fc0c7cc0a2c Format the plugin path from the prefix checked by lake_installation.
    fn lake_plugin(prefix: &ProcessResult, extension: &str) -> Result<String, String> {
        let mut lines = prefix.stdout.lines();
        let path = Path::new(lines.next().unwrap_or(""));
        if !super::lake_installation(path.is_absolute(), lines.next().is_some(), extension) {
            return Err("unsupported Lake compiler prefix or library".into());
        }
        let library = path
            .join("lib/lean")
            .join(format!("libLake_shared.{extension}"));
        Ok(format!("--plugin={}", library.display()))
    }

    // verus-boundary 1aa9a05f2eb6ebc3b12445224f706833e9e420fdf4faecf5bfc3acfb74851b63 Build the native dependency query from the interpreter command.
    fn import_command(spec: &CommandSpec) -> CommandSpec {
        let mut deps = spec.clone();
        deps.args.insert(0, "--deps".into());
        deps
    }

    // verus-boundary 2cf4f469432ce6786c9c55c91cbe65ccd4f76dd96145b9f6347bd824620b992f Decode the native path list for import_bound and direct_lean_import.
    fn check_import(
        dependencies: &ProcessResult,
        consumer: &ProcessResult,
        object: &str,
        spec: &CommandSpec,
        code: &[u8],
    ) -> Result<(), String> {
        original_process(dependencies, &import_command(spec), code)?;
        let paths = dependencies.stdout.lines().map(str::to_owned).collect();
        if !super::import_bound(
            dependencies.cwd == consumer.cwd,
            dependencies.executable == consumer.executable,
            dependencies.sha256 == consumer.sha256,
            dependencies.environment.contains_key("LEAN_PATH"),
            dependencies.environment == consumer.environment,
            dependencies.environment_digest == consumer.environment_digest,
        ) || !crate::verified_verifier::sources::direct_lean_import(&paths, object)
        {
            return Err("consumer does not directly import the candidate Lean object".into());
        }
        Ok(())
    }

    // verus-boundary f5d5ec0d9061a5b1affaf86736072e5305a2fb6708b37eb0d721f099cd7e7470 Deserialize the process and compressed object, supplying original bytes to receipt_header, compilation, compiler_binding and object_matches.
    pub(crate) fn bind(
        rev: &str,
        args: &[String],
        code: &[u8],
        test: &[u8],
        raw: &[u8],
        limit: usize,
    ) -> Result<(), String> {
        let (mode, fields) = args.split_first().ok_or("missing native invocation")?;
        let request = Invocation::parse(fields)?;
        let Invocation {
            kind,
            source,
            consumer,
            module: imported,
            ..
        } = request;
        if !super::receipt_size(mode, raw.len(), limit) {
            return Err("missing or oversized native execution receipt".into());
        }
        let r: Receipt = serde_json::from_slice(raw).map_err(|e| e.to_string())?;
        if !super::receipt_header(
            &r.schema,
            &r.revision,
            rev,
            &r.kind,
            kind,
            &r.source,
            source,
            &r.consumer,
            consumer,
            &r.environment_representation,
        ) || r.source_sha256 != sha256(code)
            || r.consumer_sha256 != sha256(test)
        {
            return Err(
                "native receipt does not bind the selected candidate source and consumer".into(),
            );
        }
        let mut spec = command(&r.process.cwd, &request)?;
        let prefix = r
            .compilation
            .as_ref()
            .and_then(|build| build.lake_prefix.as_ref());
        if super::lake_required(kind) != prefix.is_some() {
            return Err("wrong Lake compiler evidence".into());
        }
        if let Some(prefix) = prefix {
            original_process(prefix, &prefix_command(&spec), &[])?;
            let flag = r.process.argv.last().ok_or("missing Lake plugin")?;
            let extension = flag.rsplit_once('.').map(|(_, ext)| ext).unwrap_or("");
            if !super::plugin_binding(
                prefix.cwd == r.process.cwd,
                prefix.executable == r.process.executable,
                prefix.sha256 == r.process.sha256,
                || lake_plugin(prefix, extension).map(|expected| *flag == expected),
            )? {
                return Err("Lake plugin disagrees with the selected compiler installation".into());
            }
            spec.args.push(flag.clone());
        }
        let module = LeanModule::selected(kind, source, consumer, test, imported)?;
        original_process(
            &r.process,
            &spec,
            &interpreter_input(kind, code, test, r.compilation.as_ref(), module.as_ref())?,
        )?;
        successful(&request, &r.process, r.compilation.as_ref())?;
        match super::compilation(
            language(kind),
            r.compilation,
            imported.is_some(),
            r.direct_imports.is_some(),
        )? {
            None => Ok(()),
            Some(build) => {
                let p = &build.process;
                let args = if build.lake_prefix.is_some() {
                    let (plugin, args) = p.argv.split_last().ok_or("missing Lake compilation")?;
                    if Some(plugin) != spec.args.last() {
                        return Err("wrong Lake compilation plugin".into());
                    }
                    args
                } else {
                    p.argv.as_slice()
                };
                let [_, flag, dir, out_flag, olean, unit] = args else {
                    return Err("missing Lean compilation command".into());
                };
                let d = Path::new(dir);
                let unit_path = d.join(
                    module
                        .ok_or("missing registered Lean module")?
                        .relative_source(),
                );
                if !super::compiler_binding(
                    flag,
                    out_flag,
                    d.is_absolute(),
                    Path::new(olean) == unit_path.with_extension("olean"),
                    Path::new(unit) == unit_path,
                    p.cwd == r.process.cwd,
                    p.executable == r.process.executable,
                    p.sha256 == r.process.sha256,
                    build.olean_bytes,
                ) {
                    return Err("native receipt disagrees with the independent Lean import".into());
                }
                if let Some(imports) = &r.direct_imports {
                    check_import(imports, &r.process, olean, &spec, test)?;
                }
                let mut compiler = spec;
                compiler.args = p.argv[1..].to_vec();
                original_process(p, &compiler, &[])?;
                let bytes = miniz_oxide::inflate::decompress_to_vec_zlib_with_limit(
                    &build.olean_zlib,
                    build.olean_bytes,
                )
                .map_err(|_| "invalid compiled Lean object")?;
                if !super::object_matches(bytes.len(), build.olean_bytes, || {
                    sha256(&bytes) == build.olean_sha256
                }) {
                    return Err("substituted compiled Lean object".into());
                }
                Ok(())
            }
        }
    }

    // verus-boundary 44e4ca3d1bd54c59fef245872b5c60d307f07e95118a8b5536587645d1430130 Load fixed Git blobs and drive native commands and object reads with source_mode, selected_module and successful.
    pub(crate) fn execute(root: &Path, request: Invocation<'_>) -> Result<Receipt, String> {
        let Invocation {
            kind,
            source,
            consumer,
            module: imported,
            ..
        } = request;
        if source == consumer {
            return Err("native source and consumer must be distinct".into());
        }
        for path in [source, consumer] {
            crate::admit_relative_path(path)
                .map_err(|p| format!("invalid native source path: {p}"))?;
        }
        let mut spec = command(root, &request)?;
        let rev = facts::utf8(facts::git(
            root,
            &["rev-parse", "--verify", "HEAD^{commit}"],
        )?)?;
        let rev = rev.trim();
        let tree = facts::tree(root, rev)?;
        let paths = [source.to_owned(), consumer.to_owned()];
        for path in &paths {
            let entry = tree
                .get(path.as_str())
                .ok_or_else(|| format!("untracked native source: {path}"))?;
            if !super::source_mode(&entry.mode) {
                return Err(format!("expected a regular native source: {path}"));
            }
        }
        let blobs = facts::Reader::legacy().blobs(root, rev, &paths)?;
        let [code, test] = blobs.as_slice() else {
            return Err("incomplete native source inputs".into());
        };
        // Keep the private object directory alive until the independent compiler exits.
        let module = LeanModule::selected(kind, source, consumer, test, imported)?;
        let scratch = module
            .as_ref()
            .map(|_| tempfile::tempdir())
            .transpose()
            .map_err(|e| e.to_string())?;
        let lake_prefix = if super::lake_required(kind) {
            let prefix = run_process(root, &prefix_command(&spec), &[])?;
            complete(&prefix)?;
            Some(prefix)
        } else {
            None
        };
        let compilation = scratch
            .as_ref()
            .zip(module.as_ref())
            .map(|(dir, unit)| {
                compile_lean(
                    root,
                    dir.path(),
                    code,
                    &mut spec,
                    unit,
                    consumer.ends_with(".lean"),
                    lake_prefix,
                )
            })
            .transpose()?;
        let direct_imports = if imported.is_some() {
            Some(run_process(root, &import_command(&spec), test)?)
        } else {
            None
        };
        let input = interpreter_input(kind, code, test, compilation.as_ref(), module.as_ref())?;
        let process = run_process(root, &spec, &input)?;
        successful(&request, &process, compilation.as_ref())?;
        if let (Some(deps), Some(build)) = (&direct_imports, &compilation) {
            let object = build.process.argv.get(4).ok_or("missing compiler object")?;
            check_import(deps, &process, object, &spec, test)?;
        }
        if let (Some(build), Some(directory), Some(unit)) = (&compilation, &scratch, &module) {
            let object = fs::read(
                directory
                    .path()
                    .join(unit.relative_source())
                    .with_extension("olean"),
            )
            .map_err(|e| e.to_string())?;
            if sha256(&object) != build.olean_sha256 {
                return Err("compiled Lean object changed during the independent check".into());
            }
        }
        Ok(Receipt {
            schema: "chrono-native-source-execution/v1".into(),
            revision: rev.into(),
            kind: kind.into(),
            source: source.into(),
            consumer: consumer.into(),
            source_sha256: sha256(code),
            consumer_sha256: sha256(test),
            environment_representation: "sha256".into(),
            compilation,
            direct_imports: direct_imports.map(crate::prepared::process_identities),
            process: crate::prepared::process_identities(process),
        })
    }
}
