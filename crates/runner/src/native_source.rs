//! Run an authored Lean check or Python unittest against two fixed Git blobs.
//! This receipt describes the interpreter execution, separately from Verus output.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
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
    use super::complete_execution;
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
        pub(crate) fn parse(args: &'a [String]) -> Result<Self, String> {
            match args {
                [kind, source, consumer]
                    if kind != "lean-import" && kind != "lake-config" && kind != "python-case" =>
                {
                    Ok(Self {
                        kind,
                        source,
                        consumer,
                        module: None,
                        consumer_module: None,
                        case: None,
                    })
                }
                [kind, source, consumer, case]
                    if kind == "python-case"
                        && case.split_once('.').is_some_and(|(class, method)| {
                            qualified(class) && qualified(method) && !method.contains('.')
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
                        && Path::new(source).ends_with("lakefile.lean")
                        && qualified(name)
                        && name != "lakefile"
                        && Path::new(consumer).ends_with(module_source(name)) =>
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
                        && qualified(module)
                        && qualified(name)
                        && module != name
                        && Path::new(consumer).ends_with(module_source(name)) =>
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

    fn module_source(name: &str) -> PathBuf {
        PathBuf::from(name.replace('.', "/")).with_extension("lean")
    }

    fn command(root: &Path, invocation: &Invocation<'_>) -> Result<CommandSpec, String> {
        let Invocation {
            kind,
            source,
            consumer,
            consumer_module,
            ..
        } = *invocation;
        let python = python_test(invocation.case);
        let (program, args) = match kind {
            "python-unittest" | "python-case"
                if source.ends_with(".py") && consumer.ends_with(".py") =>
            {
                ("python3", vec!["-I", "-B", "-c", &python, source, consumer])
            }
            "lean-check" | "lean-import" | "lake-config"
                if source.ends_with(".lean")
                    && consumer.ends_with(".lean")
                    && source != consumer =>
            {
                ("lean", vec!["-DwarningAsError=true", "--stdin"])
            }
            "lean-check" if source.ends_with(".lean") && consumer.ends_with(".json") => {
                ("lean", vec!["--stdin"])
            }
            _ => return Err("unsupported native source/check pair".into()),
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

    fn qualified(name: &str) -> bool {
        name.split('.').all(|part| {
            let mut bytes = part.bytes();
            bytes.next().is_some_and(|b| b.is_ascii_alphabetic())
                && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
        })
    }

    impl<'a> LeanModule<'a> {
        fn selected(
            kind: &str,
            source: &str,
            consumer: &str,
            test: &'a [u8],
            imported: Option<&'a str>,
        ) -> Result<Option<Self>, String> {
            if let Some(name) = imported {
                let module = Self {
                    name,
                    declaration: None,
                };
                if !Path::new(source).ends_with(module.relative_source()) {
                    return Err("Lean import name disagrees with its registered source".into());
                }
                return Ok(Some(module));
            }
            if kind != "lean-check" {
                return Ok(None);
            }
            if consumer.ends_with(".json") {
                return Ok(Some(Self {
                    name: "ChronoNativeInput",
                    declaration: None,
                }));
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

        fn relative_source(&self) -> PathBuf {
            module_source(self.name)
        }
    }

    fn lean_bytes(bytes: &[u8]) -> String {
        let items = bytes.iter().map(u8::to_string).collect::<Vec<_>>();
        format!("(ByteArray.mk #[{}])", items.join(", "))
    }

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

    fn interpreter_input(
        kind: &str,
        source: &[u8],
        consumer: &[u8],
        compilation: Option<&LeanCompilation>,
        module: Option<&LeanModule<'_>>,
    ) -> Result<Vec<u8>, String> {
        match kind {
            "python-unittest" | "python-case" => {
                serde_json::to_vec(&(source, consumer)).map_err(|e| e.to_string())
            }
            "lean-import" | "lake-config" => {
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
            "lean-check" => {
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

    fn successful(
        request: &Invocation<'_>,
        p: &ProcessResult,
        compilation: Option<&LeanCompilation>,
    ) -> Result<(), String> {
        complete(p)?;
        match request.kind {
            "lean-check" | "lean-import" | "lake-config"
                if compilation.is_some_and(|build| {
                    p.stdout.lines().last()
                        == Some(format!("chrono:lean-check:{}", build.olean_sha256).as_str())
                }) =>
            {
                Ok(())
            }
            "python-unittest" | "python-case" => {
                let last = p.stdout.lines().last().unwrap_or("");
                let report: PythonResult = serde_json::from_str(last).map_err(|e| e.to_string())?;
                if report.tests > 0
                    && !report.calls.is_empty()
                    && report.case.as_deref() == request.case
                    && (request.case.is_none() || report.tests == 1)
                {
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
                if index == 0 && !is_stem && !same_artifact {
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
        if !metadata.is_file() || metadata.len() == 0 || metadata.len() > 32 * 1024 * 1024 {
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

    fn original_process(p: &ProcessResult, spec: &CommandSpec, input: &[u8]) -> Result<(), String> {
        complete(p)?;
        let exe = p.executable.as_path();
        if !p.cwd.is_absolute()
            || !exe.is_absolute()
            || exe.file_name().and_then(|s| s.to_str()) != Some(spec.program.as_str())
            || p.argv.first().map(String::as_str) != exe.to_str()
            || p.argv.get(1..) != Some(spec.args.as_slice())
            || !crate::verified_identifiers::valid_digest_text(&p.sha256)
            || p.stdin_sha256 != sha256(input)
            || p.stdout_sha256 != sha256(&p.stdout_bytes)
            || p.stderr_sha256 != sha256(&p.stderr_bytes)
            || p.stdout != String::from_utf8_lossy(&p.stdout_bytes)
            || p.stderr != String::from_utf8_lossy(&p.stderr_bytes)
            || p.timeout_seconds != Some(spec.timeout_seconds)
            || p.output_limit_bytes != Some(spec.output_limit_bytes)
            || p.stdout_bytes.len() > spec.output_limit_bytes
            || p.stderr_bytes.len() > spec.output_limit_bytes
            || p.exit_signal.is_some()
            || p.failure_record.is_some()
        {
            return Err("native interpreter process disagrees with its registered command or original streams".into());
        }
        Ok(())
    }

    fn prefix_command(spec: &CommandSpec) -> CommandSpec {
        let mut prefix = spec.clone();
        prefix.args = vec!["--print-prefix".into()];
        prefix
    }

    fn lake_plugin(prefix: &ProcessResult, extension: &str) -> Result<String, String> {
        let mut lines = prefix.stdout.lines();
        let path = Path::new(lines.next().unwrap_or(""));
        if !path.is_absolute() || lines.next().is_some() || !matches!(extension, "dylib" | "so") {
            return Err("unsupported Lake compiler prefix or library".into());
        }
        let library = path
            .join("lib/lean")
            .join(format!("libLake_shared.{extension}"));
        Ok(format!("--plugin={}", library.display()))
    }

    fn import_command(spec: &CommandSpec) -> CommandSpec {
        let mut deps = spec.clone();
        deps.args.insert(0, "--deps".into());
        deps
    }

    fn check_import(
        dependencies: &ProcessResult,
        consumer: &ProcessResult,
        object: &str,
        spec: &CommandSpec,
        code: &[u8],
    ) -> Result<(), String> {
        original_process(dependencies, &import_command(spec), code)?;
        let paths = dependencies.stdout.lines().map(str::to_owned).collect();
        if dependencies.cwd != consumer.cwd
            || dependencies.executable != consumer.executable
            || dependencies.sha256 != consumer.sha256
            || !dependencies.environment.contains_key("LEAN_PATH")
            || dependencies.environment != consumer.environment
            || dependencies.environment_digest != consumer.environment_digest
            || !crate::verified_verifier::sources::direct_lean_import(&paths, object)
        {
            return Err("consumer does not directly import the candidate Lean object".into());
        }
        Ok(())
    }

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
        if mode != "native-source-v1" || raw.is_empty() || raw.len() > limit {
            return Err("missing or oversized native execution receipt".into());
        }
        let r: Receipt = serde_json::from_slice(raw).map_err(|e| e.to_string())?;
        if r.schema != "chrono-native-source-execution/v1"
            || r.revision != rev
            || r.kind != kind
            || r.source != source
            || r.consumer != consumer
            || r.source_sha256 != sha256(code)
            || r.consumer_sha256 != sha256(test)
            || r.environment_representation != "sha256"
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
        if (kind == "lake-config") != prefix.is_some() {
            return Err("wrong Lake compiler evidence".into());
        }
        if let Some(prefix) = prefix {
            original_process(prefix, &prefix_command(&spec), &[])?;
            let flag = r.process.argv.last().ok_or("missing Lake plugin")?;
            let extension = flag.rsplit_once('.').map(|(_, ext)| ext).unwrap_or("");
            if prefix.cwd != r.process.cwd
                || prefix.executable != r.process.executable
                || prefix.sha256 != r.process.sha256
                || *flag != lake_plugin(prefix, extension)?
            {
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
        if imported.is_some() != r.direct_imports.is_some() {
            return Err("wrong Lean dependency evidence".into());
        }
        match (kind, r.compilation) {
            ("python-unittest" | "python-case", None) => Ok(()),
            ("lean-check" | "lean-import" | "lake-config", Some(build)) => {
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
                if flag != "-R"
                    || out_flag != "-o"
                    || !d.is_absolute()
                    || Path::new(olean) != unit_path.with_extension("olean")
                    || Path::new(unit) != unit_path
                    || p.cwd != r.process.cwd
                    || p.executable != r.process.executable
                    || p.sha256 != r.process.sha256
                    || build.olean_bytes == 0
                    || build.olean_bytes > 32 * 1024 * 1024
                {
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
                if bytes.len() != build.olean_bytes || sha256(&bytes) != build.olean_sha256 {
                    return Err("substituted compiled Lean object".into());
                }
                Ok(())
            }
            _ => Err("wrong native evidence type".into()),
        }
    }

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
            if !matches!(entry.mode.as_str(), "100644" | "100755") {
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
        let lake_prefix = if kind == "lake-config" {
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
