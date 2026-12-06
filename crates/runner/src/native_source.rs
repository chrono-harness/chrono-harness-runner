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
    use std::path::Path;

    const PYTHON_TEST: &str = r#"import json, pathlib, sys, types, unittest
source, check = (pathlib.Path(name).resolve() for name in sys.argv[1:])
program, tests = json.load(sys.stdin)
sys.path[:0] = [str(source.parent), str(check.parent)]
def load(path, content):
    module = types.ModuleType(path.stem)
    module.__file__ = str(path)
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
fixture, _ = load(check, bytes(tests))
suite = unittest.defaultTestLoader.loadTestsFromModule(fixture)
sys.setprofile(observe)
try:
    result = unittest.TextTestRunner(stream=sys.stderr).run(suite)
finally:
    sys.setprofile(None)
if not result.wasSuccessful() or not exercised or result.testsRun <= len(result.skipped):
    raise SystemExit("native source or its registered test was not exercised successfully")
print(json.dumps({"tests": result.testsRun, "calls": sorted(exercised)}))
"#;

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
        pub process: ProcessResult,
    }

    #[derive(Debug, Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    pub(crate) struct LeanCompilation {
        process: ProcessResult,
        olean_sha256: String,
        olean_bytes: usize,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct PythonResult {
        tests: usize,
        calls: Vec<String>,
    }

    fn command(kind: &str, source: &str, consumer: &str) -> Result<CommandSpec, String> {
        let (program, args) = match kind {
            "python-unittest" if source.ends_with(".py") && consumer.ends_with(".py") => (
                "python3",
                vec!["-I", "-B", "-c", PYTHON_TEST, source, consumer],
            ),
            "lean-check" if source.ends_with(".lean") && consumer.ends_with(".json") => {
                ("lean", vec!["--stdin"])
            }
            _ => return Err("unsupported native source/check pair".into()),
        };
        Ok(CommandSpec {
            program: program.into(),
            args: args.into_iter().map(str::to_owned).collect(),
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

    fn lean_bytes(bytes: &[u8]) -> String {
        let items = bytes.iter().map(u8::to_string).collect::<Vec<_>>();
        format!("(ByteArray.mk #[{}])", items.join(", "))
    }

    fn lean_input(fixture: &[u8]) -> Result<Vec<u8>, String> {
        let test: LeanCheck = serde_json::from_slice(fixture).map_err(|e| e.to_string())?;
        for part in test.symbol.split('.') {
            let mut bytes = part.bytes();
            if !bytes.next().is_some_and(|b| b.is_ascii_alphabetic())
                || !bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
            {
                return Err("invalid qualified Lean declaration".into());
            }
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
#eval IO.println "chrono:lean-check:completed"
"#
        )
        .into_bytes())
    }

    fn interpreter_input(kind: &str, source: &[u8], consumer: &[u8]) -> Result<Vec<u8>, String> {
        match kind {
            "python-unittest" => serde_json::to_vec(&(source, consumer)).map_err(|e| e.to_string()),
            "lean-check" => lean_input(consumer),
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

    fn successful(kind: &str, p: &ProcessResult) -> Result<(), String> {
        complete(p)?;
        match kind {
            "lean-check" if p.stdout.lines().last() == Some("chrono:lean-check:completed") => {
                Ok(())
            }
            "python-unittest" => {
                let last = p.stdout.lines().last().unwrap_or("");
                let report: PythonResult = serde_json::from_str(last).map_err(|e| e.to_string())?;
                if report.tests > 0 && !report.calls.is_empty() {
                    Ok(())
                } else {
                    Err("native Python test did not exercise the declared source".into())
                }
            }
            _ => Err("missing native check completion".into()),
        }
    }

    fn compile_lean(
        root: &Path,
        directory: &Path,
        source: &[u8],
        spec: &mut CommandSpec,
    ) -> Result<LeanCompilation, String> {
        let unit = directory.join("ChronoNativeInput.lean");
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
        let process = run_process(root, &compiler, &[])?;
        complete(&process)?;
        let metadata = fs::symlink_metadata(&object).map_err(|e| e.to_string())?;
        if !metadata.is_file() || metadata.len() == 0 {
            return Err("Lean produced no regular compiled module".into());
        }
        let bytes = fs::read(&object).map_err(|e| e.to_string())?;
        let mut paths = vec![directory.to_path_buf()];
        if let Some(env) = std::env::var_os("LEAN_PATH") {
            paths.extend(std::env::split_paths(&env));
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
            olean_sha256: sha256(&bytes),
            olean_bytes: bytes.len(),
        })
    }

    pub(crate) fn execute(
        root: &Path,
        kind: &str,
        source: &str,
        consumer: &str,
    ) -> Result<Receipt, String> {
        if source == consumer {
            return Err("native source and consumer must be distinct".into());
        }
        for path in [source, consumer] {
            crate::admit_relative_path(path)
                .map_err(|p| format!("invalid native source path: {p}"))?;
        }
        let mut spec = command(kind, source, consumer)?;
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
        let input = interpreter_input(kind, code, test)?;
        // Keep the private object directory alive until the independent compiler exits.
        let scratch = if kind == "lean-check" {
            Some(tempfile::tempdir().map_err(|e| e.to_string())?)
        } else {
            None
        };
        let compilation = scratch
            .as_ref()
            .map(|dir| compile_lean(root, dir.path(), code, &mut spec))
            .transpose()?;
        let process = run_process(root, &spec, &input)?;
        successful(kind, &process)?;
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
            process: crate::prepared::process_identities(process),
        })
    }
}
