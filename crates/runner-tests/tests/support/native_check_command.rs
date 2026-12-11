//! External command boundary used by the runner's native check tests.
use serde_json::{Value, json};
use std::{env, fs, io::Write, path::Path, process::ExitCode};

fn main() -> ExitCode {
    let executable = env::args_os().next().unwrap();
    let name = Path::new(&executable)
        .file_name()
        .unwrap()
        .to_string_lossy();
    let args: Vec<String> = env::args_os()
        .skip(1)
        .map(|s| s.to_string_lossy().into_owned())
        .collect();
    let first = args.first().map(String::as_str).unwrap_or("");
    let mut output = fs::OpenOptions::new()
        .append(true)
        .create(true)
        .open("calls.jsonl")
        .unwrap();
    let row = json!({"name":name,"args":args,"cwd":env::current_dir().unwrap(),
        "tmp":env::var("TMPDIR").ok(),"git":env::var("CHRONO_TEST_GIT").ok(),
        "profile":env::var("CHRONO_TEST_GIT_PROFILE_BIN").ok(),"sentinel":env::var("CHECK_TEST_SENTINEL").ok()});
    writeln!(output, "{row}").unwrap();
    if fs::read_to_string("reject").is_ok_and(|s| s == format!("{name} {first}")) {
        eprint!("original command failure\n");
        return ExitCode::from(37);
    }
    match (name.as_ref(), first) {
        ("chrono-host-bootstrap", "select-native-cargo-library") => println!("candidate stem"),
        ("chrono-host-bootstrap", "collect-cargo-proof-original") => {
            print!("{}", json!({"root":args[9]}))
        }
        ("chrono-harness", "compiler-output-v1") => {
            let originals = fs::read_to_string(&args[2]).unwrap();
            let records: Vec<Value> = originals
                .lines()
                .map(|s| serde_json::from_str(s).unwrap())
                .collect();
            println!("{}", json!({"records":records,"requested":&args[3..]}));
        }
        _ => println!("command stdout: {name} {first}"),
    }
    ExitCode::SUCCESS
}
