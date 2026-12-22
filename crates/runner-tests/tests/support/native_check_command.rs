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
    if name == "env" {
        use std::os::unix::process::CommandExt;
        let err = std::process::Command::new(&args[0]).args(&args[1..]).exec();
        if err.kind() == std::io::ErrorKind::NotFound {
            eprintln!("mock env: executable not found");
            return ExitCode::from(127);
        }
        eprintln!("mock env: {err}");
        return ExitCode::from(126);
    }
    let first = args.first().map(String::as_str).unwrap_or("");
    let mut output = fs::OpenOptions::new()
        .append(true)
        .create(true)
        .open("calls.jsonl")
        .unwrap();
    let row = json!({"name":name,"args":args,"cwd":env::current_dir().unwrap(),
        "verus":env::var("VERUS").ok(),"home":env::var("HOME").ok(),
        "cargo_home":env::var("CARGO_HOME").ok(),"rustup_home":env::var("RUSTUP_HOME").ok(),
        "target":env::var("CARGO_TARGET_DIR").ok(),
        "tmp":env::var("TMPDIR").ok(),"git":env::var("CHRONO_TEST_GIT").ok(),
        "profile":env::var("CHRONO_TEST_GIT_PROFILE_BIN").ok(),"sentinel":env::var("CHECK_TEST_SENTINEL").ok()});
    writeln!(output, "{row}").unwrap();
    if fs::read_to_string("reject").is_ok_and(|s| {
        s == format!("{name} {first}")
            || (name == "git" && first == "rev-parse" && s == format!("git rev-parse {}", args[1]))
            || (s == "check.sh candidate"
                && name == "check.sh"
                && first == "--scoped"
                && args[1].ends_with("/debug/chrono-harness"))
    }) {
        eprint!("original command failure\n");
        return ExitCode::from(37);
    }
    match (name.as_ref(), first) {
        ("git", "rev-parse") => println!(
            "{}",
            match args[1].as_str() {
                "HEAD" => "checkout",
                "HEAD^1" => "base",
                "HEAD^2" => "pull-head",
                other => panic!("{other}"),
            }
        ),
        ("git", "diff") => return ExitCode::from(u8::from(Path::new("receipt-delta").exists())),
        ("mise", "which") => println!("/fixture/verus"),
        ("check.sh", "--scoped") => {
            let report = if args[1] == "released" {
                "released.json"
            } else {
                "candidate.json"
            };
            fs::copy(report, ".chrono-harness/state/check.json").unwrap();
        }
        ("jq", _) => print!(
            "{}",
            fs::read_to_string(".chrono-harness/state/check.json").unwrap()
        ),
        ("chrono-host-release", "check-pushed-tag") => println!("false"),
        ("cargo", "metadata") if Path::new("metadata.json").exists() => {
            print!("{}", fs::read_to_string("metadata.json").unwrap());
        }
        ("cargo", "metadata") => println!(
            "{}",
            json!({"packages":[{"name":"chrono-harness","version":"1.2.3-alpha.4"}]})
        ),
        ("chrono-harness", "--version") => println!("chrono-harness 1.2.3"),
        ("chrono-harness", "--help") => println!("runner help"),
        ("sha256sum", _) => println!("original checksums"),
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
