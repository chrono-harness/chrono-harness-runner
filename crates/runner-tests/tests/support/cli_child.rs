#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use crate::identifiers;
#[cfg(not(verus_keep_ghost))]
use chrono_harness::{verified_identifiers as identifiers, verus};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::io::{self, Read, Write};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn producer_mode(mode: Option<&str>) -> (selected: bool)
    ensures selected == match mode { Some(value) => value@ == "1"@, None => false },
{
    match mode {
        Some(value) => identifiers::equal_text(value, "1"),
        None => false,
    }
}
}

#[cfg(not(verus_keep_ghost))]
fn main() {
    if producer_mode(std::env::var("CHRONO_TEST_PRODUCER").ok().as_deref()) {
        producer_fixture();
    }
    let executable = std::env::current_exe().unwrap();
    match executable.file_name().unwrap().to_str().unwrap() {
        "true" => std::process::exit(9),
        "git-fixture" => {
            let mut marker = std::fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(executable.parent().unwrap().join("facts-launches"))
                .unwrap();
            marker.write_all(b"launch").unwrap();
            print!("wrong-version");
            return;
        }
        _ => {}
    }
    match std::env::args().nth(1).unwrap().as_str() {
        "inspect-offer" => {
            let mut bytes = Vec::new();
            io::stdin().read_to_end(&mut bytes).unwrap();
            assert_eq!(bytes, b"ordinary child");
            let get = |key| std::env::var(key).ok();
            print!(
                "{}",
                json!([
                    get("KEPT"),
                    get(chrono_bulk::ENV),
                    get("CHRONO_BULK_DATA_SHA256")
                ])
            );
        }
        "bulk-query" => {
            assert_eq!(std::env::args().len(), 2);
            let peer = chrono_bulk::Receiver::from_env("bulk-query", 1024, 1024)
                .unwrap()
                .unwrap();
            let bytes = peer.read(io::stdin().lock()).unwrap();
            let value: Value = serde_json::from_slice(&bytes).unwrap();
            assert_eq!(value["key"], "x".repeat(160));
            peer.write(io::stdout().lock(), &bytes).unwrap();
            if value["fail"] == true {
                eprintln!("query rejected after write");
                std::process::exit(17);
            }
        }
        "--crate-type=lib" | "--crate-type=cdylib" => {
            let destination = std::env::args().nth(11).expect("mock compiler destination");
            std::fs::write(&destination, b"library").unwrap();
            std::fs::write(format!("{destination}.d"), b"dependency").unwrap();
            println!("compiled");
        }
        "git-version" => {
            assert_eq!(std::env::args().len(), 2);
            print!("git");
        }
        "exit" => std::process::exit(std::env::args().nth(2).unwrap().parse().unwrap()),
        "echo" => {
            println!("{}", std::env::args().nth(2).unwrap());
            println!("{}", std::env::current_dir().unwrap().display());
        }
        "argv0" => print!("{}", std::env::args().next().unwrap()),
        "pipe" => {
            let mut stat = std::mem::MaybeUninit::<libc::stat>::uninit();
            assert_eq!(unsafe { libc::fstat(0, stat.as_mut_ptr()) }, 0);
            assert_eq!(
                unsafe { stat.assume_init() }.st_mode & libc::S_IFMT,
                libc::S_IFIFO
            );
            let mut bytes = Vec::new();
            io::stdin().read_to_end(&mut bytes).unwrap();
            io::stdout().write_all(b"EOF:").unwrap();
            io::stdout().write_all(&bytes).unwrap();
            io::stderr().write_all(b"joined").unwrap();
        }
        "filter-clean" => println!("canonical"),
        "filter-fail" => {
            eprint!("unexpected filter execution");
            std::process::exit(93);
        }
        "judge" => judge(),
        mode => panic!("unknown CLI fixture mode {mode}"),
    }
}

#[cfg(not(verus_keep_ghost))]
fn judge() {
    assert!(std::env::var_os("CHRONO_TEST_PREPARATION_JOB").is_none());
    let case: Value = serde_json::from_slice(&std::fs::read("cli-case.json").unwrap()).unwrap();
    if let Some(expected) = case["inherited_sha256"].as_str() {
        let received = std::env::var("CHRONO_TEST_SCOPED_INPUT").unwrap();
        assert_eq!(chrono_harness::sha256(received.as_bytes()), expected);
    }
    match case["kind"].as_str().unwrap_or("response") {
        "sleep" => {
            std::thread::sleep(std::time::Duration::from_secs(8));
            return;
        }
        "raw" => {
            io::stdout()
                .write_all(case["text"].as_str().unwrap().as_bytes())
                .unwrap();
            return;
        }
        "flood" => {
            println!("{}", "x".repeat(8192));
            return;
        }
        "response" => {}
        mode => panic!("unknown judge fixture mode {mode}"),
    }
    let request: Value = serde_json::from_reader(io::stdin().lock()).unwrap();
    if let Some(path) = case["block_pending"].as_str() {
        std::fs::create_dir(path).unwrap();
    }
    let mut response = json!({"protocol":"chrono-ci-judge/v1", "request_id":request["request_id"],
        "status":"passed", "results":[{"id":"external","status":"passed","cause":"real execution","exit_code":0}],
        "evidence":{"executed":true}});
    if case["echo_protocol"] == true {
        response["protocol"] = request["protocol"].clone();
    }
    if let Some(fields) = case["fields"].as_object() {
        for (key, value) in fields {
            response[key] = value.clone();
        }
    }
    if let Some(code) = case["child_exit"].as_i64() {
        let child = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["exit", &code.to_string()])
            .status()
            .unwrap();
        assert_eq!(child.code(), Some(code as i32));
        response["results"][0]["exit_code"] = json!(child.code().unwrap());
    }
    let mut raw = serde_json::to_vec(&response).unwrap();
    if let Some(bytes) = case.get("replacement_bytes") {
        let position = raw.windows(6).position(|s| s == b"MARKER").unwrap();
        let bytes: Vec<u8> = serde_json::from_value(bytes.clone()).unwrap();
        raw.splice(position..position + 6, bytes);
    }
    raw.push(b'\n');
    if case["extra_json"] == true {
        raw.extend_from_slice(b"{}\n");
    }
    io::stdout().write_all(&raw).unwrap();
    io::stdout().flush().unwrap();
    std::process::exit(case["exit"].as_i64().unwrap_or(0) as i32);
}

#[cfg(not(verus_keep_ghost))]
fn producer_fixture() -> ! {
    let exit = chrono_harness::wire::judge_main("chrono-test-producer", "fixture.1", |request| {
        std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open("producer-evaluated")
            .unwrap()
            .write_all(b"call\n")
            .unwrap();
        chrono_harness::wire::Response {
            protocol: request.protocol.clone(),
            request_id: request.request_id.clone(),
            judge_id: request.judge_id.clone(),
            status: match request.mode.as_str() {
                "warn" => chrono_harness::wire::Status::Warn,
                "fail" => chrono_harness::wire::Status::Fail,
                "error" => chrono_harness::wire::Status::Error,
                _ => chrono_harness::wire::Status::Pass,
            },
            findings: vec![],
            evidence: vec![],
            outputs: [
                ("z".into(), serde_json::json!(2)),
                ("a".into(), serde_json::json!("é")),
            ]
            .into_iter()
            .collect(),
        }
    });
    std::process::exit(i32::from(exit));
}
