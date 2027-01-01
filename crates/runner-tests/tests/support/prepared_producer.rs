#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use crate::identifiers;
#[cfg(not(verus_keep_ghost))]
use chrono_harness::sha256;
#[cfg(not(verus_keep_ghost))]
use chrono_harness::{verified_identifiers as identifiers, verus};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::io::{self, Read, Write};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
fn failed_operation(argument: &str) -> (failed: bool)
    ensures failed == (argument@ == "fail"@),
{
    identifiers::equal_text(argument, "fail")
}
}

#[cfg(not(verus_keep_ghost))]
fn main() {
    assert_eq!(
        std::env::var("CHRONO_TEST_AUTHENTICATION").unwrap(),
        "inert authentication fixture λ"
    );
    assert!(std::env::var_os("CHRONO_TEST_AUTHENTICATION_ABSENT").is_none());
    match std::env::args().nth(1).as_deref() {
        Some("version") => {
            println!("prepared-producer 0.1.0");
            return;
        }
        Some("version-ci") => {
            println!("prepared-producer-ci 0.1.0");
            return;
        }
        _ => {}
    }
    if std::env::args()
        .nth(1)
        .as_deref()
        .is_some_and(failed_operation)
    {
        let streams: Vec<_> = std::env::args().skip(2).collect();
        if streams.is_empty() {
            eprintln!("producer original failure");
        } else {
            assert_eq!(streams.len(), 2);
            let request: Value = serde_json::from_reader(io::stdin()).unwrap();
            assert_eq!(request["source"], "local");
            eprint!("{}", streams[0]);
            print!("{}", streams[1]);
            io::stdout().flush().unwrap();
        }
        std::process::exit(17);
    }
    if std::env::args().nth(1).as_deref() == Some("malformed") {
        print!("{{}}");
        return;
    }
    if std::env::args().nth(1).as_deref() == Some("lifecycle") {
        assert!(
            std::env::args()
                .skip(1)
                .eq(["lifecycle", "--unit", "business"].map(str::to_owned))
        );
        print!(
            "{}",
            json!({
                "status": "failed",
                "managed_command_failed": true,
                "managed_process": {
                    "failure": null,
                    "exit_code": 7,
                    "stdout": "managed output\n",
                    "stderr": "managed error\n"
                }
            })
        );
        eprint!("owner error\n");
        return;
    }
    let mut input = Vec::new();
    io::stdin().read_to_end(&mut input).unwrap();
    let request: Value = serde_json::from_slice(&input).unwrap();
    let mut observation = json!({"producer": true});
    let mut scope = Value::Null;
    let report_path = match std::env::args().nth(1).as_deref() {
        Some("collect-local") => {
            assert_eq!(request["selection"]["kind"], "collect");
            assert!(request["prepared"].is_null());
            observation["owner"] = json!("local");
            scope = json!({"kind":"collect","manifest":".chrono-harness/state/manifest.json"});
            ".chrono-harness/state/preparation/collection-local.json"
        }
        Some("collect-ci") => {
            assert_eq!(request["selection"]["kind"], "collect");
            assert_eq!(request["source"], "local");
            assert_eq!(
                request["prepared"]["evidence"]["current_observation"]["owner"],
                "local"
            );
            observation["owner"] = json!("ci");
            scope = request["prepared"]["scope"].clone();
            ".chrono-harness/state/preparation/collection-ci.json"
        }
        _ => ".chrono-harness/state/preparation/producer-report.json",
    };
    let report = serde_json::to_vec(&json!({"current_observation": observation})).unwrap();
    let root = request["host_root"].as_str().unwrap();
    let report_file = std::path::Path::new(root).join(report_path);
    std::fs::create_dir_all(report_file.parent().unwrap()).unwrap();
    std::fs::write(&report_file, &report).unwrap();
    let report_sha256 = sha256(&report);
    let mut result = json!({
        "schema": "chrono-check-inputs/v1",
        "request_sha256": sha256(&input),
        "source": request["source"],
        "profile": request["profile"],
        "base": "a".repeat(40),
        "candidate": "b".repeat(40),
        "initial": false,
        "context": Value::Null,
        "scope": scope,
        "evidence": {
            "current_observation": observation,
            "report_path": report_path,
            "report_sha256": report_sha256,
        },
        "originals": [{"path": report_path, "sha256": report_sha256}],
    });
    if std::env::args().nth(1).as_deref() == Some("run-full") {
        let path = ".chrono-harness/state/context.json";
        let bytes = std::fs::read(std::path::Path::new(root).join(path)).unwrap();
        let context: Value = serde_json::from_slice(&bytes).unwrap();
        let digest = sha256(&bytes);
        result["base"] = context["base"].clone();
        result["candidate"] = context["candidate"].clone();
        result["context"] = json!({
            "path": path, "raw": bytes, "sha256": digest,
            "semantic_digest": chrono_harness::wire::digest(&context).unwrap(),
        });
        result["originals"]
            .as_array_mut()
            .unwrap()
            .push(json!({"path": path, "sha256": digest}));
    }
    serde_json::to_writer(io::stdout(), &result).unwrap();
    io::stdout().write_all(b"\n").unwrap();
}
