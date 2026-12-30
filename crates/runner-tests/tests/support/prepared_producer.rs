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
    if std::env::args().nth(1).as_deref() == Some("version") {
        println!("prepared-producer 0.1.0");
        return;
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
    let mut input = Vec::new();
    io::stdin().read_to_end(&mut input).unwrap();
    let request: Value = serde_json::from_slice(&input).unwrap();
    let report_path = ".chrono-harness/state/preparation/producer-report.json";
    let report = serde_json::to_vec(&json!({
        "current_observation": {"producer": true}
    }))
    .unwrap();
    let root = request["host_root"].as_str().unwrap();
    let report_file = std::path::Path::new(root).join(report_path);
    std::fs::create_dir_all(report_file.parent().unwrap()).unwrap();
    std::fs::write(&report_file, &report).unwrap();
    let report_sha256 = sha256(&report);
    let result = json!({
        "schema": "chrono-check-inputs/v1",
        "request_sha256": sha256(&input),
        "source": request["source"],
        "profile": request["profile"],
        "base": "a".repeat(40),
        "candidate": "b".repeat(40),
        "initial": false,
        "context": Value::Null,
        "scope": Value::Null,
        "evidence": {
            "current_observation": {"producer": true},
            "report_path": report_path,
            "report_sha256": report_sha256,
        },
        "originals": [{"path": report_path, "sha256": report_sha256}],
    });
    serde_json::to_writer(io::stdout(), &result).unwrap();
    io::stdout().write_all(b"\n").unwrap();
}
