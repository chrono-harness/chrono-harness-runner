//! Test-fixture inspection of the current addressed declarations. This view is
//! never persisted or consumed by a production executor.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use chrono_harness::verus;
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use std::{
    fs,
    path::{Path, PathBuf},
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
// A retired object can have no current output. Its summaries and leases still count.
fn collect_object<T>(
    outputs: &mut Vec<T>, summaries: &mut Vec<T>, retired: &mut Vec<T>,
    output: Option<T>, more: &mut Vec<T>, leases: &mut Vec<T>,
)
    ensures
        final(outputs)@ == match output { Some(value) => old(outputs)@.push(value), None => old(outputs)@ },
        final(summaries)@ == old(summaries)@ + old(more)@,
        final(retired)@ == old(retired)@ + old(leases)@,
        final(more)@.len() == 0, final(leases)@.len() == 0,
{
    if let Some(value) = output { outputs.push(value); }
    summaries.append(more);
    retired.append(leases);
}
}

#[cfg(not(verus_keep_ghost))]
pub fn object_path(root: &Path, id: &str) -> PathBuf {
    root.join(".chrono-harness/state/output-retention-v1/objects")
        .join(id)
        .join("record.json")
}
#[cfg(not(verus_keep_ghost))]
pub fn role_path(root: &Path, role: &str) -> PathBuf {
    root.join(".chrono-harness/state/output-retention-v1/roles")
        .join(chrono_harness::sha256(role.as_bytes()))
        .join("record.json")
}
#[cfg(not(verus_keep_ghost))]
fn records(root: &Path, namespace: &str) -> Vec<Value> {
    let directory = root
        .join(".chrono-harness/state/output-retention-v1")
        .join(namespace);
    let mut paths: Vec<_> = match fs::read_dir(directory) {
        Ok(entries) => entries
            .map(|e| e.unwrap().path().join("record.json"))
            .collect(),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => vec![],
        Err(e) => panic!("fixture declaration namespace: {e}"),
    };
    paths.sort();
    paths
        .into_iter()
        .map(|p| serde_json::from_slice(&fs::read(p).unwrap()).unwrap())
        .collect()
}
#[cfg(not(verus_keep_ghost))]
pub fn snapshot(root: &Path) -> Value {
    let objects = records(root, "objects");
    let roles = records(root, "roles");
    let mut outputs = Vec::new();
    let mut summaries = Vec::new();
    let mut retired = Vec::new();
    let first_policy = objects.first().map(|r| r["policy_sha256"].clone());
    for mut record in objects {
        let output = record
            .as_object_mut()
            .unwrap()
            .remove("output")
            .filter(|item| !item.is_null());
        let mut more = record["summaries"].take();
        collect_object(
            &mut outputs,
            &mut summaries,
            &mut retired,
            output,
            more.as_array_mut().unwrap(),
            record["retired_leases"].as_array_mut().unwrap(),
        );
    }
    let mut roots = serde_json::Map::new();
    for mut role in roles {
        if !role["ids"].as_array().unwrap().is_empty() {
            roots.insert(role["role"].as_str().unwrap().into(), role["ids"].take());
        }
        summaries.append(role["summaries"].as_array_mut().unwrap());
    }
    let policy =
        chrono_harness::sha256(&fs::read(root.join(".chrono-harness/retention.json")).unwrap());
    Value::Object(
        [
            (
                "policy_sha256".into(),
                first_policy.unwrap_or(Value::String(policy)),
            ),
            ("outputs".into(), Value::Array(outputs)),
            ("roots".into(), Value::Object(roots)),
            ("summaries".into(), Value::Array(summaries)),
            ("retired_leases".into(), Value::Array(retired)),
        ]
        .into_iter()
        .collect(),
    )
}
#[cfg(not(verus_keep_ghost))]
pub fn replace_output(root: &Path, output: &Value) {
    let path = object_path(root, output["id"].as_str().unwrap());
    let mut record: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    record["output"] = output.clone();
    fs::write(path, serde_json::to_vec(&record).unwrap()).unwrap();
}
