//! Decisions shared by the deployed runner check and its Verus proof.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::identifiers;
#[cfg(not(verus_keep_ghost))]
use chrono_identifiers as identifiers;

verus! {
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Invocation { Development, Native, Proofs, Scoped, Maintenance, Usage }

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum NativeScript { Development, CargoArchive, Retention }

pub fn native_script(argc: usize, first: &str) -> (mode: NativeScript)
    ensures mode == (
        if argc == 1 && first@ == "--development"@ { NativeScript::Development }
        else if argc >= 3 && first@ == "--pack-cargo-roots"@ { NativeScript::CargoArchive }
        else { NativeScript::Retention }),
{
    if argc == 1 && identifiers::equal_text(first, "--development") { NativeScript::Development }
    else if argc >= 3 && identifiers::equal_text(first, "--pack-cargo-roots") { NativeScript::CargoArchive }
    else { NativeScript::Retention }
}

pub fn invocation(argc: usize, first: &str, second: &str) -> (kind: Invocation)
    ensures kind == (
        if argc == 0 { Invocation::Development }
        else if argc == 1 && first@ == "--native"@ { Invocation::Native }
        else if argc >= 2 && first@ == "--cargo-verus-roots"@ { Invocation::Proofs }
        else if argc == 4 && first@ == "--scoped"@ { Invocation::Scoped }
        else if first@ == "--maintain"@ && (argc == 1 || (argc == 3 && second@ == "--keep-seconds"@)) { Invocation::Maintenance }
        else { Invocation::Usage }
    ),
{
    if argc == 0 { Invocation::Development }
    else if argc == 1 && identifiers::equal_text(first, "--native") { Invocation::Native }
    else if argc >= 2 && identifiers::equal_text(first, "--cargo-verus-roots") { Invocation::Proofs }
    else if argc == 4 && identifiers::equal_text(first, "--scoped") { Invocation::Scoped }
    else if identifiers::equal_text(first, "--maintain") && (argc == 1 || (argc == 3 && identifiers::equal_text(second, "--keep-seconds"))) { Invocation::Maintenance }
    else { Invocation::Usage }
}

pub fn requested_root(requests: &[Vec<u8>], root: &[u8]) -> (selected: bool)
    ensures selected == (exists|i: int| 0 <= i < requests.len() && #[trigger] requests@[i]@ == root@),
{
    let mut i = 0;
    while i < requests.len()
        invariant i <= requests.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] requests@[j]@ != root@,
        decreases requests.len() - i,
    {
        if identifiers::equal_bytes(requests[i].as_slice(), root) { return true; }
        i += 1;
    }
    false
}

pub fn command_result(code: u8) -> (outcome: Result<(), u8>)
    ensures outcome == if code == 0 { Ok(()) } else { Err(code) },
{
    if code == 0 { Ok(()) } else { Err(code) }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ProgressStream { Stdout, Stderr }

pub fn progress_stream(collecting: bool) -> (route: ProgressStream)
    ensures (route is Stderr) == collecting, (route is Stdout) == !collecting,
{
    if collecting { ProgressStream::Stderr } else { ProgressStream::Stdout }
}

pub fn route_progress<C, E, F>(collecting: bool, command: C, redirect: F) -> (out: Result<C, E>)
    where F: FnOnce(C) -> Result<C, E>,
    requires collecting ==> redirect.requires((command,)),
    ensures if collecting { redirect.ensures((command,), out) }
        else { out == Ok::<C, E>(command) },
{
    match progress_stream(collecting) {
        ProgressStream::Stdout => Ok(command),
        ProgressStream::Stderr => redirect(command),
    }
}

pub fn same_parent(observed: &[u8], expected: &[u8]) -> (matches: bool)
    ensures matches == (observed@ == expected@),
{ identifiers::equal_bytes(observed, expected) }

#[cfg(verus_keep_ghost)]
pub open spec fn receipt_id(id: Seq<char>) -> bool {
    id == "runner.verify"@ || id == "verify.shallow-reads"@ || id == "verify.shallow-reads-tests"@
        || id == "verify.resource-limits"@ || id == "verify.resource-limits-tests"@
        || id == "verify.sealed-member"@ || id == "verify.sealed-member-tests"@
}

pub fn report_actions(status: &str, rows: &[(String, String)]) -> (actions: (bool, bool))
    ensures actions.0 == (status@ == "passed"@ && exists|i: int| 0 <= i < rows.len()
                && #[trigger] rows@[i].0@ == "runner.verify"@ && rows@[i].1@ == "passed"@),
            actions.1 == (exists|i: int| 0 <= i < rows.len()
                && receipt_id(#[trigger] rows@[i].0@) && rows@[i].1@ == "passed"@),
{
    let mut runner = false;
    let mut receipts = false;
    let mut i = 0usize;
    while i < rows.len()
        invariant i <= rows.len(),
            runner == (exists|j: int| 0 <= j < i && #[trigger] rows@[j].0@ == "runner.verify"@ && rows@[j].1@ == "passed"@),
            receipts == (exists|j: int| 0 <= j < i && receipt_id(#[trigger] rows@[j].0@) && rows@[j].1@ == "passed"@),
        decreases rows.len() - i,
    {
        let id = rows[i].0.as_str();
        if identifiers::equal_text(rows[i].1.as_str(), "passed") {
            let verified = identifiers::equal_text(id, "runner.verify");
            runner = runner || verified;
            receipts = receipts || verified || identifiers::equal_text(id, "verify.shallow-reads")
                || identifiers::equal_text(id, "verify.shallow-reads-tests")
                || identifiers::equal_text(id, "verify.resource-limits") || identifiers::equal_text(id, "verify.resource-limits-tests")
                || identifiers::equal_text(id, "verify.sealed-member") || identifiers::equal_text(id, "verify.sealed-member-tests");
        }
        proof {
            if !runner {
                assert forall|j: int| 0 <= j < i + 1 && #[trigger] rows@[j].0@ == "runner.verify"@
                    implies rows@[j].1@ != "passed"@ by {
                    if j < i { } else { assert(j == i); }
                }
            }
        }
        i += 1;
    }
    (identifiers::equal_text(status, "passed") && runner, receipts)
}

pub fn tag_version_start(tag: &[u8]) -> (start: usize)
    ensures start == if tag.len() > 0 && tag@[0] == 118u8 { 1usize } else { 0usize }, start <= tag.len(),
{
    if tag.len() > 0 && tag[0] == 118u8 { 1 } else { 0 }
}

#[cfg(verus_keep_ghost)]
pub open spec fn alpha_at(bytes: Seq<u8>, i: int) -> bool {
    0 <= i && i + 7 <= bytes.len() && bytes.subrange(i, i+7) == seq![45u8,97u8,108u8,112u8,104u8,97u8,46u8]
}

pub fn stable_version_end(bytes: &[u8]) -> (end: usize)
    ensures end <= bytes.len(), end == bytes.len() || alpha_at(bytes@,end as int),
        forall|i:int| 0 <= i < end ==> !#[trigger] alpha_at(bytes@,i),
{
    let mut i = 0usize;
    while i < bytes.len()
        invariant i <= bytes.len(), forall|j:int| 0 <= j < i ==> !#[trigger] alpha_at(bytes@,j),
        decreases bytes.len() - i,
    {
        if bytes.len() - i >= 7 {
            let marker: &[u8] = &[45u8,97u8,108u8,112u8,104u8,97u8,46u8];
            let part = &bytes[i..i+7];
            if identifiers::equal_bytes(part, marker) { return i; }
        }
        i += 1;
    }
    bytes.len()
}

}
