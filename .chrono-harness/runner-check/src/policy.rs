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
/// Presence and nonemptiness are separate requirements for environment values.
pub fn required_value<T, E, F>(input: Option<T>, missing: F) -> (out: Result<T, E>)
    where F: FnOnce() -> E,
    requires input is None ==> missing.requires(()),
    ensures match input {
        Some(value) => out == Ok::<T, E>(value),
        None => out is Err && missing.ensures((), out->Err_0),
    },
{
    match input { Some(value) => Ok(value), None => Err(missing()) }
}

pub fn nonempty_value<T, F>(input: Option<T>, empty: F) -> (out: Option<T>)
    where F: FnOnce(&T) -> bool,
    requires input is Some ==> empty.requires((&input->Some_0,)),
    ensures match input {
        None => out is None,
        Some(value) => (out is None && empty.ensures((&value,), true))
            || (out == Some(value) && empty.ensures((&value,), false)),
    },
{
    match input {
        Some(value) => if empty(&value) { None } else { Some(value) },
        None => None,
    }
}

/// Preserve arbitrary Unix bytes, including CR and interior LF. A failed
/// producer's stdout is never a command argument.
pub fn captured<E>(status: Result<(), E>, mut bytes: Vec<u8>) -> (out: Result<Vec<u8>, E>)
    ensures match status {
        Err(error) => out == Err::<Vec<u8>, E>(error),
        Ok(()) => out is Ok && ({
            let raw = bytes@;
            let line = out->Ok_0@;
            line.len() <= raw.len() && line == raw.take(line.len() as int)
                && (line.len() == 0 || line.last() != 10)
                && forall|j: int| line.len() <= j < raw.len() ==> raw[j] == 10
        }),
    },
{
    status?;
    let ghost raw = bytes@;
    while bytes.len() > 0 && bytes[bytes.len() - 1] == 10
        invariant
            bytes.len() <= raw.len(), bytes@ == raw.take(bytes.len() as int),
            forall|j: int| bytes.len() <= j < raw.len() ==> raw[j] == 10,
        decreases bytes.len(),
    {
        bytes.pop();
        assert(bytes@ =~= raw.take(bytes.len() as int));
    }
    Ok(bytes)
}

/// A slash anywhere in the Unix program name bypasses PATH lookup.
pub fn explicit_program(name: &[u8]) -> (explicit: bool)
    ensures explicit == name@.contains(47u8),
{
    let mut i = 0;
    while i < name.len()
        invariant i <= name.len(), forall|j: int| 0 <= j < i ==> name@[j] != 47,
        decreases name.len() - i,
    {
        if name[i] == b'/' { return true; }
        i += 1;
    }
    false
}

pub fn executable(metadata: Option<(bool, u32)>) -> (yes: bool)
    ensures yes == (metadata is Some && metadata->Some_0.0 && (metadata->Some_0.1 & 0o111u32) != 0),
{
    match metadata {
        Some((file, mode)) => file && mode & 0o111 != 0,
        None => false,
    }
}

/// Stop at the first matching directory in the original PATH order.
pub fn first_result<T, V, F>(rows: &[T], visit: F) -> (out: Option<V>)
    where F: Fn(&T) -> Option<V>,
    requires forall|row: &T| visit.requires((row,)),
    ensures match out {
        None => forall|i: int| 0 <= i < rows.len() ==>
            #[trigger] visit.ensures((&rows@[i],), None),
        Some(_) => exists|i: int| 0 <= i < rows.len() &&
            #[trigger] visit.ensures((&rows@[i],), out) &&
            forall|j: int| 0 <= j < i ==> #[trigger] visit.ensures((&rows@[j],), None),
    },
{
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(), forall|row: &T| visit.requires((row,)),
            forall|j: int| 0 <= j < i ==> #[trigger] visit.ensures((&rows@[j],), None),
        decreases rows.len() - i,
    {
        let value = visit(&rows[i]);
        if value.is_some() { return value; }
        i += 1;
    }
    None
}

pub fn resolve_program<P, D, S>(name: &[u8], direct: D, search: S) -> (out: Option<P>)
    where D: FnOnce() -> Option<P>, S: FnOnce() -> Option<P>,
    requires if name@.contains(47u8) { direct.requires(()) } else { search.requires(()) },
    ensures if name@.contains(47u8) { direct.ensures((), out) } else { search.ensures((), out) },
{
    if explicit_program(name) { direct() } else { search() }
}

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
