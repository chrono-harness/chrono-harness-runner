//! Decisions shared by the deployed runner check and its Verus proof.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "../../../crates/proofs/identifiers/src/lib.rs"]
mod identifiers;
#[cfg(not(verus_keep_ghost))]
use chrono_identifiers as identifiers;

verus! {
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Invocation { Development, Native, Proofs, Scoped, Maintenance, Usage }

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
}
