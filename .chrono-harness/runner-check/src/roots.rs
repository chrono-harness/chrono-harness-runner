//! Ordered native checks and proof collection declared by the checkout.
#![allow(unexpected_cfgs)]
use super::policy;
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Sources {
    pub native: Vec<Native>,
    pub proofs: Vec<Proof>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Native {
    pub package: String,
    pub sources: Vec<String>,
}

verus! {
#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct Proof {
    pub package: String,
    pub manifest: String,
    pub sources: Vec<String>,
}

impl Proof {
    /// Only the first source names the root. Later entries are dependencies.
    pub fn selection(&self, requests: &[Vec<u8>]) -> (out: Option<(&String, bool)>)
        ensures match out {
            None => self.sources.len() == 0,
            Some((root, original)) => self.sources.len() > 0 && *root == self.sources@[0]
                && original == (exists|i: int| 0 <= i < requests.len()
                    && #[trigger] requests@[i]@ == vstd::utf8::encode_utf8(self.sources@[0]@)),
        },
    {
        if self.sources.is_empty() { return None; }
        let first = &self.sources[0];
        Some((first, policy::requested_root(requests, first.as_str().as_bytes())))
    }
}
}
