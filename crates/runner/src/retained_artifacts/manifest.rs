//! A sealed producer tree, not a discovery list assembled during deletion.
#![allow(unexpected_cfgs)]
#[path = "seal_policy.rs"]
pub mod seal_policy;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub enum SealError {
    DirectoryCapacity,
    TreeCapacity,
    Observation(String),
}
}

pub use self::seal_policy::sealed_member_matches;
#[cfg(verus_keep_ghost)]
pub use self::seal_policy::{previous_colon, regular_file, same_data, stamp_data_end};

#[cfg(not(verus_keep_ghost))]
pub(super) use seal_policy::{Entry, Manifest, observe};
