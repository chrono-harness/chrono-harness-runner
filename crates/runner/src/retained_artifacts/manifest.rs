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

/// Last colon strictly before the supplied endpoint, or -1 when absent.
pub open spec fn previous_colon(stamp: Seq<u8>, end: int) -> int
    decreases end,
{
    if end <= 0 || end > stamp.len() { -1 }
    else if stamp[end - 1] == 58 { end - 1 }
    else { previous_colon(stamp, end - 1) }
}

pub open spec fn stamp_data_end(stamp: Seq<u8>) -> int {
    previous_colon(stamp, previous_colon(stamp, stamp.len() as int))
}

pub open spec fn regular_file(identity: Seq<u8>) -> bool {
    identity.len() >= 5 && identity[identity.len() - 5] == 58
        && identity[identity.len() - 4] == 102 && identity[identity.len() - 3] == 105
        && identity[identity.len() - 2] == 108 && identity[identity.len() - 1] == 101
}

pub open spec fn same_data(left: Seq<u8>, right: Seq<u8>) -> bool {
    let end = stamp_data_end(left);
    end >= 0 && end == stamp_data_end(right) && left.take(end) =~= right.take(end)
}
}

pub use self::seal_policy::sealed_member_matches;

#[cfg(not(verus_keep_ghost))]
pub(super) use seal_policy::{Entry, Manifest, observe};
