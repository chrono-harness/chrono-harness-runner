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

impl SealError {
    pub(crate) fn into_message(self) -> (message: String)
        ensures message@ == match self {
            Self::DirectoryCapacity => "directory identity capacity; preserve original"@,
            Self::TreeCapacity => "tree identity manifest capacity; preserve original"@,
            Self::Observation(error) => error@,
        },
    {
        match self {
            Self::DirectoryCapacity => "directory identity capacity; preserve original".to_owned(),
            Self::TreeCapacity => "tree identity manifest capacity; preserve original".to_owned(),
            Self::Observation(error) => error,
        }
    }

    pub(crate) fn permits_overflow(&self, tree: bool) -> (permitted: bool)
        ensures permitted == (tree && matches!(self, Self::DirectoryCapacity | Self::TreeCapacity)),
    {
        tree && matches!(self, Self::DirectoryCapacity | Self::TreeCapacity)
    }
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

fn last_colon(stamp: &[u8], end: usize) -> (found: Option<usize>)
    requires end <= stamp.len(),
    ensures match found {
        Some(i) => i < end && i as int == previous_colon(stamp@, end as int),
        None => previous_colon(stamp@, end as int) == -1,
    },
{
    let mut i = end;
    while i > 0
        invariant i <= end <= stamp.len(),
            previous_colon(stamp@, i as int) == previous_colon(stamp@, end as int),
        decreases i,
    {
        if stamp[i - 1] == 58 { return Some(i - 1); }
        i -= 1;
    }
    None
}

fn data_end(stamp: &[u8]) -> (found: Option<usize>)
    ensures match found {
        Some(i) => i < stamp.len() && i as int == stamp_data_end(stamp@),
        None => stamp_data_end(stamp@) == -1,
    },
{
    match last_colon(stamp, stamp.len()) {
        Some(last) => last_colon(stamp, last),
        None => None,
    }
}

fn same_prefix(left: &[u8], right: &[u8], len: usize) -> (same: bool)
    requires len <= left.len(), len <= right.len(),
    ensures same == (left@.take(len as int) =~= right@.take(len as int)),
{
    let mut i = 0;
    while i < len
        invariant i <= len <= left.len(), len <= right.len(),
            forall|k: int| 0 <= k < i ==> left@[k] == right@[k],
        decreases len - i,
    {
        if left[i] != right[i] {
            assert(left@.take(len as int)[i as int] != right@.take(len as int)[i as int]);
            return false;
        }
        i += 1;
    }
    assert(left@.take(len as int) =~= right@.take(len as int));
    true
}

fn same_bytes(left: &[u8], right: &[u8]) -> (same: bool)
    ensures same == (left@ =~= right@),
{
    if left.len() != right.len() { return false; }
    assert(left@.take(left.len() as int) =~= left@);
    assert(right@.take(left.len() as int) =~= right@);
    same_prefix(left, right, left.len())
}

pub open spec fn regular_file(identity: Seq<u8>) -> bool {
    identity.len() >= 5 && identity[identity.len() - 5] == 58
        && identity[identity.len() - 4] == 102 && identity[identity.len() - 3] == 105
        && identity[identity.len() - 2] == 108 && identity[identity.len() - 1] == 101
}

fn regular_file_identity(identity: &[u8]) -> (file: bool)
    ensures file == regular_file(identity@),
{
    let n = identity.len();
    n >= 5 && identity[n - 5] == 58 && identity[n - 4] == 102
        && identity[n - 3] == 105 && identity[n - 2] == 108 && identity[n - 1] == 101
}

pub open spec fn same_data(left: Seq<u8>, right: Seq<u8>) -> bool {
    let end = stamp_data_end(left);
    end >= 0 && end == stamp_data_end(right) && left.take(end) =~= right.take(end)
}

/// Compare the sealed and observed bytes before any member can be unlinked.
pub fn sealed_member_matches(identity: &[u8], observed_identity: &[u8], directory: bool,
    stamp: &[u8], observed_stamp: &[u8], batch_directory: bool) -> (accepted: bool)
    ensures accepted == (identity@ == observed_identity@ && (directory || stamp@ == observed_stamp@
        || (batch_directory && regular_file(identity@) && same_data(stamp@, observed_stamp@)))),
{
    if !same_bytes(identity, observed_identity) { return false; }
    if directory || same_bytes(stamp, observed_stamp) { return true; }
    if !batch_directory || !regular_file_identity(identity) { return false; }
    match (data_end(stamp), data_end(observed_stamp)) {
        (Some(left), Some(right)) => left == right && same_prefix(stamp, observed_stamp, left),
        _ => false,
    }
}
}

#[cfg(not(verus_keep_ghost))]
pub(super) use seal_policy::{Entry, Manifest, observe};
