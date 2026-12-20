//! Decisions before admitting an entry into a sealed tree.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

pub fn entry_bytes(directory: bool, file: bool, symlink: bool, len: u64) -> (size: Option<u64>)
    ensures
        size.is_some() == (directory || file || symlink),
        size.is_some() ==> size.unwrap() == if directory { 0u64 } else { len },
{
    if directory { Some(0) } else if file || symlink { Some(len) } else { None }
}

pub enum Child { Skip, Full, Observe }

pub fn directory_slot(names: usize, limit: usize) -> (fits: bool)
    ensures fits == (names < limit),
{
    names < limit
}

/// Commit the byte total and cursor together only when the sum fits.
pub fn account_child(total: &mut u64, offset: &mut usize, next: usize, bytes: u64)
    -> (result: Result<(), String>)
    ensures
        if *old(total) as int + bytes <= u64::MAX {
            result is Ok && *final(total) == *old(total) as int + bytes && *final(offset) == next
        } else {
            result is Err && result->Err_0@ == "tree byte overflow"@
                && *final(total) == *old(total) && *final(offset) == *old(offset)
        },
{
    match total.checked_add(bytes) {
        Some(sum) => {
            *total = sum;
            *offset = next;
            Ok(())
        },
        None => Err("tree byte overflow".to_string()),
    }
}

pub fn child(name: &str, entries: usize, limit: usize) -> (action: Child)
    ensures
        (action is Skip) == (name@ == "."@ || name@ == ".."@),
        (action is Full) == (name@ != "."@ && name@ != ".."@ && entries >= limit),
        (action is Observe) == (name@ != "."@ && name@ != ".."@ && entries < limit),
{
    if name == "." || name == ".." { Child::Skip }
    else if entries >= limit { Child::Full }
    else { Child::Observe }
}

}
