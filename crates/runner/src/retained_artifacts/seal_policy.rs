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
