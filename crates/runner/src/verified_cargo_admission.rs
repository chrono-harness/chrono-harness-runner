//! Admission of a Cargo proof group before decompressing its original stdout.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize, serde::Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct ArchiveRoot<T> {
    pub path: String,
    pub original: T,
}

/// An empty tail still selects the Cargo protocol. Admission then rejects it.
pub fn cargo_roots(args: &[String]) -> (roots: Option<&[String]>)
    ensures
        roots.is_some() == (args.len() >= 2 && args@[1]@ == "--cargo-verus-roots"@),
        roots.is_some() ==> roots.unwrap()@ == args@.skip(2),
{
    if args.len() >= 2 && args[1].as_str() == "--cargo-verus-roots" {
        Some(args.split_at(2).1)
    } else {
        None
    }
}

pub fn within_group_bounds(roots: &[String], bytes: usize, limit: usize) -> (valid: bool)
    ensures valid == (roots.len() > 0 && bytes <= limit),
{
    !roots.is_empty() && bytes <= limit
}

pub fn registered_order<T>(rows: &[ArchiveRoot<T>], roots: &[String]) -> (valid: bool)
    ensures valid == (rows.len() == roots.len()
        && forall|i: int| 0 <= i < roots.len() ==> #[trigger] rows@[i].path@ == roots@[i]@),
{
    if rows.len() != roots.len() { return false; }
    let mut i = 0;
    while i < roots.len()
        invariant
            i <= roots.len() == rows.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] rows@[j].path@ == roots@[j]@,
        decreases roots.len() - i,
    {
        if rows[i].path != roots[i] { return false; }
        i += 1;
    }
    true
}

pub fn collector_size(declared: Option<u64>) -> (size: Option<usize>)
    ensures
        size.is_some() == (declared.is_some() && declared.unwrap() <= 8_388_608),
        size.is_some() ==> size.unwrap() == declared.unwrap(),
{
    match declared {
        Some(n) if n <= 8_388_608 => Some(n as usize),
        _ => None,
    }
}

}
