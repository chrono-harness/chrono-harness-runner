//! Git batch headers must identify a blob before the length is consumed.
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
#[path = "../../proofs/identifiers/src/lib.rs"]
mod policy;
#[cfg(not(verus_keep_ghost))]
use chrono_identifiers as policy;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::vpanic as panic;

verus! {

fn expect(value: bool)
    requires value,
{
    if !value { panic!(); }
}

#[cfg_attr(not(verus_keep_ghost), test)]
fn batch_metadata_rejects_wrong_kind_before_invalid_id() {
    proof { reveal_strlit(""); reveal_strlit("tree"); reveal_strlit("blob"); }
    let width = "".len();
    assert(vstd::utf8::encode_utf8(""@) =~= Seq::<u8>::empty());
    let bad = policy::batch_blob_id("", width, Some("tree"));
    expect(bad.is_err());
    let message = bad.unwrap_err();
    expect(message.as_str() == "expected exact blob metadata");
    let wrong_id = policy::batch_blob_id("", width, Some("blob"));
    expect(wrong_id.is_err());
    let detail = wrong_id.unwrap_err();
    expect(detail.as_str() == "expected full nonzero lowercase commit OID");
    expect(policy::batch_blob_id("", width, None).is_err());
}

}
