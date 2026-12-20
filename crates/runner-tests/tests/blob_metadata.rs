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
fn batch_size_requires_a_single_canonical_decimal_field() {
    let good = policy::batch_blob_size(Some("0"), false, |s: &str| -> (p: Option<(usize, String)>)
        requires s@ == "0"@,
        ensures p is Some && p->Some_0.0 == 0 && p->Some_0.1@ == "0"@
    { expect(s == "0"); Some((0, "0".to_string())) });
    match good { Ok(n) => expect(n == 0), _ => { panic!(); } }
    let leading = policy::batch_blob_size(Some("01"), false, |_: &str| -> (p: Option<(usize, String)>)
        ensures p is Some && p->Some_0.1@ == "1"@
    { Some((1, "1".to_string())) });
    let extra = policy::batch_blob_size(Some("1"), true, |_: &str| -> (p: Option<(usize, String)>)
        ensures p is Some && p->Some_0.1@ == "1"@
    { Some((1, "1".to_string())) });
    let invalid = policy::batch_blob_size(Some("x"), true, |_: &str| -> (p: Option<(usize, String)>)
        ensures p is None
    { None });
    proof { reveal_strlit("01"); reveal_strlit("1"); }
    expect(leading.is_err() && extra.is_err());
    match invalid { Err(e) => expect(e.as_str() == "invalid blob length"), _ => { panic!(); } }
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
