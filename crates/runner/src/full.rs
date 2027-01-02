//! Full-format orchestration: fixed facts, declared DAG, external processes and aggregation.
#[cfg(verus_keep_ghost)]
use super::judge_schedule::{
    Declaration, Error, admitted, check_entry, declaration_index, first_parent, indexed,
    referenced, schedule_result, walk,
};
#[cfg(verus_keep_ghost)]
use super::{
    Finding, NamedOutput, WireStatus, identifiers, retained_finding_levels, wire_header_matches,
};
#[cfg(not(verus_keep_ghost))]
use crate::verified_identifiers as identifiers;
#[cfg(not(verus_keep_ghost))]
use crate::verified_status::judge_schedule::{Declaration, Error, check_entry, first_parent, walk};
#[cfg(not(verus_keep_ghost))]
use crate::verified_status::{
    Finding, NamedOutput, WireStatus, retained_finding_levels, wire_header_matches,
};
use std::collections::BTreeMap;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::cmp::OrdSpec;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
/// A retained process has one representation. Unknown markers (including
/// explicit null) fail before conflicts with inline fields are considered.
pub(crate) fn process_format(marker: Option<Option<&str>>, inline: bool)
    -> (out: Result<Option<bool>, String>)
    ensures match marker {
        None => out == Ok::<Option<bool>,String>(None),
        Some(kind) => {
            let v1 = kind matches Some(s) && s@ == "chrono-retained-process/v1"@;
            let v2 = kind matches Some(s) && s@ == "chrono-retained-process/v2"@;
            if !v1 && !v2 { out is Err && out->Err_0@ == "unsupported retained process encoding"@ }
            else if inline { out is Err && out->Err_0@ == "retained process cannot contain inline stream aliases"@ }
            else { out == Ok::<Option<bool>,String>(Some(v2)) }
        },
    },
{
    let compressed = match marker {
        None => return Ok(None),
        Some(Some(s)) if s == "chrono-retained-process/v1" => false,
        Some(Some(s)) if s == "chrono-retained-process/v2" => true,
        _ => return Err("unsupported retained process encoding".to_string()),
    };
    if inline { return Err("retained process cannot contain inline stream aliases".to_string()); }
    Ok(Some(compressed))
}

pub(crate) fn stream_format(compressed: bool, plain: bool, packed: bool, length: bool)
    -> (out: Result<bool,String>)
    ensures if (if compressed { plain } else { packed || length }) {
        out is Err && out->Err_0@ == "retained process has conflicting encodings"@
    } else { out == Ok::<bool,String>(compressed) },
{
    if (compressed && plain) || (!compressed && (packed || length)) {
        return Err("retained process has conflicting encodings".to_string());
    }
    Ok(compressed)
}

/// Both directions process stdout first. Only the state returned by a
/// successful stdout transformation can reach the stderr transformation.
pub(crate) fn transform_streams<T,E,F>(initial:T, apply:F) -> (out:Result<T,E>)
    where F:Fn(T,&'static str) -> Result<T,E>,
    requires apply.requires((initial,"stdout")),
        forall|next:T| #[trigger] apply.ensures((initial,"stdout"), Ok::<T,E>(next)) ==>
            apply.requires((next,"stderr")),
    ensures (out is Err && apply.ensures((initial,"stdout"),out)) ||
        (exists|next:T| #[trigger] apply.ensures((initial,"stdout"),Ok::<T,E>(next))
            && apply.ensures((next,"stderr"),out)),
{
    let next = apply(initial,"stdout")?;
    apply(next,"stderr")
}

pub(crate) fn stream_length(declared:Option<u64>) -> (out:Result<u64,&'static str>)
    ensures if declared matches Some(n) && n <= 67_108_864 { out is Ok && declared == Some(out->Ok_0) }
        else { out == Err::<u64,&str>("process original stream bound/length") },
{
    match declared {
        Some(n) if n <= 67_108_864 => Ok(n),
        _ => Err("process original stream bound/length"),
    }
}

/// Check aliases before looking at packed data. Malformed packed bytes
/// take precedence over the declared size, including a missing size.
pub(crate) fn packed_input<'a, F>(alias: bool, hex: Option<&'a str>, length: Option<u64>, decode: F)
    -> (out: Result<(Vec<u8>, u64), String>)
    where F: FnOnce(&'a str) -> Result<Vec<u8>, String>,
    requires !alias && hex is Some ==> decode.requires((hex->Some_0,)),
    ensures if alias {
        out is Err && out->Err_0@ == "retained process has conflicting stream aliases"@
    } else if hex is None {
        out is Err && out->Err_0@ == "process encoding"@
    } else { match out {
        Ok((bytes,n)) => decode.ensures((hex->Some_0,), Ok::<Vec<u8>,String>(bytes))
            && length == Some(n) && n <= 67_108_864,
        Err(e) => decode.ensures((hex->Some_0,), Err::<Vec<u8>,String>(e)) ||
            ((length is None || length->Some_0 > 67_108_864) &&
             e@ == "process original stream bound/length"@ &&
             exists|bytes:Vec<u8>| #[trigger] decode.ensures((hex->Some_0,), Ok::<Vec<u8>,String>(bytes))),
    } },
{
    if alias { return Err("retained process has conflicting stream aliases".to_string()); }
    let text = match hex { Some(text) => text, None => return Err("process encoding".to_string()) };
    let bytes = decode(text)?;
    match stream_length(length) {
        Ok(n) => Ok((bytes,n)),
        Err(e) => Err(e.to_string()),
    }
}

/// The decompressor gets a one-byte overrun probe. Never hash that extra
/// byte or accept a valid stream followed by unconsumed input.
pub(crate) fn inflated<F>(input:Vec<u8>, length:usize, end:bool, consumed:usize,
    packed:usize, written:usize, digest:F) -> (out:Result<Vec<u8>,String>)
    where F:FnOnce(&Vec<u8>) -> bool,
    requires input.len() == length + 1,
        end && consumed == packed && written == length ==> (forall|v:Vec<u8>| #[trigger] v@ == input@.take(length as int) ==> digest.requires((&v,))),
    ensures if !end || consumed != packed || written != length {
        out is Err && out->Err_0@ == "process compressed stream/length differs"@
    } else { match out {
        Ok(v) => v@ == input@.take(length as int) && digest.ensures((&v,),true),
        Err(e) => e@ == "process original stream digest differs"@ &&
            exists|v:Vec<u8>| v@ == input@.take(length as int) && #[trigger] digest.ensures((&v,),false),
    } },
{
    if !end || consumed != packed || written != length {
        return Err("process compressed stream/length differs".to_string());
    }
    let mut bytes = input;
    let _ = bytes.pop();
    assert(bytes@ =~= input@.take(length as int));
    let good = digest(&bytes);
    assert(digest.ensures((&bytes,),good));
    if !good {
        assert(digest.ensures((&bytes,),false));
        return Err("process original stream digest differs".to_string());
    }
    Ok(bytes)
}

/// Validate the text and digest against the original bytes before
/// considering the bound. A packed overrun requests whole-process v1.
pub(crate) fn encoding_input(text:bool, digest:bool, length:usize) -> (out:Result<(),String>)
    ensures if !text || !digest {
        out is Err && out->Err_0@ == "process stream aliases or digest differ from original bytes"@
    } else if length > 67_108_864 {
        out is Err && out->Err_0@ == "process original stream bound"@
    } else { out is Ok },
{
    if !text || !digest { return Err("process stream aliases or digest differ from original bytes".to_string()); }
    if length > 67_108_864 { return Err("process original stream bound".to_string()); }
    Ok(())
}

pub(crate) fn retry_plain(packed:usize) -> (retry:bool)
    ensures retry == (packed > 67_108_864),
{
    packed > 67_108_864
}

pub(crate) fn finish_encoding<T,F>(result:Result<T,Option<String>>, retry:F)
    -> (out:Result<T,String>)
    where F:FnOnce() -> Result<T,String>,
    requires result == Err::<T,Option<String>>(None) ==> retry.requires(()),
    ensures match result {
        Ok(v) => out == Ok::<T,String>(v),
        Err(Some(e)) => out == Err::<T,String>(e),
        Err(None) => retry.ensures((),out),
    },
{
    match result { Ok(v) => Ok(v), Err(Some(e)) => Err(e), Err(None) => retry() }
}

#[verifier::prophetic]
pub open spec fn parsed_pair<F:Fn(u8,u8) -> Result<u8,String>>(parse:F, a:u8, b:u8) -> bool {
    exists|v:u8| #[trigger] parse.ensures((a,b),Ok::<u8,String>(v))
}

#[verifier::prophetic]
pub open spec fn parse_error<F:Fn(u8,u8) -> Result<u8,String>>(parse:F, hex:Seq<u8>, i:int, e:String) -> bool {
    0 <= 2*i && 2*i+1 < hex.len() &&
    parse.ensures((hex[2*i],hex[2*i+1]), Err::<u8,String>(e)) &&
    forall|j:int| 0 <= j < i ==> #[trigger] parsed_pair(parse,hex[2*j],hex[2*j+1])
}

/// Rust's pair parser owns the accepted alphabet and error messages.
/// Account for every pair up to the first native conversion error.
pub(crate) fn decode_pairs<F>(hex:&[u8], parse:F) -> (out:Result<Vec<u8>,String>)
    where F:Fn(u8,u8) -> Result<u8,String>,
    requires forall|a:u8,b:u8| parse.requires((a,b)),
    ensures if hex.len() > 134_217_728 || hex.len() % 2 != 0 {
        out is Err && out->Err_0@ == "artifact bound/encoding"@
    } else { match out {
        Ok(bytes) => bytes.len() * 2 == hex.len() && forall|i:int| 0 <= i < bytes.len() ==>
            parse.ensures((hex@[2*i],hex@[2*i+1]), Ok::<u8,String>(#[trigger] bytes@[i])),
        Err(e) => failed_decode(parse,hex@,e),
    } },
{
    if hex.len() > 134_217_728 || hex.len() % 2 != 0 {
        return Err("artifact bound/encoding".to_string());
    }
    let mut bytes = Vec::new();
    let mut i:usize = 0;
    while i < hex.len()
        invariant i <= hex.len(), i == bytes.len()*2, hex.len()%2 == 0, hex.len() <= 134_217_728,
            forall|a:u8,b:u8| parse.requires((a,b)),
            forall|j:int| 0 <= j < bytes.len() ==>
                parse.ensures((hex@[2*j],hex@[2*j+1]),Ok::<u8,String>(#[trigger] bytes@[j])),
        decreases hex.len() - i,
    {
        match parse(hex[i],hex[i+1]) {
            Ok(b) => bytes.push(b),
            Err(e) => {
                assert forall|j:int| 0 <= j < bytes.len() implies
                    #[trigger] parsed_pair(parse,hex@[2*j],hex@[2*j+1]) by {
                    assert(parse.ensures((hex@[2*j],hex@[2*j+1]), Ok::<u8,String>(bytes@[j])));
                }
                assert(parse_error(parse,hex@,bytes.len() as int,e));
                assert(failed_decode(parse,hex@,e));
                return Err(e);
            }
        }
        i += 2;
    }
    Ok(bytes)
}

#[verifier::prophetic]
pub open spec fn failed_decode<F:Fn(u8,u8) -> Result<u8,String>>(parse:F, hex:Seq<u8>, e:String) -> bool {
    exists|k:int| #[trigger] parse_error(parse,hex,k,e)
}

pub(crate) fn addressed(bytes:Vec<u8>, digest:bool, length:Option<u64>) -> (out:Result<Vec<u8>,String>)
    ensures if digest && length == Some(bytes.len() as u64) {
        out == Ok::<Vec<u8>,String>(bytes)
    } else { out is Err && out->Err_0@ == "original artifact digest/length"@ },
{
    if !digest || length != Some(bytes.len() as u64) {
        return Err("original artifact digest/length".to_string());
    }
    Ok(bytes)
}

/// Absent means the row is not v2. A missing length on a v2 row is an
/// error, including when the other stream has a valid length of zero.
pub(crate) type Sizes = Option<(Option<u64>,Option<u64>)>;

pub(crate) open spec fn charged(total:u64, length:Option<u64>) -> Result<u64,&'static str> {
    match length {
        Some(n) if n <= 67_108_864 => if total + n <= u64::MAX { Ok((total+n) as u64) }
            else { Err("report original stream budget overflow") },
        _ => Err("process original stream bound/length"),
    }
}

fn add_stream(total:u64, length:Option<u64>) -> (out:Result<u64,&'static str>)
    ensures out == charged(total,length),
{
    let n = stream_length(length)?;
    total.checked_add(n).ok_or("report original stream budget overflow")
}

pub(crate) open spec fn charged_row(total:u64, sizes:Sizes) -> Result<u64,&'static str> {
    match sizes {
        None => Ok(total),
        Some((stdout,stderr)) => match charged(total,stdout) {
            Err(e) => Err(e),
            Ok(next) => charged(next,stderr),
        },
    }
}

fn add_row(total:u64, sizes:Sizes) -> (out:Result<u64,&'static str>)
    ensures out == charged_row(total,sizes),
{
    match sizes {
        None => Ok(total),
        Some((stdout,stderr)) => add_stream(add_stream(total,stdout)?,stderr),
    }
}

/// Every preceding row must have been read and charged without error.
#[verifier::prophetic]
pub(crate) open spec fn charged_prefix<T,F:Fn(&T) -> Sizes>(rows:Seq<T>, read:F,
    metadata:u64, n:int, total:u64) -> bool
    decreases n,
{
    if n <= 0 { n == 0 && total == metadata }
    else { exists|prior:u64, sizes:Sizes|
        charged_prefix(rows,read,metadata,n-1,prior) &&
        read.ensures((&rows[n-1],),sizes) &&
        #[trigger] charged_row(prior,sizes) == Ok::<u64,&str>(total) }
}

pub(crate) fn transport_bytes<T,F>(rows:&[T], metadata:u64, read:F)
    -> (out:Result<u64,&'static str>)
    where F:Fn(&T) -> Sizes,
    requires forall|row:&T| read.requires((row,)),
    ensures match out {
        Ok(total) => charged_prefix(rows@,read,metadata,rows.len() as int,total),
        Err(e) => exists|i:int, prior:u64, sizes:Sizes| 0 <= i < rows.len() &&
            #[trigger] charged_prefix(rows@,read,metadata,i,prior) &&
            #[trigger] read.ensures((&rows@[i],),sizes) &&
            charged_row(prior,sizes) == Err::<u64,&str>(e),
    },
{
    let mut total = metadata;
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(), charged_prefix(rows@,read,metadata,i as int,total),
            forall|row:&T| read.requires((row,)),
        decreases rows.len()-i,
    {
        let sizes = read(&rows[i]);
        assert(read.ensures((&rows@[i as int],),sizes));
        let next = add_row(total,sizes)?;
        assert(charged_row(total,sizes) == Ok::<u64,&str>(next));
        proof { reveal_with_fuel(charged_prefix,2); }
        assert(charged_prefix(rows@,read,metadata,i+1,next));
        total = next;
        i += 1;
    }
    Ok(total)
}

/// Check the two hashes before asking for either potentially large text projection.
pub(crate) fn output_receipt<'a, D, T>(
    stdout: &'a [u8], stderr: &'a [u8], stdout_digest: &'a str, stderr_digest: &'a str,
    stdout_text: &'a str, stderr_text: &'a str, digest: D, text: T,
) -> (out: Result<(), &'static str>)
    where D: Fn(&'a [u8]) -> String, T: Fn(&'a [u8], &'a str) -> bool,
    requires digest.requires((stdout,)), digest.requires((stderr,)),
        text.requires((stdout,stdout_text)), text.requires((stderr,stderr_text)),
    ensures out is Err ==> out == Err::<(),&str>("output receipt differs from retained bytes"),
        exists|a: String| #[trigger] digest.ensures((stdout,), a) &&
        (if a@ != stdout_digest@ { out is Err } else {
            exists|b: String| #[trigger] digest.ensures((stderr,), b) &&
                (if b@ != stderr_digest@ { out is Err } else {
                    exists|first: bool| #[trigger] text.ensures((stdout,stdout_text),first)
                        && if first { text.ensures((stderr,stderr_text),out is Ok) } else { out is Err }
                })
        }),
{
    if digest(stdout).as_str() != stdout_digest || digest(stderr).as_str() != stderr_digest
        || !text(stdout,stdout_text) || !text(stderr,stderr_text) {
        Err("output receipt differs from retained bytes")
    } else {
        Ok(())
    }
}

/// A process failure owns its message. Replay the protocol only in its absence.
pub(crate) fn transport_evidence<F>(
    message: &str, failure: Option<&str>, replay: F,
) -> (out: Result<(), &'static str>)
    where F: FnOnce() -> Result<(),String>,
    requires failure is None ==> replay.requires(()),
    ensures match failure {
        Some(reason) => if message@ == reason@ { out is Ok } else {
            out == Err::<(),&str>("transport failure differs from process failure evidence")
        },
        None => exists|response: Result<(),String>| #[trigger] replay.ensures((),response)
            && if response is Err { out is Ok } else {
                out == Err::<(),&str>("transport failure accompanies a valid protocol response")
            },
    },
{
    if let Some(reason) = failure {
        if message != reason {
            return Err("transport failure differs from process failure evidence");
        }
    } else if replay().is_ok() {
        return Err("transport failure accompanies a valid protocol response");
    }
    Ok(())
}


/// Count compact JSON bytes without making a second copy of a rejected report.
pub(crate) fn count_bytes(size:u64, bytes:u64) -> (out:Result<u64,&'static str>)
    ensures if size + bytes <= u64::MAX {
        out == Ok::<u64,&str>((size + bytes) as u64)
    } else { out == Err::<u64,&str>("report size overflow") },
{
    size.checked_add(bytes).ok_or("report size overflow")
}

/// Transport errors take precedence. Diagnostic data is only needed on overflow.
pub(crate) fn report_limit<F>(charge:Result<u64,String>, bound:u64,
    physical:usize, original:usize, describe:F) -> (out:Result<(),String>)
    where F:FnOnce(u64) -> Result<String,String>,
    requires charge is Ok && charge->Ok_0 > bound && physical == original
        ==> describe.requires((charge->Ok_0,)),
    ensures match charge {
        Err(e) => out == Err::<(),String>(e),
        Ok(n) => if n <= bound { out == Ok::<(),String>(()) }
            else if physical != original {
                out is Err && out->Err_0@ == "physical and original judge counts differ"@
            } else {
                out is Err && (describe.ensures((n,),Ok::<String,String>(out->Err_0))
                    || describe.ensures((n,),Err::<String,String>(out->Err_0)))
            },
    },
{
    let total = charge?;
    if total <= bound { return Ok(()); }
    if physical != original {
        return Err("physical and original judge counts differ".to_string());
    }
    let message = describe(total);
    assert(describe.ensures((total,),message));
    Err(message?)
}

pub(crate) type Measured<D> = Result<Option<(u64,D)>, String>;

/// A legacy row consumes an input position without contributing a diagnostic.
/// A retained row appends exactly one result and charges its packed bytes.
#[verifier::prophetic]
pub(crate) open spec fn measured_prefix<T,D,F:Fn(&T,&T) -> Measured<D>>(
    physical:Seq<T>, original:Seq<T>, read:F, metadata:u64, n:int, left:u64, rows:Seq<D>) -> bool
    decreases n,
{
    if n <= 0 { n == 0 && left == metadata && rows == Seq::<D>::empty() }
    else {
        (measured_prefix(physical,original,read,metadata,n-1,left,rows)
            && read.ensures((&physical[n-1],&original[n-1]),Ok(None)))
        || (rows.len() > 0 && exists|size:u64|
            #[trigger] read.ensures((&physical[n-1],&original[n-1]),Ok(Some((size,rows.last()))))
            && left + size <= u64::MAX
            && measured_prefix(physical,original,read,metadata,n-1,(left+size) as u64,rows.drop_last()))
    }
}

pub(crate) fn measure_rows<T,D,F>(physical:&[T], original:&[T], metadata:u64, read:F)
    -> (out:Result<(Vec<D>,u64),String>)
    where F:Fn(&T,&T) -> Measured<D>,
    requires physical.len() == original.len(), forall|a:&T,b:&T| read.requires((a,b)),
    ensures match out {
        Ok((rows,left)) => left <= metadata &&
            measured_prefix(physical@,original@,read,metadata,physical.len() as int,left,rows@),
        Err(e) => exists|i:int,left:u64,rows:Seq<D>| 0 <= i < physical.len()
            && #[trigger] measured_prefix(physical@,original@,read,metadata,i,left,rows)
            && (read.ensures((&physical@[i],&original@[i]),Err(e))
                || (e@ == "encoded judge streams exceed physical metadata"@
                    && exists|size:u64,item:D| size > left &&
                        #[trigger] read.ensures((&physical@[i],&original@[i]),Ok(Some((size,item)))))),
    },
{
    let mut i = 0;
    let mut left = metadata;
    let mut rows = Vec::new();
    while i < physical.len()
        invariant physical.len() == original.len(), i <= physical.len(), left <= metadata,
            forall|a:&T,b:&T| read.requires((a,b)),
            measured_prefix(physical@,original@,read,metadata,i as int,left,rows@),
        decreases physical.len() - i,
    {
        let row = read(&physical[i], &original[i]);
        assert(read.ensures((&physical@[i as int],&original@[i as int]),row));
        proof { reveal_with_fuel(measured_prefix,2); }
        if let Some((size,item)) = row? {
            assert(read.ensures((&physical@[i as int],&original@[i as int]),Ok(Some((size,item)))));
            if size > left {
                return Err("encoded judge streams exceed physical metadata".to_string());
            }
            let ghost before = rows@;
            let ghost prior = left;
            left -= size;
            rows.push(item);
            assert(measured_prefix(physical@,original@,read,metadata,i as int,prior,before));
            assert(rows@.drop_last() =~= before);
            assert(rows@.last() == item && left + size == prior);
            assert(read.ensures((&physical@[i as int],&original@[i as int]),Ok(Some((size,rows@.last())))));
            assert(measured_prefix(physical@,original@,read,metadata,i+1,left,rows@));
        } else {
            assert(read.ensures((&physical@[i as int],&original@[i as int]),Ok(None)));
        }
        assert(measured_prefix(physical@,original@,read,metadata,i+1,left,rows@));
        i += 1;
    }
    Ok((rows,left))
}

/// A retained stream is reusable only if the request supplies the original
/// nonempty length, digest and compressed bytes.
pub fn stream_source<'a>(encoding: Option<&str>, length: Option<u64>, digest: Option<&'a str>,
    packed: Option<&'a str>) -> (out: Option<(&'a str, u64, &'a str)>)
    ensures out == match (encoding, length, digest, packed) {
        (Some(e), Some(n), Some(d), Some(p)) if e@ == "chrono-retained-process/v2"@ && n > 0
            => Some((d, n, p)),
        _ => None,
    },
{
    if let (Some(e), Some(n), Some(d), Some(p)) = (encoding, length, digest, packed) {
        if e == "chrono-retained-process/v2" && n != 0 { return Some((d, n, p)); }
    }
    None
}

pub fn environment_source(share: bool, object: bool, digest: Option<&str>) -> (out: Option<&str>)
    ensures out == if share && object { digest } else { None },
{
    if share && object { digest } else { None }
}

/// Looking up a digest is insufficient. Reuse the original index only for an
/// exact value match, preserving a missing environment as distinct from null.
pub fn shared_environment(index: usize, matches: Option<bool>) -> (out: Option<usize>)
    ensures out == if matches == Some(true) { Some(index) } else { None },
{
    match matches { Some(true) => Some(index), _ => None }
}

pub fn shared_stream(index: usize, length: u64, packed: &str, observed: Option<u64>,
    bytes: Option<&str>) -> (out: Option<usize>)
    ensures out == if observed == Some(length) && (bytes matches Some(p) && p@ == packed@) {
        Some(index)
    } else { None },
{
    if let (Some(n), Some(p)) = (observed, bytes) {
        if n == length && p == packed { return Some(index); }
    }
    None
}

pub(crate) fn reference_index(environment: bool, encoded: bool, source: Option<Option<usize>>)
    -> (out: Result<Option<usize>, String>)
    ensures if environment {
        match source {
            None => out == Ok::<Option<usize>,String>(None),
            Some(Some(i)) => out == Ok::<Option<usize>,String>(Some(i)),
            Some(None) => out is Err && out->Err_0@ == "invalid request Git environment source"@,
        }
    } else if !encoded {
        if source is None { out == Ok::<Option<usize>,String>(None) }
        else { out is Err && out->Err_0@ == "unexpected Git stdout source"@ }
    } else {
        match source {
            Some(Some(i)) => out == Ok::<Option<usize>,String>(Some(i)),
            _ => out is Err && out->Err_0@ == "missing request Git stdout source"@,
        }
    },
{
    if environment {
        return match source {
            None => Ok(None),
            Some(Some(i)) => Ok(Some(i)),
            Some(None) => Err("invalid request Git environment source".to_string()),
        };
    }
    if !encoded {
        return if source.is_none() { Ok(None) } else { Err("unexpected Git stdout source".to_string()) };
    }
    match source {
        Some(Some(i)) => Ok(Some(i)),
        _ => Err("missing request Git stdout source".to_string()),
    }
}

/// A source must exist and contain an original environment before the
/// reference conflicts or digest are checked.
pub(crate) fn restore_environment<'a, V, F>(source: Option<Option<(&'a V,bool)>>,
    inline: bool, digest: F) -> (out: Result<&'a V,String>)
    where F: FnOnce(&'a V) -> Result<bool,String>,
    requires match source {
        Some(Some((value, conflict))) => !inline && !conflict ==> digest.requires((value,)),
        _ => true,
    },
    ensures match source {
        None => out is Err && out->Err_0@ == "unknown request Git environment source"@,
        Some(None) => out is Err && out->Err_0@ == "missing request Git environment"@,
        Some(Some((value, conflict))) => if inline || conflict {
            out is Err && out->Err_0@ == "conflicting request Git environment source"@
        } else {
            (digest.ensures((value,),Ok::<bool,String>(true)) && out == Ok::<&V,String>(value))
            || (digest.ensures((value,),Ok::<bool,String>(false))
                && out is Err && out->Err_0@ == "conflicting request Git environment source"@)
            || (out is Err && digest.ensures((value,),Err::<bool,String>(out->Err_0)))
        },
    },
{
    let row = match source {
        Some(row) => row,
        None => return Err("unknown request Git environment source".to_string()),
    };
    let (value, conflict) = match row {
        Some(value) => value,
        None => return Err("missing request Git environment".to_string()),
    };
    if inline || conflict || !digest(value)? {
        return Err("conflicting request Git environment source".to_string());
    }
    Ok(value)
}

pub(crate) fn restore_stdout<'a, V, F>(source: Option<(&'a V,bool)>, inline: bool,
    validate: F) -> (out: Result<&'a V,String>)
    where F: FnOnce(&'a V) -> Result<(),String>,
    requires match source {
        Some((value, conflict)) => !inline && !conflict ==> validate.requires((value,)),
        _ => true,
    },
    ensures match source {
        None => out is Err && out->Err_0@ == "unknown request Git stdout source"@,
        Some((value,conflict)) => if inline || conflict {
            out is Err && out->Err_0@ == "conflicting request Git stdout source"@
        } else {
            (validate.ensures((value,),Ok::<(),String>(())) && out == Ok::<&V,String>(value))
                || (out is Err && validate.ensures((value,),Err::<(),String>(out->Err_0)))
        },
    },
{
    let (value, conflict) = match source {
        Some(value) => value,
        None => return Err("unknown request Git stdout source".to_string()),
    };
    if inline || conflict { return Err("conflicting request Git stdout source".to_string()); }
    validate(value)?;
    Ok(value)
}

/// Restore environment first and pass its exact successful state to stdout.
pub(crate) fn restore_references<T,F,G>(process: T, environment: F, stdout: G)
    -> (out: Result<T,String>)
    where F: FnOnce(T)->Result<T,String>, G: FnOnce(T)->Result<T,String>,
    requires environment.requires((process,)),
        forall|next:T| #[trigger] environment.ensures((process,),Ok::<T,String>(next)) ==> stdout.requires((next,)),
    ensures out is Err && environment.ensures((process,),Err::<T,String>(out->Err_0))
        || exists|next:T| #[trigger] environment.ensures((process,),Ok::<T,String>(next))
            && stdout.ensures((next,),out),
{
    let next = environment(process)?;
    stdout(next)
}

pub(crate) fn validate_reference<T,F>(stdout: bool, environment: bool, marker: bool,
    encoding: bool, share_environment: bool, process: T, validate: F) -> (out: Result<(),String>)
    where F: FnOnce(T)->Result<(),String>,
    requires (stdout || environment || marker) && encoding && (!environment || share_environment) ==> validate.requires((process,)),
    ensures if !stdout && !environment && !marker { out == Ok::<(),String>(()) }
        else if !encoding || (environment && !share_environment) {
            out is Err && out->Err_0@ == "Git process refers outside the admitted request"@
        } else { validate.ensures((process,),out) },
{
    if !stdout && !environment && !marker { return Ok(()); }
    if !encoding || (environment && !share_environment) {
        return Err("Git process refers outside the admitted request".to_string());
    }
    validate(process)
}

/// Update a process only when this exact original index was selected.
fn share_reference<T,F>(process: T, selected: Option<usize>, write: F) -> (out: T)
    where F: FnOnce(T,usize)->T,
    requires selected is Some ==> write.requires((process,selected->Some_0)),
    ensures match selected {
        Some(index) => write.ensures((process,index),out),
        None => out == process,
    },
{
    match selected {
        Some(index) => write(process,index),
        None => process,
    }
}

/// Preserve the existing key and value on a repeated digest. The payload
/// is read only for the first occurrence, so a duplicate need not be cloned.
pub(crate) fn retain_first<V,F>(entries: &mut BTreeMap<String,V>, key: String, payload: F)
    where F: FnOnce()->V,
    requires vstd::laws_cmp::obeys_cmp::<String>(),
        vstd::std_specs::btree::btree_map_inv(old(entries)),
        !(exists|k:String| #[trigger] old(entries)@.contains_key(k) && k@ == key@)
            ==> payload.requires(()),
    ensures vstd::std_specs::btree::btree_map_inv(final(entries)),
        if exists|k:String| #[trigger] old(entries)@.contains_key(k) && k@ == key@ {
            final(entries)@ == old(entries)@
        } else {
            exists|value:V| #[trigger] payload.ensures((),value)
                && final(entries)@ == old(entries)@.insert(key,value)
        },
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::laws_cmp::lemma_ref_obeys_cmp_spec;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    let occupied = entries.contains_key::<String>(&key);
    assert(vstd::std_specs::btree::btree_map_contains_key_ensures(entries,&key,occupied));
    assert(occupied == (exists|k:String| #[trigger] entries@.contains_key(k) && k@ == key@)) by {
        if occupied {
            let stored = choose|k:String| #[trigger] entries@.contains_key(k) && key.cmp_spec(&k) is Equal;
            assert(stored@ == key@);
        } else {
            assert forall|k:String| #[trigger] entries@.contains_key(k) implies k@ != key@ by {
                assert(!(key.cmp_spec(&k) is Equal));
            }
        }
    }
    if !occupied {
        let value = payload();
        let ghost before = *entries;
        let previous = entries.insert(key,value);
        proof {
            assert(vstd::std_specs::btree::btree_map_insert_ensures(&before,entries,key,value,previous));
            if previous is Some {
                let stored = choose|k:String| #[trigger] before@.contains_key(k) && key.cmp_spec(&k) is Equal;
                assert(stored@ == key@);
                assert(false);
            }
        }
    }
}

#[verifier::prophetic]
pub(crate) open spec fn source_steps<'a,R:'a,S,F:Fn(S,usize,&'a R)->S>(
    rows: &'a [R], states: Seq<S>, visit: F,
) -> bool {
    0 < states.len() <= rows.len() + 1
        && forall|i:int| 0 <= i < states.len() - 1 ==>
            #[trigger] visit.ensures((states[i],i as usize,&rows@[i]),states[i+1])
}

fn scan_sources<'a,R:'a,S,F>(rows: &'a [R], initial: S, visit: F) -> (out: S)
    where F: Fn(S,usize,&'a R)->S,
    requires forall|i:usize,state:S| i < rows.len() ==> visit.requires((state,i,&rows@[i as int])),
    ensures exists|states:Seq<S>| states.len() == rows.len() + 1 && states[0] == initial
        && states.last() == out && #[trigger] source_steps(rows,states,visit),
{
    let mut state = initial;
    let mut index = 0;
    let ghost mut states = seq![initial];
    while index < rows.len()
        invariant index <= rows.len(), states.len() == index + 1, states[0] == initial,
            states.last() == state, source_steps(rows,states,visit),
            forall|i:usize,s:S| i < rows.len() ==> visit.requires((s,i,&rows@[i as int])),
        decreases rows.len()-index,
    {
        let ghost before = state;
        state = visit(state,index,&rows[index]);
        proof {
            let prior = states;
            states = states.push(state);
            assert forall|i:int| 0 <= i < states.len()-1 implies
                #[trigger] visit.ensures((states[i],i as usize,&rows@[i]),states[i+1]) by {
                if i < index {
                    assert(visit.ensures((prior[i],i as usize,&rows@[i]),prior[i+1]));
                } else {
                    assert(i == index);
                    assert(visit.ensures((before,index,&rows@[index as int]),state));
                }
            }
            assert(source_steps(rows,states,visit));
        }
        index += 1;
    }
    state
}

pub fn retained_response<'a>(status: Option<&'a str>, encoding: Option<&str>) -> (out: Option<&'a str>)
    ensures out == if encoding matches Some(e) && e@ == "chrono-retained-process/v2"@ {
        status
    } else { None },
{
    match encoding { Some(e) if e == "chrono-retained-process/v2" => status, _ => None }
}

/// History excludes the request itself and the local executable lookup.
fn history_field(key: &str) -> (keep: bool)
    ensures keep == (key@ != "request"@ && key@ != "executable_index"@),
{
    key != "request" && key != "executable_index"
}

/// A declared codec is checked even on a blocked record with no process.
/// Without a declaration only scoped predecessors use the plain hex form.
fn predecessor_format(marker: Option<Option<&str>>, scoped: bool, object: bool)
    -> (out: Result<Option<bool>,String>)
    ensures match marker {
        None => out == Ok::<Option<bool>,String>(if scoped && object { Some(false) } else { None }),
        Some(kind) => if kind matches Some(s) && s@ == "chrono-retained-process/v2"@ {
            out == Ok::<Option<bool>,String>(if object { Some(true) } else { None })
        } else { out is Err && out->Err_0@ == "unsupported predecessor process encoding"@ },
    },
{
    match marker {
        None => Ok(if scoped && object { Some(false) } else { None }),
        Some(Some(s)) if s == "chrono-retained-process/v2" =>
            Ok(if object { Some(true) } else { None }),
        _ => Err("unsupported predecessor process encoding".to_string()),
    }
}

/// Retain the first actual value while all producers agree. Later nulls
/// still affect the diagnostic even after the first disagreement.
fn summary_step<T>(state: NamedOutput, first: Option<T>, value: T, null: bool, same: bool)
    -> (out: (NamedOutput, Option<T>))
    ensures if null || state is Null { out.0 is Null && out.1 is None }
        else if state is Missing { out.0 is Common && out.1 == Some(value) }
        else if state is Conflict || !same { out.0 is Conflict && out.1 is None }
        else { out.0 is Common && out.1 == first },
{
    let next = state.observe(null, same);
    let source = match (next, state) {
        (NamedOutput::Common, NamedOutput::Missing) => Some(value),
        (NamedOutput::Common, _) => first,
        _ => None,
    };
    (next, source)
}

fn scoped_format(marker: Option<Option<&str>>) -> (out: Result<bool,String>)
    ensures match marker {
        None => out == Ok::<bool,String>(false),
        Some(kind) => if kind matches Some(s) && s@ == "chrono-scoped-report/v1"@ {
            out == Ok::<bool,String>(true)
        } else { out is Err && out->Err_0@ == "unsupported scoped report encoding"@ },
    },
{
    match marker {
        None => Ok(false),
        Some(Some(s)) if s == "chrono-scoped-report/v1" => Ok(true),
        _ => Err("unsupported scoped report encoding".to_string()),
    }
}

/// Do not discard an independent response or decode a non-v2 process.
fn compact_response<'a,F>(status: Option<&'a str>, encoding: Option<&str>, equal: F)
    -> (out: Result<Option<&'a str>,String>)
    where F: FnOnce() -> Result<bool,String>,
    requires status is Some && (encoding matches Some(e) && e@ == "chrono-retained-process/v2"@)
        ==> equal.requires(()),
    ensures if status is None || !(encoding matches Some(e) && e@ == "chrono-retained-process/v2"@) {
        out == Ok::<Option<&str>,String>(None)
    } else { match out {
        Ok(Some(s)) => status == Some(s) && equal.ensures((),Ok::<bool,String>(true)),
        Ok(None) => equal.ensures((),Ok::<bool,String>(false)),
        Err(e) => equal.ensures((),Err::<bool,String>(e)),
    } },
{
    if let Some(s) = retained_response(status, encoding) {
        if equal()? { return Ok(Some(s)); }
    }
    Ok(None)
}

/// Reject conflicting sources before reading stdout. The decoder supplies
/// the observed response and its status comparison with the original marker.
fn restore_response<'a,T,F>(marker: Option<&'a str>, inline: bool, encoding: Option<&str>, read: F)
    -> (out: Result<T,String>)
    where F: FnOnce(&'a str) -> Result<(T,bool),String>,
    requires forall|s:&'a str| marker == Some(s) && !inline &&
        (encoding matches Some(e) && e@ == "chrono-retained-process/v2"@) ==> read.requires((s,)),
    ensures if inline || marker is None || !(encoding matches Some(e) && e@ == "chrono-retained-process/v2"@) {
        out is Err && out->Err_0@ == "conflicting scoped judge response source"@
    } else { match out {
        Ok(v) => read.ensures((marker->Some_0,), Ok::<(T,bool),String>((v,true))),
        Err(e) => read.ensures((marker->Some_0,), Err::<(T,bool),String>(e)) ||
            (e@ == "scoped judge response status differs from stdout"@ &&
             exists|v:T| #[trigger] read.ensures((marker->Some_0,), Ok::<(T,bool),String>((v,false)))),
    } },
{
    match retained_response(marker, encoding) {
        Some(expected) if !inline => {
            let (response, matches) = read(expected)?;
            if matches { Ok(response) }
            else { Err("scoped judge response status differs from stdout".to_string()) }
        }
        _ => Err("conflicting scoped judge response source".to_string()),
    }
}

/// Reject duplicates before looking up a source. Git facts come only from
/// the request, named summaries only from the agreeing producer set.
fn restore_field<T,F>(key: &str, inline: bool, named: bool, read: F)
    -> (out: Result<T,String>)
    where F: FnOnce(bool) -> Option<T>,
    requires !inline && (named || key@ == "git_facts"@) ==> read.requires((key@ == "git_facts"@,)),
    ensures if inline { out is Err && out->Err_0@ == "conflicting scoped report field sources"@ }
        else { let git = key@ == "git_facts"@;
            match out {
                Ok(v) => (git || named) && read.ensures((git,), Some(v)),
                Err(e) => e@ == "missing or conflicting scoped report source"@ &&
                    ((!git && !named) || read.ensures((git,), None)),
            }
        },
{
    if inline { return Err("conflicting scoped report field sources".to_string()); }
    let git = key == "git_facts";
    if git || named {
        if let Some(value) = read(git) { return Ok(value); }
    }
    Err("missing or conflicting scoped report source".to_string())
}

pub fn collection_idle(age: Option<u64>) -> (ready: bool)
    ensures ready == (age matches Some(seconds) && seconds >= 21600),
{
    match age { Some(seconds) => seconds >= 21600, None => false }
}

pub fn collection_expired(age: Option<u64>) -> (ready: bool)
    ensures ready == (age matches Some(seconds) && seconds >= 86400),
{
    match age { Some(seconds) => seconds >= 86400, None => false }
}

/// Directory eligibility is local to each entry. A different device or a
/// nested checkout vetoes removal without a timestamp read.
pub(crate) fn collection_entry<E, F>(checkout: bool, device: u64, parent: u64, age: F)
    -> (out: Result<bool, E>)
    where F: FnOnce() -> Result<Option<u64>, E>,
    requires !checkout && device == parent ==> age.requires(()),
    ensures if checkout || device != parent { out == Ok::<bool,E>(false) }
        else { match out {
            Err(e) => age.ensures((), Err::<Option<u64>,E>(e)),
            Ok(b) => exists|a:Option<u64>| #[trigger] age.ensures((), Ok::<Option<u64>,E>(a))
                && b == (a matches Some(s) && s >= 21600),
        } },
{
    if checkout || device != parent { return Ok(false); }
    let seconds = age()?;
    assert(age.ensures((), Ok::<Option<u64>,E>(seconds)));
    Ok(collection_idle(seconds))
}

/// Process IDs 0 and 1 cannot establish a departed reader. Only a failed
/// existence probe reporting ESRCH permits the caller to continue.
pub(crate) fn reader_departed<F>(reader: i32, absent: i32, probe: F) -> (gone: bool)
    where F: FnOnce(i32) -> Option<i32>,
    requires reader > 1 ==> probe.requires((reader,)),
    ensures if reader <= 1 { !gone } else {
        exists|code:Option<i32>| #[trigger] probe.ensures((reader,),code)
            && gone == (code == Some(absent))
    },
{
    if reader <= 1 { return false; }
    let code = probe(reader);
    assert(probe.ensures((reader,),code));
    code == Some(absent)
}

/// A live owner checks identity without waiting for expiry. A sweep needs
/// both a known age and an intact, bounded marker before decoding.
pub(crate) fn collection_marker(regular: bool, links: u64, size: u64, expiry: Option<Option<u64>>)
    -> (allowed: bool)
    ensures allowed == (regular && links == 1 && size <= 1024
        && (expiry.is_none() || (expiry matches Some(Some(age)) && age >= 86400))),
{
    regular && links == 1 && size <= 1024 &&
        match expiry { None => true, Some(age) => collection_expired(age) }
}

pub(crate) fn held_session<F>(directory: bool, held: (u64,u64), current: (u64,u64), contents: F)
    -> (same: bool)
    where F: FnOnce() -> bool,
    requires directory && held == current ==> contents.requires(()),
    ensures if !directory || held != current { !same } else { contents.ensures((),same) },
{
    directory && held.0 == current.0 && held.1 == current.1 && contents()
}

/// Recheck under the guard. Once a check declines, do not attempt removal.
pub(crate) fn remove_idle_session<E,S,R,D>(idle: Result<bool,E>, stable: S, recheck: R, remove: D)
    -> (out: Result<Option<&'static str>,E>)
    where S: FnOnce() -> Result<(),E>, R: FnOnce() -> Result<bool,E>, D: FnOnce() -> Result<(),E>,
    requires idle == Ok::<bool,E>(true) ==> stable.requires(()),
        idle == Ok::<bool,E>(true) && stable.ensures((),Ok::<(),E>(())) ==> recheck.requires(()),
        idle == Ok::<bool,E>(true) && stable.ensures((),Ok::<(),E>(()))
            && recheck.ensures((),Ok::<bool,E>(true)) ==> remove.requires(()),
    ensures match idle {
        Err(e) => out == Err::<Option<&str>,E>(e),
        Ok(false) => out == Ok::<Option<&str>,E>(Some("recent write, nested checkout or uncertain ownership")),
        Ok(true) => (out is Err && stable.ensures((),Err::<(),E>(out->Err_0))) ||
            (stable.ensures((),Ok::<(),E>(())) && (
                (out is Err && recheck.ensures((),Err::<bool,E>(out->Err_0))) ||
                (recheck.ensures((),Ok::<bool,E>(false)) &&
                    out == Ok::<Option<&str>,E>(Some("identity or reader changed"))) ||
                (recheck.ensures((),Ok::<bool,E>(true)) && match out {
                    Err(e) => remove.ensures((),Err::<(),E>(e)),
                    Ok(result) => result.is_none() && remove.ensures((),Ok::<(),E>(())),
                }))),
    },
{
    if !idle? { return Ok(Some("recent write, nested checkout or uncertain ownership")); }
    stable()?;
    if !recheck()? { return Ok(Some("identity or reader changed")); }
    remove()?;
    Ok(None)
}

/// Preserve the first failed admission and its externally reported reason.
pub(crate) fn session_admission<T,M,R>(owner: Option<T>, matches: M, departed: R)
    -> (out: Result<T,&'static str>)
    where M: FnOnce(&T) -> bool, R: FnOnce(&T) -> bool,
    requires forall|t:T| owner == Some(t) ==> matches.requires((&t,)),
        forall|t:T| owner == Some(t) && matches.ensures((&t,),true) ==> departed.requires((&t,)),
    ensures match owner {
        None => out == Err::<T,&str>("ownership unavailable or within retention window"),
        Some(t) => (matches.ensures((&t,),false) && out == Err::<T,&str>("collection identity changed")) ||
            (matches.ensures((&t,),true) &&
             ((departed.ensures((&t,),false) && out == Err::<T,&str>("reader active or unknown")) ||
              (departed.ensures((&t,),true) && out == Ok::<T,&str>(t)))),
    },
{
    let Some(owner) = owner else { return Err("ownership unavailable or within retention window"); };
    if !matches(&owner) { return Err("collection identity changed"); }
    if !departed(&owner) { return Err("reader active or unknown"); }
    Ok(owner)
}

pub(crate) struct CollectionCounts {
    pub removed: u64,
    pub retained: u64,
    pub failed: u64,
}

/// Count each entry once, before emitting its observation.
pub(crate) fn collection_outcome<'a>(counts: &mut CollectionCounts,
    result: &'a Result<Option<&'a str>,String>) -> (out: (&'static str,&'a str))
    requires old(counts).removed < u64::MAX, old(counts).retained < u64::MAX,
        old(counts).failed < u64::MAX,
    ensures match *result {
        Ok(None) => out == ("removed","expired and idle")
            && final(counts).removed == old(counts).removed + 1
            && final(counts).retained == old(counts).retained && final(counts).failed == old(counts).failed,
        Ok(Some(reason)) => out == ("retained",reason)
            && final(counts).retained == old(counts).retained + 1
            && final(counts).removed == old(counts).removed && final(counts).failed == old(counts).failed,
        Err(e) => out.0 == "failed" && out.1@ == e@
            && final(counts).failed == old(counts).failed + 1
            && final(counts).retained == old(counts).retained && final(counts).removed == old(counts).removed,
    },
{
    match result {
        Ok(None) => { counts.removed += 1; ("removed", "expired and idle") },
        Ok(Some(reason)) => { counts.retained += 1; ("retained", *reason) },
        Err(error) => { counts.failed += 1; ("failed", error.as_str()) },
    }
}

fn close_session<F>(same: bool, close: F) -> (out:Result<(),String>)
    where F: FnOnce() -> Result<(),String>,
    requires same ==> close.requires(()),
    ensures if same { close.ensures((),out) }
        else { out is Err && out->Err_0@ == "collection baseline directory changed; preserve it"@ },
{
    if same { close() } else { Err("collection baseline directory changed; preserve it".to_string()) }
}

/// Check references in row and predecessor order. This scan needs only
/// membership in the completed index, independent of how it was built.
fn first_missing(rows: &[Declaration], index: &BTreeMap<usize, usize>)
    -> (out: Option<(usize, usize)>)
    requires vstd::std_specs::btree::btree_map_inv(index),
    ensures match out {
        None => referenced(rows@, index@, rows.len() as int),
        Some((i, j)) => i < rows.len() && j < rows@[i as int].after.len()
            && !index@.contains_key(rows@[i as int].after@[j as int])
            && referenced(rows@, index@, i as int)
            && forall|k: int| 0 <= k < j ==>
                index@.contains_key(#[trigger] rows@[i as int].after@[k]),
    },
{
    let mut i = 0;
    while i < rows.len()
        invariant vstd::std_specs::btree::btree_map_inv(index), i <= rows.len(),
            referenced(rows@, index@, i as int),
        decreases rows.len() - i,
    {
        if let Some(j) = first_parent(&rows[i].after, index, false) {
            return Some((i, j));
        }
        assert(referenced(rows@, index@, i + 1));
        i += 1;
    }
    None
}

/// Establish admission once, before consulting any predecessor. A rejected
/// declaration already determines the scheduler's final error.
fn index_declarations(rows: &[Declaration], selector: &str, mode: &str)
    -> (out: Result<BTreeMap<usize, usize>, Error>)
    ensures match out {
        Err(e) => schedule_result(rows@, selector, mode, Err(e)),
        Ok(index) => vstd::std_specs::btree::btree_map_inv(&index)
            && index@.len() == rows.len() && indexed(rows@, index@)
            && index@ == declaration_index(rows@, rows.len() as int)
            && admitted(rows@, rows.len() as int, selector, mode),
    },
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let mut pending = BTreeMap::new();
    let mut i = 0;
    while i < rows.len()
        invariant vstd::std_specs::btree::btree_map_inv(&pending), i <= rows.len(), pending@.len() == i, indexed(rows@, pending@),
            pending@ == declaration_index(rows@, i as int), admitted(rows@, i as int, selector, mode),
        decreases rows.len() - i,
    {
        let row = &rows[i];
        if let Some(e) = check_entry(row, &pending, selector, mode) {
            assert(e == Error::Id || e == Error::Transport || e == Error::DuplicatePredecessor);
            assert(admitted(rows@, i as int, selector, mode));
            return Err(e);
        }
        // Instantiate admission at the current position separately from the
        // map update. Earlier declarations keep their existing lookup.
        let ghost before = pending@;
        proof {
            assert(!before.dom().contains(row.id));
            assert(declaration_index(rows@, i+1) == before.insert(row.id, i));
            assert forall|j:int| 0 <= j < i+1 implies super::judge_schedule::entry_error(
                #[trigger] &rows@[j], declaration_index(rows@,j).dom(),selector,mode).is_none() by {
                if j == i {
                    assert(&rows@[j] == row);
                    assert(declaration_index(rows@,j) == before);
                }
            }
            assert(admitted(rows@, i+1, selector, mode));
        }
        pending.insert(row.id, i);
        assert forall|id:usize| #[trigger] pending@.contains_key(id) implies
            pending@[id] < rows.len() && rows@[pending@[id] as int].id == id by {
            if id != row.id {
                assert(before.contains_key(id));
                assert(pending@[id] == before[id]);
            }
        }
        assert(indexed(rows@,pending@));
        i += 1;
    }
    Ok(pending)
}

pub fn order_declarations(rows: &[Declaration], selector: &str, mode: &str) -> (out: Result<Vec<usize>, Error>)
    ensures schedule_result(rows@, selector, mode, out),
{
    let pending = index_declarations(rows, selector, mode)?;
    if rows.is_empty() { return Err(Error::Empty); }
    if let Some((i, j)) = first_missing(rows, &pending) {
        return Err(Error::Missing(i, j));
    }
    walk(rows, pending)
}

/// Unit assignments require an object. Impact can be any common value,
/// including an explicit null. An absent output never triggers a comparison.
fn select_output<'a, T: 'a, F>(units: bool, first: Option<(&'a T, bool)>, agree: F)
    -> (out: Result<Option<&'a T>, &'static str>)
    where F: FnOnce(&'a T) -> bool,
    requires match first {
        Some((v, object)) => (!units || object) ==> agree.requires((v,)),
        None => true,
    },
    ensures match first {
        None => out == Ok::<Option<&T>, &str>(None),
        Some((v, object)) => match out {
            Ok(value) => value == Some(v) && (!units || object) && agree.ensures((v,), true),
            Err(e) => ((units && !object) || agree.ensures((v,), false)) &&
                e == if units { "invalid or conflicting execution_units outputs" }
                    else { "conflicting predecessor impact outputs" },
        },
    },
{
    let (v, object) = match first { None => return Ok(None), Some(pair) => pair };
    if (units && !object) || !agree(v) {
        return Err(if units { "invalid or conflicting execution_units outputs" }
            else { "conflicting predecessor impact outputs" });
    }
    Ok(Some(v))
}

pub(crate) enum PredecessorError {
    Missing,
    Decode(String),
    Failed,
}

/// Find the first matching history record before decoding its response.
pub(crate) fn predecessor_result<'a,R,T,M,D>(rows: &'a [R], matches: M, decode: D)
    -> (out: Result<(T,WireStatus),PredecessorError>)
    where M: Fn(&'a R)->bool, D: FnOnce(&'a R)->Result<(T,WireStatus),String>,
    requires forall|i:int| #![trigger rows@[i]] 0 <= i < rows.len() ==> matches.requires((&rows@[i],)),
        forall|i:int| 0 <= i < rows.len() && #[trigger] matches.ensures((&rows@[i],),true)
            ==> decode.requires((&rows@[i],)),
    ensures match out {
        Err(PredecessorError::Missing) => forall|i:int| #![trigger rows@[i]] 0 <= i < rows.len()
            ==> matches.ensures((&rows@[i],),false),
        Err(PredecessorError::Decode(e)) => exists|i:int| 0 <= i < rows.len()
            && #[trigger] matches.ensures((&rows@[i],),true)
            && (forall|j:int| #![trigger rows@[j]] 0 <= j < i ==> matches.ensures((&rows@[j],),false))
            && decode.ensures((&rows@[i],),Err(e)),
        Err(PredecessorError::Failed) => exists|i:int,value:T,status:WireStatus|
            0 <= i < rows.len() && matches.ensures((&rows@[i],),true)
            && (forall|j:int| #![trigger rows@[j]] 0 <= j < i ==> matches.ensures((&rows@[j],),false))
            && #[trigger] decode.ensures((&rows@[i],),Ok((value,status))) && status.rank_spec() >= 2,
        Ok(pair) => exists|i:int| 0 <= i < rows.len()
            && matches.ensures((&rows@[i],),true)
            && (forall|j:int| #![trigger rows@[j]] 0 <= j < i ==> matches.ensures((&rows@[j],),false))
            && #[trigger] decode.ensures((&rows@[i],),Ok(pair)) && pair.1.rank_spec() < 2,
    },
{
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(),
            forall|j:int| #![trigger rows@[j]] 0 <= j < rows.len() ==> matches.requires((&rows@[j],)),
            forall|j:int| 0 <= j < rows.len() && #[trigger] matches.ensures((&rows@[j],),true)
                ==> decode.requires((&rows@[j],)),
            forall|j:int| #![trigger rows@[j]] 0 <= j < i ==> matches.ensures((&rows@[j],),false),
        decreases rows.len()-i,
    {
        if matches(&rows[i]) {
            let decoded = decode(&rows[i]);
            assert(decode.ensures((&rows@[i as int],),decoded));
            match decoded {
                Err(e) => { return Err(PredecessorError::Decode(e)); },
                Ok((value,status)) => {
                    if status.exit_code() != 0 {
                        assert(status.rank_spec() >= 2);
                        return Err(PredecessorError::Failed);
                    }
                    assert(status.rank_spec() < 2);
                    assert(matches.ensures((&rows@[i as int],),true));
                    let result = Ok((value,status));
                    assert(result is Ok && result->Ok_0 == (value,status));
                    assert(exists|j:int| 0 <= j < rows.len() && matches.ensures((&rows@[j],),true)
                        && (forall|k:int| #![trigger rows@[k]] 0 <= k < j ==> matches.ensures((&rows@[k],),false))
                        && #[trigger] decode.ensures((&rows@[j],),Ok(result->Ok_0)) && result->Ok_0.1.rank_spec() < 2);
                    return result;
                },
            }
        }
        i += 1;
    }
    Err(PredecessorError::Missing)
}

/// Only a scoped request consults the unit outputs. History is published
/// before selecting impact, and an absent unit output preserves the input.
#[verifier::prophetic]
pub(crate) open spec fn request_units_ready<R,V,U,W>(scoped:bool, input:R, units:U, write:W, ready:R) -> bool
    where U:FnOnce(&R)->Result<Option<V>,&'static str>, W:FnOnce(R,V)->R,
{
    if !scoped { ready == input }
    else { units.ensures((&input,),Ok(None)) && ready == input
        || exists|v:V| #[trigger] units.ensures((&input,),Ok(Some(v))) && write.ensures((input,v),ready) }
}

pub(crate) fn request_outputs<R,V,U,W,H,I,A>(scoped:bool, input:R, units:U, write:W,
    history:H, impact:I, assign:A) -> (out:Result<R,&'static str>)
    where U:FnOnce(&R)->Result<Option<V>,&'static str>, W:FnOnce(R,V)->R,
        H:FnOnce(R)->R, I:FnOnce(&R)->Result<Option<V>,&'static str>, A:FnOnce(R,Option<V>)->R,
    requires scoped ==> units.requires((&input,)),
        forall|v:V| scoped && #[trigger] units.ensures((&input,),Ok(Some(v))) ==> write.requires((input,v)),
        forall|r:R| #[trigger] request_units_ready(scoped,input,units,write,r) ==> history.requires((r,)),
        forall|r:R,h:R| request_units_ready(scoped,input,units,write,r) && #[trigger] history.ensures((r,),h)
            ==> impact.requires((&h,)),
        forall|r:R,h:R,v:Option<V>| #![trigger history.ensures((r,),h), impact.ensures((&h,),Ok(v))]
            request_units_ready(scoped,input,units,write,r) && history.ensures((r,),h)
            && impact.ensures((&h,),Ok(v)) ==> assign.requires((h,v)),
    ensures scoped && out is Err && units.ensures((&input,),Err(out->Err_0))
        || exists|r:R,h:R| #[trigger] history.ensures((r,),h) && request_units_ready(scoped,input,units,write,r)
            && (out is Err && impact.ensures((&h,),Err(out->Err_0))
                || out is Ok && exists|v:Option<V>| #[trigger] impact.ensures((&h,),Ok(v))
                    && assign.ensures((h,v),out->Ok_0)),
{
    let ready = if scoped {
        match units(&input)? {
            Some(value) => write(input,value),
            None => input,
        }
    } else { input };
    assert(request_units_ready(scoped,input,units,write,ready));
    let current = history(ready);
    assert(history.ensures((ready,),current));
    let selected = impact(&current)?;
    Ok(assign(current,selected))
}

/// Coverage is decided before opening any original record.
pub(crate) fn retained_coverage<R,B,F>(records:&[R], bindings:&[B], same:F) -> (accepted:bool)
    where F:Fn(&R,&B)->bool,
    requires forall|r:&R,b:&B| same.requires((r,b)),
    ensures if accepted { records.len() == bindings.len()
        && forall|i:int| #![trigger records@[i]] #![trigger bindings@[i]]
            0 <= i < records.len() ==> same.ensures((&records@[i],&bindings@[i]),true) }
        else { records.len() != bindings.len() || exists|i:int| 0 <= i < records.len()
            && records.len() == bindings.len() && #[trigger] same.ensures((&records@[i],&bindings@[i]),false)
            && forall|j:int| #![trigger records@[j]] #![trigger bindings@[j]]
                0 <= j < i ==> same.ensures((&records@[j],&bindings@[j]),true) },
{
    if records.len() != bindings.len() { return false; }
    let mut i = 0;
    while i < records.len()
        invariant records.len() == bindings.len(), i <= records.len(),
            forall|r:&R,b:&B| same.requires((r,b)),
            forall|j:int| #![trigger records@[j]] #![trigger bindings@[j]]
                0 <= j < i ==> same.ensures((&records@[j],&bindings@[j]),true),
        decreases records.len()-i,
    {
        if !same(&records[i],&bindings[i]) { return false; }
        i += 1;
    }
    true
}

/// A retained template must equal the first stdin before decoding its environment.
pub(crate) fn retained_initial<T,E,F,G>(first:Result<T,String>, same:F, environment:G)
    -> (out:Result<(T,E),String>)
    where F:FnOnce(&T)->Result<bool,String>, G:FnOnce()->Result<E,String>,
    requires first is Ok ==> same.requires((&first->Ok_0,)),
        first is Ok && same.ensures((&first->Ok_0,),Ok(true)) ==> environment.requires(()),
    ensures match first {
        Err(e) => out == Err(e),
        Ok(request) => (out is Err && same.ensures((&request,),Err(out->Err_0)))
            || (same.ensures((&request,),Ok(false)) && out is Err
                && out->Err_0@ == "E_RETAINED_JUDGES: template is not original first stdin"@)
            || (same.ensures((&request,),Ok(true)) && match out {
                Ok((r,e)) => r == request && environment.ensures((),Ok(e)),
                Err(e) => environment.ensures((),Err(e)),
            }),
    },
{
    let request = first?;
    if !same(&request)? { return Err("E_RETAINED_JUDGES: template is not original first stdin".to_string()); }
    Ok((request,environment()?))
}

/// A cached first request is used exactly once; later requests use the admitted history.
pub(crate) fn retained_request<T,F>(first:Option<T>, rebuild:F) -> (out:Result<T,String>)
    where F:FnOnce()->Result<T,String>,
    requires first is None ==> rebuild.requires(()),
    ensures match first { Some(request) => out == Ok(request), None => rebuild.ensures((),out) },
{
    match first { Some(request) => Ok(request), None => rebuild() }
}

/// Response finding levels are checked before reading the process receipt.
pub(crate) fn retained_process<P,F>(status:&WireStatus, findings:&[Finding], decode:F)
    -> (out:Result<P,String>)
    where F:FnOnce()->Result<P,String>,
    requires super::finding_level_present(findings@,"error"@) == false
        && (*status == WireStatus::Pass ==> !super::finding_level_present(findings@,"warning"@))
        && (*status == WireStatus::Warn ==> super::finding_level_present(findings@,"warning"@)) ==> decode.requires(()),
    ensures if !super::finding_level_present(findings@,"error"@)
        && (*status == WireStatus::Pass ==> !super::finding_level_present(findings@,"warning"@))
        && (*status == WireStatus::Warn ==> super::finding_level_present(findings@,"warning"@)) {
        decode.ensures((),out)
    } else { out is Err && out->Err_0@ == "E_RETAINED_JUDGES: response status/findings differ"@ },
{
    if !retained_finding_levels(status,findings) {
        return Err("E_RETAINED_JUDGES: response status/findings differ".to_string());
    }
    decode()
}

pub(crate) struct RetainedIdentity<'a> {
    pub(crate) state:Option<&'a str>,
    pub(crate) transport_failure:bool,
    pub(crate) request_id:Option<&'a str>,
    pub(crate) request_digest:Option<&'a str>,
    pub(crate) exit:Option<i64>,
    pub(crate) stdin:&'a str,
    pub(crate) executable_digest:&'a str,
    pub(crate) process_exit:i32,
    pub(crate) actual_protocol:&'a str,
    pub(crate) actual_request:&'a str,
    pub(crate) actual_judge:&'a str,
    pub(crate) status:&'a WireStatus,
    pub(crate) protocol:&'a str,
    pub(crate) request:&'a str,
    pub(crate) digest:&'a str,
    pub(crate) judge:&'a str,
}

pub(crate) open spec fn retained_text_matches(observed:Option<&str>, expected:&str) -> bool {
    match observed { Some(text) => text@ == expected@, None => false }
}

fn retained_text(observed:Option<&str>, expected:&str) -> (matches:bool)
    ensures matches == retained_text_matches(observed,expected),
{
    match observed { Some(text) => identifiers::equal_text(text,expected), None => false }
}

pub(crate) open spec fn retained_metadata(row:&RetainedIdentity) -> bool {
    retained_text_matches(row.state,"executed") && !row.transport_failure && retained_text_matches(row.request_id,row.request)
        && retained_text_matches(row.request_digest,row.digest) && row.exit == Some(row.process_exit as i64)
        && row.stdin@ == row.digest@
}

pub(crate) open spec fn retained_header(row:&RetainedIdentity) -> bool {
    row.actual_protocol@ == row.protocol@ && row.actual_request@ == row.request@
        && row.actual_judge@ == row.judge@ && row.process_exit == row.status.exit_spec()
        && row.status.rank_spec() < 2
}

/// The observed argv begins with the bound image and then the substituted arguments.
pub(crate) fn retained_argv(actual:&[String], image:&str, arguments:&[String]) -> (accepted:bool)
    ensures accepted == (actual.len() == arguments.len()+1 && actual@[0]@ == image@
        && forall|i:int| 0 <= i < arguments.len() ==> actual@[i+1]@ == (#[trigger] arguments@[i])@),
{
    if actual.is_empty() || actual.len()-1 != arguments.len()
        || !identifiers::equal_text(actual[0].as_str(),image) { return false; }
    let mut i = 0;
    while i < arguments.len()
        invariant actual.len() == arguments.len()+1, actual@[0]@ == image@,
            i <= arguments.len(), forall|j:int| 0 <= j < i ==> actual@[j+1]@ == (#[trigger] arguments@[j])@,
        decreases arguments.len()-i,
    {
        if !identifiers::equal_text(actual[i+1].as_str(),arguments[i].as_str()) { return false; }
        i += 1;
    }
    true
}

/// Keep native equality and JSON decoding lazy, in the same order as replay.
pub(crate) fn retained_identity<B,C,A,S,R>(row:&RetainedIdentity, binding:B, cwd:C, argv_environment:A,
    stdout:S, embedded:R) -> (out:Result<bool,String>)
    where B:FnOnce()->Result<bool,String>, C:FnOnce()->bool, A:FnOnce()->bool,
        S:FnOnce()->Result<bool,String>, R:FnOnce()->bool,
    requires binding.requires(()),
        binding.ensures((),Ok(true)) && retained_metadata(row) ==> cwd.requires(()),
        binding.ensures((),Ok(true)) && retained_metadata(row) && cwd.ensures((),true)
            && identifiers::digest_format(row.executable_digest.spec_bytes()) ==> argv_environment.requires(()),
        binding.ensures((),Ok(true)) && retained_metadata(row) && cwd.ensures((),true)
            && identifiers::digest_format(row.executable_digest.spec_bytes()) && argv_environment.ensures((),true)
            && retained_header(row) ==> stdout.requires(()),
        binding.ensures((),Ok(true)) && retained_metadata(row) && cwd.ensures((),true)
            && identifiers::digest_format(row.executable_digest.spec_bytes()) && argv_environment.ensures((),true)
            && retained_header(row) && stdout.ensures((),Ok(true)) ==> embedded.requires(()),
    ensures (out is Err && binding.ensures((),Err(out->Err_0))) ||
        (binding.ensures((),Ok(false)) && out == Ok(false)) ||
        (binding.ensures((),Ok(true)) && if !retained_metadata(row) { out == Ok(false) } else {
            exists|c:bool| #[trigger] cwd.ensures((),c) &&
                if !c || !identifiers::digest_format(row.executable_digest.spec_bytes()) { out == Ok(false) }
                else { exists|a:bool| #[trigger] argv_environment.ensures((),a) &&
                    if !a || !retained_header(row) { out == Ok(false) } else {
                        (out is Err && stdout.ensures((),Err(out->Err_0))) ||
                        (stdout.ensures((),Ok(false)) && out == Ok(false)) ||
                        (stdout.ensures((),Ok(true)) && out is Ok && embedded.ensures((),out->Ok_0))
                    }
                }
        }),
{
    if !binding()? { return Ok(false); }
    assert(binding.ensures((),Ok(true)));
    if !retained_text(row.state,"executed") || row.transport_failure
        || !retained_text(row.request_id,row.request) || !retained_text(row.request_digest,row.digest)
        || row.exit != Some(row.process_exit as i64) || !identifiers::equal_text(row.stdin,row.digest) {
        return Ok(false);
    }
    assert(retained_metadata(row));
    if !cwd() || !identifiers::valid_digest_text(row.executable_digest) { return Ok(false); }
    assert(cwd.ensures((),true));
    assert(identifiers::digest_format(row.executable_digest.spec_bytes()));
    if !argv_environment() { return Ok(false); }
    assert(argv_environment.ensures((),true));
    if !wire_header_matches(row.actual_protocol,row.actual_request,row.actual_judge,row.status,row.process_exit,
            row.protocol,row.request,row.judge) || row.status.exit_code() != 0 { return Ok(false); }
    assert(retained_header(row));
    if !stdout()? { return Ok(false); }
    assert(stdout.ensures((),Ok(true)));
    Ok(embedded())
}

/// Only a matched record may validate its findings against the admitted request.
pub(crate) fn retained_accept<F>(matched:Result<bool,String>, judge:&str, validate:F) -> (out:Result<(),String>)
    where F:FnOnce()->Result<(),String>,
    requires matched == Ok(true) ==> validate.requires(()),
    ensures match matched {
        Err(e) => out == Err(e),
        Ok(false) => out is Err && out->Err_0@ == "E_RETAINED_JUDGES: original request/process/response differs: "@ + judge@,
        Ok(true) => validate.ensures((),out),
    },
{
    if !matched? {
        let mut message = "E_RETAINED_JUDGES: original request/process/response differs: ".to_string();
        message.push_str(judge);
        return Err(message);
    }
    validate()
}

pub(crate) open spec fn replay_first<T>(first:T,i:int) -> Option<T> {
    if i == 0 { Some(first) } else { None }
}

#[verifier::prophetic]
pub(crate) open spec fn replay_steps<'a,R:'a,B,T,S,F:Fn(S,Option<T>,&'a R,B)->Result<S,String>>(
    records:&'a [R], bindings:Seq<B>, first:T, states:Seq<S>, visit:F,
) -> bool {
    0 < states.len() <= records.len()+1 && records.len() == bindings.len()
        && forall|i:int| 0 <= i < states.len()-1 ==> #[trigger] visit.ensures((states[i],
            replay_first(first,i),&records@[i],bindings[i]),Ok(states[i+1]))
}

/// Consume the scheduled bindings once and stop at the first failed visit.
pub(crate) fn replay_retained<'a,R:'a,B,T,S,F>(records:&'a [R], bindings:Vec<B>, first:T, initial:S, visit:F)
    -> (out:Result<S,String>)
    where F:Fn(S,Option<T>,&'a R,B)->Result<S,String>,
    requires records.len() == bindings.len(),
        forall|i:int,s:S| 0 <= i < records.len() ==> visit.requires((s,
            replay_first(first,i),&records@[i],bindings@[i])),
    ensures exists|states:Seq<S>| states[0] == initial && #[trigger] replay_steps(records,bindings@,first,states,visit)
        && match out {
            Ok(s) => states.len() == records.len()+1 && states.last() == s,
            Err(e) => states.len() <= records.len() && visit.ensures((states.last(),
                replay_first(first,states.len()-1),&records@[states.len()-1],bindings@[states.len()-1]),Err(e)),
        },
{
    let ghost ordered = bindings@;
    let ghost original = first;
    let mut source = bindings.into_iter();
    let mut pending = Some(first);
    let mut state = initial;
    let mut i = 0;
    let ghost mut states = seq![initial];
    while i < records.len()
        invariant i <= records.len(), ordered == bindings@, ordered.len() == records.len(),
            source.remaining() == ordered.skip(i as int), original == first,
            pending == replay_first(original,i as int),
            states.len() == i+1, states[0] == initial, states.last() == state,
            replay_steps(records,ordered,original,states,visit),
            forall|j:int,s:S| 0 <= j < records.len() ==> visit.requires((s,
                replay_first(original,j),&records@[j],ordered[j])),
        decreases records.len()-i,
    {
        let binding = source.next().unwrap();
        let ghost before = state;
        let next = visit(state,pending.take(),&records[i],binding);
        match next {
            Err(e) => return Err(e),
            Ok(s) => {
                state = s;
                proof {
                    let prior = states;
                    states = states.push(s);
                    assert forall|j:int| 0 <= j < states.len()-1 implies #[trigger] visit.ensures((states[j],
                        replay_first(original,j),&records@[j],ordered[j]),Ok(states[j+1])) by {
                        if j < i { assert(visit.ensures((prior[j],
                            replay_first(original,j),&records@[j],ordered[j]),Ok(prior[j+1]))); }
                        else { assert(j == i); assert(visit.ensures((before,
                            replay_first(original,i as int),&records@[i as int],binding),Ok(s))); }
                    }
                    assert(replay_steps(records,ordered,original,states,visit));
                }
            }
        }
        i += 1;
    }
    Ok(state)
}

/// Read both groups in order before staging either. Only the second
/// group carries receipts for settling local acquisitions.
pub(crate) fn preparation_originals<T, E, O, R>(present: bool, originals: O, receipts: R)
    -> (out: Result<(Vec<T>, Vec<T>), E>)
    where O: FnOnce() -> Result<Vec<T>, E>, R: FnOnce() -> Result<Vec<T>, E>,
    requires present ==> originals.requires(()),
        present && (exists|v: Vec<T>| #[trigger] originals.ensures((), Ok::<Vec<T>, E>(v)))
            ==> receipts.requires(()),
    ensures if !present { out is Ok && out->Ok_0.0@.len() == 0 && out->Ok_0.1@.len() == 0 }
        else { match out {
            Ok((a, b)) => originals.ensures((), Ok(a)) && receipts.ensures((), Ok(b)),
            Err(e) => originals.ensures((), Err(e)) || (receipts.ensures((), Err(e)) &&
                exists|v: Vec<T>| #[trigger] originals.ensures((), Ok::<Vec<T>, E>(v))),
        } },
{
    if !present { return Ok((Vec::new(), Vec::new())); }
    let first = originals()?;
    Ok((first, receipts()?))
}

/// A handoff failure blocks the slot. If the retained write failed we
/// still attempt the slot, but only two successful writes can be settled.
pub(crate) fn publish_slot<E, W, S>(retained: bool, handoff: Option<E>, write: W, settle: S)
    -> (out: (bool, Option<E>))
    where W: FnOnce() -> bool, S: FnOnce() -> Option<E>,
    requires handoff is None ==> write.requires(()),
        handoff is None && retained && write.ensures((), true) ==> settle.requires(()),
    ensures if handoff is Some { out == (false, handoff) }
        else { write.ensures((), out.0) &&
            (if retained && out.0 { settle.ensures((), out.1) } else { out.1 is None }) },
{
    if handoff.is_some() { return (false, handoff); }
    let written = write();
    let failure = if retained && written { settle() } else { None };
    (written, failure)
}

}

#[cfg(not(verus_keep_ghost))]
use crate::{
    decode, facts, json, no_symlink_parents, sha256,
    wire::{self, Binding, Context, Endpoint, Executable, Registries, Request, Response, Status},
};
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json as value};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
// verus-boundary e6a157f80e402292fae82cd06b83c77a1044590bb4d1979d6dfa219953788057 Pass the public delta binding list and fixed selector and mode to schedule_mode.
pub fn schedule(bindings: &[Binding]) -> Result<Vec<Binding>, String> {
    schedule_mode(bindings, "every-delta", "evaluate")
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 24e9b31aa17198c86be9d1477bb7440a478f40e891d3cac3b19899796aa5ca5c Rank native binding names and references by UTF-8 order. Project judge_schedule indices and diagnostics back to the original bindings.
pub(crate) fn schedule_mode(
    bindings: &[Binding],
    selector: &str,
    mode: &str,
) -> Result<Vec<Binding>, String> {
    use crate::verified_status::judge_schedule::{self, Declaration, Error};
    // Intern the original strings once. BTreeMap's UTF-8 key order defines the rank
    // for both declarations and references, including undeclared predecessor names.
    let mut ids = BTreeMap::new();
    for b in bindings {
        ids.insert(b.id.as_str(), 0);
        for parent in &b.after {
            ids.insert(parent.as_str(), 0);
        }
    }
    for (rank, slot) in ids.values_mut().enumerate() {
        *slot = rank;
    }
    let rows: Vec<_> = bindings
        .iter()
        .map(|b| Declaration {
            id: ids[b.id.as_str()],
            empty: b.id.is_empty(),
            selector: &b.selector,
            modes: &b.modes,
            after: b.after.iter().map(|p| ids[p.as_str()]).collect(),
        })
        .collect();
    match judge_schedule::schedule(&rows, selector, mode) {
        Ok(order) => Ok(order.into_iter().map(|i| bindings[i].clone()).collect()),
        Err(Error::Id) => Err("duplicate/empty judge ID".into()),
        Err(Error::Transport) => Err("unsupported judge transport selection/mode".into()),
        Err(Error::DuplicatePredecessor) => Err("duplicate predecessor".into()),
        Err(Error::Empty) => Err("no configured judges".into()),
        Err(Error::Missing(i, j)) => Err(format!("missing predecessor {}", bindings[i].after[j])),
        Err(Error::Cycle) => Err("judge dependency cycle".into()),
    }
}
/// The single original stdin construction rule. History never contains requests.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 4b5c071a0c4b512c9a7781ecdf15f9ceaf7d6845e5134308d222e87fab7c0e52 Traverse the serde object, copying only keys admitted by history_field. Nonobjects have no history fields.
pub fn predecessor(record: &Value) -> Value {
    match record.as_object() {
        Some(fields) => Value::Object(
            fields
                .iter()
                .filter(|(key, _)| history_field(key))
                .map(|(key, value)| (key.clone(), value.clone()))
                .collect(),
        ),
        None => record.clone(),
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary a7b0d5b73c87d05135b10a178133a2cc519c174ec0e8e673882b7411ce9403e1 Supply compacted JSON observations to the request builder. read_ordered preserves history order and the first codec failure.
pub fn judge_request(
    template: &Request,
    binding: &Binding,
    history: &[Value],
) -> Result<Request, String> {
    let observations =
        facts::read_ordered(history, |record| predecessor_observation(record, template))?;
    judge_request_from_observations(template, binding, &observations)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary ce1dd504746167bc88f05e0a287e94c26d4db9ff8658f5cc83c5cfb9bad9a475 Pass the projected JSON through compact_record for live stdin and retained replay. Propagate its first error.
fn predecessor_observation(record: &Value, template: &Request) -> Result<Value, String> {
    let mut record = predecessor(record);
    compact_record(&mut record, template)?;
    Ok(record)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 0179ff5f6c5c27694adf5e4eb6d5b0c1b66fc59caa5baf418e9cd809601b9df9 Seal the assembled wire request with its canonical JSON identity and propagate construction or digest errors.
fn judge_request_from_observations(
    template: &Request,
    binding: &Binding,
    observations: &[Value],
) -> Result<Request, String> {
    let mut req = request_from_observations(template, binding, observations)?;
    req.seal()?;
    Ok(req)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary c4cbd3d9e024e2f38e996e6ca74fa1a63dc96ce6ddfb69a66e5b4c4dc724eb50 Supply the first serde value, its object type and equality against the remaining iterator to select_output.
fn agreed_output<'a>(
    units: bool,
    mut admitted: impl Iterator<Item = &'a Value>,
) -> Result<Option<&'a Value>, &'static str> {
    let first = admitted.next().map(|v| (v, v.is_object()));
    select_output(units, first, |v| admitted.all(|other| other == v))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 6caeeb33fc5d0046f6199aa4e2b52db5b8790029eb6b091764c3823f3819dd06 Bind the native history ID and response decoder to predecessor_result in the declared after order. request_outputs governs scope, unit assignment, history and impact; the adapters project and write serde fields.
fn request_from_observations(
    template: &Request,
    binding: &Binding,
    observations: &[Value],
) -> Result<Request, String> {
    let mut req = template.clone();
    req.judge_id = binding.id.clone();
    req.prior_results = facts::read_ordered(&binding.after, |id| {
        predecessor_result(
            observations,
            |row| row["id"] == *id,
            |row| {
                let response =
                    Response::deserialize(&row["response"]).map_err(|e| e.to_string())?;
                let status = response.status.clone();
                Ok((response, status))
            },
        )
        .map(|(response, _)| response)
        .map_err(|error| match error {
            PredecessorError::Missing => format!("missing predecessor {id}"),
            PredecessorError::Decode(error) => error,
            PredecessorError::Failed => format!("failed predecessor {id}"),
        })
    })?;
    request_outputs(
        req.scope.is_some(),
        req,
        |req| {
            agreed_output(
                true,
                req.prior_results
                    .iter()
                    .filter_map(|r| r.outputs.get("execution_units")),
            )
            .map(|value| value.cloned())
        },
        |mut req, units| {
            req.observations["execution_units"] = units;
            req
        },
        |mut req| {
            req.observations["judges"] = Value::Array(observations.to_vec());
            req
        },
        |req| {
            agreed_output(
                false,
                req.prior_results
                    .iter()
                    .filter_map(|r| r.outputs.get("impact")),
            )
            .map(|value| value.cloned())
        },
        |mut req, impact| {
            req.impact = impact.unwrap_or(Value::Null);
            req
        },
    )
    .map_err(str::to_string)
}
/// Read one v2 stream without materializing JSON byte arrays for an entire process.
#[cfg(not(verus_keep_ghost))]
// verus-boundary c10f222080bdc0741cfe437f155faaaf1844a161c10fb84401b50afc128579ce Read serde fields and run miniz and SHA-256. packed_input and inflated enforce decode order, exact consumption and digest acceptance.
fn original_stream(value: &Value, field: &str) -> Result<Vec<u8>, String> {
    let alias = value.get(field).is_some()
        || value.get(format!("{field}_bytes")).is_some()
        || value.get(format!("{field}_hex")).is_some();
    let packed_key = format!("{field}_zlib_hex");
    let length_key = format!("{field}_length");
    let digest_key = format!("{field}_sha256");
    let (packed, length) = packed_input(
        alias,
        value[&packed_key].as_str(),
        value[&length_key].as_u64(),
        decode_hex,
    )?;
    let length = length as usize;
    // One extra byte detects a false length without unbounded inflation.
    let mut bytes = vec![0; length + 1];
    let mut state =
        miniz_oxide::inflate::stream::InflateState::new_boxed(miniz_oxide::DataFormat::Zlib);
    let result = miniz_oxide::inflate::stream::inflate(
        &mut state,
        &packed,
        &mut bytes,
        miniz_oxide::MZFlush::Finish,
    );
    inflated(
        bytes,
        length,
        result.status == Ok(miniz_oxide::MZStatus::StreamEnd),
        result.bytes_consumed,
        packed.len(),
        result.bytes_written,
        |raw| value[&digest_key] == sha256(raw),
    )
}

/// Index original stdout and environments in the sealed request. Each later Git
/// invocation keeps its own identity, result and independently observed digests.
#[derive(Default)]
#[cfg(not(verus_keep_ghost))]
pub struct RequestGitSources {
    streams: BTreeMap<String, (usize, u64, String)>,
    environments: BTreeMap<String, (usize, Value)>,
}

#[cfg(not(verus_keep_ghost))]
impl RequestGitSources {
    // verus-boundary 1e10b1dea817b72c7a1337a8d1e24886aa79de6cdc5cd2d53e13145138b4fef9 Project each serde row at the index given by scan_sources. Apply stream_source and environment_source and retain the first exact source in both native maps.
    pub fn new(facts: &Value, share_environments: bool) -> Self {
        scan_sources(
            facts["processes"]
                .as_array()
                .map(Vec::as_slice)
                .unwrap_or_default(),
            Self::default(),
            |mut sources, index, process| {
                if let Some((digest, length, packed)) = stream_source(
                    process["encoding"].as_str(),
                    process["stdout_length"].as_u64(),
                    process["stdout_sha256"].as_str(),
                    process["stdout_zlib_hex"].as_str(),
                ) {
                    retain_first(&mut sources.streams, digest.to_owned(), || {
                        (index, length, packed.to_owned())
                    });
                }
                if let Some(digest) = environment_source(
                    share_environments,
                    process["environment"].is_object(),
                    process["environment_digest"].as_str(),
                ) {
                    retain_first(&mut sources.environments, digest.to_owned(), || {
                        (index, process["environment"].clone())
                    });
                }
                sources
            },
        )
    }
    // verus-boundary f493a14537f245ad36ef07a9efce8bbf86f828b2bc2e5e75936f67488d1483a7 Supply original serde lookups and full native equality to shared_environment and shared_stream. Apply share_reference to the same process and write the selected indexes.
    pub fn share(&self, process: &mut Value) {
        let environment = process["environment_digest"]
            .as_str()
            .and_then(|digest| self.environments.get(digest))
            .and_then(|(index, environment)| {
                shared_environment(*index, process.get("environment").map(|v| v == environment))
            });
        share_reference(&mut *process, environment, |process, index| {
            process.as_object_mut().unwrap().remove("environment");
            process["environment_from_request"] = value!(index);
            process
        });
        let stdout = process["stdout_sha256"]
            .as_str()
            .and_then(|digest| self.streams.get(digest))
            .and_then(|(index, length, packed)| {
                shared_stream(
                    *index,
                    *length,
                    packed,
                    process["stdout_length"].as_u64(),
                    process["stdout_zlib_hex"].as_str(),
                )
            });
        share_reference(&mut *process, stdout, |process, index| {
            process.as_object_mut().unwrap().remove("stdout_zlib_hex");
            process["stdout_from_request"] = value!(index);
            process["encoding"] = value!(crate::full::REQUEST_GIT_PROCESS);
            process
        });
    }
}
#[cfg(not(verus_keep_ghost))]
pub const REQUEST_GIT_PROCESS: &str = "chrono-request-git-process/v1";

/// Restore only data whose identity agrees with this independently recorded process.
#[cfg(not(verus_keep_ghost))]
// verus-boundary bf53585c10a868c99a63d3e6e4423385a834807ded31f6d62737422f38fc9bab Supply original serde references and exact equality, digest and inflate observations to reference_index, restore_environment and restore_stdout. restore_references orders the two writes and propagates the first error.
pub fn resolve_git_process(process: Value, facts: &Value) -> Result<Value, String> {
    let index = |source: Value| source.as_u64().and_then(|n| usize::try_from(n).ok());
    restore_references(
        process,
        |mut process| {
            let source = process
                .as_object_mut()
                .and_then(|p| p.remove("environment_from_request"));
            if let Some(index) = reference_index(true, false, source.map(index))? {
                let original = facts["processes"].get(index).map(|row| {
                    row.get("environment")
                        .filter(|v| v.is_object())
                        .map(|environment| {
                            (
                                environment,
                                row.get("environment_from_request").is_some()
                                    || row["environment_digest"] != process["environment_digest"],
                            )
                        })
                });
                let environment = restore_environment(
                    original,
                    process.get("environment").is_some(),
                    |environment| {
                        Ok(Some(wire::digest(environment)?.as_str())
                            == process["environment_digest"].as_str())
                    },
                )?;
                process["environment"] = environment.clone();
            }
            Ok(process)
        },
        |mut process| {
            let source = process
                .as_object_mut()
                .and_then(|p| p.remove("stdout_from_request"));
            if let Some(index) = reference_index(
                false,
                process["encoding"] == REQUEST_GIT_PROCESS,
                source.map(index),
            )? {
                let original = facts["processes"].get(index).map(|row| {
                    (
                        row,
                        row["encoding"] != "chrono-retained-process/v2"
                            || row.get("stdout_from_request").is_some()
                            || row["stdout_sha256"] != process["stdout_sha256"]
                            || row["stdout_length"] != process["stdout_length"],
                    )
                });
                let inline = ["stdout_zlib_hex", "stdout", "stdout_bytes", "stdout_hex"]
                    .iter()
                    .any(|key| process.get(*key).is_some());
                let original = restore_stdout(original, inline, |row| {
                    original_stream(row, "stdout").map(|_| ())
                })?;
                process["stdout_zlib_hex"] = original["stdout_zlib_hex"].clone();
                process["encoding"] = value!("chrono-retained-process/v2");
            }
            Ok(process)
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 130d362373e2fcf11958c7fbabe9e2601af855fde09c409a5f6c91094ec71e20 Project response rows in read_ordered order and both opt-ins from the original request into validate_reference. Resolve with that same request's Git facts.
pub(crate) fn validate_git_stream_sources(
    req: &Request,
    response: &Response,
) -> Result<(), String> {
    if let Some(processes) = response
        .outputs
        .get("git_facts")
        .and_then(|facts| facts["processes"].as_array())
    {
        facts::read_ordered(processes, |process| {
            validate_reference(
                process.get("stdout_from_request").is_some(),
                process.get("environment_from_request").is_some(),
                process["encoding"] == REQUEST_GIT_PROCESS,
                req.observations["git_process_encoding"] == REQUEST_GIT_PROCESS,
                req.observations["git_environment_from_request"] == true,
                process,
                |process| {
                    resolve_git_process(process.clone(), &req.observations["git_facts"]).map(|_| ())
                },
            )
        })?;
    }
    Ok(())
}

/// Lossless process encoding shared by Git evidence and scoped DAG records.
/// Legacy inline records remain readable without rewriting their originals.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 1fd6f9d8d2a8aee745d05ae323fe92175e19984704d239a183e7f3148dcd656f Project serde fields and restore bytes and lossy text. process_format, stream_format and transform_streams select the representation and first error.
pub fn expand_process(value: &Value) -> Result<Value, String> {
    let inline = ["stdout", "stderr", "stdout_bytes", "stderr_bytes"]
        .iter()
        .any(|key| value.get(key).is_some());
    let Some(compressed) = process_format(value.get("encoding").map(Value::as_str), inline)? else {
        return Ok(value.clone());
    };
    let mut value = transform_streams(value.clone(), |mut value, field| {
        let key = format!("{field}_hex");
        let packed_key = format!("{field}_zlib_hex");
        let length_key = format!("{field}_length");
        let digest_key = format!("{field}_sha256");
        let bytes = if stream_format(
            compressed,
            value.get(&key).is_some(),
            value.get(&packed_key).is_some(),
            value.get(&length_key).is_some(),
        )? {
            let bytes = original_stream(&value, field)?;
            value.as_object_mut().unwrap().remove(&packed_key);
            value.as_object_mut().unwrap().remove(&length_key);
            bytes
        } else {
            let hex = value[&key].as_str().ok_or("process encoding")?;
            let raw = decode_hex(hex)?;
            let valid = value[&digest_key] == sha256(&raw);
            let bytes = addressed(raw, valid, Some((hex.len() / 2) as u64))?;
            value.as_object_mut().unwrap().remove(&key);
            bytes
        };
        value[format!("{field}_bytes")] = value!(&bytes);
        value[field] = value!(String::from_utf8_lossy(&bytes));
        Ok::<_, String>(value)
    })?;
    value.as_object_mut().unwrap().remove("encoding");
    Ok(value)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 015bceb5e9e823a556b111bfe0c2bcefd58193034af24877dd75dd5f11c9f6db Rebuild the serde map once, delegating only the process value to expand_process and preserving other fields.
pub fn expand_record(record: &Value) -> Result<Value, String> {
    let Some(fields) = record.as_object() else {
        return Ok(record.clone());
    };
    let mut result = serde_json::Map::new();
    for (key, value) in fields {
        let field = if key == "process" {
            expand_process(value)?
        } else {
            value.clone()
        };
        result.insert(key.clone(), field);
    }
    Ok(Value::Object(result))
}
#[cfg(not(verus_keep_ghost))]
const SUMMARIES: [&str; 5] = ["tools", "effective_inputs", "impact", "tests", "costs"];

#[cfg(not(verus_keep_ghost))]
// verus-boundary 076224701b2bb469a54e6c9cd513b4b358ad13bc53d784add2f06e2920a0bb73 Visit present serde outputs in order, reporting each index. summary_step selects the original using JSON null and equality observations.
fn summary_source<'a>(
    rows: &'a [Value],
    key: &str,
    mut record_source: impl FnMut(usize),
) -> (NamedOutput, Option<&'a Value>) {
    let mut state = (NamedOutput::Missing, None);
    for (index, row) in rows.iter().enumerate() {
        if let Some(value) = row["response"]["outputs"].get(key) {
            record_source(index);
            let same = state.1 == Some(value);
            state = summary_step(state.0, state.1, value, value.is_null(), same);
        }
    }
    state
}

/// Scoped publication retains one authoritative copy whenever the physical process
/// bytes and the materialized JSON agree. Independent or unavailable evidence stays inline.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 64c7c0c6ca4579ddf8c41d1c2cb45c4e87d0ff3094720e311dbe0166199ff707 Compare serde fields with their original sources. Stage only the statuses accepted by compact_response until all stdout reads succeed.
pub fn compact_scoped_report(report: &mut Value) -> Result<(), String> {
    let rows = report["judges"].as_array().ok_or("report judges")?;
    let mut derived = Vec::new();
    for key in SUMMARIES {
        if summary_source(rows, key, |_| {})
            .1
            .is_some_and(|source| report.get(key) == Some(source))
        {
            derived.push(key);
        }
    }
    if report["request"]["observations"]
        .get("git_facts")
        .is_some_and(|source| report.get("git_facts") == Some(source))
    {
        derived.push("git_facts");
    }
    // Validate all retained originals before removing any materialized field.
    let mut responses = Vec::new();
    for (index, row) in rows.iter().enumerate() {
        if let Some(status) = compact_response(
            row["response"]["status"].as_str(),
            row["process"]["encoding"].as_str(),
            || {
                let bytes = original_stream(&row["process"], "stdout")?;
                Ok(json(&bytes).ok().as_ref() == row.get("response"))
            },
        )? {
            responses.push((index, status.to_owned()));
        }
    }
    for key in &derived {
        report.as_object_mut().ok_or("report object")?.remove(*key);
    }
    for (index, status) in responses {
        let row = &mut report["judges"][index];
        row.as_object_mut()
            .ok_or("judge record")?
            .remove("response");
        row["response_from_stdout"] = Value::String(status);
    }
    report["report_encoding"] = value!("chrono-scoped-report/v1");
    report["derived_fields"] = value!(derived);
    Ok(())
}

/// Restore the original logical report, keeping its retained process encoding.
/// No reported identity or success state is manufactured by this projection.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 02b9432a3ada2a5351e5d8d93b88c12d181440611c6ba1c12f565dc7ef15d6e7 Adapt serde fields and retained stdout to scoped_format, restore_response and restore_field in wire order. Preserve original read and parse failures.
pub fn expand_scoped_report(mut report: Value) -> Result<Value, String> {
    if !scoped_format(report.get("report_encoding").map(Value::as_str))? {
        return Ok(report);
    }
    for row in report["judges"].as_array_mut().ok_or("report judges")? {
        if let Some(marker) = row
            .as_object_mut()
            .ok_or("judge record")?
            .remove("response_from_stdout")
        {
            row["response"] = restore_response(
                marker.as_str(),
                row.get("response").is_some(),
                row["process"]["encoding"].as_str(),
                |expected| {
                    let response = json(&original_stream(&row["process"], "stdout")?)?;
                    let same = response["status"].as_str() == Some(expected);
                    Ok((response, same))
                },
            )?;
        }
    }
    let derived: Vec<String> = serde_json::from_value(
        report
            .as_object_mut()
            .ok_or("report object")?
            .remove("derived_fields")
            .ok_or("missing scoped report field sources")?,
    )
    .map_err(|e| e.to_string())?;
    for key in derived {
        let source = restore_field(
            &key,
            report.get(&key).is_some(),
            SUMMARIES.contains(&key.as_str()),
            |git| {
                if git {
                    report["request"]["observations"].get(&key)
                } else {
                    summary_source(report["judges"].as_array()?, &key, |_| {}).1
                }
            },
        )?;
        report[&key] = source.clone();
    }
    report.as_object_mut().unwrap().remove("report_encoding");
    Ok(report)
}

/// Current compressed reports charge metadata plus their original judge streams.
/// Historical inline/v1 reports retain their existing serialized-byte contract.
/// This preflight never replaces subsequent original-byte/digest validation.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 6f744bfbc46d724cbfe202ef86425290bedfe5305ab7f8e40ef7848323f9795f Read v2 length fields from JSON. transport_bytes charges metadata and every row in order with checked addition.
pub fn report_transport_bytes(report: &Value, metadata_bytes: u64) -> Result<u64, String> {
    let rows = report["judges"].as_array().ok_or("report judges")?;
    transport_bytes(rows, metadata_bytes, |row| {
        let process = &row["process"];
        (process["encoding"] == "chrono-retained-process/v2").then(|| {
            (
                process["stdout_length"].as_u64(),
                process["stderr_length"].as_u64(),
            )
        })
    })
    .map_err(str::to_owned)
}
// Count the publisher's compact JSON representation without allocating a copy.
#[cfg(not(verus_keep_ghost))]
struct JsonSize(u64);

#[cfg(not(verus_keep_ghost))]
impl std::io::Write for JsonSize {
    // verus-boundary 3fed07fdff14080a4f242155dfd4cf76b4ea76c19bdcbec68bf1f06780c3419e Adapt count_bytes to the serializer's Write callback and IO error.
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        self.0 = count_bytes(self.0, bytes.len() as u64).map_err(std::io::Error::other)?;
        Ok(bytes.len())
    }
    // verus-boundary 4ddb9f3e22779ec0a33e3006661acf712f1164cc34f86733058ddc0a4f60e81d Write requires a flush callback. This counter has no buffered bytes.
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// Enforce the registered limit after compaction. Never include output values in the error.
#[cfg(not(verus_keep_ghost))]
// verus-boundary a72a85e6291a2401588de9fe68a5d0537e71672ac019621b3d3a790a5f93a949 Project JSON fields and serialize compact sizes. report_limit gates diagnostics and measure_rows pairs and charges the original rows in order.
pub fn check_report_bound(
    report: &Value,
    judges: &[Value],
    metadata: u64,
    bound: u64,
) -> Result<(), String> {
    let physical = report["judges"].as_array().ok_or("report judges")?;
    let charge = report_transport_bytes(report, metadata);
    report_limit(charge, bound, physical.len(), judges.len(), |total| {
        let size = |value: &Value| {
            let mut counter = JsonSize(0);
            serde_json::to_writer(&mut counter, value).map_err(|e| e.to_string())?;
            Ok::<_, String>(counter.0)
        };
        let stored_streams = |process: &Value| {
            let length = |key: &str| process[key].as_str().map_or(0, |hex| hex.len() as u64);
            count_bytes(length("stdout_zlib_hex"), length("stderr_zlib_hex"))
        };
        let (streams, other) = measure_rows(physical, judges, metadata, |record, logical| {
            let process = &record["process"];
            if process["encoding"] != "chrono-retained-process/v2" {
                return Ok(None);
            }
            let stored = stored_streams(process)?;
            let outputs = &logical["response"]["outputs"];
            let mut fields = serde_json::Map::new();
            for field in [
                "git_facts",
                "registration_view",
                "impact",
                "effective_inputs",
                "tests",
                "workflow",
            ] {
                if let Some(value) = outputs.get(field) {
                    fields.insert(field.into(), value!(size(value)?));
                }
            }
            let detail = value!({"judge":record["id"], "stdout":process["stdout_length"],
                "stderr":process["stderr_length"], "stored_hex":stored, "output_fields":fields});
            Ok(Some((stored, detail)))
        })?;
        let request = &report["request"];
        let git = &request["observations"]["git_facts"];
        let git_hex = git["processes"]
            .as_array()
            .into_iter()
            .flatten()
            .try_fold(0, |sum, process| count_bytes(sum, stored_streams(process)?))?;
        let sizes = value!({"judges":size(&report["judges"])?, "request":size(request)?,
            "request_git_facts":size(git)?, "request_git_stored_hex":git_hex,
            "judge_stored_hex":metadata - other, "other_metadata":other});
        Ok(format!(
            "full execution evidence exceeds registered report bound: bytes={total} bound={bound} metadata={metadata} judge_streams={} metadata_fields={sizes}",
            value!(streams)
        ))
    })
}

/// Pure original DAG/process validation, shared by unit admission and collected proof consumption.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 1cd5ecfc64555bc1664fa570abcc3ca8ea62c9c829c284e4fdafcda40b11bb9e Supply the registered schedule, original JSON and native codecs to retained_coverage, retained_initial and replay_retained. Each visit uses the selected request, typed response, original process and image, substituted arguments and retained_identity before findings validation and native history/map insertion.
pub fn retained_judges(
    template: &Request,
    bindings: &[Binding],
    records: &[Value],
) -> Result<BTreeMap<String, (Request, Binding, Response, crate::ProcessResult)>, String> {
    let ordered = schedule(bindings)?;
    if !retained_coverage(records, &ordered, |row, binding| row["id"] == binding.id) {
        return Err("E_RETAINED_JUDGES: original scheduling/coverage".into());
    }
    let (first, environment) = retained_initial(
        judge_request(template, &ordered[0], &[]),
        |first| {
            Ok(serde_json::to_value(first).map_err(|e| e.to_string())?
                == serde_json::to_value(template).map_err(|e| e.to_string())?)
        },
        || {
            BTreeMap::<String, String>::deserialize(
                &template.observations["environment"]["effective"],
            )
            .map_err(|e| e.to_string())
        },
    )?;
    let (_, parsed) = replay_retained(
        records,
        ordered,
        first,
        (vec![], BTreeMap::new()),
        |(mut history, mut parsed), first, compact, binding| {
            let record = expand_record(compact)?;
            let request = retained_request(first, || {
                judge_request_from_observations(template, &binding, &history)
            })?;
            let digest = sha256(&request.canonical()?);
            let response = Response::deserialize(&record["response"]).map_err(|e| e.to_string())?;
            let process = retained_process(&response.status, &response.findings, || {
                crate::ProcessResult::deserialize(&record["process"]).map_err(|e| e.to_string())
            })?;
            crate::observation::process_success(&process)?;
            let executable = binding
                .receipt_image(&template.candidate.root, &process)?
                .to_str()
                .ok_or("judge executable path")?;
            let arguments = wire::binding_args(
                &binding.argv,
                &template.base.commit,
                &template.candidate.commit,
            );
            let identity = RetainedIdentity {
                state: record["state"].as_str(),
                transport_failure: record.get("transport_failure").is_some(),
                request_id: record["request_id"].as_str(),
                request_digest: record["request_digest"].as_str(),
                exit: record["exit_code"].as_i64(),
                stdin: &process.stdin_sha256,
                executable_digest: &process.sha256,
                process_exit: process.exit_code,
                actual_protocol: &response.protocol,
                actual_request: &response.request_id,
                actual_judge: &response.judge_id,
                status: &response.status,
                protocol: wire::PROTOCOL,
                request: &request.request_id,
                digest: &digest,
                judge: &binding.id,
            };
            let matched = retained_identity(
                &identity,
                || {
                    Ok(record["binding"]
                        == serde_json::to_value(&binding).map_err(|e| e.to_string())?)
                },
                || process.cwd == template.candidate.root,
                || {
                    retained_argv(&process.argv, executable, &arguments)
                        && process.environment == environment
                },
                || {
                    Ok(json(&process.stdout_bytes)?
                        == serde_json::to_value(&response).map_err(|e| e.to_string())?)
                },
                || {
                    record
                        .get("request")
                        .is_none_or(|v| *v == serde_json::to_value(&request).unwrap())
                },
            );
            retained_accept(matched, &binding.id, || {
                wire::validate_recorded_findings(&request, &response)
                    .map_err(|e| format!("E_RETAINED_JUDGES: {}: {e}", binding.id))
            })?;
            // The original first stdin declares the current codec; absent markers
            // retain historical full-inline/scoped-v1 construction semantics.
            history.push(predecessor_observation(&record, template)?);
            parsed.insert(binding.id.clone(), (request, binding, response, process));
            Ok((history, parsed))
        },
    )?;
    Ok(parsed)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary e426b1813df7952e108ad40b5c6d96222604975507b0c0b629d8687016be816e Supply serde marker, scope and object presence to predecessor_format and apply its selected process codec in place.
fn compact_record(record: &mut Value, template: &Request) -> Result<(), String> {
    if let Some(compressed) = predecessor_format(
        template
            .observations
            .get("process_encoding")
            .map(Value::as_str),
        template.scope.is_some(),
        record["process"].is_object(),
    )? {
        record["process"] = encode_process(&record["process"], compressed)?;
    }
    Ok(())
}
/// Encode each original stream once; retain all process identity and failures.
#[cfg(not(verus_keep_ghost))]
// verus-boundary ea01db46779e0a922074f8e1d7e1a8dc8c1a17b9889ac97a2fb62800cbd09af0 Request v2 for the public JSON encoder. Scoped predecessor inputs may separately request v1.
pub fn compact_process(value: &Value) -> Result<Value, String> {
    encode_process(value, true)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 77bdcd7163f0cc85e262eb927a203b20586134388e2100f182053ac9ecaedc10 Adapt serde, SHA-256 and zlib to transform_streams. encoding_input checks aliases and bounds. retry_plain and finish_encoding govern whole-process fallback.
fn encode_process(original: &Value, compressed: bool) -> Result<Value, String> {
    if original.get("encoding").is_some() {
        expand_process(original)?;
        return Ok(original.clone());
    }
    let encoded = transform_streams(original.clone(), |mut value, field| {
        let process = value
            .as_object_mut()
            .ok_or_else(|| "process object".to_string())?;
        let bytes: Vec<u8> = serde_json::from_value(
            process
                .remove(&format!("{field}_bytes"))
                .ok_or_else(|| "process bytes".to_string())?,
        )
        .map_err(|e| e.to_string())?;
        let text = process.get(field) == Some(&value!(String::from_utf8_lossy(&bytes)));
        encoding_input(
            text,
            text && process.get(&format!("{field}_sha256")) == Some(&value!(sha256(&bytes))),
            bytes.len(),
        )?;
        process.remove(field);
        if compressed {
            let packed = miniz_oxide::deflate::compress_to_vec_zlib(&bytes, 1);
            if retry_plain(packed.len()) {
                // Only an oversized packed stream requests v1 for both streams.
                return Err(None);
            }
            process.insert(format!("{field}_zlib_hex"), value!(hex_bytes(&packed)));
            process.insert(format!("{field}_length"), value!(bytes.len()));
        } else {
            process.insert(format!("{field}_hex"), value!(hex_bytes(&bytes)));
        }
        Ok::<_, Option<String>>(value)
    });
    let encoded = encoded.map(|mut value| {
        value["encoding"] = value!(if compressed {
            "chrono-retained-process/v2"
        } else {
            "chrono-retained-process/v1"
        });
        value
    });
    finish_encoding(encoded, || encode_process(original, false))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary f17432a7fbed4811e8bee2291b131d396ce40dd9cfd468786379550db005bda9 Use the native UTF-8 view of checkout::object_id_ascii for both streams and artifacts.
pub(crate) fn hex_bytes(bytes: &[u8]) -> String {
    crate::checkout::object_id_text(bytes)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary abcd4ed3f7a38fc74f90b34c76ea16ef09c25bb75144a64c7bd1bae4c0d716ee Supply Rust UTF-8 and radix parsing errors to decode_pairs, including uppercase and leading plus.
fn decode_hex(hex: &str) -> Result<Vec<u8>, String> {
    decode_pairs(hex.as_bytes(), |a, b| {
        let pair = [a, b];
        let text = std::str::from_utf8(&pair).map_err(|e| e.to_string())?;
        u8::from_str_radix(text, 16).map_err(|e| e.to_string())
    })
}
/// Bounded addressed bytes. Original addresses remain intact during transport.
#[cfg(not(verus_keep_ghost))]
// verus-boundary a35f75d4eb65763eca336f57d738b4f58bf87c685ad394da91d900dd692c6c23 Serialize the original length, SHA-256 and verified lowercase digits as an addressed JSON value.
pub fn artifact(bytes: &[u8]) -> Value {
    value!({"sha256":sha256(bytes),"length":bytes.len(),"hex":hex_bytes(bytes)})
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 576ed2706889016bee802ac62fbc329cf4057663b57890c8a9e54546a0c412c6 Project only the verified bytes for public callers of the JSON reader.
pub fn artifact_bytes(artifacts: &Value, address: &str) -> Result<Vec<u8>, String> {
    checked_artifact(artifacts, address).map(|(bytes, _)| bytes)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 5f17229e33d2def534a6f4e14880e46040b944b149a309324e76c0309928e491 Resolve the JSON address and return the same SHA-256 that addressed checked against the decoded bytes and declared length.
pub(crate) fn checked_artifact(
    artifacts: &Value,
    address: &str,
) -> Result<(Vec<u8>, String), String> {
    let a = artifacts
        .get(address)
        .ok_or_else(|| format!("missing original artifact {address}"))?;
    let hex = a["hex"].as_str().ok_or("artifact encoding")?;
    let bytes = decode_hex(hex)?;
    let digest = sha256(&bytes);
    let valid = a["sha256"] == digest;
    Ok((addressed(bytes, valid, a["length"].as_u64())?, digest))
}
#[cfg(not(verus_keep_ghost))]
type Preparation = (
    Vec<crate::prepared::Original>,
    Vec<crate::prepared::Original>,
);

#[cfg(not(verus_keep_ghost))]
fn retain_artifacts(
    req: &Request,
    judges: &[Value],
    failed: bool,
    prepare: impl FnOnce() -> Result<Preparation, String>,
) -> Result<(Value, Value, Option<Preparation>), String> {
    let mut out = serde_json::Map::new();
    let mut unavailable = serde_json::Map::new();
    // Only unit contributions and collection need a portable original closure.
    // Ordinary full checks keep local blob references, validated by registration
    // through streaming identities, without imposing the unit transport bound.
    if req.scope.is_none() {
        return Ok((Value::Object(out), Value::Object(unavailable), None));
    }
    let directory = req.observations["preparation"]["request"]["native_artifacts"]["directory"]
        .as_str()
        .unwrap_or(".chrono-harness/state/retained/");
    let mut originals =
        crate::retained_artifacts::ArtifactCollection::new(&req.candidate.root, directory);
    let reports = || {
        judges.iter().flat_map(|row| {
            row["response"]["outputs"]["tests"]["completion"]["reports"]
                .as_array()
                .into_iter()
                .flatten()
        })
    };
    if !failed && matches!(&req.scope, Some(crate::units::Scope::Collect { .. })) {
        for report in reports() {
            if let (Some(map), Some(transport)) = (
                report.get("retained_artifacts"),
                report.get("artifacts").filter(|v| !v.is_null()),
            ) {
                let transport =
                    serde_json::from_value(transport.clone()).map_err(|e| e.to_string())?;
                originals.include(map, &transport)?;
            }
        }
    }
    let mut retain = |address: &str, path: Result<PathBuf, String>| -> Result<(), String> {
        if out.contains_key(address) {
            return Ok(());
        }
        let result = (|| {
            let path = path?;
            let descriptor = originals.stage(&path)?;
            out.insert(address.into(), descriptor);
            Ok(())
        })();
        match result {
            Err(error) if failed => {
                // Preserve the already-produced judge failure. Missing originals
                // remain unavailable to collection; no evidence is substituted.
                unavailable.insert(address.into(), Value::String(error));
                Ok(())
            }
            result => result,
        }
    };
    retain(
        req.context.path.to_str().ok_or("context path")?,
        Ok(req.context.path.clone()),
    )?;
    let ctx = json(&fs::read(&req.context.path).map_err(|e| e.to_string())?)?;
    if let Some(p) = ctx["retained_inputs"].as_str() {
        retain(p, no_symlink_parents(&req.candidate.root, p))?;
    }
    let prepared = prepare()?;
    for original in prepared.0.iter().chain(&prepared.1) {
        retain(
            &original.path,
            no_symlink_parents(&req.candidate.root, &original.path),
        )?;
    }
    for name in ["base", "candidate"] {
        for file in req.observations["retained"][name]["files"]
            .as_object()
            .into_iter()
            .flat_map(|m| m.values())
        {
            if let Some(p) = file["blob"].as_str() {
                retain(p, no_symlink_parents(&req.candidate.root, p))?;
            }
        }
    }
    for row in judges {
        if let Some(evidence) = row["response"]["evidence"].as_array() {
            for e in evidence {
                if let Some(p) = e["path"].as_str() {
                    retain(p, no_symlink_parents(&req.candidate.root, p))?;
                }
            }
        }
        if let Some(reports) =
            row["response"]["outputs"]["tests"]["completion"]["reports"].as_array()
        {
            for report in reports {
                let p = report["retained_path"]
                    .as_str()
                    .ok_or("retained unit path")?;
                retain(p, no_symlink_parents(&req.candidate.root, p))?;
            }
        }
    }
    // Imported reports retain unchanged bytes plus their full external storage closure.
    drop(retain);
    for report in reports() {
        let Some(map) = report.get("retained_artifacts") else {
            continue;
        };
        let nested = (|| {
            let staged = originals.restage(map, None)?;
            let resolved = crate::retained_artifacts::resolve_map(map, Some(&staged))?;
            Ok::<_, String>((staged, resolved))
        })();
        let (staged, resolved) = match nested {
            Ok(v) => v,
            Err(error) if failed => {
                unavailable.insert(
                    format!(
                        "nested:{}",
                        report["retained_path"].as_str().unwrap_or("unknown")
                    ),
                    Value::String(error),
                );
                continue;
            }
            Err(error) => return Err(error),
        };
        for (address, descriptor) in staged
            .as_object()
            .ok_or("nested stage map")?
            .iter()
            .chain(resolved.as_object().ok_or("nested closure map")?)
        {
            if out
                .insert(address.clone(), descriptor.clone())
                .is_some_and(|v| v != *descriptor)
            {
                return Err("nested artifact address conflict".into());
            }
        }
    }
    Ok((
        Value::Object(out),
        Value::Object(unavailable),
        Some(prepared),
    ))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary a2d63c864f68a2d5b94861df063e3a25566738865b6b862596e2eafb5f368b3a Forward the scheduled native bindings and caller's process limits to execute_ordered, propagating schedule failures.
pub fn execute(
    template: &Request,
    bindings: &[Binding],
    env: &BTreeMap<String, String>,
    timeout: u64,
    limit: usize,
) -> Result<(Status, Vec<Value>), String> {
    let ordered = schedule(bindings)?;
    Ok(execute_ordered(template, &ordered, env, timeout, limit))
}

#[cfg(not(verus_keep_ghost))]
fn execute_ordered(
    template: &Request,
    ordered: &[Binding],
    env: &BTreeMap<String, String>,
    timeout: u64,
    limit: usize,
) -> (Status, Vec<Value>) {
    let mut passed = BTreeSet::new();
    let mut records = vec![];
    let mut observations = vec![];
    let mut status = Status::Pass;
    for b in ordered {
        let blocked = crate::initial::blocked_by(&b.after, |id| passed.contains(id.as_str()));
        if !blocked.is_empty() {
            records.push(value!({"id":b.id,"binding":b,"state":"blocked","blocked_by":blocked,"exit_code":null}));
            status = Status::Error;
            continue;
        }
        let req = match (|| {
            for record in &records[observations.len()..] {
                observations.push(predecessor_observation(record, template)?);
            }
            wire::PreparedRequest::new(request_from_observations(template, b, &observations)?)
        })() {
            Ok(req) => req,
            Err(message) => {
                records.push(value!({"id":b.id,"binding":b,"state":"blocked","exit_code":null,"transport_failure":message}));
                status = Status::Error;
                continue;
            }
        };
        match wire::invoke_prepared(&req, b, env, timeout, limit) {
            Ok((r, p)) => {
                status = status.maximum(r.status.clone());
                // The process already digested the canonical request bytes it consumed.
                // Reuse that observation instead of serializing the same request again.
                records.push(value!({"id":b.id,"binding":b,"state":"executed","request_id":req.request().request_id,"request_digest":p.stdin_sha256,"exit_code":p.exit_code,"response":r,"process":p}));
                if r.status < Status::Fail {
                    passed.insert(b.id.as_str());
                }
            }
            Err(e) => {
                status = Status::Error;
                let exit = e.process.as_ref().map(|p| p.exit_code);
                let diagnostic = e.diagnostic();
                records.push(value!({"id":b.id,"binding":b,"state":if e.process.is_some(){"executed"}else{"error"},"request_id":req.request().request_id,"transport_failure":e.message,"transport_diagnostic":diagnostic,"exit_code":exit,"process":e.process}));
            }
        }
    }
    (status, records)
}

/// Independently audit the records emitted by [`execute`].
///
/// The process loop is deliberately allowed to evolve separately from this
/// checker.  A malformed record must not become a successful report merely
/// because the same helper assembled and consumed it.  This boundary checks
/// the explicit binding DAG, request identities, response/process agreement,
/// blocked predecessors, and the aggregate status.  It does not discover
/// dependencies or inspect host source files.
#[cfg(not(verus_keep_ghost))]
pub fn validate_execution(
    template: &Request,
    bindings: &[Binding],
    status: &Status,
    records: &[Value],
) -> Result<(), String> {
    let ordered = independent_schedule(bindings)?;
    if records.len() != ordered.len() {
        return Err(format!(
            "E_SELF_DIAGNOSTIC: execution record count {} differs from binding count {}",
            records.len(),
            ordered.len()
        ));
    }
    let mut observations = Vec::new();
    let mut failed = BTreeSet::<&str>::new();
    let mut expected_status = Status::Pass;
    let expected_environment: BTreeMap<String, String> = template
        .observations
        .get("environment")
        .and_then(|environment| environment.get("effective"))
        .map(BTreeMap::deserialize)
        .transpose()
        .map_err(|e| format!("E_SELF_DIAGNOSTIC: effective environment: {e}"))?
        .unwrap_or_default();
    let expected_environment_digest = wire::digest(&expected_environment)
        .map_err(|e| format!("E_SELF_DIAGNOSTIC: effective environment digest: {e}"))?;
    for (index, (record, binding)) in records.iter().zip(ordered).enumerate() {
        let id = record["id"]
            .as_str()
            .ok_or_else(|| format!("E_SELF_DIAGNOSTIC: record {index} has no string id"))?;
        if id != binding.id {
            return Err(format!(
                "E_SELF_DIAGNOSTIC: record {index} id {id:?} differs from scheduled {:?}",
                binding.id
            ));
        }
        let bound = serde_json::to_value(binding).map_err(|e| e.to_string())?;
        if record.get("binding") != Some(&bound) {
            return Err(format!(
                "E_SELF_DIAGNOSTIC: record {id} binding differs from registered binding"
            ));
        }
        let state = record["state"]
            .as_str()
            .ok_or_else(|| format!("E_SELF_DIAGNOSTIC: record {id} has no string state"))?;
        if let Some(diagnostic) = record.get("transport_diagnostic") {
            let diagnostic: wire::TransportDiagnostic = serde_json::from_value(diagnostic.clone())
                .map_err(|e| format!("E_SELF_DIAGNOSTIC: record {id} transport diagnostic: {e}"))?;
            let error = &diagnostic.error.error;
            if error.message != record["transport_failure"].as_str().unwrap_or_default()
                || error.context.get("request_id") != record.get("request_id")
                || error.context.get("judge_id") != Some(&value!(id))
                || error.context.get("operation") != Some(&value!("judge.invoke"))
                || error.context.get("operation_started") != Some(&value!(state == "executed"))
                || !matches!(state, "executed" | "error")
            {
                return Err(format!(
                    "E_SELF_DIAGNOSTIC: record {id} transport diagnostic context differs from invocation"
                ));
            }
            if let Some(process_error) = record["process"].get("failure_record") {
                let expected: crate::process_error::ErrorRecord =
                    serde_json::from_value(process_error.clone()).map_err(|e| {
                        format!("E_SELF_DIAGNOSTIC: record {id} process failure record: {e}")
                    })?;
                if error.source.as_deref() != Some(&expected.error) {
                    return Err(format!(
                        "E_SELF_DIAGNOSTIC: record {id} transport cause differs from process evidence"
                    ));
                }
            }
        }
        match state {
            "executed" => {
                let process = record.get("process").ok_or_else(|| {
                    format!("E_SELF_DIAGNOSTIC: executed record {id} has no process")
                })?;
                let process: crate::ProcessResult = serde_json::from_value(process.clone())
                    .map_err(|e| format!("E_SELF_DIAGNOSTIC: record {id} process: {e}"))?;
                validate_process_receipt(&process, &format!("record {id}"))
                    .map_err(|e| format!("E_SELF_DIAGNOSTIC: {e}"))?;
                let (expected_executable, installed) =
                    wire::judge_executable(&template.candidate.root, binding).map_err(|e| {
                        format!("E_SELF_DIAGNOSTIC: record {id} executable binding: {e}")
                    })?;
                if installed != process.judge_version_process.is_some() {
                    return Err(format!(
                        "E_SELF_DIAGNOSTIC: record {id} installed version receipt missing or unexpected"
                    ));
                }
                binding
                    .receipt_image(&template.candidate.root, &process)
                    .map_err(|e| {
                        format!("E_SELF_DIAGNOSTIC: record {id} executable binding: {e}")
                    })?;
                let expected_argv =
                    std::iter::once(expected_executable.to_string_lossy().into_owned())
                        .chain(binding.argv.iter().map(|arg| match arg.as_str() {
                            "{base}" => template.base.commit.clone(),
                            "{candidate}" => template.candidate.commit.clone(),
                            _ => arg.clone(),
                        }))
                        .collect::<Vec<_>>();
                if process.executable != expected_executable || !wire::is_digest(&process.sha256) {
                    return Err(format!(
                        "E_SELF_DIAGNOSTIC: record {id} executable receipt differs from binding"
                    ));
                }
                if process.argv != expected_argv {
                    return Err(format!(
                        "E_SELF_DIAGNOSTIC: record {id} argv receipt differs from binding"
                    ));
                }
                if process.environment != expected_environment
                    || process.environment_digest != expected_environment_digest
                {
                    return Err(format!(
                        "E_SELF_DIAGNOSTIC: record {id} environment receipt differs from request"
                    ));
                }
                let expected_cwd = fs::canonicalize(&template.candidate.root)
                    .map_err(|e| format!("E_SELF_DIAGNOSTIC: record {id} candidate root: {e}"))?;
                if process.cwd != expected_cwd {
                    return Err(format!(
                        "E_SELF_DIAGNOSTIC: record {id} cwd receipt differs from candidate root"
                    ));
                }
                if record["exit_code"] != process.exit_code {
                    return Err(format!(
                        "E_SELF_DIAGNOSTIC: record {id} exit differs from process"
                    ));
                }
                let request = judge_request_from_observations(template, binding, &observations)
                    .map_err(|e| format!("E_SELF_DIAGNOSTIC: request {id}: {e}"))?;
                let request_digest = crate::sha256(
                    &request
                        .canonical()
                        .map_err(|e| format!("E_SELF_DIAGNOSTIC: request {id} canonical: {e}"))?,
                );
                if record["request_id"] != request.request_id {
                    return Err(format!(
                        "E_SELF_DIAGNOSTIC: record {id} request identity differs from DAG (observed id {:?}, expected {:?})",
                        record["request_id"], request.request_id
                    ));
                }
                if process.stdin_sha256 != request_digest {
                    return Err(format!(
                        "E_SELF_DIAGNOSTIC: record {id} stdin identity differs from request"
                    ));
                }
                if let Some(message) = record.get("transport_failure") {
                    if message.as_str().is_none() || message.as_str().is_some_and(str::is_empty) {
                        return Err(format!(
                            "E_SELF_DIAGNOSTIC: record {id} has an empty transport failure"
                        ));
                    }
                    if record
                        .get("request_digest")
                        .is_some_and(|digest| digest != &Value::String(request_digest.clone()))
                    {
                        return Err(format!(
                            "E_SELF_DIAGNOSTIC: record {id} request digest differs from process"
                        ));
                    }
                    validate_transport_failure(message.as_str().unwrap(), &process, &request)
                        .map_err(|e| format!("E_SELF_DIAGNOSTIC: record {id}: {e}"))?;
                    expected_status = expected_status.maximum(Status::Error);
                    failed.insert(id);
                } else {
                    if record["request_digest"] != request_digest {
                        return Err(format!(
                            "E_SELF_DIAGNOSTIC: record {id} request digest differs from DAG"
                        ));
                    }
                    let response: Response =
                        serde_json::from_value(record.get("response").cloned().ok_or_else(
                            || format!("E_SELF_DIAGNOSTIC: executed record {id} has no response"),
                        )?)
                        .map_err(|e| format!("E_SELF_DIAGNOSTIC: record {id} response: {e}"))?;
                    crate::verified_status::validate_record_response(
                        &response.protocol,
                        &response.request_id,
                        &response.judge_id,
                        &response.status,
                        process.exit_code,
                        wire::PROTOCOL,
                        &request.request_id,
                        &request.judge_id,
                        &response.findings,
                    )
                    .map_err(|e| format!("E_SELF_DIAGNOSTIC: record {id}: {e}"))?;
                    wire::validate_recorded_findings(&request, &response)
                        .map_err(|e| format!("E_SELF_DIAGNOSTIC: record {id}: {e}"))?;
                    if process.failure.is_some()
                        || json(&process.stdout_bytes).map_err(|e| {
                            format!("E_SELF_DIAGNOSTIC: record {id} original response: {e}")
                        })? != record["response"]
                    {
                        return Err(format!(
                            "E_SELF_DIAGNOSTIC: record {id} response differs from process"
                        ));
                    }
                    expected_status = expected_status.maximum(response.status.clone());
                    if response.status >= Status::Fail {
                        failed.insert(id);
                    }
                }
            }
            "blocked" => {
                if record["exit_code"] != Value::Null
                    || record.get("response").is_some()
                    || record.get("process").is_some()
                {
                    return Err(format!(
                        "E_SELF_DIAGNOSTIC: blocked record {id} contains execution evidence"
                    ));
                }
                let expected_blocked: Vec<_> = binding
                    .after
                    .iter()
                    .filter(|parent| failed.contains(parent.as_str()))
                    .collect();
                if expected_blocked.is_empty() {
                    let failure = judge_request_from_observations(template, binding, &observations)
                        .err()
                        .ok_or_else(|| {
                            format!(
                                "E_SELF_DIAGNOSTIC: record {id} has no blocking request failure"
                            )
                        })?;
                    if record.get("blocked_by").is_some()
                        || record["transport_failure"].as_str() != Some(failure.as_str())
                    {
                        return Err(format!(
                            "E_SELF_DIAGNOSTIC: record {id} request failure differs from DAG"
                        ));
                    }
                } else if record["blocked_by"] != value!(expected_blocked)
                    || record.get("transport_failure").is_some()
                {
                    return Err(format!(
                        "E_SELF_DIAGNOSTIC: record {id} has invalid blocked predecessors"
                    ));
                }
                expected_status = expected_status.maximum(Status::Error);
                failed.insert(id);
            }
            "error" => {
                if record["exit_code"] != Value::Null
                    || record.get("response").is_some_and(|value| !value.is_null())
                    || record.get("process").is_some_and(|value| !value.is_null())
                {
                    return Err(format!(
                        "E_SELF_DIAGNOSTIC: error record {id} contains execution evidence"
                    ));
                }
                let request = judge_request_from_observations(template, binding, &observations)
                    .map_err(|e| format!("E_SELF_DIAGNOSTIC: request {id}: {e}"))?;
                if record["request_id"] != request.request_id {
                    return Err(format!(
                        "E_SELF_DIAGNOSTIC: error record {id} request identity differs from DAG"
                    ));
                }
                if record.get("request_digest").is_some() {
                    return Err(format!(
                        "E_SELF_DIAGNOSTIC: error record {id} contains process request digest"
                    ));
                }
                if record
                    .get("transport_failure")
                    .and_then(Value::as_str)
                    .is_none_or(str::is_empty)
                {
                    return Err(format!(
                        "E_SELF_DIAGNOSTIC: error record {id} has no transport failure"
                    ));
                }
                expected_status = expected_status.maximum(Status::Error);
                failed.insert(id);
            }
            other => {
                return Err(format!(
                    "E_SELF_DIAGNOSTIC: record {id} has unknown state {other:?}"
                ));
            }
        }
        observations.push(
            predecessor_observation(record, template).map_err(|e| {
                format!("E_SELF_DIAGNOSTIC: record {id} predecessor observation: {e}")
            })?,
        );
    }
    if status != &expected_status {
        return Err(format!(
            "E_SELF_DIAGNOSTIC: aggregate status {status:?} differs from records {expected_status:?}"
        ));
    }
    Ok(())
}

/// Check receipt invariants independently of the process loop.  These checks
/// deliberately derive facts from retained bytes rather than enumerating
/// possible runtime error strings.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 9bc68be55f366de4ab0ccc57ae904eafaf9c51af4dd1449c5983623d5d2e3ed9 Supply retained bytes, SHA-256 and lossy UTF-8 to output_receipt and add the caller label to its error.
pub(crate) fn validate_process_receipt(
    process: &crate::ProcessResult,
    label: &str,
) -> Result<(), String> {
    output_receipt(
        &process.stdout_bytes,
        &process.stderr_bytes,
        &process.stdout_sha256,
        &process.stderr_sha256,
        &process.stdout,
        &process.stderr,
        sha256,
        |raw, shown| shown == String::from_utf8_lossy(raw),
    )
    .map_err(|error| format!("{label} {error}"))
}

/// Validate the relation between a transport failure and the independently
/// retained process observation.  The process engine owns its failure text;
/// protocol failures are checked by replaying the protocol predicate over the
/// captured bytes, without maintaining a list of expected error messages.
#[cfg(not(verus_keep_ghost))]
// verus-boundary f9a51297eae5601315ad3a3bf692c69d3f588b2baef9505df5e39950d8789af3 Supply the process failure and a decoder for the original stdout, request and exit code to transport_evidence.
fn validate_transport_failure(
    message: &str,
    process: &crate::ProcessResult,
    request: &Request,
) -> Result<(), String> {
    transport_evidence(message, process.failure.as_deref(), || {
        let response = decode::<Response>(&process.stdout_bytes)?;
        wire::validate_response(request, &response, process.exit_code)
    })
    .map_err(str::to_string)
}

/// Independent Kahn walk used only by the report audit.  Keeping this small
/// copy separate from `schedule` prevents a future scheduling edit from also
/// making the audit accept the same malformed order.
#[cfg(not(verus_keep_ghost))]
fn independent_schedule(bindings: &[Binding]) -> Result<Vec<&Binding>, String> {
    let mut pending = BTreeMap::new();
    for binding in bindings {
        if binding.id.is_empty() || pending.insert(binding.id.as_str(), binding).is_some() {
            return Err("E_SELF_DIAGNOSTIC: duplicate/empty judge binding".into());
        }
        if binding.after.iter().collect::<BTreeSet<_>>().len() != binding.after.len() {
            return Err(format!(
                "E_SELF_DIAGNOSTIC: duplicate predecessor for {}",
                binding.id
            ));
        }
    }
    if pending.is_empty() {
        return Err("E_SELF_DIAGNOSTIC: no configured judges".into());
    }
    if bindings
        .iter()
        .flat_map(|binding| &binding.after)
        .any(|id| !pending.contains_key(id.as_str()))
    {
        return Err("E_SELF_DIAGNOSTIC: missing predecessor".into());
    }
    let mut done = BTreeSet::new();
    let mut ordered = Vec::with_capacity(pending.len());
    while !pending.is_empty() {
        let id = pending
            .iter()
            .find(|(_, binding)| {
                binding
                    .after
                    .iter()
                    .all(|parent| done.contains(parent.as_str()))
            })
            .map(|(id, _)| *id)
            .ok_or("E_SELF_DIAGNOSTIC: judge dependency cycle")?;
        let binding = pending
            .remove(id)
            .ok_or("E_SELF_DIAGNOSTIC: missing scheduled judge")?;
        done.insert(id);
        ordered.push(binding);
    }
    Ok(ordered)
}

/// Bind a full check to the OS-reported image and its independently observed
/// target. The invocation's resolved path alone cannot identify the running process.
#[cfg(not(verus_keep_ghost))]
pub fn observe_runner_image(entry: &mut Value, running: &Path) -> Result<Executable, String> {
    let target = fs::canonicalize(running).map_err(|e| e.to_string())?;
    if let Some(invocation) = entry
        .pointer_mut("/resolved_paths/paths/0")
        .and_then(Value::as_object_mut)
    {
        // Input for this live observation may only come from the running image.
        invocation.remove("executable");
        if target != running {
            invocation.insert("executable".into(), value!(&target));
        }
    }
    Ok(Executable {
        path: running.to_str().ok_or("non UTF-8 runner path")?.into(),
        sha256: sha256(&fs::read(target).map_err(|e| e.to_string())?),
        version: env!("CARGO_PKG_VERSION").into(),
    })
}

/// Build fixed full inputs without executing judges or business tools.
#[allow(clippy::too_many_arguments)]
#[cfg(not(verus_keep_ghost))]
pub fn prepare_request(
    root: &Path,
    config_path: &str,
    base: &str,
    candidate: &str,
    context: &Path,
    entry: Value,
    scope: Option<crate::units::Scope>,
    preparation: Option<Value>,
) -> Result<(Request, Vec<Binding>, facts::Reader, Value), String> {
    prepare_request_with_snapshot(
        root,
        config_path,
        base,
        candidate,
        context,
        entry,
        scope,
        preparation,
        None,
    )
}

/// Only this directory is disposable. No manifest is kept for the exported tree.
#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize, serde::Serialize, PartialEq)]
#[serde(deny_unknown_fields)]
struct CollectionOwner {
    name: String,
    parent: String,
    session: String,
    tree: String,
    marker: String,
    reader: i32,
}

#[cfg(not(verus_keep_ghost))]
pub(crate) struct CollectionSnapshot {
    directory: Option<tempfile::TempDir>,
    handle: fs::File,
    owner: CollectionOwner,
}

#[cfg(not(verus_keep_ghost))]
impl CollectionSnapshot {
    const ROOT: &str = ".chrono-harness/state/collection-baselines";
    const MARKER: &str = ".owner-v1";

    // verus-boundary 712b004a4696c6b987c62fe3f4b1ac5d16afdf722664d1dbd140a35f1a09f61a Bind the native basename, parent, session, tree and marker identities and the pipe reader to one serde record.
    fn owner(path: &Path, reader: i32) -> Result<CollectionOwner, String> {
        use crate::artifact_disposal::identity;
        let parent = path.parent().ok_or("collection parent")?;
        Ok(CollectionOwner {
            name: path
                .file_name()
                .and_then(|s| s.to_str())
                .ok_or("collection name")?
                .into(),
            parent: identity(parent)?,
            session: identity(path)?,
            tree: identity(&path.join("tree"))?,
            marker: identity(&path.join(Self::MARKER))?,
            reader,
        })
    }

    // verus-boundary 7662c71a8e56731ac02f14820c373f51c26eb46a7a07131208a3dbcce2ef6816 Allocate the temporary tree and shared lease, sync the owner marker and transfer cleanup to the live session.
    fn create(root: &Path) -> Result<(Self, PathBuf), String> {
        use std::io::Write;
        use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt, PermissionsExt};
        let parent = no_symlink_parents(root, Self::ROOT)?;
        fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(&parent)
            .map_err(|e| e.to_string())?;
        Self::maintain(root, std::time::SystemTime::now(), |_| Ok(()))?;
        let mut directory = tempfile::Builder::new()
            .prefix("session-")
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir_in(&parent)
            .map_err(|error| error.to_string())?;
        let path = directory.path();
        let handle = fs::File::open(path).map_err(|e| e.to_string())?;
        handle.try_lock_shared().map_err(|e| e.to_string())?;
        let tree = path.join("tree");
        fs::create_dir(&tree).map_err(|e| e.to_string())?;
        let mut marker = fs::OpenOptions::new()
            .create_new(true)
            .write(true)
            .mode(0o600)
            .open(path.join(Self::MARKER))
            .map_err(|e| e.to_string())?;
        // Judge CI spawns exec-with-descriptors-v1, which execs git-facts-v1
        // in the same PID. The pipe's reader may outlive this process.
        let owner = Self::owner(path, std::os::unix::process::parent_id() as i32)?;
        marker
            .write_all(&serde_json::to_vec(&owner).map_err(|e| e.to_string())?)
            .and_then(|_| marker.sync_all())
            .map_err(|e| e.to_string())?;
        directory.disable_cleanup(true);
        Ok((
            Self {
                directory: Some(directory),
                handle,
                owner,
            },
            tree,
        ))
    }

    // verus-boundary 59a9c5168e538a19cda97193e6c91dc5bd68fec40c93f19f54710c9f3826f96b Enumerate native session names and emit collection_outcome rows and counters through the maintenance stream.
    pub(crate) fn maintain(
        root: &Path,
        now: std::time::SystemTime,
        mut emit: impl FnMut(&Value) -> Result<(), String>,
    ) -> Result<Value, String> {
        let mut counts = CollectionCounts {
            removed: 0,
            retained: 0,
            failed: 0,
        };
        let summary = |c: &CollectionCounts| value!({"removed":c.removed,"retained":c.retained,"failed":c.failed});
        let mut record = |path: &str, result: Result<Option<&str>, String>| {
            let (status, reason) = collection_outcome(&mut counts, &result);
            emit(
                &value!({"kind":"collection-baseline","path":path,"status":status,"reason":reason}),
            )
        };
        let parent = no_symlink_parents(root, Self::ROOT)?;
        let entries = match fs::read_dir(&parent) {
            Ok(entries) => entries,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(summary(&counts)),
            Err(e) => return Err(format!("list collection baselines: {e}")),
        };
        for entry in entries {
            let entry = match entry {
                Ok(entry) => entry,
                Err(e) => {
                    record(Self::ROOT, Err(e.to_string()))?;
                    continue;
                }
            };
            let name = entry.file_name();
            let Some(name) = name.to_str().filter(|name| name.starts_with("session-")) else {
                continue;
            };
            let relative = format!("{}/{name}", Self::ROOT);
            record(&relative, Self::retire(root, &relative, now))?;
        }
        Ok(summary(&counts))
    }

    // verus-boundary 9c51a088aa42dd38a4f53a6d84dc3cea1f5a1de38e5f37de350182275cfd3f80 Acquire the directory lease and source guard. Bind session_admission and remove_idle_session to fresh observations and the guarded directory removal.
    fn retire(
        root: &Path,
        relative: &str,
        now: std::time::SystemTime,
    ) -> Result<Option<&'static str>, String> {
        use std::os::unix::fs::OpenOptionsExt;
        let path = root.join(relative);
        let meta = fs::symlink_metadata(&path).map_err(|e| e.to_string())?;
        if !meta.is_dir() {
            return Ok(Some("not a physical session directory"));
        }
        let handle = fs::File::options()
            .read(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_DIRECTORY)
            .open(&path)
            .map_err(|e| e.to_string())?;
        match handle.try_lock() {
            Ok(()) => (),
            Err(fs::TryLockError::WouldBlock) => return Ok(Some("active directory lease")),
            Err(fs::TryLockError::Error(error)) => return Err(error.to_string()),
        }
        let matches = |owner: &CollectionOwner| Self::matches(&path, &handle, owner);
        let owner = match session_admission(Self::read_owner(&path, Some(now))?, matches, |o| {
            Self::reader_gone(o.reader)
        }) {
            Ok(owner) => owner,
            Err(reason) => return Ok(Some(reason)),
        };
        crate::artifact_disposal::source_safe(root, relative)?;
        let guard = crate::retained_artifacts::retention::external_removal_guard(root, relative)?;
        remove_idle_session(
            Self::idle(&path, now).map_err(|e| e.to_string()),
            || guard.as_ref().map_or(Ok(()), |guard| guard.stable()),
            || {
                Ok(no_symlink_parents(root, relative)? == path
                    && Self::read_owner(&path, Some(now))?.as_ref() == Some(&owner)
                    && matches(&owner)
                    && Self::reader_gone(owner.reader))
            },
            || fs::remove_dir_all(&path).map_err(|e| format!("remove interrupted collection: {e}")),
        )
    }

    // Check the last write at every depth. Only the directory has a custody record.
    // verus-boundary 9e2fbc9e64e5904f08852609057b117a280b5b7986be261f094b3c7df0561da1 Traverse directory entries without following links and give collection_entry each filename, device and observed modification age.
    fn idle(path: &Path, now: std::time::SystemTime) -> std::io::Result<bool> {
        use std::os::unix::fs::MetadataExt;
        let device = fs::symlink_metadata(path.parent().unwrap())?.dev();
        let idle = |meta: &fs::Metadata, checkout| -> std::io::Result<bool> {
            collection_entry(checkout, meta.dev(), device, || {
                Ok(now
                    .duration_since(meta.modified()?)
                    .ok()
                    .map(|age| age.as_secs()))
            })
        };
        if !idle(&fs::symlink_metadata(path)?, false)? {
            return Ok(false);
        }
        let mut pending = vec![fs::read_dir(path)?];
        while let Some(entries) = pending.last_mut() {
            let Some(entry) = entries.next() else {
                pending.pop();
                continue;
            };
            let entry = entry?;
            let meta = entry.metadata()?;
            if !idle(&meta, entry.file_name() == ".git")? {
                return Ok(false);
            }
            if meta.is_dir() {
                pending.push(fs::read_dir(entry.path())?);
            }
        }
        Ok(true)
    }

    // verus-boundary eadd6cdcc57cfce5ccd68810acbb2a0119ba9ecee02f06118d9dd0e42f55751e Map signal zero and its immediate OS error to reader_departed. A missing error code cannot establish departure.
    fn reader_gone(reader: i32) -> bool {
        // Signal 0 only checks existence. Reused PIDs and permission errors defer cleanup.
        reader_departed(reader, libc::ESRCH, |pid| {
            if unsafe { libc::kill(pid, 0) } == -1 {
                std::io::Error::last_os_error().raw_os_error()
            } else {
                None
            }
        })
    }

    // verus-boundary b9229444b75ce422c172ed4cdfc6ffc891f9cf5ecf2ed00f6737d3655b7650dd Bind no-follow file metadata and marker age to collection_marker before the capped read and JSON decoding.
    fn read_owner(
        path: &Path,
        expiry: Option<std::time::SystemTime>,
    ) -> Result<Option<CollectionOwner>, String> {
        use std::io::Read;
        use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
        let marker = match fs::File::options()
            .read(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
            .open(path.join(Self::MARKER))
        {
            Ok(file) => file,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e.to_string()),
        };
        let meta = marker.metadata().map_err(|e| e.to_string())?;
        let age = expiry.map(|now| {
            meta.modified()
                .ok()
                .and_then(|t| now.duration_since(t).ok())
                .map(|age| age.as_secs())
        });
        if !collection_marker(meta.is_file(), meta.nlink(), meta.len(), age) {
            return Ok(None);
        }
        let mut bytes = Vec::new();
        marker
            .take(1025)
            .read_to_end(&mut bytes)
            .map_err(|e| e.to_string())?;
        crate::decode(&bytes).map(Some)
    }

    // verus-boundary e16dd21a31752a7b58df42c0b2b62b3f5c4f9cdf0c8987fdda1d94fb5a157bd0 Give held_session both directory identities and recheck the allowed entries, marker bytes and physical owner record.
    fn matches(path: &Path, handle: &fs::File, owner: &CollectionOwner) -> bool {
        use std::os::unix::fs::MetadataExt;
        let (Ok(held), Ok(current), Ok(entries)) = (
            handle.metadata(),
            fs::symlink_metadata(path),
            fs::read_dir(path),
        ) else {
            return false;
        };
        held_session(
            current.is_dir(),
            (held.dev(), held.ino()),
            (current.dev(), current.ino()),
            || {
                entries.into_iter().all(|e| {
                    e.is_ok_and(|e| {
                        let name = e.file_name();
                        name == "tree" || name == Self::MARKER
                    })
                }) && Self::read_owner(path, None)
                    .is_ok_and(|actual| actual.as_ref() == Some(owner))
                    && Self::owner(path, owner.reader).as_ref() == Ok(owner)
            },
        )
    }

    // verus-boundary 9782419e7e59a446b9ba7dd673d2f1ec499a0738845feb97c8722c1ac0726e44 Take the temporary directory once. Only close_session can invoke its explicit close after the identity check.
    pub(crate) fn close(&mut self) -> Result<(), String> {
        let Some(directory) = self.directory.take() else {
            return Ok(());
        };
        close_session(
            Self::matches(directory.path(), &self.handle, &self.owner),
            || directory.close().map_err(|error| error.to_string()),
        )
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for CollectionSnapshot {
    // verus-boundary 66d1b44866faaca4f7d80f939dbf66c88c093c4180eef3da36ffd6eaa50c0439 Rust Drop invokes the same one-shot close and cannot propagate its result.
    fn drop(&mut self) {
        let _ = self.close();
    }
}

#[cfg(all(feature = "retention-test", not(verus_keep_ghost)))]
// verus-boundary aeeee68145d3b78dcfe37e3b0c419986819c1564637f20cbc0313f320c7f18d5 Pass the test clock through to the actual maintenance sweep without a streaming observer.
pub fn maintain_collection_at(root: &Path, now: std::time::SystemTime) -> Result<(), String> {
    CollectionSnapshot::maintain(root, now, |_| Ok(())).map(|_| ())
}

#[allow(clippy::too_many_arguments)]
#[cfg(not(verus_keep_ghost))]
pub(crate) fn prepare_request_with_snapshot(
    root: &Path,
    config_path: &str,
    base: &str,
    candidate: &str,
    context: &Path,
    mut entry: Value,
    scope: Option<crate::units::Scope>,
    preparation: Option<Value>,
    collection_temp: Option<&mut Option<CollectionSnapshot>>,
) -> Result<(Request, Vec<Binding>, facts::Reader, Value), String> {
    let profile = crate::load_selected_config(root, config_path)?;
    if let Some(crate::units::Scope::Collect { manifest }) = &scope {
        let block =
            crate::units::full_execution_units(&profile)?.ok_or("full collection units missing")?;
        let units: BTreeMap<String, crate::units::Unit> =
            serde_json::from_value(block["units"].clone()).map_err(|e| e.to_string())?;
        crate::units::validate_collection_paths(
            manifest,
            block["report_path"]
                .as_str()
                .ok_or("collection output missing")?,
            &units
                .values()
                .map(|u| u.report_path.clone())
                .collect::<Vec<_>>(),
        )?;
    }
    let reader = facts::Reader::for_config(root, config_path)?;
    reader.verify_config(root, candidate)?;
    let base_tree = reader.verify_oid(root, base)?;
    let candidate_tree = reader.verify_oid(root, candidate)?;
    let base_values = reader.registry_values(root, base, config_path)?;
    let candidate_values = reader.registry_values(root, candidate, config_path)?;
    let base_identity = facts::registry_identity(&base_values, config_path)?;
    let candidate_identity = facts::registry_identity(&candidate_values, config_path)?;
    let cfg = candidate_values
        .get(&candidate_identity.effective_path)
        .ok_or("missing effective candidate configuration")?;
    crate::units::full_execution_units(cfg)?;
    let workflow_path = cfg["registries"]["workflow"]
        .as_str()
        .ok_or("workflow registry path")?;
    crate::units::report_paths(
        cfg,
        candidate_values[workflow_path]["integration"]["evidence"].as_str(),
    )?;
    let judges_path = cfg["registries"]["judges"]
        .as_str()
        .ok_or("missing judges path")?;
    let bindings = wire::judge_bindings(judges_path, &candidate_values[judges_path])?;
    let mut env = BTreeMap::new();
    let mut observed = BTreeMap::new();
    let credentials = if cfg["schema_version"] == 5 {
        crate::prepared::credential_environment(cfg)?
    } else {
        BTreeSet::new()
    };
    for k in cfg["environment"]["inherit"]
        .as_array()
        .ok_or("missing environment.inherit")?
    {
        let k = k.as_str().ok_or("environment key must be string")?;
        let v = std::env::var(k).ok();
        observed.insert(
            k.to_string(),
            if credentials.contains(k) {
                None
            } else {
                v.clone()
            },
        );
        if credentials.contains(k) {
            continue;
        }
        if let Some(v) = v {
            env.insert(k.into(), v);
        }
    }
    for (k, v) in cfg["environment"]["values"]
        .as_object()
        .ok_or("missing environment.values")?
    {
        env.insert(
            k.clone(),
            v.as_str().ok_or("environment value must be string")?.into(),
        );
    }
    if cfg["protocol"]["id"] != wire::PROTOCOL || cfg["protocol"]["encoding"] != "UTF-8" {
        return Err("unsupported protocol/encoding".into());
    }
    let _timeout = cfg["protocol"]["timeout_seconds"]
        .as_u64()
        .filter(|n| *n > 0)
        .ok_or("invalid protocol timeout")?;
    let _limit = cfg["protocol"]["stdout_limit_bytes"]
        .as_u64()
        .filter(|n| *n > 0 && *n <= 64 * 1024 * 1024)
        .ok_or("invalid protocol output bound")? as usize;
    let a = reader.tree(root, base)?;
    let b = reader.tree(root, candidate)?;
    let delta = facts::delta(&a, &b);
    let checkout =
        reader.checkout_excluding(root, candidate, &facts::artifact_directories(cfg)?)?;
    let state = no_symlink_parents(root, ".chrono-harness/state")?;
    fs::create_dir_all(&state).map_err(|e| e.to_string())?;
    let inventory = crate::retained_artifacts::retention::Inventory::adopted(root)?;
    let collecting = collection_temp.is_some();
    let (snapshot, snapshot_publication, limit) = if let Some(temporary) = collection_temp {
        let (dir, path) = CollectionSnapshot::create(root)?;
        *temporary = Some(dir);
        let relative = path
            .strip_prefix(root)
            .ok()
            .and_then(Path::to_str)
            .ok_or("collection snapshot outside host")?;
        let limit = inventory
            .as_ref()
            .and_then(|owner| owner.output_limit("full-original", relative));
        (path, None, limit)
    } else {
        let path = crate::retained_artifacts::retention::unique_path(&state, "base-", "")?;
        let publication = crate::retained_artifacts::retention::create_adopted_for_consumer(
            root,
            "full-original",
            &path,
            true,
            value!({"kind":"base-snapshot","base":base,"outcome":"not-established"}),
            None,
            "publication-recheck",
        )?;
        let limit = publication.as_ref().map(|p| p.byte_limit());
        (path, publication, limit)
    };
    reader.export_limited(root, base, &a, &snapshot, limit.unwrap_or(u64::MAX))?;
    if let Some(publication) = snapshot_publication {
        publication.complete(value!({"kind":"base-snapshot","base":base,"identity":"fixed-source-data","completion":"not-established"}))?;
    }
    if let Some(inventory) = inventory.filter(|_| !collecting) {
        if let Some(path) = snapshot.strip_prefix(root).ok().and_then(|p| p.to_str()) {
            inventory.reference_paths(
                &format!("full-recovery:{}", sha256(config_path.as_bytes())),
                &[path.into()],
            )?;
        }
    }
    let context = fs::canonicalize(if context.is_absolute() {
        context.to_path_buf()
    } else {
        root.join(context)
    })
    .map_err(|e| e.to_string())?;
    let context_value = json(&fs::read(&context).map_err(|e| e.to_string())?)?;
    let context_digest = wire::digest(&context_value)?;
    let retained = match context_value.get("retained_inputs").and_then(Value::as_str) {
        Some(path) => json(&fs::read(no_symlink_parents(root, path)?).map_err(|e| e.to_string())?)?,
        None => Value::Null,
    };
    let runner = std::env::current_exe().map_err(|e| e.to_string())?;
    let runner = observe_runner_image(&mut entry, &runner)?;
    let run = format!("{}:{:?}", std::process::id(), std::time::SystemTime::now());
    let report_directory = preparation
        .as_ref()
        .and_then(|b| b["request"]["native_artifacts"]["directory"].as_str())
        .unwrap_or(".chrono-harness/state/");
    let report_path = format!("{report_directory}run-{}.json", wire::digest(&run)?);
    let mut environment = value!({"inherited":observed,"effective":env});
    if cfg["schema_version"] == 5 {
        environment["omitted_credentials"] = value!(credentials);
    }
    let mut req = Request {
        scope: scope.clone(),
        observations: value!({"process_encoding":"chrono-retained-process/v2","git_facts":reader.observation(),"entry":entry,"preparation":preparation,"run":run,"report_path":report_path,"environment":environment,"retained":retained,
            "execution_units":cfg.get("execution_units"),"registry_bindings":{"base":{"entry_path":base_identity.entry_path,"effective_path":base_identity.effective_path,"selection":base_identity.selection},"candidate":{"entry_path":candidate_identity.entry_path,"effective_path":candidate_identity.effective_path,"selection":candidate_identity.selection}}}),
        protocol: wire::PROTOCOL.into(),
        request_id: String::new(),
        judge_id: String::new(),
        mode: "evaluate".into(),
        base: Endpoint {
            commit: base.into(),
            tree: base_tree,
            root: snapshot.clone(),
        },
        candidate: Endpoint {
            commit: candidate.into(),
            tree: candidate_tree,
            root: root.into(),
        },
        delta,
        registries: Registries {
            base: snapshot.join(".chrono-harness"),
            candidate: root.join(".chrono-harness"),
            digest: facts::registry_digest(&base_values, &candidate_values)?,
        },
        context: Context {
            path: context,
            sha256: context_digest,
        },
        impact: Value::Null,
        prior_results: vec![],
        config_path: config_path.into(),
        checkout,
        runner,
    };
    req.observations["git_process_encoding"] = value!(REQUEST_GIT_PROCESS);
    req.observations["git_environment_from_request"] = value!(true);
    req.observations["verified_registry_batches"] = value!(true);
    Ok((req, bindings, reader, cfg.clone()))
}
#[allow(clippy::too_many_arguments)]
#[cfg(not(verus_keep_ghost))]
pub fn check_prepared(
    root: &Path,
    config_path: &str,
    base: &str,
    candidate: &str,
    context: &Path,
    entry: Value,
    scope: Option<crate::units::Scope>,
    preparation: Option<Value>,
) -> Result<(u8, String), String> {
    let _read_scope = crate::retained_artifacts::retention::read_scope(root)?;
    let (req, bindings, reader, cfg) = prepare_request(
        root,
        config_path,
        base,
        candidate,
        context,
        entry,
        scope.clone(),
        preparation,
    )?;
    let env: BTreeMap<String, String> =
        BTreeMap::deserialize(&req.observations["environment"]["effective"])
            .map_err(|e| e.to_string())?;
    let environment = &req.observations["environment"];
    let snapshot = &req.base.root;
    let delta = &req.delta;
    let candidate_tree = &req.candidate.tree;
    let context_digest = &req.context.sha256;
    let context_value = json(&fs::read(&req.context.path).map_err(|e| e.to_string())?)?;
    let report_path = req.observations["report_path"]
        .as_str()
        .ok_or("full report path")?
        .to_owned();
    let report_directory = report_path
        .rsplit_once('/')
        .ok_or("full report directory")?
        .0
        .to_owned()
        + "/";
    let retained_report = crate::prepare_publication(root, &report_path)?;
    let retained_publication = crate::retained_artifacts::retention::create_adopted_for_consumer(
        root,
        "full-original",
        &retained_report,
        false,
        value!({"publication":"started","outcome":"not-established"}),
        None,
        "report-recheck",
    )?;
    let timeout = cfg["protocol"]["timeout_seconds"]
        .as_u64()
        .ok_or("full timeout")?;
    let limit = cfg["protocol"]["stdout_limit_bytes"]
        .as_u64()
        .ok_or("full limit")? as usize;
    if cfg.get("execution_units").is_some() {
        let mut protected = vec![report_path.clone()];
        if let Some(p) = req
            .context
            .path
            .strip_prefix(root)
            .ok()
            .and_then(|p| p.to_str())
        {
            protected.push(p.into());
        }
        if let Some(p) = context_value["retained_inputs"].as_str() {
            protected.push(p.into());
        }
        for name in ["base", "candidate"] {
            for file in req.observations["retained"][name]["files"]
                .as_object()
                .into_iter()
                .flat_map(|m| m.values())
            {
                if let Some(p) = file["blob"].as_str() {
                    protected.push(p.into());
                }
            }
        }
        let mut paths = vec![
            cfg["execution_units"]["report_path"]
                .as_str()
                .ok_or("collection report")?,
        ];
        let unit_paths: Vec<String> = cfg["execution_units"]["units"]
            .as_object()
            .ok_or("units")?
            .values()
            .map(|unit| {
                unit["report_path"]
                    .as_str()
                    .ok_or("unit report")
                    .map(str::to_owned)
            })
            .collect::<Result<_, _>>()?;
        if let Some(crate::units::Scope::Collect { manifest }) = &scope {
            crate::units::validate_collection_paths(manifest, paths[0], &unit_paths)?;
            paths.push(manifest.as_str());
        }
        paths.extend(unit_paths.iter().map(String::as_str));
        if paths
            .iter()
            .any(|p| protected.iter().any(|a| crate::units::overlap(p, a)))
        {
            return Err("execution report overlaps original retained evidence".into());
        }
    }
    let publication_path = match &scope {
        Some(crate::units::Scope::Unit { unit }) => {
            let units = req.observations["execution_units"]["units"]
                .as_object()
                .ok_or("unit selection requires registered execution_units")?;
            units
                .get(unit)
                .and_then(|definition| definition["report_path"].as_str())
                .ok_or("unregistered CI unit")?
        }
        Some(crate::units::Scope::Collect { .. }) => {
            req.observations["execution_units"]["report_path"]
                .as_str()
                .ok_or("execution unit collection report path missing")?
        }
        None => "",
    };
    let publication_path = if publication_path.is_empty() {
        format!("{report_directory}report.json")
    } else {
        publication_path.into()
    };
    crate::prepare_publication(root, &publication_path)?;
    let ordered = schedule(&bindings)?;
    let (status, mut judges) = execute_ordered(&req, &ordered, &env, timeout, limit);
    validate_execution(&req, &bindings, &status, &judges)?;
    let images: Vec<_> = judges
        .iter()
        .filter(|record| record["process"].is_object())
        .map(|record| value!({"id":record["id"], "sha256":record["process"]["sha256"]}))
        .collect();
    let judge_sha256 = wire::digest(&images)?;
    let mut unresolved = BTreeMap::<String, String>::new();
    let mut sources = BTreeMap::<String, Vec<String>>::new();
    let mut executables = vec![value!(req.runner)];
    let mut findings = vec![];
    let mut missing_responses = vec![];
    let mut missing_processes = vec![];
    for (index, judge) in judges.iter_mut().enumerate() {
        if judge["process"].is_object() {
            let executable_index = executables.len();
            executables.push(value!({
                "path":judge["process"]["executable"],
                "sha256":judge["process"]["sha256"],
                "version":judge["process"]["judge_version_process"]["stdout"].as_str().map(str::trim_end)
            }));
            judge["executable_index"] = value!(executable_index);
            for (field, process_field) in [("path", "executable"), ("sha256", "sha256")] {
                sources.insert(
                    format!("/executables/{executable_index}/{field}"),
                    vec![format!("/judges/{index}/process/{process_field}")],
                );
            }
            let version_ref = format!("/executables/{executable_index}/version");
            if judge["process"]["judge_version_process"].is_object() {
                sources.insert(
                    version_ref,
                    vec![format!(
                        "/judges/{index}/process/judge_version_process/stdout"
                    )],
                );
            } else {
                unresolved.insert(version_ref, "judge version was not observed".into());
            }
        } else {
            missing_processes.push(judge["id"].clone());
        }
        if let Some(items) = judge["response"]["findings"].as_array() {
            for (finding_index, finding) in items.iter().enumerate() {
                sources.insert(
                    format!("/findings/{}", findings.len()),
                    vec![format!("/judges/{index}/response/findings/{finding_index}")],
                );
                findings.push(finding.clone());
            }
        } else {
            missing_responses.push(judge["id"].clone());
        }
    }
    if !missing_processes.is_empty() {
        unresolved.insert("/executables".into(), format!("only observed executables listed; process observations unavailable for {missing_processes:?}; see judge states/transport failures"));
    }
    if !missing_responses.is_empty() {
        unresolved.insert("/findings".into(), format!("only validated responses aggregated; responses unavailable for {missing_responses:?}; see judge states/transport failures"));
    }
    let findings = if missing_responses.len() == judges.len() {
        Value::Null
    } else {
        value!(findings)
    };
    let mut report = value!({"schema_version":1,"scope":"configured-judges","status":status,"base":base,"candidate":candidate,"candidate_tree":candidate_tree,"context_digest":context_digest,"registry_digest":req.registries.digest,"runner":{"path":req.runner.path,"sha256":req.runner.sha256,"version":req.runner.version},"judge_sha256":judge_sha256,"executables":executables,"environment":environment,"parity":{"status":"unestablished","compared_report":null},"delta":delta,"judges":judges,"findings":findings,"base_snapshot":snapshot});
    let original = judge_request(&req, &ordered[0], &[])?;
    report["operation_request_id"] = value!(req.request_id);
    report["request"] = value!(original);
    report["request_digest"] = sha256(&original.canonical()?).into();
    let binding = &req.observations["preparation"];
    let prepare = || {
        let decode = |v: &Value| Vec::deserialize(v).map_err(|e| e.to_string());
        preparation_originals(
            binding.is_object(),
            || decode(&binding["result"]["originals"]),
            || decode(&binding["receipts"]),
        )
    };
    let (artifacts, unavailable, prepared) =
        retain_artifacts(&req, &judges, status.exit_code() != 0, prepare)?;
    report["artifacts"] = artifacts;
    if !unavailable
        .as_object()
        .ok_or("unavailable artifacts")?
        .is_empty()
    {
        unresolved.insert(
            "/artifacts".into(),
            "original artifact closure incomplete; see artifact_failures".into(),
        );
        report["artifact_failures"] = unavailable;
    }
    report["git_facts"] = reader.observation();
    report["entry"] = req.observations["entry"].clone();
    report["preparation"] = req.observations["preparation"].clone();
    report["report_path"] = value!(report_path);
    if let Some(scope) = &scope {
        let global_selected = judges
            .iter()
            .find_map(|judge| judge["response"]["outputs"]["global_selected"].as_array())
            .or_else(|| {
                judges
                    .iter()
                    .find_map(|judge| judge["response"]["outputs"]["impact"]["tests"].as_array())
            })
            .cloned()
            .unwrap_or_default();
        let own = judges
            .iter()
            .find_map(|judge| {
                judge["response"]["outputs"]["execution_plan"]["selected"].as_object()
            })
            .map(|selected| selected.keys().cloned().collect::<Vec<_>>())
            .unwrap_or_default();
        let projections = judges
            .iter()
            .map(|judge| &judge["response"])
            .filter(|response| response["status"] == "pass" || response["status"] == "warn")
            .filter_map(|response| response["outputs"].get("execution_units"));
        let execution_units =
            agreed_output(true, projections)?.unwrap_or(&req.observations["execution_units"]);
        let all_tests: BTreeSet<String> = execution_units["units"]
            .as_object()
            .into_iter()
            .flat_map(|units| units.values())
            .flat_map(|unit| unit["tests"].as_array().into_iter().flatten())
            .filter_map(Value::as_str)
            .map(str::to_owned)
            .collect();
        let global_set: BTreeSet<_> = global_selected
            .iter()
            .filter_map(Value::as_str)
            .map(str::to_owned)
            .collect();
        let units: BTreeMap<String, crate::units::Unit> =
            serde_json::from_value(execution_units["units"].clone())
                .map_err(|e| format!("invalid execution units: {e}"))?;
        let required_units = crate::units::required(&units, &global_set);
        report["execution_scope"] = value!(scope);
        report["unit_evidence"] = value!({
            "global_selected":global_selected,
            "own":own,
            "assigned_elsewhere":global_set.difference(&own.iter().cloned().collect()).cloned().collect::<Vec<_>>(),
            "required_units":required_units,
            "not_required":all_tests.difference(&global_set).cloned().collect::<Vec<_>>(),
            "acceptance":if matches!(scope, crate::units::Scope::Unit { .. }) {"contribution-only"} else {"global collection"}
        });
    }
    // Only validated named outputs supply these fields. Configuration and absent
    // producers cannot stand in for observations; conflicting results remain visible.
    for field in SUMMARIES {
        let mut paths = Vec::new();
        let (agreement, source) = summary_source(&judges, field, |index| {
            paths.push(format!("/judges/{index}/response/outputs/{field}"));
        });
        sources.insert(format!("/{field}"), paths);
        let reason = match agreement {
            NamedOutput::Missing => format!(
                "no validated judge response supplied outputs.{field}; configured metadata is not an observed result"
            ),
            NamedOutput::Null => {
                format!("a producer supplied null for outputs.{field}; see sources")
            }
            NamedOutput::Conflict => {
                format!("conflicting outputs.{field}; see sources and original judge responses")
            }
            NamedOutput::Common => {
                report[field] = source.ok_or("missing agreed output")?.clone();
                continue;
            }
        };
        unresolved.insert(format!("/{field}"), reason);
        report[field] = Value::Null;
    }
    report["unresolved"] = value!(unresolved);
    report["sources"] = value!(sources);
    for record in report["judges"].as_array_mut().ok_or("report judges")? {
        compact_record(record, &req)?;
    }
    // Unscoped reports first need these paths here, after record compaction.
    let (prepared, receipts) = match prepared {
        Some(groups) => groups,
        None => prepare()?,
    };
    let mut originals: Vec<String> = prepared
        .into_iter()
        .map(|original| original.path)
        .chain(receipts.iter().map(|receipt| receipt.path.clone()))
        .collect();
    if let Some(path) = report["tests"]["operation_state"]["path"].as_str() {
        crate::relative_path(path)?;
        originals.push(path.to_owned());
    }
    if let Some(path) = snapshot.strip_prefix(root).ok().and_then(|p| p.to_str()) {
        originals.push(path.into());
    }
    for map in [&report["artifacts"], &report["artifact_closure"]] {
        if let Some(map) = map.as_object() {
            for descriptor in map.values() {
                if let Some(storage) = descriptor["storage"].as_str() {
                    originals.push(storage.to_owned());
                }
            }
        }
    }
    for name in ["base", "candidate"] {
        if let Some(files) = req.observations["retained"][name]["files"].as_object() {
            for file in files.values() {
                if let Some(blob) = file["blob"].as_str() {
                    originals.push(blob.to_owned());
                }
            }
        }
    }
    if let Some(context) = req
        .context
        .path
        .strip_prefix(root)
        .ok()
        .and_then(|p| p.to_str())
    {
        originals.push(context.into());
    }
    let delivery_id = report["request"]["request_id"]
        .as_str()
        .ok_or("full original request identity")?;
    let pending_native = (req.observations["preparation"]["request"]["source"] == "ci")
        .then_some(delivery_id.to_owned());
    let recovery_root = format!("full-recovery:{}", sha256(config_path.as_bytes()));
    let (publication, _slot) = crate::scoped_report::publication(
        root,
        &publication_path,
        originals.clone(),
        pending_native.clone(),
        Some(recovery_root.clone()),
        status.exit_code() as u8,
    );
    let mut handoff_error = publication.failure().map(str::to_owned);
    report["publication"] = serde_json::to_value(publication).map_err(|e| e.to_string())?;
    let serialize = |report: &Value| {
        serde_json::to_string(report)
            .map(|mut text| {
                text.push('\n');
                text
            })
            .map_err(|e| e.to_string())
    };
    let mut text = serialize(&report)?;
    if scope.is_some() {
        let bound = req.observations["execution_units"]["collection_limits"]["report_bytes"]
            .as_u64()
            .ok_or("full report bound")?;
        if report_transport_bytes(&report, text.len() as u64)? > bound {
            compact_scoped_report(&mut report)?;
            text = serialize(&report)?;
            let metadata = text.len() as u64;
            check_report_bound(&report, &judges, metadata, bound)?;
        }
    }
    // This exact destination was admitted before execution. Observe current
    // path failures only after retaining the completed result below.
    let path = root.join(&publication_path);
    let mut publication_failures = Vec::new();
    let mut publish = |path: &Path| match if path == retained_report {
        fs::write(path, &text)
    } else {
        crate::retained_artifacts::retention::replace_report(path, text.as_bytes())
    } {
        Ok(()) => true,
        Err(error) => {
            publication_failures.push(
                crate::process_error::Failure::wrap(
                    "E_FULL_REPORT_PUBLISH",
                    "full report publication failed",
                    crate::process_error::NativeIoError::new(error),
                )
                .at("path", path.to_string_lossy().into_owned())
                .at("phase", "write"),
            );
            false
        }
    };
    if let Some(publication) = &retained_publication {
        publication.check_length(text.len() as u64)?;
    }
    let retained_written = publish(&retained_report);
    if retained_written {
        if let Some(publication) = retained_publication {
            publication.complete(value!({"status":report["status"],"request_id":req.request_id,"exit_code":status.exit_code()}))?;
        }
        if handoff_error.is_none() {
            handoff_error = crate::retained_artifacts::retention::reference_report_held(
                root,
                &publication_path,
                &report_path,
                &originals,
                pending_native.as_deref(),
            )
            .err();
        }
    }
    let settle = || {
        crate::retained_artifacts::retention::settle_report(root, &publication_path, &report_path)?;
        if let Some(inventory) = crate::retained_artifacts::retention::Inventory::adopted(root)? {
            if status.exit_code() == 0 && report["preparation"]["request"]["source"] == "local" {
                for receipt in &receipts {
                    inventory.settle_local_acquisition(receipt)?;
                }
            }
            inventory.reference_paths(&recovery_root, &[])?;
        }
        Ok::<_, String>(())
    };
    let (current_written, handoff_error) = publish_slot(
        retained_written,
        handoff_error,
        || publish(&path),
        || settle().err(),
    );
    if let Some(error) = handoff_error {
        publication_failures.push(
            crate::process_error::Failure::wrap(
                "E_FULL_REPORT_HANDOFF",
                "full report publication handoff failed",
                crate::process_error::NativeIoError::new(std::io::Error::other(error)),
            )
            .at("path", publication_path),
        );
    }
    if !publication_failures.is_empty() {
        let original = report["judges"]
            .as_array()
            .into_iter()
            .flatten()
            .find_map(|row| row.get("transport_diagnostic"))
            .map(|value| serde_json::from_value::<wire::TransportDiagnostic>(value.clone()))
            .transpose()
            .map_err(|e| e.to_string())?;
        let mut failure = match original {
            Some(original) => crate::process_error::Failure::wrap(
                "E_FULL_REPORT_EVIDENCE",
                "full report publication failed after judge failure",
                crate::process_error::ReceivedError::from(original.error),
            ),
            None => publication_failures.remove(0),
        };
        for error in publication_failures {
            failure = failure.with_related("report_publication", error);
        }
        // Only this failure response consumes the receipts. Both writes
        // use the same bytes, including the terminating newline.
        let mut published = Vec::new();
        let mut recovery = Value::Null;
        if retained_written || current_written {
            let digest = sha256(text.as_bytes());
            let receipt = |path: &Path| value!({"path":path,"sha256":digest,"length":text.len()});
            if retained_written {
                published.push(receipt(&retained_report));
                recovery = value!({"operation":"recover-report",
                    "report":{"path":report_path,"sha256":digest}});
            }
            if current_written {
                published.push(receipt(&path));
            }
        }
        return Err(format!(
            "E_REPORT_EVIDENCE: {}",
            value!({
                "schema":"chrono-full-report-publication-failure/v1",
                "error":failure.record(),"report":report,"published":published,
                "recovery":recovery,
            })
        ));
    }
    Ok((status.exit_code() as u8, text))
}
