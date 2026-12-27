//! Admission and framing of Git objects read through the bound transport.
#[cfg(verus_keep_ghost)]
use super::identifiers;
#[cfg(not(verus_keep_ghost))]
use crate::verified_identifiers as identifiers;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

verus! {
pub(crate) struct BlobObject {
    pub(crate) oid: String,
    pub(crate) length: usize,
}

pub(crate) fn immutable_limit(limit: usize) -> (out: Result<(), &'static str>)
    ensures out.is_ok() == (1 <= limit <= 67108864),
        out is Err ==> out->Err_0@ == "invalid immutable input limit"@,
{
    if limit == 0 || limit > 64 * 1024 * 1024 {
        Err("invalid immutable input limit")
    } else { Ok(()) }
}

/// The native decoder distinguishes malformed UTF-8 from a missing final LF.
pub(crate) fn immutable_fields<'a>(decoded: Option<Option<Vec<&'a str>>>, width: usize)
    -> (out: Result<(&'a str, &'a str), &'static str>)
    ensures match decoded {
        None => out == Err::<(&str,&str),&str>("invalid immutable input metadata"),
        Some(None) => out == Err::<(&str,&str),&str>("missing immutable input metadata terminator"),
        Some(Some(fields)) => if fields.len() != 3 || fields@[1]@ != "blob"@
                || fields@[0].spec_bytes().len() != width {
            out == Err::<(&str,&str),&str>("expected exact immutable blob metadata")
        } else if !identifiers::oid(fields@[0].spec_bytes()) {
            out == Err::<(&str,&str),&str>("expected full nonzero lowercase commit OID")
        } else { out == Ok::<(&str,&str),&str>((fields@[0],fields@[2])) },
    },
{
    let fields = match decoded {
        None => return Err("invalid immutable input metadata"),
        Some(None) => return Err("missing immutable input metadata terminator"),
        Some(Some(f)) => f,
    };
    if fields.len() != 3 || fields[1] != "blob" || fields[0].as_bytes().len() != width {
        return Err("expected exact immutable blob metadata");
    }
    if !identifiers::valid_oid(fields[0].as_bytes()) {
        return Err("expected full nonzero lowercase commit OID");
    }
    Ok((fields[0],fields[2]))
}

/// Reject before transport. An empty object still needs a byte to detect excess output.
pub(crate) fn read_immutable<T,F,E>(text: &str, parsed: Option<(usize,String)>, limit: usize,
    oversized: E, read: F) -> (out: Result<T,String>)
    where F: FnOnce(usize,usize) -> Result<T,String>, E: FnOnce(usize) -> String,
    requires match parsed {
        Some((n,canonical)) if canonical@ == text@ => if n > limit { oversized.requires((n,)) }
            else { read.requires((n,if n == 0 { 1usize } else { n })) },
        _ => true,
    },
    ensures match parsed {
        None => out is Err && out->Err_0@ == "invalid immutable input length"@,
        Some((n,canonical)) => if canonical@ != text@ {
            out is Err && out->Err_0@ == "noncanonical immutable input length"@
        } else if n > limit {
            out is Err && oversized.ensures((n,),out->Err_0)
        } else { read.ensures((n,if n == 0 { 1usize } else { n }),out) },
    },
{
    let (length,canonical) = match parsed {
        None => return Err("invalid immutable input length".to_string()),
        Some(pair) => pair,
    };
    if canonical.as_str() != text {
        return Err("noncanonical immutable input length".to_string());
    }
    if length > limit { return Err(oversized(length)); }
    read(length, if length == 0 { 1 } else { length })
}

pub(crate) fn immutable_bytes(bytes: Vec<u8>, matched: bool) -> (out: Result<Vec<u8>, &'static str>)
    ensures if matched { out == Ok::<Vec<u8>,&str>(bytes) }
        else { out == Err::<Vec<u8>,&str>("immutable input bytes differ from object metadata") },
{
    if matched { Ok(bytes) } else { Err("immutable input bytes differ from object metadata") }
}

pub(crate) fn commit_response(bytes: &[u8], commit: &[u8], missing: &[u8])
    -> (out: Result<bool,&'static str>)
    ensures if bytes@ == commit@ { out == Ok::<bool,&str>(true) }
        else if bytes@ == missing@ { out == Ok::<bool,&str>(false) }
        else { out == Err::<bool,&str>("expected exact commit or missing object response") },
{
    if identifiers::equal_bytes(bytes,commit) { Ok(true) }
    else if identifiers::equal_bytes(bytes,missing) { Ok(false) }
    else { Err("expected exact commit or missing object response") }
}

pub(crate) fn snapshot_allocation(length: usize, limit: usize, oid: &str, expected: &str,
    remaining: u64, inline: usize) -> (out: Result<(u64,Option<usize>),&'static str>)
    ensures if length > limit {
        out == Err::<(u64,Option<usize>),&str>("snapshot blob exceeds registered Git output limit")
    } else if oid@ != expected@ {
        out == Err::<(u64,Option<usize>),&str>("snapshot object metadata differs from fixed tree")
    } else if length > remaining {
        out == Err::<(u64,Option<usize>),&str>("snapshot output byte capacity exceeded before writing")
    } else {
        out is Ok && out->Ok_0.0 + length == remaining
            && (out->Ok_0.1 is Some) == (length <= inline)
            && (out->Ok_0.1 is Some ==> out->Ok_0.1->Some_0 + length == inline)
    },
{
    if length > limit { return Err("snapshot blob exceeds registered Git output limit"); }
    if !identifiers::equal_text(oid, expected) {
        return Err("snapshot object metadata differs from fixed tree");
    }
    if length as u64 > remaining {
        return Err("snapshot output byte capacity exceeded before writing");
    }
    Ok((remaining - length as u64, inline.checked_sub(length)))
}

/// A checked frame includes the exact metadata row and a trailing LF.
pub(crate) fn next_total(used: usize, header: usize, length: usize, limit: usize)
    -> (out: Option<usize>)
    ensures (out is Some) == (used + header + length + 1 <= limit),
        out is Some ==> out->Some_0 == used + header + length + 1,
{
    let space = match limit.checked_sub(used) { None => return None, Some(n) => n };
    if header >= space || length >= space - header { return None; }
    Some(used + header + length + 1)
}

/// Each parsed header length includes its LF. A frame also ends with a payload LF.
pub(crate) open spec fn batch_bytes(objects: Seq<(BlobObject,usize)>, first: int, end: int) -> int
    decreases end - first,
{
    if end <= first { 0 } else {
        batch_bytes(objects,first,end-1) + objects[end-1].1 + objects[end-1].0.length + 1
    }
}

/// Use the longest consecutive batch that fits. With fewer than two frames,
/// read just the first object via show, even when its frame alone is too large.
pub(crate) fn registry_group(objects: &[(BlobObject,usize)], first: usize, limit: usize)
    -> (out: (usize,bool))
    requires first < objects.len(),
    ensures first < out.0 <= objects.len(),
        out.1 == (out.0 == first + 1),
        !out.1 ==> batch_bytes(objects@,first as int,out.0 as int) <= limit,
        out.0 < objects.len() ==> batch_bytes(objects@,first as int,out.0 + 1) > limit,
{
    let mut end = first;
    let mut used = 0usize;
    while end < objects.len()
        invariant first < objects.len(), first <= end <= objects.len(), used <= limit,
            used == batch_bytes(objects@,first as int,end as int),
        decreases objects.len() - end,
    {
        let (object, header) = &objects[end];
        assert(batch_bytes(objects@,first as int,end + 1) == used + *header + object.length + 1);
        match next_total(used, *header, object.length, limit) {
            Some(total) => used = total,
            None => {
                if end == first {
                    if first + 1 < objects.len() {
                        assert(batch_bytes(objects@,first as int,first + 2)
                            > batch_bytes(objects@,first as int,first + 1));
                    }
                    return (first + 1, true);
                }
                return (end, end == first + 1);
            },
        }
        end += 1;
    }
    (end, end == first + 1)
}

pub(crate) open spec fn frame_bounds(stream:Seq<u8>, offset:usize, header:Seq<u8>, length:usize)
    -> Result<(usize,usize),&'static str>
{
    let start = offset + header.len();
    let stop = start + length;
    if start > stream.len() || stream.subrange(offset as int,start) != header {
        Err("batch blob header mismatch")
    } else if stop > usize::MAX {
        Err("batch blob length overflow")
    } else if stop > stream.len() {
        Err("truncated batch blob")
    } else if stop == stream.len() || stream[stop] != 10 {
        Err("batch blob bytes/terminator mismatch")
    } else { Ok((start as usize,stop as usize)) }
}

pub(crate) fn batch_payload<'a>(stream: &'a [u8], offset: usize, header: &[u8], length: usize)
    -> (out: Result<(usize,usize,&'a [u8]),&'static str>)
    ensures match frame_bounds(stream@,offset,header@,length) {
        Err(e) => out == Err::<(usize,usize,&[u8]),&str>(e),
        Ok((start,stop)) => out is Ok && out->Ok_0.0 == start && out->Ok_0.1 == stop
            && out->Ok_0.2@ == stream@.subrange(start as int,stop as int)
            && offset <= start <= stop < stream.len(),
    },
{
    if offset > stream.len() || header.len() > stream.len() - offset {
        return Err("batch blob header mismatch");
    }
    let (_, rest) = stream.split_at(offset);
    let (actual, tail) = rest.split_at(header.len());
    let start = offset + header.len();
    assert(actual@ =~= stream@.subrange(offset as int,start as int));
    if !identifiers::equal_bytes(actual, header) { return Err("batch blob header mismatch"); }
    let stop = match start.checked_add(length) {
        None => return Err("batch blob length overflow"), Some(n) => n,
    };
    if stop > stream.len() { return Err("truncated batch blob"); }
    if stop == stream.len() || stream[stop] != 10 {
        return Err("batch blob bytes/terminator mismatch");
    }
    let (bytes, _) = tail.split_at(length);
    assert(bytes@ =~= stream@.subrange(start as int,stop as int));
    Ok((start,stop,bytes))
}

/// The decoder supplies UTF-8 lines without their final LF. Each line
/// therefore has room for the terminator in the original response.
#[verifier::prophetic]
pub(crate) open spec fn parsed_rows<'a, F: Fn(&'a str,usize)->Result<BlobObject,String>>(
    rows:Seq<&'a str>, width:usize, parse:F, objects:Seq<(BlobObject,usize)>,
) -> bool {
    objects.len() <= rows.len() && forall|i:int| 0 <= i < objects.len() ==>
        #[trigger] parse.ensures((rows[i],width),Ok::<BlobObject,String>(objects[i].0))
        && objects[i].1 == rows[i].spec_bytes().len() + 1
}

/// Validate the entire envelope before interpreting the first object.
/// The caller uses each original header length for the output budget.
pub(crate) fn registry_metadata<'a,F>(
    decoded:Option<Option<Vec<&'a str>>>, count:usize, width:usize, parse:F,
) -> (out:Result<Vec<(BlobObject,usize)>,String>)
    where F: Fn(&'a str,usize)->Result<BlobObject,String>,
    requires forall|i:int| decoded is Some && decoded.unwrap() is Some &&
        0 <= i < decoded.unwrap().unwrap().len() ==>
            parse.requires((#[trigger] decoded.unwrap().unwrap()@[i],width)) &&
            decoded.unwrap().unwrap()@[i].spec_bytes().len() < usize::MAX,
    ensures match decoded {
        None => out matches Err(e) && e@ == "non UTF-8 batch metadata"@,
        Some(None) => out matches Err(e) && e@ == "missing batch metadata terminator"@,
        Some(Some(rows)) => if rows.len() != count {
            out matches Err(e) && e@ == "batch metadata count mismatch"@
        } else {
            match out {
                Ok(objects) => objects.len() == count && parsed_rows(rows@,width,parse,objects@),
                Err(e) => exists|prior:Seq<(BlobObject,usize)>| prior.len() < count &&
                    #[trigger] parsed_rows(rows@,width,parse,prior) &&
                    parse.ensures((rows@[prior.len() as int],width),Err::<BlobObject,String>(e)),
            }
        },
    },
{
    let rows = match decoded {
        None => return Err("non UTF-8 batch metadata".to_string()),
        Some(None) => return Err("missing batch metadata terminator".to_string()),
        Some(Some(lines)) => lines,
    };
    if rows.len() != count {
        return Err("batch metadata count mismatch".to_string());
    }
    let mut objects = Vec::with_capacity(count);
    while objects.len() < count
        invariant decoded == Some(Some(rows)), rows.len() == count, parsed_rows(rows@,width,parse,objects@),
            forall|j:int| 0 <= j < count ==> parse.requires((#[trigger] rows@[j],width)) &&
                rows@[j].spec_bytes().len() < usize::MAX,
        decreases count - objects.len(),
    {
        let ghost prior = objects@;
        let line = rows[objects.len()];
        let parsed = parse(line,width);
        assert(parse.ensures((line,width),parsed));
        let object = match parsed {
            Err(e) => {
                assert(parsed_rows(rows@,width,parse,prior));
                return Err(e);
            }
            Ok(object) => object,
        };
        objects.push((object,line.as_bytes().len() + 1));
        assert forall|j:int| 0 <= j < objects.len() implies
            #[trigger] parse.ensures((rows@[j],width),Ok::<BlobObject,String>(objects@[j].0))
            && objects@[j].1 == rows@[j].spec_bytes().len() + 1 by {
            if j < prior.len() {
                assert(parse.ensures((rows@[j],width),Ok::<BlobObject,String>(prior[j].0)));
            }
        }
    }
    Ok(objects)
}

pub(crate) fn batch_request(count: usize, limit: usize) -> (batch: bool)
    ensures batch == (3 <= count && (count * 91 <= limit || limit == usize::MAX)),
{
    count >= 3 && count.saturating_mul(91) <= limit
}

/// Admit the commit and the ordered paths before any metadata request.
/// All existing Git object formats fit within 91 bytes per metadata line.
pub(crate) fn registry_inputs<P,M>(oid:&str, count:usize, limit:usize, paths:P, metadata:M)
    -> (out:Result<Option<Vec<(BlobObject,usize)>>,String>)
    where P:FnOnce()->Result<(),String>, M:FnOnce()->Result<Vec<(BlobObject,usize)>,String>,
    requires identifiers::oid(oid.spec_bytes()) ==> paths.requires(()),
        identifiers::oid(oid.spec_bytes()) && paths.ensures((),Ok::<(),String>(()))
            && 3 <= count && (count * 91 <= limit || limit == usize::MAX) ==> metadata.requires(()),
    ensures if !identifiers::oid(oid.spec_bytes()) {
        out matches Err(e) && e@ == "expected full nonzero lowercase commit OID"@
    } else {
        exists|r:Result<(),String>| #[trigger] paths.ensures((),r) && match r {
            Err(e) => out == Err::<Option<Vec<(BlobObject,usize)>>,String>(e),
            Ok(()) => if 3 <= count && (count * 91 <= limit || limit == usize::MAX) {
                match out {
                    Err(e) => metadata.ensures((),Err::<Vec<(BlobObject,usize)>,String>(e)),
                    Ok(Some(rows)) => metadata.ensures((),Ok::<_,String>(rows)),
                    Ok(None) => false,
                }
            } else { out == Ok::<_,String>(None) },
        }
    },
{
    identifiers::full_oid(oid)?;
    let admitted = paths();
    assert(paths.ensures((),admitted));
    admitted?;
    if !batch_request(count,limit) { return Ok(None); }
    let reply = metadata();
    assert(metadata.ensures((),reply));
    Ok(Some(reply?))
}

/// A missing metadata table selects one show per path. In batch mode
/// the first rejected frame bounds the next consecutive range.
pub(crate) open spec fn selected_group(
    objects:Option<&[(BlobObject,usize)]>, limit:usize, first:usize, end:usize, single:bool,
) -> bool {
    match objects {
        None => end == first + 1 && single,
        Some(m) => first < end <= m.len() && single == (end == first + 1)
            && (!single ==> batch_bytes(m@,first as int,end as int) <= limit)
            && (end < m.len() ==> batch_bytes(m@,first as int,end + 1) > limit),
    }
}

pub(crate) enum RegistryRead<'a> {
    Show(usize,Option<&'a BlobObject>),
    Batch(usize,usize,&'a [(BlobObject,usize)]),
}

pub(crate) open spec fn group_read<'a>(
    objects:Option<&'a [(BlobObject,usize)]>, first:usize, end:usize, single:bool,
) -> RegistryRead<'a> {
    match objects {
        None => RegistryRead::Show(first,None),
        Some(m) => if single { RegistryRead::Show(first,Some(&m@[first as int].0)) }
            else { RegistryRead::Batch(first,end,m) },
    }
}

#[verifier::prophetic]
pub(crate) open spec fn remaining_groups<'a,S,F:Fn(S,RegistryRead<'a>)->Result<S,String>>(
    objects:Option<&'a [(BlobObject,usize)]>, limit:usize, count:usize, first:usize,
    state:S, read:F, result:Result<S,String>,
) -> bool
    decreases count-first,
{
    if first >= count { result == Ok::<S,String>(state) }
    else {
        exists|end:usize,single:bool,reply:Result<S,String>|
            first < end <= count && #[trigger] selected_group(objects,limit,first,end,single)
            && #[trigger] read.ensures((state,group_read(objects,first,end,single)),reply)
            && match reply {
                Err(e) => result == Err::<S,String>(e),
                Ok(next) => remaining_groups(objects,limit,count,end,next,read,result),
            }
    }
}

/// Pass each group its predecessor's exact state. The first failing
/// callback terminates the read, without returning a partial prefix.
pub(crate) fn registry_groups<'a,S,F:Fn(S,RegistryRead<'a>)->Result<S,String>>(
    objects:Option<&'a [(BlobObject,usize)]>, limit:usize, count:usize, start:S, read:F,
) -> (out:Result<S,String>)
    requires objects is Some ==> objects.unwrap().len() == count,
        forall|s:S,r:RegistryRead<'a>| read.requires((s,r)),
    ensures remaining_groups(objects,limit,count,0,start,read,out),
{
    let mut first = 0usize;
    let mut state = start;
    while first < count
        invariant first <= count, objects is Some ==> objects.unwrap().len() == count,
            forall|s:S,r:RegistryRead<'a>| read.requires((s,r)),
            forall|res:Result<S,String>|
                #[trigger] remaining_groups(objects,limit,count,first,state,read,res)
                    ==> remaining_groups(objects,limit,count,0,start,read,res),
        decreases count-first,
    {
        let (end,single) = match objects {
            None => (first+1,true),
            Some(m) => registry_group(m,first,limit),
        };
        assert(selected_group(objects,limit,first,end,single));
        let request = match objects {
            None => RegistryRead::Show(first,None),
            Some(m) => if single { RegistryRead::Show(first,Some(&m[first].0)) }
                else { RegistryRead::Batch(first,end,m) },
        };
        assert(request == group_read(objects,first,end,single));
        let reply = read(state,request);
        assert(read.ensures((state,group_read(objects,first,end,single)),reply));
        let next = match reply {
            Err(e) => {
                assert(remaining_groups(objects,limit,count,first,state,read,Err(e)));
                return Err(e);
            },
            Ok(next) => next,
        };
        assert forall|res:Result<S,String>|
            #[trigger] remaining_groups(objects,limit,count,end,next,read,res)
            implies remaining_groups(objects,limit,count,0,start,read,res) by {
            assert(remaining_groups(objects,limit,count,first,state,read,res));
        }
        state = next;
        first = end;
    }
    assert(remaining_groups(objects,limit,count,first,state,read,Ok(state)));
    Ok(state)
}

/// A standalone show has no metadata. A show inside a batch must
/// agree with the exact object that caused the fallback.
pub(crate) fn checked_show<F:FnOnce(&BlobObject,&[u8])->bool,E:FnOnce(&str)->String>(
    expected:Option<&BlobObject>, reply:Result<(usize,Vec<u8>),String>, valid:F, error:E,
) -> (out:Result<(usize,Vec<u8>),String>)
    requires forall|m:&BlobObject,b:&[u8]| valid.requires((m,b)),
        error.requires(("blob bytes differ from batch metadata",)),
    ensures match reply {
        Err(e) => out == Err::<(usize,Vec<u8>),String>(e),
        Ok((process,bytes)) => match expected {
            None => out == reply,
            Some(m) => exists|b:&[u8],ok:bool| b@ == bytes@ && #[trigger] valid.ensures((m,b),ok)
                && if ok { out == reply }
                   else { out matches Err(e) && error.ensures(("blob bytes differ from batch metadata",),e) },
        }
    },
{
    let (process,bytes) = reply?;
    if let Some(m) = expected {
        let b = bytes.as_slice();
        let ok = valid(m,b);
        assert(valid.ensures((m,b),ok));
        if let Err(reason) = batch_content(ok,true) {
            return Err(error(reason));
        }
    }
    Ok((process,bytes))
}

/// A frame may supply a receipt only after both the framing and content check.
pub(crate) fn checked_frame<'a,F>(stream:&'a [u8], offset:usize, header:&[u8], length:usize, valid:F)
    -> (out:Result<(usize,usize),&'static str>)
    where F:FnOnce(&'a [u8])->bool,
    requires forall|bytes:&'a [u8]| #[trigger] valid.requires((bytes,)),
    ensures match frame_bounds(stream@,offset,header@,length) {
        Err(e) => out == Err::<(usize,usize),&str>(e),
        Ok((start,stop)) =>
            exists|bytes:&'a [u8], ok:bool| #[trigger] valid.ensures((bytes,),ok) &&
                bytes@ == stream@.subrange(start as int,stop as int) && (if ok {
                    out == Ok::<_,&str>((start,stop))
                } else { out == Err::<(usize,usize),&str>("batch blob bytes/terminator mismatch") }),
    },
    out is Ok ==> offset <= out->Ok_0.0 <= out->Ok_0.1 < stream.len(),
{
    let (start,stop,bytes) = batch_payload(stream,offset,header,length)?;
    let ok = valid(bytes);
    assert(valid.ensures((bytes,),ok));
    batch_content(ok,false)?;
    Ok((start,stop))
}

pub(crate) fn batch_content(matched: bool, single: bool) -> (out: Result<(), &'static str>)
    ensures if matched { out == Ok::<(),&str>(()) }
        else if single { out == Err::<(),&str>("blob bytes differ from batch metadata") }
        else { out == Err::<(),&str>("batch blob bytes/terminator mismatch") },
{
    if matched { Ok(()) }
    else if single { Err("blob bytes differ from batch metadata") }
    else { Err("batch blob bytes/terminator mismatch") }
}

pub(crate) fn retained_frame(payload: &[u8], length: usize)
    -> (out: Result<(&[u8],&[u8]),&'static str>)
    ensures if length > payload.len() {
        out == Err::<(&[u8],&[u8]),&str>("incomplete batch blob")
    } else if length == payload.len() || payload@[length as int] != 10 {
        out == Err::<(&[u8],&[u8]),&str>("invalid batch delimiter")
    } else {
        out is Ok && out->Ok_0.0@ == payload@.take(length as int)
            && out->Ok_0.1@ == payload@.skip(length + 1)
            && out->Ok_0.1.len() < payload.len()
    },
{
    if length > payload.len() { return Err("incomplete batch blob"); }
    if length == payload.len() || payload[length] != 10 { return Err("invalid batch delimiter"); }
    let (data,_) = payload.split_at(length);
    let (_,rest) = payload.split_at(length + 1);
    Ok((data,rest))
}

pub(crate) fn retain_object<'a,F>(wanted: &str, oid: &str, previous: Option<&'a [u8]>, data: &'a [u8],
    matches: F) -> (out: Result<Option<&'a [u8]>,&'static str>)
    where F: FnOnce(&'a [u8]) -> bool,
    requires wanted@ == oid@ ==> matches.requires((data,)),
    ensures if wanted@ != oid@ { out == Ok::<Option<&[u8]>,&str>(previous) }
        else { (out == Ok::<Option<&[u8]>,&str>(Some(data)) && matches.ensures((data,),true))
            || (out == Err::<Option<&[u8]>,&str>("registry blob differs from fixed Git tree")
                && matches.ensures((data,),false)) },
{
    if !identifiers::equal_text(wanted,oid) { return Ok(previous); }
    if !matches(data) { return Err("registry blob differs from fixed Git tree"); }
    Ok(Some(data))
}

pub(crate) fn retained_result<'a>(input: &str, expected: &str, found: Option<&'a [u8]>)
    -> (out: Result<Option<&'a [u8]>,&'static str>)
    ensures if input@ == expected@ { out == Ok::<Option<&[u8]>,&str>(found) }
        else { out == Err::<Option<&[u8]>,&str>("registry batch differs from recorded Git input") },
{
    if identifiers::equal_text(input,expected) { Ok(found) }
    else { Err("registry batch differs from recorded Git input") }
}
pub(crate) open spec fn parsed_header(value: Result<BlobObject, String>)
    -> Result<(Seq<char>, usize), Seq<char>>
{
    match value { Ok(o) => Ok((o.oid@, o.length)), Err(e) => Err(e@) }
}

pub(crate) open spec fn retained_bytes(value: Option<&[u8]>) -> Option<Seq<u8>> {
    match value { Some(data) => Some(data@), None => None }
}

pub(crate) open spec fn retained_view(value: Result<Option<&[u8]>, String>)
    -> Result<Option<Seq<u8>>, Seq<char>>
{
    match value { Ok(hit) => Ok(retained_bytes(hit)), Err(e) => Err(e@) }
}

/// A matching object is provisional until the remaining frames have been
/// checked and all object names, including duplicates, bind the original stdin.
pub(crate) open spec fn batch_record(
    raw: Seq<u8>, wanted: Seq<char>, width: usize, expected: Seq<char>,
    input: Seq<char>, hit: Option<Seq<u8>>,
    parse: spec_fn(Seq<u8>, usize) -> Result<(Seq<char>, usize), Seq<char>>,
    valid: spec_fn(Seq<char>, usize, Seq<u8>) -> bool,
    digest: spec_fn(Seq<char>) -> Seq<char>,
) -> Result<Option<Seq<u8>>, Seq<char>>
    decreases raw.len(),
{
    let end = identifiers::header_line_end(raw);
    if raw.len() == 0 {
        if digest(input) == expected { Ok(hit) }
        else { Err("registry batch differs from recorded Git input"@) }
    } else if end < 0 || end >= raw.len() {
        Err("incomplete batch header"@)
    } else {
        match parse(raw.take(end), width) {
            Err(error) => Err(error),
            Ok((id, size)) => {
                let payload = raw.skip(end + 1);
                if size > payload.len() {
                    Err("incomplete batch blob"@)
                } else if size == payload.len() || payload[size as int] != 10 {
                    Err("invalid batch delimiter"@)
                } else {
                    let bytes = payload.take(size as int);
                    if id == wanted && !valid(id, size, bytes) {
                        Err("registry blob differs from fixed Git tree"@)
                    } else {
                        batch_record(payload.skip(size + 1), wanted, width, expected,
                            input + id + seq!['\n'], if id == wanted { Some(bytes) } else { hit },
                            parse, valid, digest)
                    }
                }
            },
        }
    }
}

fn header_end(raw: &[u8]) -> (end: usize)
    ensures end <= raw.len(), end == identifiers::header_line_end(raw@),
{
    let mut end = 0;
    while end < raw.len() && raw[end] != 10
        invariant end <= raw.len(), forall|i: int| 0 <= i < end ==> raw@[i] != 10,
        decreases raw.len() - end,
    { end += 1; }
    proof { identifiers::header_line_end_is(raw@, end as int); }
    end
}

pub(crate) fn read_recorded_batch<'a,P,V,D>(
    raw: &'a [u8], wanted: &str, expected: &str, parse: P, valid: V, digest: D,
    #[cfg(verus_keep_ghost)] Ghost(decode): Ghost<spec_fn(Seq<u8>, usize) -> Result<(Seq<char>, usize), Seq<char>>>,
    #[cfg(verus_keep_ghost)] Ghost(check): Ghost<spec_fn(Seq<char>, usize, Seq<u8>) -> bool>,
    #[cfg(verus_keep_ghost)] Ghost(hash): Ghost<spec_fn(Seq<char>) -> Seq<char>>,
) -> (out: Result<Option<&'a [u8]>, String>)
    where P: Fn(&[u8], usize) -> Result<BlobObject, String>,
          V: Fn(&BlobObject, &[u8]) -> bool,
          D: Fn(&str) -> String,
    requires
        forall|h: &[u8], w: usize| #[trigger] parse.requires((h,w)),
        forall|h: &[u8], w: usize, r: Result<BlobObject, String>| #[trigger] parse.ensures((h,w),r)
            ==> parsed_header(r) == decode(h@,w),
        forall|o: &BlobObject, data: &[u8]| #[trigger] valid.requires((o,data)),
        forall|o: &BlobObject, data: &[u8], b: bool| #[trigger] valid.ensures((o,data),b)
            ==> b == check(o.oid@,o.length,data@),
        forall|s: &str| #[trigger] digest.requires((s,)),
        forall|s: &str, d: String| #[trigger] digest.ensures((s,),d) ==> d@ == hash(s@),
    ensures retained_view(out) == batch_record(raw@, wanted@, wanted.spec_bytes().len() as usize,
        expected@, Seq::empty(), None, decode, check, hash),
{
    let width = wanted.as_bytes().len();
    let mut input = String::new();
    let mut found = None;
    let mut stream = raw;
    let ghost answer = batch_record(raw@, wanted@, width, expected@, Seq::empty(), None,
        decode, check, hash);
    loop
        invariant
            width == wanted.spec_bytes().len(),
            answer == batch_record(raw@, wanted@, width, expected@, Seq::empty(), None, decode, check, hash),
            answer == batch_record(stream@, wanted@, width, expected@, input@,
                retained_bytes(found), decode, check, hash),
            forall|h: &[u8], w: usize| #[trigger] parse.requires((h,w)),
            forall|h: &[u8], w: usize, r: Result<BlobObject, String>| #[trigger] parse.ensures((h,w),r)
                ==> parsed_header(r) == decode(h@,w),
            forall|o: &BlobObject, data: &[u8]| #[trigger] valid.requires((o,data)),
            forall|o: &BlobObject, data: &[u8], b: bool| #[trigger] valid.ensures((o,data),b)
                ==> b == check(o.oid@,o.length,data@),
            forall|s: &str| #[trigger] digest.requires((s,)),
            forall|s: &str, d: String| #[trigger] digest.ensures((s,),d) ==> d@ == hash(s@),
        decreases stream.len(),
    {
        proof { reveal_with_fuel(batch_record, 1); }
        if stream.is_empty() {
            let actual = digest(input.as_str());
            assert(actual@ == hash(input@));
            return match retained_result(actual.as_str(), expected, found) {
                Ok(value) => Ok(value),
                Err(e) => Err(e.to_string()),
            };
        }
        let end = header_end(stream);
        if end == stream.len() { return Err("incomplete batch header".to_string()); }
        let (header, _) = stream.split_at(end);
        let parsed = parse(header, width);
        assert(parsed_header(parsed) == decode(header@,width));
        let object = match parsed { Ok(o) => o, Err(e) => return Err(e) };
        let (_, payload) = stream.split_at(end + 1);
        let (data, rest) = match retained_frame(payload, object.length) {
            Ok(pair) => pair,
            Err(e) => return Err(e.to_string()),
        };
        let ghost old_input = input@;
        let ghost old_hit = found;
        input.push_str(object.oid.as_str());
        input.push_str("\n");
        proof { reveal_strlit("\n"); }
        let matches = |bytes: &'a [u8]| -> (b: bool)
            ensures b == check(object.oid@,object.length,bytes@),
        { valid(&object, bytes) };
        found = match retain_object(wanted, object.oid.as_str(), found, data, matches) {
            Ok(hit) => hit,
            Err(e) => return Err(e.to_string()),
        };
        assert(input@ =~= old_input + object.oid@ + seq!['\n']);
        assert(retained_bytes(found) == if object.oid@ == wanted@ { Some(data@) } else { retained_bytes(old_hit) });
        assert(object.oid@ == wanted@ ==> check(object.oid@, object.length, data@));
        assert(answer == batch_record(rest@, wanted@, width, expected@, input@, retained_bytes(found), decode, check, hash));
        stream = rest;
    }
}

pub(crate) fn batch_object<'a,F>(width: usize, oid: Option<&str>, kind: Option<&str>,
    size: Option<&'a str>, extra: bool, parse: F) -> (out: Result<BlobObject,String>)
    where F: FnOnce(&'a str) -> Option<(usize,String)>,
    requires size is Some ==> parse.requires((size->Some_0,)),
    ensures match oid {
        None => out is Err && out->Err_0@ == "missing batch object"@,
        Some(id) => if id.spec_bytes().len() != width || !(kind matches Some(k) && k@ == "blob"@) {
            out is Err && out->Err_0@ == "expected exact blob metadata"@
        } else if !identifiers::oid(id.spec_bytes()) {
            out is Err && out->Err_0@ == "expected full nonzero lowercase commit OID"@
        } else {
            match size {
                None => out is Err && out->Err_0@ == "missing batch size"@,
                Some(s) => exists|p: Option<(usize,String)>| #[trigger] parse.ensures((s,),p)
                    && match p {
                        None => out is Err && out->Err_0@ == "invalid blob length"@,
                        Some((n,text)) => if extra || text@ != s@ {
                            out is Err && out->Err_0@ == "noncanonical blob metadata"@
                        } else { out is Ok && out->Ok_0.oid@ == id@ && out->Ok_0.length == n },
                    },
            }
        },
    },
{
    let id = match oid { None => return Err("missing batch object".to_string()), Some(s) => s };
    if let Err(e) = identifiers::batch_blob_id(id, width, kind) { return Err(e); }
    match identifiers::batch_blob_size(size,extra,parse) {
        Ok(length) => Ok(BlobObject { oid: id.to_string(), length }),
        Err(e) => Err(e),
    }
}

pub(crate) fn bound_read<T,L,B>(bound: bool, legacy: L, observed: B) -> (out: T)
    where L: FnOnce() -> T, B: FnOnce() -> T,
    requires if bound { observed.requires(()) } else { legacy.requires(()) },
    ensures if bound { observed.ensures((),out) } else { legacy.ensures((),out) },
{
    if bound { observed() } else { legacy() }
}

pub(crate) fn registry_path<'a>(entry: &str, selection: Option<(&str,&'a str)>)
    -> (out: Option<&'a str>)
    ensures match selection {
        None => out is None,
        Some((path,target)) => if entry@ == path@ { out == Some(target) } else { out is None },
    },
{
    match selection {
        Some((path,target)) if identifiers::equal_text(entry,path) => Some(target),
        _ => None,
    }
}
}

#[cfg(not(verus_keep_ghost))]
impl BlobObject {
    // verus-boundary a15756f494459cf6adc2480bf0672266d884d338e3104884fa59567eca41c8db Split native header fields and provide decimal conversion to batch_object.
    pub(crate) fn parse(header: &str, oid_length: usize) -> Result<Self, String> {
        let mut fields = header.split(' ');
        batch_object(
            oid_length,
            fields.next(),
            fields.next(),
            fields.next(),
            fields.next().is_some(),
            |s| s.parse::<usize>().ok().map(|n| (n, n.to_string())),
        )
    }
    // verus-boundary eaac1371356c0509447446609fb35b91096470a803f16868c1b1cb9c8f5a18e7 Render the Git batch header with native decimal formatting.
    pub(crate) fn header(&self) -> String {
        format!("{} blob {}\n", self.oid, self.length)
    }
    // verus-boundary e05a517ccab2944e5516ede27445ebfd4114c93470c08220e0cd8dd830fc105c Supply native SHA-1 and SHA-256 implementations to git_blob_matches.
    pub(crate) fn matches(&self, bytes: &[u8]) -> bool {
        crate::verified_status::git_blob_matches(
            &self.oid,
            self.length,
            bytes,
            |length, bytes| {
                let header = format!("blob {length}\0");
                use sha1::Digest;
                let mut hash = sha1::Sha1::new();
                hash.update(header.as_bytes());
                hash.update(bytes);
                crate::checkout::object_id_text(&hash.finalize())
            },
            |length, bytes| {
                let header = format!("blob {length}\0");
                use sha2::Digest;
                let mut hash = sha2::Sha256::new();
                hash.update(header.as_bytes());
                hash.update(bytes);
                crate::checkout::object_id_text(&hash.finalize())
            },
        )
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary c9bd3e1db87b044a6dae40d0984624efa79bd228824f0ec0559bfd23d048b68c Adapt the borrowed object name and bytes to BlobObject::matches.
pub(crate) fn matches_blob_oid(oid: &str, bytes: &[u8]) -> bool {
    BlobObject {
        oid: oid.into(),
        length: bytes.len(),
    }
    .matches(bytes)
}

/// Read one explicitly declared immutable input. Metadata remains diagnostic
/// traffic; only the object's exact stdout receives the declared data bound.
/// Both original processes are retained by the caller, including failures.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 1762396d559612b277d4ee504f5fae5450b5fa0cbbd0545b55f1d1c05ea591ba Supply Git transport, UTF-8 fields and decimal conversion to immutable_limit, immutable_fields, read_immutable and immutable_bytes.
pub fn acquire_immutable_input(
    oid: &str,
    path: &str,
    limit: usize,
    mut git: impl FnMut(&[&str], &[u8], Option<usize>) -> Result<Vec<u8>, String>,
) -> Result<Vec<u8>, String> {
    identifiers::full_oid(oid)?;
    crate::relative_path(path)?;
    immutable_limit(limit)?;
    let query = format!("{oid}:{path}\0");
    let metadata = git(&["cat-file", "--batch-check", "-z"], query.as_bytes(), None)?;
    let decoded = std::str::from_utf8(&metadata)
        .ok()
        .map(|text| text.strip_suffix('\n').map(|row| row.split(' ').collect()));
    let (id, size) = immutable_fields(decoded, oid.len())?;
    read_immutable(
        size,
        size.parse::<usize>().ok().map(|n| (n, n.to_string())),
        limit,
        |length| format!("immutable input {path} has {length} bytes; declared limit is {limit}"),
        |length, bound| {
            let object = BlobObject {
                oid: id.into(),
                length,
            };
            let bytes = git(&["cat-file", "blob", &object.oid], &[], Some(bound))?;
            let matched = object.matches(&bytes);
            Ok(immutable_bytes(bytes, matched)?)
        },
    )
}
