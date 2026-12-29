//! The installed diagnostics producer owns policy, formatting, and rolling files.
//! Runner retains its actual output handles and any native errors returned by them.
#[cfg(verus_keep_ghost)]
use super::identifiers;
#[cfg(not(verus_keep_ghost))]
use crate::verified_identifiers as identifiers;
use std::collections::VecDeque;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
#[cfg_attr(not(verus_keep_ghost), derive(Deserialize), serde(rename_all = "snake_case"))]
pub(crate) enum Reply<T> {
    Ready,
    Accepted,
    Write(String),
    Flush,
    Finished(T),
}

/// Preserve the owner's list or wrap the transport error once before draining
/// the still-unmatched native objects.
pub(crate) fn trace_errors<T,E,F>(result:Result<Vec<T>,E>, wrap:F) -> (out:Vec<T>)
    where F:FnOnce(E) -> T,
    requires result is Err ==> wrap.requires((result->Err_0,)),
    ensures match result {
        Ok(records) => out@ == records@,
        Err(e) => out@.len() == 1 && wrap.ensures((e,),out@[0]),
    },
{
    match result {
        Ok(records) => records,
        Err(e) => {
            let mut errors = Vec::new();
            errors.push(wrap(e));
            errors
        }
    }
}

pub(crate) fn append_writer_errors<T,E,F>(
    errors:&mut Vec<T>, originals:&mut VecDeque<E>, wrap:F,
)
    where F:Fn(E) -> T,
    requires forall|e:E| wrap.requires((e,)),
    ensures final(originals)@.len() == 0,
        final(errors)@.len() == old(errors)@.len() + old(originals)@.len(),
        final(errors)@.take(old(errors)@.len() as int) == old(errors)@,
        forall|i:int| 0 <= i < old(originals)@.len() ==>
            wrap.ensures((#[trigger] old(originals)@[i],),final(errors)@[old(errors)@.len()+i]),
{
    let ghost offset = errors@.len() as int;
    let ghost all = originals@;
    while originals.len() != 0
        invariant
            forall|e:E| wrap.requires((e,)),
            offset == old(errors)@.len(), 0 <= offset <= errors@.len(), all == old(originals)@,
            errors@.len() + originals@.len() == offset + all.len(),
            originals@.len() <= all.len(),
            originals@ == all.skip(errors@.len() - offset),
            errors@.take(offset) == old(errors)@,
            forall|i:int| 0 <= i < errors@.len() - offset ==>
                wrap.ensures((#[trigger] all[i],),errors@[offset+i]),
        decreases originals@.len(),
    {
        let ghost i = errors@.len() - offset;
        let error = originals.pop_front().unwrap();
        let next = wrap(error);
        assert(wrap.ensures((all[i],),next));
        errors.push(next);
        assert(originals@ =~= all.skip(i+1));
        assert(errors@.take(offset) =~= old(errors)@);
    }
}

/// The next read is permitted only after acknowledging the exact sink result.
/// Control replies return to the caller without touching the sink.
pub(crate) fn trace_step<T,E,S,W,F,A>(reply:Reply<T>, sink:S, write:W, flush:F, ack:A)
    -> (out:Result<Option<Reply<T>>,E>)
    where W:FnOnce(S,String) -> Result<(),E>, F:FnOnce(S) -> Result<(),E>,
        A:FnOnce(Result<(),E>) -> Result<(),E>,
    requires match reply {
        Reply::Write(bytes) => write.requires((sink,bytes)),
        Reply::Flush => flush.requires((sink,)),
        _ => true,
    },
        forall|r:Result<(),E>| ack.requires((r,)),
    ensures match reply {
        Reply::Write(_) | Reply::Flush => exists|r:Result<(),E>,sent:Result<(),E>|
            (match reply {
                Reply::Write(bytes) => write.ensures((sink,bytes),r),
                _ => flush.ensures((sink,),r),
            }) && #[trigger] ack.ensures((r,),sent)
                && match sent {Ok(()) => out == Ok::<Option<Reply<T>>,E>(None), Err(e) => out == Err::<Option<Reply<T>>,E>(e)},
        _ => out == Ok::<Option<Reply<T>>,E>(Some(reply)),
    },
{
    let result = match reply {
        Reply::Write(bytes) => write(sink,bytes),
        Reply::Flush => flush(sink),
        control => return Ok(Some(control)),
    };
    let sent = ack(result);
    assert(ack.ensures((result,),sent));
    sent?;
    Ok(None)
}

/// A failed acknowledgment still leaves the original available to the caller.
pub(crate) fn retain_writer<E>(writers:&mut VecDeque<E>, error:E)
    ensures final(writers)@ == old(writers)@.push(error),
{
    writers.push_back(error);
}

/// Keep the native error before exposing its wire description to the sender.
pub(crate) fn writer_confirmation<E,T,D,P>(result:Result<(),E>, describe:D, preserve:P)
    -> (frame:Option<T>)
    where D:FnOnce(&E) -> T, P:FnOnce(E),
    requires result is Err ==> describe.requires((&result->Err_0,)) && preserve.requires((result->Err_0,)),
    ensures match result {
        Ok(()) => frame is None,
        Err(e) => frame is Some && describe.ensures((&e,),frame->Some_0) && preserve.ensures((e,),()),
    },
{
    match result {
        Ok(()) => None,
        Err(error) => {
            let description = describe(&error);
            preserve(error);
            Some(description)
        }
    }
}

pub(crate) fn start_trace<T,E,F>(reply:Result<Reply<T>,E>, invalid:F) -> (out:Result<Option<T>,E>)
    where F:FnOnce() -> E,
    requires match reply { Ok(Reply::Ready) | Ok(Reply::Finished(_)) | Err(_) => true, _ => invalid.requires(()) },
    ensures match reply {
        Err(e) => out == Err::<Option<T>,E>(e),
        Ok(Reply::Ready) => out == Ok::<Option<T>,E>(None),
        Ok(Reply::Finished(records)) => out == Ok::<Option<T>,E>(Some(records)),
        _ => out is Err && invalid.ensures((),out->Err_0),
    },
{
    match reply? {
        Reply::Ready => Ok(None),
        Reply::Finished(records) => Ok(Some(records)),
        _ => Err(invalid()),
    }
}

pub(crate) fn confirm_trace<T,E,F>(reply:Result<Reply<T>,E>, missing:F) -> (out:Result<(),E>)
    where F:FnOnce() -> E,
    requires match reply { Ok(Reply::Accepted) | Err(_) => true, _ => missing.requires(()) },
    ensures match reply {
        Err(e) => out == Err::<(),E>(e),
        Ok(Reply::Accepted) => out == Ok::<(),E>(()),
        _ => out is Err && missing.ensures((),out->Err_0),
    },
{
    match reply? {
        Reply::Accepted => Ok(()),
        _ => Err(missing()),
    }
}

pub(crate) fn finish_trace<T,E,F>(reply:Result<Reply<T>,E>, missing:F) -> (out:Result<T,E>)
    where F:FnOnce() -> E,
    requires match reply { Ok(Reply::Finished(_)) | Err(_) => true, _ => missing.requires(()) },
    ensures match reply {
        Err(e) => out == Err::<T,E>(e),
        Ok(Reply::Finished(records)) => out == Ok::<T,E>(records),
        _ => out is Err && missing.ensures((),out->Err_0),
    },
{
    match reply? {
        Reply::Finished(records) => Ok(records),
        _ => Err(missing()),
    }
}

/// Only format the native message after its record kind and optional errno match.
pub fn writer_record_matches<F>(
    code: &str, source: Option<(Option<i64>, &str)>, observed: Option<i64>, original: F,
) -> (paired: bool)
    where F: FnOnce() -> String,
    requires code@ == "E_LOG_IO"@ && source.is_some() && source.unwrap().0 == observed
        ==> original.requires(()),
    ensures match source {
        Some((reported, message)) => if code@ == "E_LOG_IO"@ && reported == observed {
            exists|text: String| #[trigger] original.ensures((), text) && paired == (message@ == text@)
        } else { !paired },
        None => !paired,
    },
{
    if !identifiers::equal_text(code, "E_LOG_IO") { return false; }
    let (reported, message) = match source { Some(pair) => pair, None => return false };
    let same_number = match (reported, observed) {
        (Some(left), Some(right)) => left == right,
        (None, None) => true,
        _ => false,
    };
    same_number && identifiers::equal_text(message, original().as_str())
}

/// Consume exactly the matching head, leaving later native writer objects in order.
pub fn take_matching_front<T, F>(writers: &mut VecDeque<T>, matches: F) -> (original: Option<T>)
    where F: FnOnce(&T) -> bool,
    requires forall|v: &T| matches.requires((v,)),
    ensures if old(writers)@.len() == 0 {
        original.is_none() && final(writers)@ == old(writers)@
    } else {
        exists|matched: bool| #[trigger] matches.ensures((&old(writers)@[0],), matched) &&
            if matched {
                original == Some(old(writers)@[0]) &&
                    final(writers)@ == old(writers)@.subrange(1, old(writers)@.len() as int)
            } else { original.is_none() && final(writers)@ == old(writers)@ }
    },
{
    if writers.len() != 0 && matches(&writers[0]) { writers.pop_front() } else { None }
}

/// EOF is not a JSON parse error. A transport error wins over both.
pub(crate) fn reply_line<T,E,F,D>(read: Result<usize,E>, eof: F, decode: D)
    -> (out: Result<T,E>)
    where F: FnOnce() -> E, D: FnOnce() -> Result<T,E>,
    requires read == Ok::<usize,E>(0) ==> eof.requires(()),
        read is Ok && read->Ok_0 > 0 ==> decode.requires(()),
    ensures match read {
        Err(e) => out == Err::<T,E>(e),
        Ok(n) => if n == 0 { out is Err && eof.ensures((),out->Err_0) }
            else { decode.ensures((),out) },
    },
{
    if read? == 0 { return Err(eof()); }
    decode()
}

/// Do not attempt framing or flushing after serialization has failed.
pub(crate) fn finish_line<E,F>(encoded: Result<(),E>, complete: F) -> (out: Result<(),E>)
    where F: FnOnce() -> Result<(),(E,&'static str)>,
    requires encoded is Ok ==> complete.requires(()),
    ensures match encoded {
        Err(e) => out == Err::<(),E>(e),
        Ok(()) => exists|r:Result<(),(E,&'static str)>| #[trigger] complete.ensures((),r)
            && match r { Ok(()) => out is Ok, Err((error,_)) => out == Err::<(),E>(error) },
    },
{
    encoded?;
    let result = complete();
    assert(complete.ensures((),result));
    match result {
        Ok(()) => Ok(()),
        Err((error,_)) => Err(error),
    }
}

/// A response may refer to a different writer. Preserve both the record
/// and every unmatched native error for the next comparison.
pub(crate) fn receive_record<R,W,T,M,N,F>(record:R, writers:&mut VecDeque<W>,
    matches:M, native:N, wire:F) -> (out:T)
    where M:FnOnce(&R,&W) -> bool, N:FnOnce(R,W) -> T, F:FnOnce(R) -> T,
    requires forall|r:&R,w:&W| matches.requires((r,w)),
        forall|w:W| native.requires((record,w)), wire.requires((record,)),
    ensures if old(writers)@.len() == 0 {
        final(writers)@ == old(writers)@ && wire.ensures((record,),out)
    } else {
        let first = old(writers)@[0];
        (matches.ensures((&record,&first),false)
            && final(writers)@ == old(writers)@ && wire.ensures((record,),out))
        || (matches.ensures((&record,&first),true)
            && final(writers)@ == old(writers)@.skip(1)
            && native.ensures((record,first),out))
    },
{
    let paired = take_matching_front(writers, |w:&W| -> (ok:bool)
        ensures matches.ensures((&record,w),ok),
        { matches(&record,w) });
    match paired {
        Some(writer) => native(record,writer),
        None => wire(record),
    }
}

pub(crate) fn diagnostic_exit<E,F>(result: Result<u8,E>, emit: F) -> (code: u8)
    where F: FnOnce(E),
    requires result is Err ==> emit.requires((result->Err_0,)),
    ensures match result {
        Ok(n) => code == n,
        Err(e) => code == 2 && emit.ensures((e,),()),
    },
{
    match result {
        Ok(n) => n,
        Err(e) => { emit(e); 2 }
    }
}

/// Only an absent policy skips the diagnostics owner. Other lookup errors
/// still go through that owner.
pub(crate) fn logged_exit<W,L>(policy:Result<(),bool>, work:W, logged:L) -> (code:u8)
    where W:FnOnce() -> u8, L:FnOnce(W) -> u8,
    requires work.requires(()), logged.requires((work,)),
    ensures if policy == Err::<(),bool>(true) { work.ensures((),code) }
        else { logged.ensures((work,),code) },
{
    match policy {
        Err(true) => work(),
        _ => logged(work),
    }
}

/// Only a flag with a following OS argument names a root. Keep the first
/// such argument, even when it is not valid text or is itself a flag.
pub(crate) fn root_argument<'a,T,F>(args: &'a [T], equal: F) -> (root: Option<&'a T>)
    where F: Fn(&'a T, &'static str) -> bool,
    requires forall|v:&'a T| equal.requires((v,"--host-root")),
    ensures match root {
        Some(value) => exists|i:int| 0 <= i && i + 1 < args.len()
            && #[trigger] equal.ensures((&args@[i],"--host-root"),true)
            && *value == args@[i+1]
            && forall|j:int| 0 <= j < i ==>
                #[trigger] equal.ensures((&args@[j],"--host-root"),false),
        None => forall|j:int| 0 <= j && j + 1 < args.len() ==>
            #[trigger] equal.ensures((&args@[j],"--host-root"),false),
    },
{
    let mut i = 0;
    while i < args.len()
        invariant i <= args.len(), forall|v:&'a T| equal.requires((v,"--host-root")),
            forall|j:int| 0 <= j < i ==> #[trigger] equal.ensures((&args@[j],"--host-root"),false),
        decreases args.len() - i,
    {
        if i + 1 == args.len() { return None; }
        if equal(&args[i],"--host-root") {
            assert(equal.ensures((&args@[i as int],"--host-root"),true));
            return Some(&args[i + 1]);
        }
        i += 1;
    }
    None
}

/// Resolve a native root before decoding the operation. A failed lookup
/// stops both the decoder and the caller's session.
pub(crate) fn resolve_context<'a,T,P,E,R,C,D>(args: &'a [T], root: Option<&'a T>,
    path: R, current: C, decode: D) -> (out: Result<(P,String),E>)
    where R:FnOnce(&'a T) -> P, C:FnOnce() -> Result<P,E>, D:FnOnce(&'a T) -> Option<&'a str>,
    requires root is Some ==> path.requires((root->Some_0,)),
        root is None ==> current.requires(()),
        args.len() > 0 && (root is Some || exists|p:P| #[trigger] current.ensures((),Ok::<P,E>(p)))
            ==> decode.requires((&args@[0],)),
    ensures match out {
        Err(e) => root is None && current.ensures((),Err::<P,E>(e)),
        Ok((p,op)) => (match root {
            Some(arg) => path.ensures((arg,),p),
            None => current.ensures((),Ok::<P,E>(p)),
        }) && if args.len() == 0 { op@ == ""@ } else {
            (decode.ensures((&args@[0],),None) && op@ == ""@)
            || exists|name:&'a str| #[trigger] decode.ensures((&args@[0],),Some(name)) && op@ == name@
        },
    },
{
    let directory = match root { Some(arg) => path(arg), None => current()? };
    let name = if args.is_empty() { None } else { decode(&args[0]) };
    let op = match name { Some(text) => text, None => "" };
    Ok((directory, op.to_owned()))
}

/// The same lookup gates the normal command and the raw argument diagnostic.
/// Preserve both the submitted payload and the original failure.
pub(crate) fn with_context<P,E,A,F>(context: Result<(P,String),E>, producer:&str, payload:A, run:F)
    -> (out:Result<u8,E>)
    where F:FnOnce(P,&str,String,A) -> Result<u8,E>,
    requires context is Ok ==> run.requires((context->Ok_0.0,producer,context->Ok_0.1,payload)),
    ensures match context {
        Err(e) => out == Err::<u8,E>(e),
        Ok((root,op)) => run.ensures((root,producer,op,payload),out),
    },
{
    let (root,op) = context?;
    run(root,producer,op,payload)
}

/// Start only on the exact one-field ready object. The initial argument
/// diagnostic, when present, must be sent before the business callback.
pub(crate) fn begin_cli<W,A,E,F,I>(ready: Result<Option<(usize,bool)>,E>,
    writer: W, initial: Option<A>, send: F, invalid: I) -> (out:Result<W,E>)
    where F: FnOnce(W,A) -> Result<W,E>, I: FnOnce() -> E,
    requires
        ready is Ok && ready->Ok_0 != Some((1usize,true)) ==> invalid.requires(()),
        ready == Ok::<Option<(usize,bool)>,E>(Some((1usize,true))) && initial is Some
            ==> send.requires((writer,initial->Some_0)),
    ensures match ready {
        Err(e) => out == Err::<W,E>(e),
        Ok(reply) => if reply == Some((1usize,true)) {
            match initial {
                None => out == Ok::<W,E>(writer),
                Some(event) => send.ensures((writer,event),out),
            }
        } else { out is Err && invalid.ensures((),out->Err_0) },
    },
{
    match ready? {
        Some((1,true)) => (),
        _ => return Err(invalid()),
    }
    match initial {
        Some(event) => send(writer,event),
        None => Ok(writer),
    }
}

/// Preserve the first error across tracing callbacks and the final frame.
/// No further writes are attempted once a callback has failed.
pub(crate) fn send_cli<E,F>(previous: Result<(),E>, send: F) -> (out:Result<(),E>)
    where F: FnOnce() -> Result<(),E>,
    requires previous is Ok ==> send.requires(()),
    ensures match previous { Err(e) => out == Err::<(),E>(e), Ok(()) => send.ensures((),out) },
{
    previous?;
    send()
}

pub(crate) fn end_cli<E,F>(previous: Result<(),E>, code: u8, send: F) -> (out:Result<u8,E>)
    where F: FnOnce(u8) -> Result<(),E>,
    requires previous is Ok ==> send.requires((code,)),
    ensures match previous {
        Err(e) => out == Err::<u8,E>(e),
        Ok(()) => match out {
            Err(e) => send.ensures((code,),Err::<(),E>(e)),
            Ok(n) => n == code && send.ensures((code,),Ok::<(),E>(())),
        },
    },
{
    previous?;
    send(code)?;
    Ok(code)
}

/// Reconcile the trace owner's process status with its terminal error records.
/// A transport failure remains primary. A conflicting exit follows every reported cause.
pub(crate) fn trace_outcome<T,E,F>(run:Result<Vec<T>,E>, status:Option<i32>, mismatch:F)
    -> (out:Result<Vec<T>,E>)
    where F:FnOnce() -> T,
    requires run is Ok && status != Some(if run->Ok_0@.len() == 0 { 0i32 } else { 2i32 })
        ==> mismatch.requires(()),
    ensures match run {
        Err(error) => out == Err::<Vec<T>,E>(error),
        Ok(records) => out is Ok && if status == Some(if records@.len() == 0 { 0i32 } else { 2i32 }) {
            out->Ok_0@ == records@
        } else {
            exists|error:T| #[trigger] mismatch.ensures((),error)
                && out->Ok_0@ == records@.push(error)
        },
    },
{
    let mut errors = run?;
    let expected = if errors.is_empty() { 0 } else { 2 };
    match status {
        Some(code) if code == expected => (),
        _ => errors.push(mismatch()),
    }
    Ok(errors)
}

/// The owner already reported exit 2 on stderr. Otherwise keep the first
/// protocol error, or require the child's status to match the business code.
pub(crate) fn cli_outcome<E,F>(run: Result<u8,E>, status: Option<i32>, mismatch: F)
    -> (out:Result<u8,E>)
    where F: FnOnce(u8) -> E,
    requires run is Ok && status != Some(2i32) && status != Some(run->Ok_0 as i32)
        ==> mismatch.requires((run->Ok_0,)),
    ensures if status == Some(2i32) { out == Ok::<u8,E>(2) }
        else { match run {
            Err(e) => out == Err::<u8,E>(e),
            Ok(code) => if status == Some(code as i32) { out == Ok::<u8,E>(code) }
                else { out is Err && mismatch.ensures((code,),out->Err_0) },
        } },
{
    if let Some(2) = status { return Ok(2); }
    let code = run?;
    if let Some(n) = status {
        if n == code as i32 { return Ok(code); }
    }
    Err(mismatch(code))
}
}

#[cfg(not(verus_keep_ghost))]
use crate::{
    process_error::{ErrorRecord, Failure, NativeIoError, ReceivedError, RecordedError},
    trace_source::Source,
};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    io::{self, BufRead, BufReader, BufWriter, Write},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::{Arc, Mutex},
};

#[cfg(not(verus_keep_ghost))]
// verus-boundary 594c9a7cf563873d52bd62f3b25ac9a9b7e4c6d3ada58403e837fe1f34449aa2 Prepare the native chrono-diagnostics command and pass inherited descriptors through process_fds::forward_command before spawn.
fn command() -> Result<Command, io::Error> {
    let mut child = Command::new("chrono-diagnostics");
    crate::process_fds::forward_command(&mut child, &[]).map_err(io::Error::other)?;
    Ok(child)
}
#[cfg(not(verus_keep_ghost))]
#[derive(Serialize)]
struct TraceMessage {
    event: tracing_tunnel::TracingEvent,
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary f7f83c868db01f3bae54baee217db6831c72e6d556f88905b82f1da03390d7dd Bind serde_json serialization and write_output on the newline to finish_line.
fn line(writer: &mut impl Write, data: impl Serialize) -> io::Result<()> {
    let encoded = serde_json::to_writer(&mut *writer, &data).map_err(io::Error::from);
    finish_line(encoded, || crate::publication::write_output(writer, b"\n"))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 8c0c4a7ae32c99fcde2fc99e6aa11c6a24b89dfc1d69a56283d8b6aa48ba5d5e Bind BufRead, UnexpectedEof and serde_json decoding to reply_line.
fn read<T: serde::de::DeserializeOwned>(reader: &mut impl BufRead) -> io::Result<T> {
    let mut data = String::new();
    reply_line(
        reader.read_line(&mut data),
        || {
            io::Error::new(
                io::ErrorKind::UnexpectedEof,
                "diagnostics session ended before its reply",
            )
        },
        || serde_json::from_str(&data).map_err(io::Error::other),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary afa61c37e301496eaef291f841208d9d47587784838592c9406f98b3c69af6b3 Emit the original stderr text through tracing at the call site selected by cli_entry::publish.
pub fn log_cli_error(message: &str) {
    tracing::error!(event_id = "cli.diagnostic", message = message);
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 92621588f7f6c5fa7954d05481f70700017becb57eb791ee9538ac31d41ec56b Bind OS argv, native equality, path conversion, current directory and UTF-8 decoding to root_argument and resolve_context.
fn context() -> io::Result<(PathBuf, String)> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let root = root_argument(&args, |arg, flag| arg == flag);
    resolve_context(&args, root, PathBuf::from, std::env::current_dir, |arg| {
        arg.to_str()
    })
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 7ff2d3e40f77e8233575d22a91b3920c44810d7484196234588dee729f380421 Render diagnostic_exit errors on the CLI stderr handle.
fn report(result: io::Result<u8>) -> u8 {
    diagnostic_exit(result, |e| eprintln!("chrono-diagnostics: {e}"))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 675ab2331f673df0ccb4e6329485f7eb173b2e34cc0703d03fc4f18cb3462f14 Pass the native host context and business callback through with_context to the logging policy adapter and report.
pub fn logged_main(producer: &str, work: impl FnOnce() -> u8) -> u8 {
    report(with_context(
        context(),
        producer,
        work,
        |root, name, op, work| Ok(logged_main_at(&root, name, &op, work)),
    ))
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 5a167993ca1963bf3ebd20bf47d4ecfeb684ffee1e168351e1208864ee295761 Pass the host policy metadata result and Diagnostics session to logged_exit.
pub fn logged_main_at(
    root: &Path,
    producer: &str,
    operation: &str,
    work: impl FnOnce() -> u8,
) -> u8 {
    let policy = std::fs::symlink_metadata(root.join(".chrono-harness/logging.json"))
        .map(|_| ())
        .map_err(|e| e.kind() == io::ErrorKind::NotFound);
    logged_exit(policy, work, |work| {
        report(cli(root, producer, operation, None, work))
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 093ae493372c0bbd71968411e3038a9ce454fa71acd542b10181ff985b10e5c4 Encode the original invalid argument payload from with_context for the native diagnostic session and report its result.
pub(crate) fn invalid_argument(producer: &str, index: usize, bytes: &[u8]) -> u8 {
    report(with_context(
        context(),
        producer,
        (index, bytes),
        |root, name, op, (index, bytes)| {
            cli(
                &root,
                name,
                &op,
                Some(json!({"invalid_argument":{"argv_index":index,"bytes":bytes}})),
                || 2,
            )
        },
    ))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b2477a07abeaa88b3f2cbde94f9f54643181cf0aa5fb072a29b527b43c4b22c9 Bind process pipes, JSON fields, the tracing subscriber and wait status to begin_cli, send_cli, end_cli and cli_outcome.
fn cli(
    root: &Path,
    producer: &str,
    operation: &str,
    event: Option<Value>,
    work: impl FnOnce() -> u8,
) -> io::Result<u8> {
    let mut child = command()?
        .arg("cli-events-v1")
        .arg(root)
        .arg(producer)
        .arg(operation)
        .arg(std::process::id().to_string())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let mut reply = BufReader::new(child.stdout.take().unwrap());
    let writer = BufWriter::new(child.stdin.take().unwrap());
    let run = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| -> io::Result<u8> {
        let ready = read::<Value>(&mut reply).map(|value| {
            let object = value.as_object()?;
            Some((object.len(), object.get("ready")?.as_bool()?))
        });
        let writer = begin_cli(
            ready,
            writer,
            event,
            |mut writer, event| {
                line(&mut writer, event)?;
                Ok(writer)
            },
            || io::Error::other("invalid diagnostics ready reply"),
        )?;
        let state = Arc::new(Mutex::new((writer, Ok(()))));
        let to_session = state.clone();
        let subscriber = Source::new(move |event| {
            let mut s = to_session.lock().unwrap();
            s.1 = send_cli(std::mem::replace(&mut s.1, Ok(())), || {
                line(&mut s.0, TraceMessage { event })
            });
        });
        let code = tracing::subscriber::with_default(subscriber, work);
        let mut s = state.lock().unwrap();
        end_cli(std::mem::replace(&mut s.1, Ok(())), code, |exit| {
            line(&mut s.0, json!({"exit_code":exit}))
        })
    }));
    let status = child.wait()?;
    let result = run.unwrap_or_else(|panic| std::panic::resume_unwind(panic));
    cli_outcome(result, status.code(), |code| {
        io::Error::other(format!(
            "diagnostics exited {status} after business exit {code}"
        ))
    })
}
#[cfg(not(verus_keep_ghost))]
struct Trace<I, O, W> {
    input: I,
    output: O,
    sink: W,
    originals: Arc<Mutex<VecDeque<io::Error>>>,
}
#[cfg(not(verus_keep_ghost))]
impl<I: Write, O: BufRead, W: Write> Trace<I, O, W> {
    // verus-boundary 3f37e4ba5f0ad8f0d9f125bcd57f6ae0ab15f6db89ab25e1b05cfec37b84cacc Read the live pipe until trace_step returns a control frame. Bind write_all, flush, writer_confirmation, mutex-protected retain_writer and the JSON acknowledgment to the same open session.
    fn reply(&mut self) -> io::Result<Reply<Vec<ErrorRecord>>> {
        loop {
            let next = trace_step(
                read(&mut self.output)?,
                &mut self.sink,
                |sink, bytes| sink.write_all(bytes.as_bytes()),
                |sink| sink.flush(),
                |result| {
                    let frame = writer_confirmation(
                        result,
                        |e| {
                            json!({"error":{
                                "native_code": e.raw_os_error(),
                                "kind": format!("{:?}", e.kind()),
                                "custom_source": e.get_ref().is_some(),
                                "message": e.to_string()
                            }})
                        },
                        |e| retain_writer(&mut self.originals.lock().unwrap(), e),
                    );
                    match frame {
                        Some(error) => line(&mut self.input, error),
                        None => line(&mut self.input, "ok"),
                    }
                },
            )?;
            if let Some(reply) = next {
                return Ok(reply);
            }
        }
    }
    // verus-boundary 662fe348ca18db0aa26a5f24249ed6be2efe04b968c8062836cab2f05d27ebb5 Borrow the native queue under its mutex and bind each deserialized reply to receive_record and writer_record_matches in wire order.
    fn finish_errors(&mut self, records: Vec<ErrorRecord>) -> Vec<ReceivedError> {
        let mut originals = self.originals.lock().unwrap();
        records
            .into_iter()
            .map(|record| {
                receive_record(
                    record,
                    &mut originals,
                    |record, error| {
                        let source = record
                            .error
                            .source
                            .as_deref()
                            .map(|source| (source.native_code, source.message.as_str()));
                        writer_record_matches(
                            &record.error.code,
                            source,
                            error.raw_os_error().map(i64::from),
                            || error.to_string(),
                        )
                    },
                    ReceivedError::with_native,
                    ReceivedError::from,
                )
            })
            .collect()
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary a3319b9f57c85f61e5e819c2199ed5aac05f0315f6631fd8de889d159383828d Box the serialized IO cause and return the original native object through the diagnostic protocol adapter.
fn protocol(error: io::Error) -> ReceivedError {
    let native = NativeIoError::new(error);
    let mut record = Failure::new("E_LOG_PROTOCOL", "diagnostic publication failed").record();
    record.error.source = Some(Box::new(native.error_node()));
    ReceivedError::with_native(record, native.into_inner())
}
#[cfg(not(verus_keep_ghost))]
pub(crate) fn publish_failure(
    id: &str,
    failure: &Failure,
    sink: impl Write + Send + 'static,
) -> Vec<ReceivedError> {
    let originals = Arc::new(Mutex::new(VecDeque::new()));
    let result = (|| -> io::Result<Vec<ReceivedError>> {
        let mut child = command()?
            .args(["trace-events-v1", "--sink-only", "chrono-harness"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let stream = Trace {
            input: BufWriter::new(child.stdin.take().unwrap()),
            output: BufReader::new(child.stdout.take().unwrap()),
            sink,
            originals: originals.clone(),
        };
        let run = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let mut stream = stream;
            if let Some(records) = start_trace(stream.reply(), || {
                io::Error::other("invalid diagnostic trace ready")
            })? {
                return Ok(stream.finish_errors(records));
            }
            let state = Arc::new(Mutex::new((stream, Ok(()))));
            let transport = state.clone();
            let subscriber = Source::new(move |event| {
                let mut lock = transport.lock().unwrap();
                let (stream, sent) = &mut *lock;
                *sent = send_cli(std::mem::replace(sent, Ok(())), || {
                    line(&mut stream.input, TraceMessage { event })?;
                    confirm_trace(stream.reply(), || {
                        io::Error::other("missing diagnostic trace acknowledgment")
                    })
                });
            });
            let record = serde_json::to_string(&failure.record())?;
            tracing::subscriber::with_default(
                subscriber,
                || tracing::error!(target:"chrono",event_id=id,message=%failure,chrono_error=record.as_str()),
            );
            let mut lock = state.lock().unwrap();
            let (stream, sent) = &mut *lock;
            send_cli(std::mem::replace(sent, Ok(())), || {
                line(&mut stream.input, "finish")
            })?;
            let records = finish_trace(stream.reply(), || {
                io::Error::other("missing diagnostic trace terminal")
            })?;
            Ok(stream.finish_errors(records))
        }));
        let status = child.wait()?;
        let result = run.unwrap_or_else(|panic| std::panic::resume_unwind(panic));
        trace_outcome(result, status.code(), || {
            protocol(io::Error::other(format!("diagnostics exited {status}")))
        })
    })();
    let mut errors = trace_errors(result, protocol);
    append_writer_errors(&mut errors, &mut originals.lock().unwrap(), protocol);
    errors
}
#[cfg(not(verus_keep_ghost))]
#[derive(Debug, Deserialize, Serialize)]
pub struct ExpiredLogs {
    pub removed: usize,
    pub legacy: usize,
    pub busy: bool,
    pub errors: Vec<String>,
}
#[cfg(not(verus_keep_ghost))]
pub fn maintain_runtime_logs(root: &Path) -> Result<Option<ExpiredLogs>, Failure> {
    if std::fs::symlink_metadata(root.join(".chrono-harness/logging.json"))
        .is_err_and(|e| e.kind() == io::ErrorKind::NotFound)
    {
        return Ok(None);
    }
    let run = command()
        .and_then(|mut child| child.arg("expire-logs-v1").arg(root).output())
        .map_err(|e| Failure::wrap("E_LOG_IO", "log maintenance", NativeIoError::new(e)))?;
    if !matches!(run.status.code(), Some(0 | 1)) {
        return Err(Failure::new(
            "E_LOG_PROTOCOL",
            String::from_utf8_lossy(&run.stderr),
        ));
    }
    serde_json::from_slice(&run.stdout).map_err(|e| Failure::new("E_LOG_PROTOCOL", e.to_string()))
}
