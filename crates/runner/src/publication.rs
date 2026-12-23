//! The CLI boundary owns output policy; diagnostics owns records and logging.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// Both channels have been attempted. Keep stdout first when both failed.
pub fn channel_failures<E, F>(stdout: Option<E>, stderr: Option<E>, join: F) -> (result: Result<(), E>)
    where F: FnOnce(E, E) -> E,
    requires stdout.is_some() && stderr.is_some() ==> join.requires((stdout.unwrap(), stderr.unwrap())),
    ensures match (stdout, stderr) {
        (Some(first), Some(second)) => exists|both: E| #[trigger] join.ensures((first, second), both)
            && result == Err::<(), E>(both),
        (Some(error), None) | (None, Some(error)) => result == Err::<(), E>(error),
        (None, None) => result.is_ok(),
    },
{
    match (stdout, stderr) {
        (Some(first), Some(second)) => Err(join(first, second)),
        (Some(error), None) | (None, Some(error)) => Err(error),
        (None, None) => Ok(()),
    }
}

pub fn needs_separator(last: Option<u8>) -> (needed: bool)
    ensures needed == (last.is_some() && last.unwrap() != 10),
{
    match last { Some(byte) => byte != 10u8, None => false }
}

pub(crate) fn native_count(len: usize) -> (n: usize)
    ensures n == if len <= isize::MAX { len } else { isize::MAX as usize },
{
    if len <= isize::MAX as usize { len } else { isize::MAX as usize }
}

pub(crate) fn native_result<E,F>(written: isize, errno: F) -> (out: Result<usize,E>)
    where F: FnOnce() -> E,
    requires written < 0 ==> errno.requires(()),
    ensures if written < 0 { out is Err && errno.ensures((),out->Err_0) }
        else { out is Ok && out->Ok_0 == written },
{
    if written < 0 { Err(errno()) } else { Ok(written as usize) }
}

pub(crate) struct ObservedWriter<W> {
    writer: W,
    published: usize,
    last_byte: Option<u8>,
}

impl<W> ObservedWriter<W> {
    fn new(writer: W) -> (out: Self)
        ensures out.writer == writer, out.published == 0, out.last_byte is None,
    {
        Self { writer, published: 0, last_byte: None }
    }
}

/// Each observer sees one payload. Write::write bounds each count by the
/// remaining slice. A zero write cannot erase the preceding byte.
pub(crate) fn written_prefix<E>(published: &mut usize, last: &mut Option<u8>, bytes: &[u8],
    result: Result<usize,E>) -> (out: Result<usize,E>)
    requires result is Ok ==> result->Ok_0 <= bytes.len()
        && *old(published) as int + result->Ok_0 <= usize::MAX,
    ensures out == result,
        match result {
            Err(_) => *final(published) == *old(published) && *final(last) == *old(last),
            Ok(n) => *final(published) == *old(published) as int + n
                && *final(last) == if n == 0 { *old(last) } else { Some(bytes@[n - 1]) },
        },
{
    let n = result?;
    *published += n;
    if n > 0 { *last = Some(bytes[n - 1]); }
    Ok(n)
}

/// If the separator fails it remains pending. Once accepted it must not
/// be repeated, including when the following event write fails.
pub(crate) fn framed_write<S,E,F,W>(pending: &mut bool, sink: S, separator: F, write: W)
    -> (out: Result<usize,E>)
    where F: FnOnce(S) -> (S,Result<(),E>), W: FnOnce(S) -> Result<usize,E>,
    requires *old(pending) ==> separator.requires((sink,)), forall|s:S| write.requires((s,)),
    ensures if !*old(pending) { !*final(pending) && write.ensures((sink,),out) }
        else { exists|next:S,r:Result<(),E>| #[trigger] separator.ensures((sink,),(next,r))
            && match r {
                Err(e) => *final(pending) && out == Err::<usize,E>(e),
                Ok(()) => !*final(pending) && write.ensures((next,),out),
            } },
{
    if !*pending { return write(sink); }
    let (next,r) = separator(sink);
    assert(separator.ensures((sink,),(next,r)));
    r?;
    *pending = false;
    write(next)
}

pub(crate) fn channel_result<E,T,F>(result: Result<(),(E,&'static str)>, code: u8,
    failure: F) -> (out: Result<(),T>)
    where F: FnOnce(E,&'static str,bool) -> T,
    requires forall|e:E,p:&'static str,b:bool| failure.requires((e,p,b)),
    ensures match result {
        Ok(()) => out is Ok,
        Err((e,phase)) => out is Err && failure.ensures((e,phase,code == 0),out->Err_0),
    },
{
    match result {
        Ok(()) => Ok(()),
        Err((e,phase)) => Err(failure(e,phase,code == 0)),
    }
}

/// An unsuccessful stdout does not excuse a stderr attempt.
pub(crate) fn attempt_channels<E,O,R,J>(stdout: O, stderr: R, join: J) -> (out: Result<(),E>)
    where O: FnOnce() -> Option<E>, R: FnOnce() -> Option<E>, J: FnOnce(E,E) -> E,
    requires stdout.requires(()), stderr.requires(()), forall|a:E,b:E| join.requires((a,b)),
    ensures exists|first:Option<E>,second:Option<E>|
        #[trigger] stdout.ensures((),first) && #[trigger] stderr.ensures((),second)
        && match (first,second) {
            (None,None) => out is Ok,
            (Some(a),None) => out == Err::<(),E>(a),
            (None,Some(b)) => out == Err::<(),E>(b),
            (Some(a),Some(b)) => out is Err && join.ensures((a,b),out->Err_0),
        },
{
    let first = stdout();
    let second = stderr();
    channel_failures(first,second,join)
}

#[verifier::prophetic]
pub open spec fn diagnostic_order<E,D,A>(first:E, later:Seq<D>, attach:A, result:E) -> bool
    where A: Fn(E,D) -> E,
{
    exists|states:Seq<E>| states.len() == later.len() + 1 && states[0] == first
        && #[trigger] states.last() == result
        && forall|i:int| 0 <= i < later.len() ==>
            attach.ensures((#[trigger] states[i],later[i]),states[i + 1])
}

/// Keep the original failure and append every diagnostic in delivery order.
pub(crate) fn finish_output<E,D,F,A>(exit:u8, attempt:Result<(),E>, last:Option<u8>,
    diagnose:F, attach:A) -> (out:Result<u8,E>)
    where F: FnOnce(&E,bool) -> std::collections::VecDeque<D>, A: Fn(E,D) -> E,
    requires forall|e:&E,b:bool| diagnose.requires((e,b)),
        forall|e:E,d:D| attach.requires((e,d)),
    ensures match attempt {
        Ok(()) => out == Ok::<u8,E>(exit),
        Err(e) => out is Err && exists|later:std::collections::VecDeque<D>,split:bool|
            #[trigger] diagnose.ensures((&e,split),later)
            && split == (last is Some && last->Some_0 != 10)
            && diagnostic_order(e,later@,attach,out->Err_0),
    },
{
    let Err(mut error) = attempt else { return Ok(exit); };
    let split = needs_separator(last);
    let mut rest = diagnose(&error,split);
    let ghost all = rest;
    let ghost mut states = seq![error];
    assert(diagnose.ensures((&error,split),all));
    while rest.len() > 0
        invariant
            diagnose.ensures((&attempt->Err_0,split),all),
            states.len() == all@.len() - rest@.len() + 1,
            rest@.len() <= all@.len(), rest@ == all@.skip(states.len() - 1),
            states[0] == attempt->Err_0, states.last() == error,
            forall|e:E,d:D| attach.requires((e,d)),
            forall|i:int| 0 <= i < states.len() - 1 ==>
                attach.ensures((#[trigger] states[i],all@[i]),states[i + 1]),
        decreases rest@.len(),
    {
        let diagnostic = rest.pop_front().unwrap();
        let next = attach(error,diagnostic);
        assert(attach.ensures((states.last(),all@[states.len() - 1]),next));
        proof {
            assert(rest@ =~= all@.skip(states.len() as int));
            states = states.push(next);
        }
        error = next;
    }
    assert(diagnostic_order(attempt->Err_0,all@,attach,error));
    Err(error)
}
}

#[cfg(not(verus_keep_ghost))]
use crate::CliOutput;
#[cfg(not(verus_keep_ghost))]
use crate::process_error::{Failure, NativeIoError};
#[cfg(not(verus_keep_ghost))]
use std::io::{self, Write};

#[cfg(not(verus_keep_ghost))]
/// Write through the supplied output handle without duplicating its descriptor.
/// Unlike Rust's standard output writers, native write failures (including EBADF)
/// reach the publication owner unchanged. This adapter has no userspace buffer.
#[cfg(unix)]
pub struct NativeOutput<W>(W);

#[cfg(not(verus_keep_ghost))]
#[cfg(unix)]
impl<W: std::os::fd::AsFd> NativeOutput<W> {
    // verus-boundary cd291ae81e5ef795470e6133bd345ca764654d839221913427af6b180cd7d2b9 Keep the original AsFd handle in the unbuffered output adapter.
    pub fn new(writer: W) -> Self {
        Self(writer)
    }
}

#[cfg(not(verus_keep_ghost))]
#[cfg(unix)]
impl<W: std::os::fd::AsFd> Write for NativeOutput<W> {
    // verus-boundary 3d2177b55cd933653f8d7b7f57a6cf1b9531e8b08dcfc9bca2b721514ef024d4 Borrow the live descriptor and byte slice for libc write, with native_count and native_result controlling the limit and errno path.
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        use std::os::fd::AsRawFd;
        let count = native_count(bytes.len());
        // The handle keeps the borrowed descriptor live; the slice remains valid
        // for this synchronous call. No close or ownership transfer occurs here.
        let written =
            unsafe { libc::write(self.0.as_fd().as_raw_fd(), bytes.as_ptr().cast(), count) };
        native_result(written, io::Error::last_os_error)
    }

    // verus-boundary 6001e7c4eb8693b533a294fb07255e0aed50ec18be27ecac63d16cfe866aae4f Implement Write for an unbuffered descriptor with no user buffer or fsync request.
    fn flush(&mut self) -> io::Result<()> {
        // Native stdout/stderr have no buffer to flush. This is not fsync.
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
/// The actual CLI uses the same native adapter for both output channels.
// verus-boundary 09a0d95367d8f8900f40b010c6b95b2a50739268f768d7d75010907dd9b74f57 Supply the platform standard output handles to publish_output.
pub fn publish_native_output(output: &CliOutput) -> Result<u8, Failure> {
    #[cfg(unix)]
    {
        publish_output(
            output,
            &mut NativeOutput::new(io::stdout().lock()),
            NativeOutput::new(io::stderr()),
        )
    }
    #[cfg(not(unix))]
    publish_output(output, &mut io::stdout().lock(), io::stderr())
}

#[cfg(not(verus_keep_ghost))]
impl<W: Write> Write for ObservedWriter<W> {
    // verus-boundary e88690daac8ae62511b6c726876a718a3c29f83da2032bd6e20c0a0df3b6b01b Pass the result of Write on the remaining payload to written_prefix. The writer contract bounds the count by the supplied slice.
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        written_prefix(
            &mut self.published,
            &mut self.last_byte,
            bytes,
            self.writer.write(bytes),
        )
    }
    // verus-boundary e8f7be4db3df770e2b831712b5293bdb0bc42002a4aff24805ce396e30d6ad5c Forward the actual writer flush result without replacing the IO error.
    fn flush(&mut self) -> io::Result<()> {
        self.writer.flush()
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 970b1f31922d47936ce253a996540e33fb219d4ba01a47d9d26f4f481780dcde Bind publish_bytes to the same mutable Write handle for write_all and flush.
pub(crate) fn write_output(
    writer: &mut impl Write,
    bytes: &[u8],
) -> Result<(), (io::Error, &'static str)> {
    crate::verified_cli::publish_bytes(
        writer,
        |writer| {
            let result = writer.write_all(bytes);
            (writer, result)
        },
        |writer| {
            let result = writer.flush();
            (writer, result)
        },
    )
    .1
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0d30cfb5e34365b19abf6558f603cbdcd828cc330f969b2bcdc46fece46b1910 Render channel_result as an output Failure with the actual IO cause, phase, byte counts and business exit.
fn publish_channel<W: Write>(
    writer: &mut ObservedWriter<W>,
    stream: &'static str,
    bytes: &str,
    output: &CliOutput,
) -> Result<(), Failure> {
    channel_result(
        write_output(writer, bytes.as_bytes()),
        output.exit_code,
        |source, phase, success| {
            Failure::wrap(
                "E_OUTPUT_PUBLISH",
                "runner output publication failed",
                NativeIoError::new(source),
            )
            .at("stream", stream)
            .at("phase", phase)
            .at("operation_exit_code", output.exit_code)
            .at("operation_succeeded", success)
            .at("output_bytes", bytes.len() as u64)
            .at("published_bytes", writer.published as u64)
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 88bd5f06f489948d5f8769449990497535910f86b82727e0427566ece8c148a0 Connect the two real payloads and writers to attempt_channels and the secondary_output_publication role.
fn attempt_output<WOut: Write, WErr: Write>(
    output: &CliOutput,
    stdout: &mut ObservedWriter<WOut>,
    stderr: &mut ObservedWriter<WErr>,
) -> Result<(), Failure> {
    attempt_channels(
        || publish_channel(stdout, "stdout", &output.stdout, output).err(),
        || publish_channel(stderr, "stderr", &output.stderr, output).err(),
        |stdout, stderr| stdout.with_related("secondary_output_publication", stderr),
    )
}

#[cfg(not(verus_keep_ghost))]
/// Attempt both existing channels, returning original typed IO failures.
// verus-boundary 5eb26eed521e4c82a59435191b2498554892d7b72e7b49aa5c18bf3e0d2b3386 Wrap the two borrowed Write handles for attempt_output without opening a diagnostic session.
pub fn publish_output_to<WOut: Write, WErr: Write>(
    output: &CliOutput,
    stdout: &mut WOut,
    stderr: &mut WErr,
) -> Result<(), Failure> {
    attempt_output(
        output,
        &mut ObservedWriter::new(stdout),
        &mut ObservedWriter::new(stderr),
    )
}

#[cfg(not(verus_keep_ghost))]
struct BoundaryWriter<W> {
    writer: W,
    needs_newline: bool,
}
#[cfg(not(verus_keep_ghost))]
impl<W: Write> Write for BoundaryWriter<W> {
    // verus-boundary 1a7f250c3af9592ebad91c0f99f64334df2ab6947682660c2f95ea046aa82689 Bind framed_write to the separator write_all and the event write on the same sink.
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        framed_write(
            &mut self.needs_newline,
            &mut self.writer,
            |writer| {
                let result = writer.write_all(b"\n");
                (writer, result)
            },
            |writer| writer.write(bytes),
        )
    }
    // verus-boundary e8f7be4db3df770e2b831712b5293bdb0bc42002a4aff24805ce396e30d6ad5c Forward the diagnostic sink flush result to its protocol owner.
    fn flush(&mut self) -> io::Result<()> {
        self.writer.flush()
    }
}

#[cfg(not(verus_keep_ghost))]
/// Publish CLI output and one failure event on stderr. On unavailable stderr,
/// return all causes without claiming that the diagnostic was retained durably.
// verus-boundary cf0a72573d08e10e329721cdfb4782d88b96419d69eef450c3b5a43550168c83 Supply the actual stderr handle and failure event to finish_output, attaching each received diagnostic to the original failure.
pub fn publish_output<WOut: Write, WErr: Write + Send + 'static>(
    output: &CliOutput,
    stdout: &mut WOut,
    stderr: WErr,
) -> Result<u8, Failure> {
    let mut stdout = ObservedWriter::new(stdout);
    let mut stderr = ObservedWriter::new(stderr);
    let attempt = attempt_output(output, &mut stdout, &mut stderr);
    finish_output(
        output.exit_code,
        attempt,
        stderr.last_byte,
        |error, needs_newline| {
            let writer = BoundaryWriter {
                needs_newline,
                writer: stderr.writer,
            };
            crate::diagnostic_session::publish_failure(
                "runner.output_publication_failed",
                error,
                writer,
            )
            .into()
        },
        |error, failure: crate::process_error::ReceivedError| {
            error.with_related("diagnostic_publication", failure)
        },
    )
}
