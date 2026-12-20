//! Binary stdout/stderr frames share the original bounded readers and their real acquisition deadline.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// A whole-second command deadline includes its exact endpoint.
pub fn acquisition_within(seconds: u64, nanos: u32, bound_seconds: u64) -> (ok: bool)
    requires nanos < 1_000_000_000,
    ensures ok == (seconds as int * 1_000_000_000 + nanos <= bound_seconds as int * 1_000_000_000),
{
    seconds < bound_seconds || (seconds == bound_seconds && nanos == 0)
}

pub fn admit_observed<T>(seconds: u64, nanos: u32, bound: u64, request: T)
    -> (out: Result<T, String>)
    requires nanos < 1_000_000_000,
    ensures if seconds as int * 1_000_000_000 + nanos <= bound as int * 1_000_000_000 {
        out == Ok::<T, String>(request)
    } else {
        out is Err && out->Err_0@ == "acquisition timeout exceeds the declared command bound"@
    },
{
    if acquisition_within(seconds, nanos, bound) {
        Ok(request)
    } else {
        Err("acquisition timeout exceeds the declared command bound".to_string())
    }
}

pub fn forward_frame<'a, E, F>(kind: u8, bytes: &'a [u8], write: F) -> (out: Result<usize, E>)
    where F: FnOnce(u8, &'a [u8]) -> Result<(), E>,
    requires bytes.len() > 0 ==> write.requires((kind, bytes)),
    ensures if bytes.len() == 0 { out == Ok::<usize, E>(0usize) } else {
        exists|sent: Result<(), E>| #[trigger] write.ensures((kind, bytes), sent)
            && out == match sent {
                Ok(()) => Ok::<usize, E>(bytes.len()),
                Err(e) => Err(e),
            }
    },
{
    if bytes.is_empty() { return Ok(0); }
    match write(kind, bytes) {
        Ok(()) => Ok(bytes.len()),
        Err(e) => Err(e),
    }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::verified_limits::{CapturedStreams, StreamSizes};
#[cfg(not(verus_keep_ghost))]
use crate::{CommandSpec, ProcessForward, ProcessResult, run_process_observed_forwarded_for};
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::json;
#[cfg(not(verus_keep_ghost))]
use std::{
    io::{self, BufRead, Read, Write},
    path::Path,
    sync::Mutex,
    time::Duration,
};

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    command: CommandSpec,
    expected_sha256: String,
    timeout: Duration,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary d6bad53cd4ca435d4a822664a03451bdc4e1dc76e33847d050754fbc884a1533 Write a tagged big-endian frame to the native sink and flush it.
fn frame(output: &mut impl Write, kind: u8, bytes: &[u8]) -> io::Result<()> {
    output.write_all(&[kind])?;
    output.write_all(&(bytes.len() as u64).to_be_bytes())?;
    output.write_all(bytes)?;
    output.flush()
}

#[cfg(not(verus_keep_ghost))]
struct Stream<'a, W> {
    output: &'a Mutex<W>,
    kind: u8,
}
#[cfg(not(verus_keep_ghost))]
impl<W: Write> Write for Stream<'_, W> {
    // verus-boundary 96e533f3db538a24f3d7721bc349a25eb9cdbd1befaee5a0bd6314fb147faabd Lock the shared writer and perform frame I/O only through forward_frame.
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        forward_frame(self.kind, bytes, |kind, payload| {
            frame(
                &mut *self
                    .output
                    .lock()
                    .map_err(|_| io::Error::other("stream lock poisoned"))?,
                kind,
                payload,
            )
        })
    }
    // verus-boundary 59b864887d118afab03a745e4e66878bb5f8ed718132c9e84d489cfba16b98b1 Implement std::io::Write on an unbuffered adapter. Each frame already flushes its sink.
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary cc947508470dcfc5e44571ec0f931e099a1d5c93913360d0538838d2abcd7065 Bind read_request, admit_observed and deliver to serde, process forwarding and the locked frame writer.
pub fn serve(
    mut input: impl BufRead,
    output: impl Write + Send,
    invoke: impl FnOnce(
        &CommandSpec,
        &[u8],
        &str,
        Duration,
        ProcessForward<'_>,
    ) -> Result<ProcessResult, String>,
) -> Result<(), String> {
    use crate::command_stream::{COMMAND_HEADER_BYTES, deliver, read_request};
    let mut line = vec![];
    (&mut input)
        .take(COMMAND_HEADER_BYTES as u64 + 1)
        .read_until(b'\n', &mut line)
        .map_err(|e| e.to_string())?;
    let (request, bytes) = read_request(
        &line,
        true,
        |header| {
            let request: Request = crate::decode(header)?;
            admit_observed(
                request.timeout.as_secs(),
                request.timeout.subsec_nanos(),
                request.command.timeout_seconds,
                request,
            )
        },
        |limit| {
            let mut bytes = Vec::new();
            input
                .take(limit)
                .read_to_end(&mut bytes)
                .map_err(|e| e.to_string())?;
            Ok(bytes)
        },
    )?;
    let output = Mutex::new(output);
    let result = invoke(
        &request.command,
        &bytes,
        &request.expected_sha256,
        request.timeout,
        ProcessForward {
            stdout: &mut Stream {
                output: &output,
                kind: b'O',
            },
            stderr: &mut Stream {
                output: &output,
                kind: b'E',
            },
        },
    );
    deliver(result, |observed| {
        let ProcessResult {
            stdout_bytes,
            stderr_bytes,
            ..
        } = &observed;
        let StreamSizes {
            stdout_size,
            stderr_size,
        } = CapturedStreams {
            stdout_bytes,
            stderr_bytes,
        }
        .sizes();
        let terminal = json!({
            "argv":observed.argv,"cwd":observed.cwd,"launcher_pid":observed.launcher_pid,"child_pid":observed.child_pid,
            "executable":observed.executable,"sha256":observed.sha256,"environment_digest":observed.environment_digest,
            "exit_signal":observed.exit_signal,"exit_code":observed.exit_code,"failure":observed.failure,
            "stdout_complete":observed.stdout_complete,"stderr_complete":observed.stderr_complete,
            "stdout_size":stdout_size,"stderr_size":stderr_size,
            "stdout_sha256":observed.stdout_sha256,"stderr_sha256":observed.stderr_sha256
        });
        frame(
            &mut output.into_inner().map_err(|_| "stream lock poisoned")?,
            b'T',
            &serde_json::to_vec(&terminal).map_err(|e| e.to_string())?,
        )
        .map_err(|e| e.to_string())
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 39f8b24b500247b8da58866dfd8b61a6e2a7f63d2c9e9bc5474c78563e076af5 Connect standard streams and the working directory to the native forwarding engine.
pub(crate) fn command(root: &Path) -> Result<(), String> {
    serve(
        io::stdin().lock(),
        io::stdout(),
        |spec, input, digest, timeout, forward| {
            run_process_observed_forwarded_for(root, spec, input, digest, timeout, forward)
        },
    )
}
