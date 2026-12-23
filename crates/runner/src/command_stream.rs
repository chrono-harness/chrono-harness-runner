//! Transport a host-selected command to the runner without encoding its binary streams.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub const COMMAND_HEADER_BYTES: usize = 1_048_576;
pub const COMMAND_INPUT_BYTES: usize = 67_108_864;

pub open spec fn header_valid(line: &[u8]) -> bool {
    0 < line.len() <= 1_048_576 && line@[line.len() - 1] == 10u8
}

pub fn command_header(line: &[u8]) -> (ok: bool)
    ensures ok == header_valid(line),
{
    !line.is_empty() && line.len() <= COMMAND_HEADER_BYTES && line[line.len() - 1] == 10
}

pub fn command_input(length: usize) -> (ok: bool)
    ensures ok == (length <= 67_108_864),
{
    length <= COMMAND_INPUT_BYTES
}

/// A malformed header must not reach the decoder. A failed decoder must
/// not consume the body, which can come from a blocking pipe.
pub fn read_request<'a, T, D, B>(
    line: &'a [u8], observed: bool, decode: D, read: B,
) -> (out: Result<(T, Vec<u8>), String>)
    where D: FnOnce(&'a [u8]) -> Result<T, String>,
          B: FnOnce(u64) -> Result<Vec<u8>, String>,
    requires
        header_valid(line) ==> decode.requires((line,)),
        header_valid(line) && (exists|t: T| #[trigger] decode.ensures((line,), Ok(t)))
            ==> read.requires((67_108_865u64,)),
    ensures if !header_valid(line) {
        out is Err && out->Err_0@ == if observed {
            "observed command requires a JSON line of at most 1 MiB"@
        } else {
            "E_PROCESS: command specification must be a JSON line of at most 1 MiB"@
        }
    } else {
        exists|decoded: Result<T, String>| #[trigger] decode.ensures((line,), decoded)
            && match decoded {
                Err(e) => out == Err::<(T, Vec<u8>), String>(e),
                Ok(t) => exists|body: Result<Vec<u8>, String>| #[trigger] read.ensures((67_108_865u64,), body)
                    && match body {
                        Err(e) => out == Err::<(T, Vec<u8>), String>(e),
                        Ok(bytes) => if bytes.len() <= 67_108_864 {
                            out == Ok::<(T, Vec<u8>), String>((t, bytes))
                        } else {
                            out is Err && out->Err_0@ == if observed {
                                "observed command input exceeds 64 MiB"@
                            } else {
                                "E_PROCESS: command input exceeds 64 MiB"@
                            }
                        },
                    },
            }
    },
{
    if !command_header(line) {
        return Err(if observed {
            "observed command requires a JSON line of at most 1 MiB".to_string()
        } else {
            "E_PROCESS: command specification must be a JSON line of at most 1 MiB".to_string()
        });
    }
    let request = match decode(line) { Ok(t) => t, Err(e) => return Err(e) };
    let bytes = match read(COMMAND_INPUT_BYTES as u64 + 1) { Ok(b) => b, Err(e) => return Err(e) };
    if !command_input(bytes.len()) {
        return Err(if observed {
            "observed command input exceeds 64 MiB".to_string()
        } else {
            "E_PROCESS: command input exceeds 64 MiB".to_string()
        });
    }
    Ok((request, bytes))
}

pub fn launch<'a, T, F, G>(identity: Option<&'a str>, bound: F, plain: G) -> (out: T)
    where F: FnOnce(&'a str) -> T, G: FnOnce() -> T,
    requires match identity {
        Some(digest) => bound.requires((digest,)),
        None => plain.requires(()),
    },
    ensures match identity {
        Some(digest) => bound.ensures((digest,), out),
        None => plain.ensures((), out),
    },
{
    match identity {
        Some(digest) => bound(digest),
        None => plain(),
    }
}

pub fn record_bound<'a, T, F>(identity: Option<&'a str>, invoke: F) -> (out: Result<T, String>)
    where F: FnOnce(&'a str) -> Result<T, String>,
    requires identity is Some ==> invoke.requires((identity->Some_0,)),
    ensures match identity {
        Some(digest) => invoke.ensures((digest,), out),
        None => out is Err && out->Err_0@ == "E_PROCESS: record-command-v1 requires expected_sha256"@,
    },
{
    match identity {
        Some(digest) => invoke(digest),
        None => Err("E_PROCESS: record-command-v1 requires expected_sha256".to_string()),
    }
}

pub fn stream_result(failure: Option<String>, streams: Streams) -> (out: Result<Streams, String>)
    ensures match failure {
        Some(e) => out == Err::<Streams, String>(e),
        None => out == Ok::<Streams, String>(streams),
    },
{
    completed_value(failure, streams)
}

/// Plain callers reject a recorded failure even after the process has exited.
/// Observed callers keep the entire receipt and do not call this projection.
pub(crate) fn completed_value<T>(failure:Option<String>, value:T) -> (out:Result<T,String>)
    ensures match failure {
        Some(e) => out == Err::<T,String>(e),
        None => out == Ok::<T,String>(value),
    },
{
    match failure { Some(error) => Err(error), None => Ok(value) }
}

/// An invocation error cannot produce a response. A returned record
/// goes to the writer intact, including any recorded process failure.
pub fn deliver<T, F>(result: Result<T, String>, write: F) -> (out: Result<(), String>)
    where F: FnOnce(T) -> Result<(), String>,
    requires result is Ok ==> write.requires((result->Ok_0,)),
    ensures match result {
        Err(e) => out == Err::<(), String>(e),
        Ok(value) => write.ensures((value,), out),
    },
{
    match result {
        Err(e) => Err(e),
        Ok(value) => write(value),
    }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::{CommandSpec, run_process, run_process_observed};
#[cfg(not(verus_keep_ghost))]
use serde::Serialize;
#[cfg(not(verus_keep_ghost))]
use std::io::{BufRead, Read, Write};
#[cfg(not(verus_keep_ghost))]
use std::path::Path;

#[cfg(not(verus_keep_ghost))]
#[derive(Serialize)]
struct Lengths {
    exit_code: i32,
    stdout_length: usize,
    stderr_length: usize,
}

pub type Streams = (i32, Vec<u8>, Vec<u8>);

#[cfg(not(verus_keep_ghost))]
// verus-boundary 26fd2ce20b8e45bd0f8d585183a9e22b89fd8adf71437257bc273edd81490ea9 Adapt the two process engine calls to launch and pass native results to stream_result.
fn run(
    root: &Path,
    spec: &CommandSpec,
    bytes: &[u8],
    identity: Option<&str>,
) -> Result<Streams, String> {
    let result = launch(
        identity,
        |digest| run_process_observed(root, spec, bytes, digest),
        || run_process(root, spec, bytes),
    )?;
    stream_result(
        result.failure,
        (result.exit_code, result.stdout_bytes, result.stderr_bytes),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 4e56e442124e6fc9a3fe2cce82e26cbbd6f4a46aefd59bc8d347bf3595c05dd7 Lock standard streams and bind the working directory to the native process engine.
pub(crate) fn command(root: &Path) -> Result<(), String> {
    serve(
        std::io::stdin().lock(),
        std::io::stdout().lock(),
        |spec, bytes, identity| run(root, spec, bytes, identity),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 0f6d68f6d4c932310b2ce67908769ddc979fa1fc045d1ecc0f07dbcba5ab40f7 Read a UTF-8 line and supply serde decoding and bounded pipe reads to read_request.
fn request(mut input: impl BufRead) -> Result<(CommandSpec, Vec<u8>, Option<String>), String> {
    let mut header = String::new();
    (&mut input)
        .take(COMMAND_HEADER_BYTES as u64 + 1)
        .read_line(&mut header)
        .map_err(|error| error.to_string())?;
    let ((spec, identity), bytes) = read_request(
        header.as_bytes(),
        false,
        |line| {
            let mut fields: serde_json::Map<String, serde_json::Value> = crate::decode(line)?;
            let identity = fields
                .remove("expected_sha256")
                .map(serde_json::from_value::<String>)
                .transpose()
                .map_err(|e| e.to_string())?;
            let spec = serde_json::from_value(serde_json::Value::Object(fields))
                .map_err(|e| e.to_string())?;
            Ok((spec, identity))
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
    Ok((spec, bytes, identity))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 34b26163761b44056717f3a578fd43a7749f72ed259fbfe8ec054afb2611518f Connect record_bound to the process engine and serialize the original record via deliver.
pub fn serve_record(
    input: impl BufRead,
    mut output: impl Write,
    invoke: impl FnOnce(&CommandSpec, &[u8], &str) -> Result<crate::ProcessResult, String>,
) -> Result<(), String> {
    let (spec, bytes, identity) = request(input)?;
    let result = record_bound(identity.as_deref(), |digest| invoke(&spec, &bytes, digest));
    deliver(result, |original| {
        serde_json::to_writer(&mut output, &original).map_err(|e| e.to_string())?;
        output.flush().map_err(|e| e.to_string())
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ea55b4d8d96ac6c4fad209e4eb4ce973d0880fc2a025c8ba0e755386140176ab Lock standard streams and bind the observed process engine to the record protocol.
pub(crate) fn record(root: &Path) -> Result<(), String> {
    serve_record(
        std::io::stdin().lock(),
        std::io::stdout().lock(),
        |spec, bytes, digest| run_process_observed(root, spec, bytes, digest),
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary b152d57f455f2a477fec451fa0b95db20be76d689315c71ba4638518882c714e Invoke the supplied process adapter and write the length header and binary streams via deliver.
pub fn serve(
    input: impl BufRead,
    mut output: impl Write,
    invoke: impl FnOnce(&CommandSpec, &[u8], Option<&str>) -> Result<Streams, String>,
) -> Result<(), String> {
    let (spec, bytes, identity) = request(input)?;
    let result = invoke(&spec, &bytes, identity.as_deref());
    deliver(result, |(exit_code, stdout, stderr)| {
        let sizes = crate::verified_limits::CapturedStreams {
            stdout_bytes: &stdout,
            stderr_bytes: &stderr,
        }
        .sizes();
        let lengths = Lengths {
            exit_code,
            stdout_length: sizes.stdout_size,
            stderr_length: sizes.stderr_size,
        };
        serde_json::to_writer(&mut output, &lengths).map_err(|error| error.to_string())?;
        output
            .write_all(b"\n")
            .and_then(|()| output.write_all(&stdout))
            .and_then(|()| output.write_all(&stderr))
            .and_then(|()| output.flush())
            .map_err(|error| error.to_string())
    })
}
