//! Pass at most one bounded batch over the session's anonymous Unix input socket.
//! The receiver shares the very same open file descriptions, including their locks.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub const DESCRIPTOR_BATCH: usize = 32;

pub enum BatchError<E> { Send(E), MarkerLength }

/// Nonempty SCM_RIGHTS sends carry one marker byte. Preserve native errors.
pub fn send_descriptor_batch<E, F>(count: usize, send: F) -> (out: Result<usize, BatchError<E>>)
    where F: FnOnce() -> Result<usize, E>,
    requires 0 < count ==> send.requires(()),
    ensures if count == 0 { out == Ok::<usize, BatchError<E>>(0usize) } else {
        exists|original: Result<usize, E>| #[trigger] send.ensures((), original)
            && out == match original {
                Ok(1usize) => Ok::<usize, BatchError<E>>(count),
                Ok(_) => Err(BatchError::MarkerLength),
                Err(e) => Err(BatchError::Send(e)),
            }
    },
{
    if count == 0 { return Ok(0); }
    match send() {
        Ok(1) => Ok(count),
        Ok(_) => Err(BatchError::MarkerLength),
        Err(error) => Err(BatchError::Send(error)),
    }
}

/// Never emit a marker without its complete SCM_RIGHTS payload.
pub fn send_packed<F>(packed: bool, transmit: F) -> (out: Result<usize, String>)
    where F: FnOnce() -> Result<usize, String>,
    requires packed ==> transmit.requires(()),
    ensures if packed { transmit.ensures((), out) } else {
        out is Err && out->Err_0@ == "retained descriptors exceed ancillary capacity"@
    },
{
    if !packed {
        return Err("retained descriptors exceed ancillary capacity".to_string());
    }
    transmit()
}

pub fn descriptor_result(batch: Result<usize, BatchError<String>>) -> (out: Result<usize, String>)
    ensures match batch {
        Ok(n) => out == Ok::<usize, String>(n),
        Err(BatchError::Send(e)) => out == Err::<usize, String>(e),
        Err(BatchError::MarkerLength) => out is Err
            && out->Err_0@ == "retained descriptor transfer was incomplete"@,
    },
{
    match batch {
        Ok(n) => Ok(n),
        Err(BatchError::Send(e)) => Err(e),
        Err(BatchError::MarkerLength) => Err("retained descriptor transfer was incomplete".to_string()),
    }
}
}

#[cfg(not(verus_keep_ghost))]
use rustix::net::{SendAncillaryBuffer, SendAncillaryMessage, SendFlags, sendmsg};
#[cfg(not(verus_keep_ghost))]
use std::{io::IoSlice, mem::MaybeUninit, os::fd::AsFd};

#[cfg(not(verus_keep_ghost))]
// verus-boundary be3f030845779ece5ae3610099640da3d1a3bdf94c53c9f35c2a52a30f980e72 Borrow scoped FDs and pass rustix push and sendmsg results to the checked batch functions.
pub(super) fn send(offset: usize) -> Result<usize, String> {
    crate::process_fds::with_scoped_descriptors(offset, DESCRIPTOR_BATCH, |fds| {
        descriptor_result(send_descriptor_batch(fds.len(), || {
            let mut buffer =
                [MaybeUninit::uninit(); rustix::cmsg_space!(ScmRights(DESCRIPTOR_BATCH))];
            let mut messages = SendAncillaryBuffer::new(&mut buffer);
            let packed = messages.push(SendAncillaryMessage::ScmRights(&fds));
            send_packed(packed, || {
                sendmsg(
                    std::io::stdin().as_fd(),
                    &[IoSlice::new(&[1])],
                    &mut messages,
                    SendFlags::empty(),
                )
                .map_err(|error| error.to_string())
            })
        }))
    })
}
