//! Read the runner's public tracing events in an isolated test process.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use chrono_harness::verus;
#[cfg(not(verus_keep_ghost))]
use std::{
    io::{self, Write},
    sync::{Arc, Mutex},
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
// A trace is acknowledged only after the full original slice was written.
fn write_event<'a, F: FnOnce(&'a [u8])>(
    bytes: &'a [u8], write_all: F,
) -> (n: usize)
    requires write_all.requires((bytes,)),
    ensures n == bytes.len(), write_all.ensures((bytes,), ()),
{
    write_all(bytes);
    bytes.len()
}
}

#[cfg(not(verus_keep_ghost))]
struct CheckedWriter<W>(Arc<Mutex<W>>);

#[cfg(not(verus_keep_ghost))]
impl<W: Write> Write for CheckedWriter<W> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        Ok(write_event(bytes, |data| {
            self.0
                .lock()
                .unwrap()
                .write_all(data)
                .expect("write original trace")
        }))
    }

    fn flush(&mut self) -> io::Result<()> {
        self.0
            .lock()
            .unwrap()
            .flush()
            .expect("flush original trace");
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
pub fn capture<W: Write + Send + 'static, R>(output: W, run: impl FnOnce() -> R) -> R {
    let writer = Arc::new(Mutex::new(output));
    let events = writer.clone();
    let subscriber = tracing_subscriber::fmt()
        .json()
        .without_time()
        .with_max_level(tracing::Level::DEBUG)
        .with_writer(move || CheckedWriter(events.clone()))
        .finish();
    let result = tracing::subscriber::with_default(subscriber, run);
    CheckedWriter(writer).flush().unwrap();
    result
}
