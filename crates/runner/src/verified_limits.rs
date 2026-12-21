//! 执行器、登记和路由共用的资源上限判断。
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "command_stream.rs"]
mod command_stream;
#[cfg(not(verus_keep_ghost))]
pub use crate::command_stream::{
    command_header, command_input, deliver, launch, read_request, record_bound, stream_result,
};
#[cfg(verus_keep_ghost)]
pub use command_stream::{
    command_header, command_input, deliver, launch, read_request, record_bound, stream_result,
};

#[cfg(verus_keep_ghost)]
#[path = "observed_command.rs"]
mod observed_command;
#[cfg(not(verus_keep_ghost))]
pub use crate::observed_command::{acquisition_within, admit_observed, forward_frame};
#[cfg(verus_keep_ghost)]
pub use observed_command::{acquisition_within, admit_observed, forward_frame};

#[path = "process_failures.rs"]
pub(crate) mod process_failures;

#[cfg(verus_keep_ghost)]
#[path = "process_child.rs"]
mod process_child;
#[cfg(not(verus_keep_ghost))]
pub use crate::process_child::{
    ProbeAction, apply_probe, cleanup_child, collect_probe, install_waiter, mark_waited,
    probe_action, resolve_status, signal_owned,
};
#[cfg(verus_keep_ghost)]
pub use process_child::{
    ProbeAction, apply_probe, cleanup_child, collect_probe, install_waiter, mark_waited,
    probe_action, resolve_status, signal_owned,
};

#[cfg(verus_keep_ghost)]
#[path = "process_fds.rs"]
mod process_fds;
#[cfg(not(verus_keep_ghost))]
pub use crate::process_fds::{
    admit_fd, bind_carriers, descriptors_present, directory_held, forward_once, inherited_list,
    keep_scope, ownership_source, replace_carriers, select_private_copy, transfer_flag,
    transfer_group,
};
#[cfg(verus_keep_ghost)]
pub use process_fds::{
    admit_fd, bind_carriers, descriptors_present, directory_held, forward_once, inherited_list,
    keep_scope, ownership_source, replace_carriers, select_private_copy, transfer_flag,
    transfer_group,
};

#[cfg(verus_keep_ghost)]
#[path = "retained_artifacts/session/descriptors.rs"]
mod descriptor_batch;
#[cfg(not(verus_keep_ghost))]
pub use crate::retained_artifacts::session::descriptors::{
    BatchError, DESCRIPTOR_BATCH, descriptor_result, send_descriptor_batch, send_packed,
};
#[cfg(verus_keep_ghost)]
pub use descriptor_batch::{
    BatchError, DESCRIPTOR_BATCH, descriptor_result, send_descriptor_batch, send_packed,
};

#[cfg(verus_keep_ghost)]
#[path = "retained_artifacts/session.rs"]
#[rustfmt::skip]
mod removal_session;
#[cfg(not(verus_keep_ghost))]
pub use crate::retained_artifacts::session::protocol;
#[cfg(not(verus_keep_ghost))]
pub use crate::retained_artifacts::session::{
    AcquisitionError, Frame, acquire_removal, collect_original, frame_state,
};
#[cfg(verus_keep_ghost)]
pub use removal_session::protocol;
#[cfg(verus_keep_ghost)]
pub use removal_session::{
    AcquisitionError, Frame, acquire_removal, collect_original, frame_state,
};

verus! {

pub struct CapturedStreams<'a> {
    pub stdout_bytes: &'a [u8],
    pub stderr_bytes: &'a [u8],
}

pub struct StreamSizes {
    pub stdout_size: usize,
    pub stderr_size: usize,
}

impl<'a> CapturedStreams<'a> {
    pub fn sizes(&self) -> (sizes: StreamSizes)
        ensures
            sizes.stdout_size == self.stdout_bytes.len(),
            sizes.stderr_size == self.stderr_bytes.len(),
    {
        StreamSizes {
            stdout_size: self.stdout_bytes.len(),
            stderr_size: self.stderr_bytes.len(),
        }
    }
}

pub const MAX_OUTPUT_BYTES: usize = 67_108_864;

pub fn valid_field(bytes: &[u8], key: bool) -> (ok: bool)
    ensures ok == ((!key || bytes.len() > 0) && forall|i:int| 0 <= i < bytes.len() ==>
        (#[trigger] bytes@[i]) != 0 && (!key || bytes@[i] != 61)),
{
    if key && bytes.is_empty() { return false; }
    let mut i = 0;
    while i < bytes.len()
        invariant
            i <= bytes.len(),
            forall|j:int| 0 <= j < i ==> (#[trigger] bytes@[j]) != 0 && (!key || bytes@[j] != 61),
        decreases bytes.len() - i,
    {
        if bytes[i] == 0 || (key && bytes[i] == 61) { return false; }
        i += 1;
    }
    true
}

pub fn command_arguments(program: &[u8], args: &[String]) -> (ok: bool)
    ensures ok == (program.len() > 0 && !program@.contains(0u8) &&
        forall|i:int| 0 <= i < args.len() ==> !vstd::utf8::encode_utf8(args@[i]@).contains(0u8)),
{
    if program.is_empty() || !valid_field(program, false) { return false; }
    let mut i = 0;
    while i < args.len()
        invariant
            i <= args.len(),
            forall|j:int| 0 <= j < i ==> !vstd::utf8::encode_utf8(args@[j]@).contains(0u8),
        decreases args.len() - i,
    {
        if !valid_field(args[i].as_str().as_bytes(), false) { return false; }
        i += 1;
    }
    true
}

pub open spec fn output_limit(bytes: usize) -> bool {
    0 < bytes && bytes <= MAX_OUTPUT_BYTES
}

pub open spec fn execution_bounds(timeout_seconds: u64, output_bytes: usize) -> bool {
    0 < timeout_seconds && output_limit(output_bytes)
}

pub fn valid_output_limit(bytes: usize) -> (valid: bool)
    ensures valid == output_limit(bytes),
{
    bytes > 0 && bytes <= MAX_OUTPUT_BYTES
}

pub fn valid_execution_bounds(timeout_seconds: u64, output_bytes: usize) -> (valid: bool)
    ensures valid == execution_bounds(timeout_seconds, output_bytes),
{
    timeout_seconds > 0 && valid_output_limit(output_bytes)
}

}
