//! 执行器、登记和路由共用的资源上限判断。
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

#[cfg(verus_keep_ghost)]
#[path = "../../bulk/src/lib.rs"]
pub mod bulk;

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

pub(crate) mod launch_policy {
    use super::*;
    verus! {

    /// Preserve earlier typed causes. A failed launch publication already
    /// contributes its own evidence error, even if re-reading fails too.
    pub(crate) fn launch_failure<E>(publication_failed:bool, read:Result<(),E>) -> (out:Option<E>)
        ensures out == if publication_failed { None } else { match read {
            Ok(()) => None, Err(e) => Some(e),
        } },
    {
        if publication_failed { return None; }
        match read { Ok(()) => None, Err(e) => Some(e) }
    }

    /// Both launch and stream retention failures preserve a prior process
    /// failure as the primary cause, with the new error attached second.
    pub(crate) fn publication_cause<P,E,T,A,N>(prior:Option<P>, error:E, attach:A, first:N) -> (out:T)
        where A:FnOnce(P,E) -> T, N:FnOnce(E) -> T,
        requires prior is Some ==> attach.requires((prior->Some_0,error)),
            prior is None ==> first.requires((error,)),
        ensures match prior {
            Some(p) => attach.ensures((p,error),out),
            None => first.ensures((error,),out),
        },
    {
        match prior { Some(p) => attach(p,error), None => first(error) }
    }

    /// An original descriptor requires both a host-relative UTF-8 name
    /// and a successful file observation, in that order.
    pub(crate) fn descriptor<P,D,T,H,F>(path:Option<P>, observe:H, record:F) -> (out:Option<T>)
        where H:FnOnce() -> Option<D>, F:FnOnce(P,D) -> T,
        requires path is Some ==> observe.requires(()),
            path is Some ==> forall|d:D| record.requires((path->Some_0,d)),
        ensures match path {
            None => out is None,
            Some(p) => match out {
                None => observe.ensures((),None::<D>),
                Some(t) => exists|d:D| #[trigger] observe.ensures((),Some(d)) && record.ensures((p,d),t),
            },
        },
    {
        let name = path?;
        let digest = observe()?;
        Some(record(name,digest))
    }

    /// Cleanup after a failed launch may unlink only a regular, non-link file.
    /// Absence is already clean. Other metadata failures keep the native cause.
    pub(crate) fn cleanup_original<I,E,N,F,R>(metadata:Result<(bool,bool),(bool,I)>, native:N, refuse:F, remove:R)
        -> (out:Result<(),E>)
        where N:FnOnce(I) -> E, F:FnOnce(bool) -> E, R:FnOnce() -> Result<(),E>,
        requires forall|e:I| native.requires((e,)), refuse.requires((true,)), refuse.requires((false,)), remove.requires(()),
        ensures match metadata {
            Err((missing,e)) => if missing { out is Ok } else { out is Err && native.ensures((e,),out->Err_0) },
            Ok((link,file)) => if link || !file {
                out is Err && refuse.ensures((link,),out->Err_0)
            } else { remove.ensures((),out) },
        },
    {
        match metadata {
            Err((true,_)) => Ok(()),
            Err((false,e)) => Err(native(e)),
            Ok((link,file)) => if link || !file { Err(refuse(link)) } else { remove() },
        }
    }

    /// Check the actual environment without collecting or cloning the map.
    pub open spec fn valid_variable(row: (String, String)) -> bool {
        let key = vstd::utf8::encode_utf8(row.0@);
        let value = vstd::utf8::encode_utf8(row.1@);
        key.len() > 0 && !key.contains(0u8) && !key.contains(61u8) && !value.contains(0u8)
    }

    pub(crate) fn command_valid(program: &[u8], args: &[String],
        env: &std::collections::BTreeMap<String,String>, timeout: u64, limit: usize) -> (ok:bool)
        requires vstd::std_specs::btree::btree_map_wf(env), vstd::laws_cmp::obeys_cmp::<String>(),
        ensures ok == (program.len() > 0 && !program@.contains(0u8)
            && (forall|i:int| 0 <= i < args.len() ==> !vstd::utf8::encode_utf8(args@[i]@).contains(0u8))
            && (forall|row:(String,String)| #[trigger] env@.kv_pairs().contains(row) ==> valid_variable(row))
            && execution_bounds(timeout,limit)),
    {
        if !command_arguments(program,args) { return false; }
        let mut iter = env.iter();
        let ghost items = iter.remaining();
        let ghost rows = items.unref();
        let ghost mut i:int = 0;
        loop
            invariant
                program.len() > 0, !program@.contains(0u8),
                forall|j:int| 0 <= j < args.len() ==> !vstd::utf8::encode_utf8(args@[j]@).contains(0u8),
                iter.remaining() == items.skip(i), rows == items.unref(),
                0 <= i <= rows.len(), rows.to_set() == env@.kv_pairs(),
                forall|j:int| 0 <= j < i ==> valid_variable(#[trigger] rows[j]),
            decreases rows.len() - i,
        {
            match iter.next() {
                None => {
                    assert forall|row:(String,String)| #[trigger] env@.kv_pairs().contains(row)
                        implies valid_variable(row) by {
                        assert(rows.contains(row));
                    }
                    return valid_execution_bounds(timeout,limit);
                },
                Some((key,value)) => {
                    assert(rows[i] == (*key,*value));
                    if !valid_field(key.as_str().as_bytes(),true)
                        || !valid_field(value.as_str().as_bytes(),false) {
                        assert(!valid_variable(rows[i]));
                        assert(env@.kv_pairs().contains(rows[i]));
                        return false;
                    }
                    assert(valid_variable(rows[i]));
                    proof {
                        items.lemma_seq_skip_skip(i);
                        assert(iter.remaining() =~= items.skip(i+1));
                        i = i + 1;
                    }
                },
            }
        }
    }

    /// First acquisition has no expected digest, but like replay it must use
    /// an absolute executable and the declared environment only.
    #[derive(Clone, Copy)]
    pub enum Launch<'a> {
        Inherited,
        First,
        Observed(&'a str),
    }

    impl<'a> Launch<'a> {
        pub(crate) fn digest(self) -> (out:Option<&'a str>)
            ensures match self {
                Self::Observed(digest) => out == Some(digest),
                _ => out is None,
            },
        {
            match self { Self::Observed(value) => Some(value), _ => None }
        }

        pub(crate) fn inherits(self) -> (yes:bool)
            ensures yes == (self is Inherited),
        {
            matches!(self, Self::Inherited)
        }

        pub(crate) fn executable<P,F,B>(self, stdout_limit:usize, absolute:bool, search:F, bound:B)
            -> (out:Result<P,String>)
            where F:FnOnce() -> Result<P,String>, B:FnOnce() -> P,
            requires output_limit(stdout_limit) && self is Inherited ==> search.requires(()),
                output_limit(stdout_limit) && !(self is Inherited) && absolute ==> bound.requires(()),
            ensures if !output_limit(stdout_limit) {
                out is Err && out->Err_0@ == "invalid immutable input transport bound"@
            } else if self is Inherited { search.ensures((),out) }
            else if !absolute {
                out is Err && out->Err_0@ == "bound executable must be absolute; no ambient PATH resolution"@
            } else { out is Ok && bound.ensures((),out->Ok_0) },
        {
            if !valid_output_limit(stdout_limit) {
                return Err("invalid immutable input transport bound".to_string());
            }
            if self.inherits() { return search(); }
            if !absolute {
                return Err("bound executable must be absolute; no ambient PATH resolution".to_string());
            }
            Ok(bound())
        }
    }

    /// A failed image read takes precedence over any digest comparison.
    pub(crate) fn checked_image<E,F>(read:Result<String,E>, expected:Option<&str>, mismatch:F)
        -> (out:Result<String,E>)
        where F:FnOnce() -> E,
        requires read is Ok && expected is Some && expected->Some_0@ != read->Ok_0@ ==> mismatch.requires(()),
        ensures match read {
            Err(e) => out == Err::<String,E>(e),
            Ok(hash) => if expected is Some && expected->Some_0@ != hash@ {
                out is Err && mismatch.ensures((),out->Err_0)
            } else { out == Ok::<String,E>(hash) },
        },
    {
        let hash = read?;
        if let Some(want) = expected {
            if want != hash.as_str() { return Err(mismatch()); }
        }
        Ok(hash)
    }

    pub(crate) fn evidence_paths<P,E,S,T,L>(stdout:S, stderr:T, launch:L) -> (out:Result<(P,P,P),E>)
        where S:FnOnce() -> Result<P,E>, T:FnOnce() -> Result<P,E>, L:FnOnce() -> Result<P,E>,
        requires stdout.requires(()), stderr.requires(()), launch.requires(()),
        ensures match out {
            Ok((s,t,l)) => stdout.ensures((),Ok::<P,E>(s)) && stderr.ensures((),Ok::<P,E>(t))
                && launch.ensures((),Ok::<P,E>(l)),
            Err(e) => stdout.ensures((),Err::<P,E>(e)) || (exists|s:P| #[trigger] stdout.ensures((),Ok::<P,E>(s))
                && (stderr.ensures((),Err::<P,E>(e)) || (exists|t:P| #[trigger] stderr.ensures((),Ok::<P,E>(t))
                    && launch.ensures((),Err::<P,E>(e))))),
        },
    {
        let s = stdout()?;
        let t = stderr()?;
        let l = launch()?;
        Ok((s,t,l))
    }

    /// Presence failures precede comparisons, in receipt order.
    pub(crate) struct LaunchBounds {
        pub child_pid:u32,
        pub launcher_pid:u32,
        pub timeout_seconds:u64,
        pub output_limit_bytes:usize,
    }

    pub(crate) fn receipt_bounds(child:Option<u32>, launcher:Option<u32>, timeout:Option<u64>,
        limit:Option<usize>) -> (out:Result<LaunchBounds,&'static str>)
        ensures if child is None { out == Err::<LaunchBounds,&str>("process receipt missing child identity") }
            else if launcher is None { out == Err::<LaunchBounds,&str>("process receipt missing launcher identity") }
            else if timeout is None { out == Err::<LaunchBounds,&str>("process receipt missing timeout bound") }
            else if limit is None { out == Err::<LaunchBounds,&str>("process receipt missing output bound") }
            else { out is Ok && child == Some(out->Ok_0.child_pid) && launcher == Some(out->Ok_0.launcher_pid)
                && timeout == Some(out->Ok_0.timeout_seconds) && limit == Some(out->Ok_0.output_limit_bytes) },
    {
        Ok(LaunchBounds {
            child_pid: child.ok_or("process receipt missing child identity")?,
            launcher_pid: launcher.ok_or("process receipt missing launcher identity")?,
            timeout_seconds: timeout.ok_or("process receipt missing timeout bound")?,
            output_limit_bytes: limit.ok_or("process receipt missing output bound")?,
        })
    }

    pub(crate) struct LaunchText<'a> {
        pub argv:&'a [String],
        pub digest:&'a str,
        pub environment:&'a str,
        pub ownership:Option<&'a str>,
        pub stdin:&'a str,
    }

    pub open spec fn same_arguments(left:&[String], right:&[String]) -> bool {
        left.len() == right.len() && forall|i:int| 0 <= i < left.len() ==>
            (#[trigger] left@[i])@ == right@[i]@
    }

    fn arguments_equal(left:&[String], right:&[String]) -> (ok:bool)
        ensures ok == same_arguments(left,right),
    {
        if left.len() != right.len() { return false; }
        let mut i = 0;
        while i < left.len()
            invariant i <= left.len(), left.len() == right.len(),
                forall|j:int| 0 <= j < i ==> (#[trigger] left@[j])@ == right@[j]@,
            decreases left.len() - i,
        {
            if left[i].as_str() != right[i].as_str() { return false; }
            i += 1;
        }
        true
    }

    pub open spec fn rejected(row:(&'static str,bool)) -> Option<&'static str> {
        if row.1 { None } else { Some(row.0) }
    }

    fn rejected_fields(checks:&[(&'static str,bool)]) -> (out:Result<(),Vec<&'static str>>)
        ensures match out {
            Ok(()) => checks@.filter_map(|r:(&'static str,bool)| rejected(r)).len() == 0,
            Err(fields) => fields.len() > 0 && fields@ == checks@.filter_map(|r:(&'static str,bool)| rejected(r)),
        },
    {
        let mut failures = Vec::new();
        let mut i = 0;
        while i < checks.len()
            invariant i <= checks.len(), failures@ == checks@.take(i as int).filter_map(|r:(&'static str,bool)| rejected(r)),
            decreases checks.len() - i,
        {
            proof { checks@.lemma_filter_map_take_succ(|r:(&'static str,bool)| rejected(r), i as int); }
            let (name,passed) = checks[i];
            if !passed { failures.push(name); }
            i += 1;
        }
        assert(checks@.take(i as int) =~= checks@);
        if failures.is_empty() { Ok(()) } else { Err(failures) }
    }

    pub(crate) open spec fn launch_checks(schema:&str, seen:LaunchBounds, expected:LaunchBounds,
        actual:LaunchText, receipt:LaunchText, cwd_equal:bool, executable_equal:bool)
        -> Seq<(&'static str,bool)>
    {
        seq![
            ("schema", schema@ == "chrono-process-launch/v2"@),
            ("launcher_pid", seen.launcher_pid == expected.launcher_pid && expected.launcher_pid != 0),
            ("child_pid", seen.child_pid == expected.child_pid && expected.child_pid != 0),
            ("argv", same_arguments(actual.argv,receipt.argv)),
            ("cwd", cwd_equal),
            ("executable", executable_equal),
            ("executable_sha256", actual.digest@ == receipt.digest@),
            ("environment_digest", actual.environment@ == receipt.environment@),
            ("ownership_fds", match (actual.ownership,receipt.ownership) {
            (Some(a),Some(b)) => a@ == b@, (None,None) => true, _ => false,
            }),
            ("stdin_sha256", actual.stdin@ == receipt.stdin@),
            ("timeout_seconds", seen.timeout_seconds == expected.timeout_seconds),
            ("output_limit_bytes", seen.output_limit_bytes == expected.output_limit_bytes),
        ]
    }

    /// Compare all fields in wire diagnostic order, including both nonzero PID
    /// obligations. Path equality uses the platform's native Path semantics.
    pub(crate) fn check_launch(schema:&str, seen:LaunchBounds, expected:LaunchBounds,
        actual:LaunchText, receipt:LaunchText, cwd_equal:bool, executable_equal:bool)
        -> (out:Result<(),Vec<&'static str>>)
        ensures ({
            let failures = launch_checks(schema,seen,expected,actual,receipt,cwd_equal,executable_equal).filter_map(|r:(&'static str,bool)| rejected(r));
            match out {
                Ok(()) => failures.len() == 0,
                Err(fields) => fields.len() > 0 && fields@ == failures,
            }
        }),
    {
        let ownership_equal = match (actual.ownership,receipt.ownership) {
            (Some(a),Some(b)) => a == b, (None,None) => true, _ => false,
        };
        let checks = [
            ("schema",schema == "chrono-process-launch/v2"),
            ("launcher_pid",seen.launcher_pid == expected.launcher_pid && expected.launcher_pid != 0),
            ("child_pid",seen.child_pid == expected.child_pid && expected.child_pid != 0),
            ("argv",arguments_equal(actual.argv,receipt.argv)),
            ("cwd",cwd_equal),
            ("executable",executable_equal),
            ("executable_sha256",actual.digest == receipt.digest),
            ("environment_digest",actual.environment == receipt.environment),
            ("ownership_fds",ownership_equal),
            ("stdin_sha256",actual.stdin == receipt.stdin),
            ("timeout_seconds",seen.timeout_seconds == expected.timeout_seconds),
            ("output_limit_bytes",seen.output_limit_bytes == expected.output_limit_bytes),
        ];
        assert(checks@ =~= launch_checks(schema,seen,expected,actual,receipt,cwd_equal,executable_equal));
        rejected_fields(&checks)
    }

    }
}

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

/// Never relabel an explicit scope or authorize a misdirected offer.
pub fn mark_child_offer(scoped: bool, target: Option<&str>, operation: &str) -> (mark: bool)
    ensures mark == (!scoped && target is Some && target->Some_0@ == operation@),
{
    match target {
        Some(value) => !scoped && str::eq(value, operation),
        None => false,
    }
}

/// Only an unchanged offer addressed to a different data operation belongs to the parent.
pub fn inherited_data_offer(scope: &str, digest: &str, target: &str, service: &str) -> (outer: bool)
    ensures outer == (scope@ == digest@ && target@ != service@),
{
    str::eq(scope, digest) && !str::eq(target, service)
}

/// A complete short-check response may outgrow the pipe but must fit one original.
pub fn addressed_response(offered: bool, unique: bool, bound: bool, bytes: u64, pipe: u64)
    -> (valid: bool)
    ensures valid == (offered && unique && bound && 0 < pipe <= 67108864
        && bytes <= 67108864 && (bytes > pipe || bytes == 67108864)),
{
    offered && unique && bound && pipe > 0 && pipe <= 67_108_864
        && bytes <= 67_108_864 && (bytes > pipe || bytes == 67_108_864)
}

pub fn original_response_matches(length: usize, expected: u64, newline: bool,
    status_matches: bool, nested: bool) -> (valid: bool)
    ensures valid == (length as int == expected as int && newline && status_matches && !nested),
{
    length as u64 == expected && newline && status_matches && !nested
}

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
