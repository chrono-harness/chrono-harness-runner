//! 字符串 CLI 的完整参数顺序与首个解码失败；OS 解码由标准库提供。
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(all(verus_keep_ghost, not(feature = "linked-identifiers")))]
pub use crate::verified_status::identifiers;
#[cfg(all(verus_keep_ghost, feature = "linked-identifiers"))]
pub extern crate chrono_identifiers as identifiers;
#[cfg(not(verus_keep_ghost))]
use crate::verified_identifiers as identifiers;

#[cfg(verus_keep_ghost)]
#[path = "trace_source.rs"]
mod trace_source;
#[cfg(not(verus_keep_ghost))]
pub use crate::trace_source::publish_new_callsite;
#[cfg(verus_keep_ghost)]
pub use trace_source::publish_new_callsite;

#[cfg(verus_keep_ghost)]
#[path = "diagnostic_session.rs"]
pub(crate) mod diagnostic_session;
#[cfg(not(verus_keep_ghost))]
pub use crate::diagnostic_session::{take_matching_front, writer_record_matches};
#[cfg(verus_keep_ghost)]
pub use diagnostic_session::{take_matching_front, writer_record_matches};

#[cfg(verus_keep_ghost)]
#[path = "process_error.rs"]
mod process_error;
#[cfg(not(verus_keep_ghost))]
pub use crate::process_error::received_source;
#[cfg(verus_keep_ghost)]
pub use process_error::received_source;

#[cfg(verus_keep_ghost)]
#[path = "publication.rs"]
pub(crate) mod publication;
#[cfg(not(verus_keep_ghost))]
pub use crate::publication::{channel_failures, needs_separator};
#[cfg(verus_keep_ghost)]
pub use publication::{channel_failures, needs_separator};

#[cfg(verus_keep_ghost)]
#[path = "short_console.rs"]
pub(crate) mod short_console;
#[cfg(not(verus_keep_ghost))]
pub use crate::short_console::{completed, display_operation, original_locator};
#[cfg(verus_keep_ghost)]
pub use short_console::{display_operation, original_locator};

verus! {

pub(crate) open spec fn locale_is_set(value: Option<String>) -> bool {
    value is Some && value->Some_0@.len() != 0
}

pub(crate) open spec fn chinese_locale(bytes: Seq<u8>) -> bool {
    bytes == "zh".spec_bytes() || bytes == "zh-CN".spec_bytes()
        || (bytes.len() >= 5 && bytes.take(5) == "zh_CN".spec_bytes())
}

fn message_for_locale(locale: &str, english: &'static str, chinese: &'static str)
    -> (out: &'static str)
    ensures out == if chinese_locale(locale.spec_bytes()) { chinese } else { english },
{
    let bytes = locale.as_bytes();
    if identifiers::equal_bytes(bytes, "zh".as_bytes())
        || identifiers::equal_bytes(bytes, "zh-CN".as_bytes())
        || (bytes.len() >= 5 && identifiers::equal_bytes(&bytes[..5], "zh_CN".as_bytes()))
    {
        chinese
    } else {
        english
    }
}

/// Query only as far as the first readable nonempty locale.
pub(crate) fn localized_message<F: Fn(&'static str) -> Option<String>>(
    english: &'static str, chinese: &'static str, read: F,
) -> (out: &'static str)
    requires
        read.requires(("LC_ALL",)),
        forall|first: Option<String>| #[trigger] read.ensures(("LC_ALL",), first)
            && !locale_is_set(first) ==> read.requires(("LC_MESSAGES",)),
        forall|first: Option<String>, second: Option<String>|
            #[trigger] read.ensures(("LC_ALL",), first)
            && #[trigger] read.ensures(("LC_MESSAGES",), second)
            && !locale_is_set(first) && !locale_is_set(second) ==> read.requires(("LANG",)),
    ensures exists|first: Option<String>| #[trigger] read.ensures(("LC_ALL",), first)
        && if locale_is_set(first) {
            out == if chinese_locale(vstd::utf8::encode_utf8(first->Some_0@)) { chinese } else { english }
        } else {
            exists|second: Option<String>| #[trigger] read.ensures(("LC_MESSAGES",), second)
            && if locale_is_set(second) {
                out == if chinese_locale(vstd::utf8::encode_utf8(second->Some_0@)) { chinese } else { english }
            } else {
                exists|third: Option<String>| #[trigger] read.ensures(("LANG",), third)
                && out == if locale_is_set(third) && chinese_locale(vstd::utf8::encode_utf8(third->Some_0@)) {
                    chinese
                } else { english }
            }
        },
{
    let first = read("LC_ALL");
    assert(read.ensures(("LC_ALL",), first));
    if let Some(ref locale) = first {
        if !locale.is_empty() {
            return message_for_locale(locale.as_str(), english, chinese);
        }
    }
    let second = read("LC_MESSAGES");
    assert(read.ensures(("LC_MESSAGES",), second));
    if let Some(ref locale) = second {
        if !locale.is_empty() {
            return message_for_locale(locale.as_str(), english, chinese);
        }
    }
    let third = read("LANG");
    assert(read.ensures(("LANG",), third));
    if let Some(ref locale) = third {
        if !locale.is_empty() {
            return message_for_locale(locale.as_str(), english, chinese);
        }
    }
    english
}

/// Return the original failed operation and its stream phase.
pub fn publish_bytes<S, E, W, F>(state: S, write: W, flush: F)
    -> (out: (S, Result<(), (E, &'static str)>))
    where W: FnOnce(S) -> (S, Result<(), E>), F: FnOnce(S) -> (S, Result<(), E>),
    requires write.requires((state,)), forall|s: S| flush.requires((s,)),
    ensures exists|written: S, first: Result<(), E>|
        #[trigger] write.ensures((state,), (written, first)) &&
        match first {
            Err(error) => out == (written, Err::<(), (E, &str)>((error, "write"))),
            Ok(()) => exists|finished: S, last: Result<(), E>|
                #[trigger] flush.ensures((written,), (finished, last)) &&
                out == (finished, match last { Ok(()) => Ok::<(), (E, &str)>(()), Err(error) => Err((error, "flush")) }),
        },
{
    let (written, result) = write(state);
    match result {
        Err(error) => (written, Err((error, "write"))),
        Ok(()) => {
            let (finished, result) = flush(written);
            (finished, match result { Ok(()) => Ok(()), Err(error) => Err((error, "flush")) })
        },
    }
}

pub struct InvalidArgument {
    pub argv_index: usize,
    pub argument_index: Option<usize>,
}

pub const MAX_JUDGE_REQUEST_BYTES: usize = 64 * 1024 * 1024;
pub const JUDGE_READ_LIMIT: u64 = 64 * 1024 * 1024 + 1;

pub enum JudgeMode { Version, Protocol, Usage }

pub open spec fn judge_mode_fields(count: nat, first: Seq<char>, second: Seq<char>) -> JudgeMode {
    if count == 1 && first == "--version"@ {
        JudgeMode::Version
    } else if count == 2 && first == "--protocol"@ && second == "chrono-judge/v1"@ {
        JudgeMode::Protocol
    } else { JudgeMode::Usage }
}

pub open spec fn judge_mode_spec(args: Seq<&str>) -> JudgeMode {
    judge_mode_fields(args.len(), if args.len() > 0 { args[0]@ } else { Seq::empty() },
        if args.len() > 1 { args[1]@ } else { Seq::empty() })
}

pub fn judge_mode(args: &[&str]) -> (mode: JudgeMode)
    ensures mode == judge_mode_spec(args@),
{
    if args.len() == 1 && identifiers::equal_text(args[0], "--version") {
        JudgeMode::Version
    } else if args.len() == 2
        && identifiers::equal_text(args[0], "--protocol")
        && identifiers::equal_text(args[1], "chrono-judge/v1") {
        JudgeMode::Protocol
    } else { JudgeMode::Usage }
}

/// 实际字符串参数只借用最多两项；原数量参与判定，不复制名称或另建向量。
pub fn judge_owned_mode(args: &[String]) -> (mode: JudgeMode)
    ensures mode == judge_mode_fields(args.len() as nat,
        if args.len() > 0 { args[0]@ } else { Seq::empty() },
        if args.len() > 1 { args[1]@ } else { Seq::empty() }),
{
    if args.len() == 1 { judge_mode(&[args[0].as_str()]) }
    else if args.len() == 2 { judge_mode(&[args[0].as_str(), args[1].as_str()]) }
    else { JudgeMode::Usage }
}

pub fn judge_request_admissible(read_ok: bool, length: usize) -> (allowed: bool)
    ensures allowed == (read_ok && length <= 67108864),
{
    read_ok && length <= MAX_JUDGE_REQUEST_BYTES
}

pub enum JudgeOutcome<E> {
    Version,
    Usage,
    ReadBound,
    Codec(E),
    OutputFailed,
    Delivered(u8),
}

#[verifier::prophetic]
pub open spec fn judge_publish_result<S, E, WE, O>(
    state: S, bytes: Vec<u8>, exit: u8, publish: O, out: (S, JudgeOutcome<E>),
) -> bool where O: FnOnce(S, Vec<u8>) -> (S, Result<(), WE>),
{
    exists|after: S, result: Result<(), WE>|
        #[trigger] publish.ensures((state, bytes), (after, result)) && out.0 == after
        && out.1 == match result { Err(_) => JudgeOutcome::<E>::OutputFailed,
            Ok(_) => JudgeOutcome::<E>::Delivered(exit) }
}

#[verifier::prophetic]
pub open spec fn judge_encode_result<S, P, E, WE, C, O>(
    state: S, response: P, exit: u8, encode: C, publish: O, out: (S, JudgeOutcome<E>),
) -> bool where C: FnOnce(S, P) -> (S, Result<Vec<u8>, E>),
    O: FnOnce(S, Vec<u8>) -> (S, Result<(), WE>),
{
    exists|after: S, encoded: Result<Vec<u8>, E>|
        #[trigger] encode.ensures((state, response), (after, encoded))
        && match encoded { Err(error) => out == (after, JudgeOutcome::Codec(error)),
            Ok(bytes) => judge_publish_result(after, bytes, exit, publish, out) }
}

#[verifier::prophetic]
pub open spec fn judge_evaluation_result<S, Q, P, E, WE, J, C, O>(
    state: S, request: Q, judge: J, encode: C, publish: O, out: (S, JudgeOutcome<E>),
) -> bool where J: FnOnce(S, Q) -> (S, P, u8),
    C: FnOnce(S, P) -> (S, Result<Vec<u8>, E>),
    O: FnOnce(S, Vec<u8>) -> (S, Result<(), WE>),
{
    exists|after: S, response: P, exit: u8|
        #[trigger] judge.ensures((state, request), (after, response, exit))
        && judge_encode_result(after, response, exit, encode, publish, out)
}

#[verifier::prophetic]
pub open spec fn judge_decode_result<S, Q, P, E, WE, D, J, C, O>(
    state: S, bytes: Vec<u8>, decode: D, judge: J, encode: C, publish: O, out: (S, JudgeOutcome<E>),
) -> bool where D: FnOnce(S, Vec<u8>) -> (S, Result<Q, E>),
    J: FnOnce(S, Q) -> (S, P, u8), C: FnOnce(S, P) -> (S, Result<Vec<u8>, E>),
    O: FnOnce(S, Vec<u8>) -> (S, Result<(), WE>),
{
    exists|after: S, decoded: Result<Q, E>|
        #[trigger] decode.ensures((state, bytes), (after, decoded))
        && match decoded { Err(error) => out == (after, JudgeOutcome::Codec(error)),
            Ok(request) => judge_evaluation_result(after, request, judge, encode, publish, out) }
}

/// 状态逐阶段转交；规范保留真实接口观察、完整载荷和首错停止后的状态。
#[verifier::prophetic]
pub open spec fn judge_protocol_result<S, Q, P, E, RE, WE, R, D, J, C, O>(
    initial: S, read: R, decode: D, judge: J, encode: C, publish: O,
    out: (S, JudgeOutcome<E>),
) -> bool
    where R: FnOnce(S) -> (S, Result<Vec<u8>, RE>),
        D: FnOnce(S, Vec<u8>) -> (S, Result<Q, E>),
        J: FnOnce(S, Q) -> (S, P, u8),
        C: FnOnce(S, P) -> (S, Result<Vec<u8>, E>),
        O: FnOnce(S, Vec<u8>) -> (S, Result<(), WE>),
{
    exists|s1: S, input: Result<Vec<u8>, RE>|
        #[trigger] read.ensures((initial,), (s1, input))
        && match input {
            Err(_) => out == (s1, JudgeOutcome::<E>::ReadBound),
            Ok(bytes) => if bytes.len() > 67108864 {
                out == (s1, JudgeOutcome::<E>::ReadBound)
            } else {
                judge_decode_result(s1, bytes, decode, judge, encode, publish, out)
            },
        }
}

pub fn run_judge_entry<S, Q, P, E, RE, WE, R, D, J, C, O>(
    state: S, mode: JudgeMode, read: R, decode: D, judge: J, encode: C, publish: O,
) -> (out: (S, JudgeOutcome<E>))
    where R: FnOnce(S) -> (S, Result<Vec<u8>, RE>),
        D: FnOnce(S, Vec<u8>) -> (S, Result<Q, E>),
        J: FnOnce(S, Q) -> (S, P, u8),
        C: FnOnce(S, P) -> (S, Result<Vec<u8>, E>),
        O: FnOnce(S, Vec<u8>) -> (S, Result<(), WE>),
    requires
        read.requires((state,)),
        forall|s: S, bytes: Vec<u8>| decode.requires((s, bytes)),
        forall|s: S, request: Q| judge.requires((s, request)),
        forall|s: S, response: P| encode.requires((s, response)),
        forall|s: S, bytes: Vec<u8>| publish.requires((s, bytes)),
    ensures match mode {
        JudgeMode::Version => out == (state, JudgeOutcome::<E>::Version),
        JudgeMode::Usage => out == (state, JudgeOutcome::<E>::Usage),
        JudgeMode::Protocol => judge_protocol_result(state, read, decode, judge, encode, publish, out),
    },
{
    match mode {
        JudgeMode::Version => return (state, JudgeOutcome::Version),
        JudgeMode::Usage => return (state, JudgeOutcome::Usage),
        JudgeMode::Protocol => {},
    }
    let (state, input) = read(state);
    let bytes = match input {
        Err(_) => return (state, JudgeOutcome::ReadBound),
        Ok(bytes) => bytes,
    };
    if !judge_request_admissible(true, bytes.len()) {
        return (state, JudgeOutcome::ReadBound);
    }
    let (state, decoded) = decode(state, bytes);
    let request = match decoded {
        Err(error) => return (state, JudgeOutcome::Codec(error)),
        Ok(request) => request,
    };
    let (state, response, exit) = judge(state, request);
    let (state, encoded) = encode(state, response);
    let bytes = match encoded {
        Err(error) => return (state, JudgeOutcome::Codec(error)),
        Ok(bytes) => bytes,
    };
    let (state, result) = publish(state, bytes);
    match result {
        Err(_) => (state, JudgeOutcome::OutputFailed),
        Ok(_) => (state, JudgeOutcome::Delivered(exit)),
    }
}

pub fn finish_judge_entry<S, E, V, U, B, F>(
    state: S, outcome: JudgeOutcome<E>, version: V, usage: U, bound: B, codec: F,
) -> (out: (S, u8))
    where V: FnOnce(S) -> S, U: FnOnce(S) -> S, B: FnOnce(S) -> S,
        F: FnOnce(S, E) -> S,
    requires version.requires((state,)), usage.requires((state,)), bound.requires((state,)),
        forall|error: E| codec.requires((state, error)),
    ensures match outcome {
        JudgeOutcome::Version => version.ensures((state,), out.0) && out.1 == 0,
        JudgeOutcome::Usage => usage.ensures((state,), out.0) && out.1 == 2,
        JudgeOutcome::ReadBound => bound.ensures((state,), out.0) && out.1 == 2,
        JudgeOutcome::Codec(error) => codec.ensures((state, error), out.0) && out.1 == 2,
        JudgeOutcome::OutputFailed => out == (state, 2u8),
        JudgeOutcome::Delivered(exit) => out == (state, exit),
    },
{
    match outcome {
        JudgeOutcome::Version => (version(state), 0),
        JudgeOutcome::Usage => (usage(state), 2),
        JudgeOutcome::ReadBound => (bound(state), 2),
        JudgeOutcome::Codec(error) => (codec(state, error), 2),
        JudgeOutcome::OutputFailed => (state, 2),
        JudgeOutcome::Delivered(exit) => (state, exit),
    }
}

pub open spec fn argument_position(index: usize) -> Option<usize> {
    if index == 0 { None } else { Some((index - 1) as usize) }
}

/// 成功保持完整原文、顺序、空串和重复；失败精确返回首个 None。
/// argv[0] 没有用户参数序号，其余参数的序号从零开始。
pub fn decoded_arguments<'a>(arguments: &[Option<&'a str>])
    -> (out: Result<Vec<&'a str>, InvalidArgument>)
    ensures match out {
        Ok(texts) => texts.len() == arguments.len()
            && forall|j: int| 0 <= j < arguments.len() ==> (
                arguments[j].is_some()
                && texts[j]@ == arguments[j].unwrap()@
            ),
        Err(error) => error.argv_index < arguments.len()
            && arguments[error.argv_index as int].is_none()
            && error.argument_index == argument_position(error.argv_index)
            && forall|j: int| 0 <= j < error.argv_index ==> arguments[j].is_some(),
    },
{
    let mut texts: Vec<&'a str> = Vec::new();
    let mut i = 0;
    while i < arguments.len()
        invariant
            i <= arguments.len(), texts.len() == i,
            forall|j: int| 0 <= j < i ==> (
                arguments[j].is_some()
                && texts[j]@ == arguments[j].unwrap()@
            ),
        decreases arguments.len() - i,
    {
        match arguments[i] {
            Some(text) => texts.push(text),
            None => return Err(InvalidArgument {
                argv_index: i,
                argument_index: if i == 0 { None } else { Some(i - 1) },
            }),
        }
        i += 1;
    }
    Ok(texts)
}

}
