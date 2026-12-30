//! Process evidence retains native errors in the process that observed them and exports chrono-error/v1.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// Rust callers receive the local writer object, or the source retained in the wire record.
pub fn received_source<T, F>(writer: Option<T>, wire: F) -> (source: Option<T>)
    where F: FnOnce() -> Option<T>,
    requires writer.is_none() ==> wire.requires(()),
    ensures match writer {
        Some(error) => source == Some(error),
        None => wire.ensures((), source),
    },
{
    match writer { Some(error) => Some(error), None => wire() }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::verified_limits::process_failures;
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{collections::BTreeMap, error::Error, fmt, io};

#[cfg(not(verus_keep_ghost))]
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum ErrorSchema {
    #[serde(rename = "chrono-error/v1")]
    V1,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ErrorRecord {
    pub schema: ErrorSchema,
    pub error: ErrorNode,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ErrorNode {
    #[serde(rename = "type")]
    pub error_type: String,
    pub code: String,
    pub message: String,
    pub context: BTreeMap<String, Value>,
    pub source: Option<Box<ErrorNode>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub native_code: Option<i64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub traceback: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub related: Vec<RelatedError>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RelatedError {
    pub role: String,
    pub error: ErrorNode,
}
#[cfg(not(verus_keep_ghost))]
impl ErrorNode {
    // verus-boundary 05afdac7323688e59e99d1b78a7b6fc84d430bf5415397fea001cb13592fbca2 Convert native strings to the initial serde node with no optional observations.
    fn new(kind: &str, code: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            error_type: kind.into(),
            code: code.into(),
            message: message.into(),
            context: BTreeMap::new(),
            native_code: None,
            traceback: None,
            source: None,
            related: Vec::new(),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub trait RecordedError: Error + Send + Sync + 'static {
    fn error_node(&self) -> ErrorNode;
}

#[cfg(not(verus_keep_ghost))]
#[derive(Debug)]
pub struct NativeIoError(io::Error);
#[cfg(not(verus_keep_ghost))]
impl NativeIoError {
    // verus-boundary 2fe997ab1682d87af55089db0624c34b88d929775ce211a179e0487ed1f5f18e Move the same std IO object into the received diagnostic after recording it.
    pub(crate) fn into_inner(self) -> io::Error {
        self.0
    }

    // verus-boundary 835f47b4599690e427fe857d1aa5bcb1831a441ff904d0c7eec3016be8aa912b Retain the native std IO object without converting its payload to text.
    pub fn new(error: io::Error) -> Self {
        Self(error)
    }
}
#[cfg(not(verus_keep_ghost))]
impl fmt::Display for NativeIoError {
    // verus-boundary 990395a9bff44332695b791a13788591bd2a55e3f2cc9a0dbf601625baa8ef56 Delegate display to the retained std IO object.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}
#[cfg(not(verus_keep_ghost))]
impl Error for NativeIoError {
    // verus-boundary 1c21e047291a4a164739c932a77105f67b5be7e654d19836ad5a11c53f175d8e Borrow the original std IO object as the dynamic Error source.
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        Some(&self.0)
    }
}
#[cfg(not(verus_keep_ghost))]
impl RecordedError for NativeIoError {
    // verus-boundary 2f3cc4c61c3c96d2abf79e8d1bf26e96edb22d5b09f0f5577b6a091d916e0c48 Read std::io errors and downcast the payload for io_payload and native_code, then box the resulting wire nodes.
    fn error_node(&self) -> ErrorNode {
        let kind = format!("{:?}", self.0.kind());
        let mut io = ErrorNode::new("std::io::Error", format!("io::{kind}"), self.to_string());
        io.context.insert("kind".into(), json!(kind));
        io.native_code = process_failures::native_code(self.0.raw_os_error());
        let io = process_failures::io_payload(
            io,
            self.0.get_ref(),
            |source| source.downcast_ref::<Failure>(),
            |mut io, recorded| {
                io.source = Some(Box::new(recorded.error_node()));
                io
            },
            |mut io| {
                io.context
                    .insert("custom_source".into(), json!("not_recorded"));
                io
            },
        );
        let mut cause = ErrorNode::new(
            std::any::type_name::<Self>(),
            "E_NATIVE_IO",
            self.to_string(),
        );
        cause.context.insert("kind".into(), json!(kind));
        cause.native_code = io.native_code;
        cause.source = Some(Box::new(io));
        cause
    }
}

#[cfg(not(verus_keep_ghost))]
/// Record the same native error object used by Rust callers, together with ordered secondary failures.
#[derive(Debug)]
pub struct Failure {
    node: ErrorNode,
    source: Option<Box<dyn RecordedError>>,
    related: Vec<(String, Box<dyn RecordedError>)>,
}
#[cfg(not(verus_keep_ghost))]
impl Failure {
    // verus-boundary b5e8b62cac1728a8b0378ac8ba4481d49ea92b48c1d3ceea6c60855da62c3678 Use the Rust type name for the initial wire node with no dynamic source or secondary errors.
    pub fn new(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            node: ErrorNode::new(std::any::type_name::<Self>(), code, message),
            source: None,
            related: Vec::new(),
        }
    }
    // verus-boundary a6dd1ec47e699a385e5906f579d41b3d87860ddbfe3c41343d345fc83400314d Convert context fields to serde_json values and insert them by the supplied key.
    pub fn at(mut self, key: impl Into<String>, value: impl Into<Value>) -> Self {
        self.node.context.insert(key.into(), value.into());
        self
    }
    // verus-boundary 55fe79aa3d398c5bfc5c5df3a11653b16e1f906bbc13c9584303ff55bbe63aff Box the original dynamic RecordedError as the source without re-creating it from the message.
    pub fn wrap(
        code: impl Into<String>,
        message: impl Into<String>,
        source: impl RecordedError,
    ) -> Self {
        let mut error = Self::new(code, message);
        error.source = Some(Box::new(source));
        error
    }
    // verus-boundary 3a6d723b03809a0f435227534ff0ec5c7651af8d410ee5a3df7cd0c9666a3283 Convert the role and box the dynamic error for push_related.
    pub fn with_related(mut self, role: impl Into<String>, error: impl RecordedError) -> Self {
        process_failures::push_related(&mut self.related, role.into(), Box::new(error));
        self
    }
    // verus-boundary b63d4455735393be41e6ac7e1fcd7f79f49b2cdecac980565ae18d2b9f9d2f91 Expose borrowed role strings and dynamic RecordedError references in native vector order.
    pub fn related(&self) -> impl Iterator<Item = (&str, &dyn RecordedError)> {
        self.related
            .iter()
            .map(|(name, error)| (name.as_str(), error.as_ref()))
    }
    // verus-boundary 17665e63f6f485f11f09532053f8c9d712263481ed4e4f3b9769532f37e2579c Wrap the dynamic error projection in the chrono-error/v1 serialization type.
    pub fn record(&self) -> ErrorRecord {
        ErrorRecord {
            schema: ErrorSchema::V1,
            error: self.error_node(),
        }
    }
}
#[cfg(not(verus_keep_ghost))]
impl fmt::Display for Failure {
    // verus-boundary ec981e39bb8904c5259158e010ec68b00c919f30877eb8192743bf7a47212bb8 Write the stored primary message to the native formatter.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.node.message)
    }
}
#[cfg(not(verus_keep_ghost))]
impl Error for Failure {
    // verus-boundary 97b72c87d0726cb53341585523b386657ac02ef86b615fa3fd199352475cde17 Expose the boxed RecordedError as a borrowed std::error::Error through record_source.
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        process_failures::record_source(self.source.as_deref(), |e| e as &dyn Error)
    }
}
#[cfg(not(verus_keep_ghost))]
impl RecordedError for Failure {
    // verus-boundary 31133cae50ada2f988516c36b710fafc84a5102671b7cdeef8555c18086c0b3c Clone the wire fields and dispatch trait objects through record_source and project_related.
    fn error_node(&self) -> ErrorNode {
        let mut node = self.node.clone();
        node.source =
            process_failures::record_source(self.source.as_ref(), |e| Box::new(e.error_node()));
        node.related =
            process_failures::project_related(&self.related, |role, error| RelatedError {
                role: role.clone(),
                error: error.error_node(),
            });
        node
    }
}

#[cfg(not(verus_keep_ghost))]
impl fmt::Display for ErrorNode {
    // verus-boundary c8f90413d4e76ac988e636b35ed7b110542b0f8dec54571bd8200629db5e140f Write the deserialized message to the native formatter.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}
#[cfg(not(verus_keep_ghost))]
impl Error for ErrorNode {
    // verus-boundary b0621c812e86ac6fcd60e24a08128ea86cc7ce0e9f91b105c3b16d4161147e13 Borrow the boxed wire node as a std::error::Error through record_source.
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        process_failures::record_source(self.source.as_deref(), |node| node as &dyn Error)
    }
}
#[cfg(not(verus_keep_ghost))]
/// A received record retains its wire tree and the native writer error if the caller observed it.
#[derive(Debug)]
pub struct ReceivedError {
    node: ErrorNode,
    writer: Option<io::Error>,
}
#[cfg(not(verus_keep_ghost))]
impl ReceivedError {
    // verus-boundary 9caf9c46c5cdf61842b4709b775da4413541d54038ebde8d438f7ce46df62570 Bind the wire node to the exact std IO object selected by receive_record or retained by protocol.
    pub(crate) fn with_native(record: ErrorRecord, writer: io::Error) -> Self {
        Self {
            node: record.error,
            writer: Some(writer),
        }
    }
}
#[cfg(not(verus_keep_ghost))]
impl From<ErrorRecord> for ReceivedError {
    // verus-boundary 45285e83851d2b8baded75000e5ffecbfa585fd99a424db91cf24693d9c97865 Unwrap the chrono-error/v1 envelope for the wire-only constructor.
    fn from(record: ErrorRecord) -> Self {
        Self::from(record.error)
    }
}
#[cfg(not(verus_keep_ghost))]
impl From<ErrorNode> for ReceivedError {
    // verus-boundary 6da0d38f1fb64ceecf6d6b02a4de740bb1cdd7fb3b56ae160bd84fa64a91ad8b Retain the decoded node without manufacturing a local writer object.
    fn from(node: ErrorNode) -> Self {
        Self { node, writer: None }
    }
}
#[cfg(not(verus_keep_ghost))]
impl fmt::Display for ReceivedError {
    // verus-boundary fa096a93e0c9716546c99425ec6a351e9c2f4b6e06ebba8949da3ddc3705231d Render the wire node through its native Display implementation.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.node.fmt(f)
    }
}
#[cfg(not(verus_keep_ghost))]
impl Error for ReceivedError {
    // verus-boundary c862f606dde967bb328e5871d3453edf8ca997714c768ace501cff294b745420 Borrow the native writer and wire error as trait objects for received_source.
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        received_source(
            process_failures::record_source(self.writer.as_ref(), |error| error as &dyn Error),
            || self.node.source(),
        )
    }
}
#[cfg(not(verus_keep_ghost))]
impl RecordedError for ReceivedError {
    // verus-boundary 49a7a6628ca81adb2e7ee7dfb5b14a97a575f0ff79081cb2e3e4b7898b28a610 Clone the complete serialized node for the owning error record.
    fn error_node(&self) -> ErrorNode {
        self.node.clone()
    }
}
