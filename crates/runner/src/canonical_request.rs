//! Canonical JSON for the already typed request projection. Keep large
//! observations borrowed and write containers directly into one output buffer.
#[cfg(not(verus_keep_ghost))]
use serde::Serialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;

#[cfg(not(verus_keep_ghost))]
// verus-boundary 14da9fc5255ebdd78a9ec7c1fdaa6e2f77a947b5aa875da6fe3fb8de94aa8f0a Borrow the Serde request projection and observation tree for the output buffer.
pub(crate) fn encode<T: Serialize>(header: &T, observations: &Value) -> Result<Vec<u8>, String> {
    let header = serde_json::to_value(header).map_err(|e| e.to_string())?;
    let mut out = Vec::new();
    object(
        header
            .as_object()
            .ok_or("request projection must be an object")?
            .iter()
            .map(|(k, v)| (k.as_str(), v))
            .chain(std::iter::once(("observations", observations))),
        &mut out,
    )?;
    Ok(out)
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 8e33a219404f79bbe43576094dcaf5a60495de2a41e5a717c3cacf595da0748d Sort native property names with the UTF-16 iterator and stream JSON object syntax.
fn object<'a>(
    entries: impl Iterator<Item = (&'a str, &'a Value)>,
    out: &mut Vec<u8>,
) -> Result<(), String> {
    let mut entries: Vec<_> = entries.collect();
    // RFC 8785 orders unescaped property names by UTF-16 code units.
    entries.sort_unstable_by(|(a, _), (b, _)| a.encode_utf16().cmp(b.encode_utf16()));
    out.push(b'{');
    for (i, (key, value)) in entries.into_iter().enumerate() {
        if i != 0 {
            out.push(b',');
        }
        serde_json::to_writer(&mut *out, key).map_err(|e| e.to_string())?;
        out.push(b':');
        write(value, out)?;
    }
    out.push(b'}');
    Ok(())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary ea8f42f40b26375c79437dd20831d473a201e66f7ceed9a2dfa84f6c14b4c8a3 Dispatch Serde values to the JSON and JCS writers using direct_integer.
fn write(value: &Value, out: &mut Vec<u8>) -> Result<(), String> {
    match value {
        Value::Object(values) => object(values.iter().map(|(k, v)| (k.as_str(), v)), out),
        Value::Array(values) => {
            out.push(b'[');
            for (i, value) in values.iter().enumerate() {
                if i != 0 {
                    out.push(b',');
                }
                write(value, out)?;
            }
            out.push(b']');
            Ok(())
        }
        // These integers have exactly the same decimal spelling in JSON and
        // ECMAScript. In particular, original byte arrays avoid per-element
        // floating point formatting and the JCS formatter's boxed writers.
        Value::Number(n) if n.as_i64().is_some_and(direct_integer) => {
            serde_json::to_writer(out, n).map_err(|e| e.to_string())
        }
        // The fixed dependency still owns every floating point/large integer
        // normalization, including negative zero and precision boundaries.
        Value::Number(n) => serde_jcs::to_writer(out, &n.as_f64().ok_or("invalid JSON number")?)
            .map_err(|e| e.to_string()),
        _ => serde_json::to_writer(out, value).map_err(|e| e.to_string()),
    }
}

// serde_json's Value keeps raw JSON objects and integers intact. Capture the
// Serde types that JSON would erase before applying the v1 binary64 profile.
#[cfg(not(verus_keep_ghost))]
use serde_content::{Data, Number, Value as Content};

#[cfg(not(verus_keep_ghost))]
// verus-boundary 631993192de960ee9d66d41c0b8203cc38adf7862318a9c6c7a286b8898a2194 Run the Serde content serializers with top_number validation.
pub(crate) fn canonical<T: Serialize>(value: &T) -> Result<Vec<u8>, String> {
    let mut source = serde_content::Serializer::new()
        .human_readable()
        .serialize(value)
        .map_err(|error| error.to_string())?;
    let (kind, finite) = match &source {
        Content::Number(Number::F32(n)) => (Numeric::Float32, n.is_finite()),
        Content::Number(Number::F64(n)) => (Numeric::Float64, n.is_finite()),
        Content::Number(Number::I128(_)) => (Numeric::Signed128, true),
        Content::Number(Number::U128(_)) => (Numeric::Unsigned128, true),
        _ => (Numeric::Ordinary, true),
    };
    top_number(kind, finite)?;
    prepare(&mut source, false)?;
    let value = serde_json::to_value(source).map_err(|error| error.to_string())?;
    let mut bytes = Vec::new();
    write(&value, &mut bytes)?;
    Ok(bytes)
}

// Preserve typed numeric map keys before serde_json converts them to strings.
// RawValue is replayed through serde_json's native Value serializer, including
// when its JSON contains an ordinary map with serde_json's private field name.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 5f48a78e9d07119b7b29d89542a4b2a33df28f6b683ba6447d5bc832434065ec Traverse the native Serde value graph using encoding for numeric conversions.
fn prepare(value: &mut Content<'_>, key: bool) -> Result<(), String> {
    match value {
        Content::Number(number) => {
            let (kind, binary64) = match *number {
                Number::I64(n) => (Numeric::Ordinary, n as f64),
                Number::U64(n) => (Numeric::Ordinary, n as f64),
                Number::I128(n) => (Numeric::Signed128, n as f64),
                Number::U128(n) => (Numeric::Unsigned128, n as f64),
                Number::F32(n) => (Numeric::Float32, f64::from(n)),
                Number::F64(n) => (Numeric::Float64, n),
                _ => return Ok(()),
            };
            match encoding(kind, key) {
                Encoding::Text => {
                    *value = Content::String(
                        serde_jcs::to_string(&binary64)
                            .map_err(|error| error.to_string())?
                            .into(),
                    );
                }
                Encoding::Binary64 => *number = Number::F64(binary64),
                Encoding::Preserve => {}
            }
        }
        Content::Seq(values) | Content::Tuple(values) => {
            for value in values {
                prepare(value, false)?;
            }
        }
        Content::Map(entries) => {
            for (key, value) in entries {
                prepare(key, true)?;
                prepare(value, false)?;
            }
        }
        Content::Option(Some(value)) => prepare(value, key)?,
        Content::Struct(definition) => prepare_data(&mut definition.data, key)?,
        Content::Enum(variant) => prepare_data(&mut variant.data, false)?,
        _ => {}
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 36d8fc619feac84c83ab9fcab2d3d62d02a78fac29acfabf79f1320e811ef577 Borrow fields inside serde_content tuple, struct and newtype variants.
fn prepare_data(data: &mut Data<'_>, key: bool) -> Result<(), String> {
    match data {
        Data::Unit => {}
        Data::NewType { value } => prepare(value, key)?,
        Data::Tuple { values } => {
            for value in values {
                prepare(value, false)?;
            }
        }
        Data::Struct { fields } => {
            for (_, value) in fields {
                prepare(value, false)?;
            }
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Numeric { Ordinary, Float32, Float64, Signed128, Unsigned128 }

pub(crate) fn top_number(number: Numeric, finite: bool) -> (out: Result<(), &'static str>)
    ensures match number {
        Numeric::Signed128 => out is Err && out->Err_0@ == "i128 is not supported"@,
        Numeric::Unsigned128 => out is Err && out->Err_0@ == "u128 is not supported"@,
        Numeric::Ordinary => out is Ok,
        _ => if finite { out is Ok } else { out is Err && out->Err_0@ == "invalid float value"@ },
    },
{
    match number {
        Numeric::Signed128 => Err("i128 is not supported"),
        Numeric::Unsigned128 => Err("u128 is not supported"),
        Numeric::Float32 | Numeric::Float64 => if finite { Ok(()) } else { Err("invalid float value") },
        Numeric::Ordinary => Ok(()),
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Encoding { Text, Binary64, Preserve }

pub(crate) fn encoding(number: Numeric, key: bool) -> (out: Encoding)
    ensures (out == Encoding::Text) == key,
        (out == Encoding::Binary64) == (!key && (number == Numeric::Signed128
            || number == Numeric::Unsigned128 || number == Numeric::Float32)),
        (out == Encoding::Preserve) == (!key && (number == Numeric::Ordinary
            || number == Numeric::Float64)),
{
    if key { Encoding::Text } else {
        match number {
            Numeric::Signed128 | Numeric::Unsigned128 | Numeric::Float32 => Encoding::Binary64,
            _ => Encoding::Preserve,
        }
    }
}

/// Within these endpoints consecutive integer values have exact binary64 representations.
pub(crate) fn direct_integer(n: i64) -> (direct: bool)
    ensures direct == (-9_007_199_254_740_992 <= n && n <= 9_007_199_254_740_992),
{
    -9_007_199_254_740_992i64 <= n && n <= 9_007_199_254_740_992i64
}
}
