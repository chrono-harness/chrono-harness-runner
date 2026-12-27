//! Version facts stay opaque unless a selected operation requires a feature.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn at_least(v: (u64, u64, u64), m: (u64, u64, u64)) -> (ok: bool)
    ensures ok == (v.0 > m.0 || (v.0 == m.0 && v.1 > m.1)
        || (v.0 == m.0 && v.1 == m.1 && v.2 >= m.2)),
{
    if v.0 != m.0 { v.0 > m.0 }
    else if v.1 != m.1 { v.1 > m.1 }
    else { v.2 >= m.2 }
}

pub(crate) type Version = (u64, u64, u64);

/// Bash accepts a zero-padded build number. Release fields are canonical.
pub(crate) fn decimal(bytes: &[u8], canonical: bool) -> (ok: bool)
    ensures ok == (bytes.len() > 0 && (!canonical || bytes.len() == 1 || bytes@[0] != 48)
        && forall|i:int| 0 <= i < bytes.len() ==> 48 <= #[trigger] bytes@[i] <= 57),
{
    if bytes.is_empty() || (canonical && bytes.len() > 1 && bytes[0] == b'0') {
        return false;
    }
    let mut i = 0;
    while i < bytes.len()
        invariant i <= bytes.len(),
            forall|j:int| 0 <= j < i ==> 48 <= #[trigger] bytes@[j] <= 57,
        decreases bytes.len() - i,
    {
        if bytes[i] < b'0' || bytes[i] > b'9' { return false; }
        i += 1;
    }
    true
}

pub(crate) fn components(major: Option<u64>, minor: Option<u64>, patch: Option<u64>, extra: bool)
    -> (out: Option<Version>)
    ensures out == match (major, minor, patch) {
        (Some(a), Some(b), Some(c)) if !extra => Some((a,b,c)),
        _ => None,
    },
{
    if extra { return None; }
    Some((major?, minor?, patch?))
}

pub(crate) fn release_token<'a>(first: &'a str, second: Option<&'a str>, third: Option<&'a str>,
    extra: bool, tool_name: bool) -> (out: Option<&'a str>)
    ensures out == match (second, third) {
        (None, None) if !extra => Some(first),
        (Some(s), None) if !extra && tool_name => Some(s),
        (Some(v), Some(s)) if !extra && first@ == "git"@ && v@ == "version"@ => Some(s),
        _ => None,
    },
{
    if extra { return None; }
    match (second, third) {
        (None, None) => Some(first),
        (Some(s), None) if tool_name => Some(s),
        (Some(v), Some(s)) if first == "git" && v == "version" => Some(s),
        _ => None,
    }
}

pub(crate) fn valid_name(empty: bool, space: bool, control: bool) -> (ok: bool)
    ensures ok == (!empty && !space && !control),
{
    !empty && !space && !control
}

pub(crate) open spec fn applies_to(consumers: Seq<&str>, name: &str) -> bool {
    exists|i:int| 0 <= i < consumers.len() && #[trigger] consumers[i]@ == name@
}

pub(crate) fn selected(consumers: &[&str], name: &str) -> (found: bool)
    ensures found == applies_to(consumers@, name),
{
    let mut i = 0;
    while i < consumers.len()
        invariant i <= consumers.len(),
            forall|j:int| 0 <= j < i ==> #[trigger] consumers@[j]@ != name@,
        decreases consumers.len() - i,
    {
        if consumers[i] == name { return true; }
        i += 1;
    }
    false
}

pub(crate) enum Rejection { Minimum, Declaration, Unavailable }

/// Syntax applies even to unselected rows. Observe a release only for an
/// applicable feature, and preserve the first reason for rejection.
pub(crate) fn feature<F: FnOnce() -> Option<Version>>(minimum: Option<Version>,
    valid: bool, consumers: &[&str], name: &str, observe: F) -> (out: Result<(), Rejection>)
    requires minimum is Some && valid && applies_to(consumers@,name) ==> observe.requires(()),
    ensures if minimum is None { out == Err::<(),Rejection>(Rejection::Minimum) }
        else if !valid { out == Err::<(),Rejection>(Rejection::Declaration) }
        else if !applies_to(consumers@,name) { out is Ok }
        else { exists|actual:Option<Version>| #[trigger] observe.ensures((),actual) && {
            let m = minimum->Some_0;
            if actual matches Some(v) && (v.0 > m.0 || (v.0 == m.0 && v.1 > m.1)
                || (v.0 == m.0 && v.1 == m.1 && v.2 >= m.2)) {
                out is Ok
            } else { out == Err::<(),Rejection>(Rejection::Unavailable) }
        } },
{
    let minimum = match minimum { Some(m) => m, None => return Err(Rejection::Minimum) };
    if !valid { return Err(Rejection::Declaration); }
    if !selected(consumers,name) { return Ok(()); }
    match observe() {
        Some(v) if at_least(v, minimum) => Ok(()),
        _ => Err(Rejection::Unavailable),
    }
}

#[verifier::prophetic]
spec fn accepted<'a,T: 'a,S,E,F: Fn(S,&'a T) -> Result<S,E>>(rows: Seq<T>, step: F,
    initial: S, n: int, states: Seq<S>) -> bool
{
    states.len() == n + 1 && states[0] == initial &&
        forall|j:int| 0 <= j < n ==> step.ensures((states[j], &rows[j]),
            Ok::<S,E>(#[trigger] states[j+1]))
}

/// Thread the actual duplicate set through the accepted prefix. An error
/// must come from the very next row, with that prefix's state.
fn check_rows<'a,T,S,E,F: Fn(S,&'a T) -> Result<S,E>>(rows: &'a [T], initial: S, step: F)
    -> (out: Result<(),E>)
    requires forall|s:S, row:&T| step.requires((s,row)),
    ensures match out {
        Ok(()) => exists|states:Seq<S>| #[trigger] accepted(rows@,step,initial,rows.len() as int,states),
        Err(e) => exists|i:int,states:Seq<S>| 0 <= i < rows.len() &&
            #[trigger] accepted(rows@,step,initial,i,states) &&
            step.ensures((states[i],&rows@[i]),Err::<S,E>(e)),
    },
{
    let ghost mut states = seq![initial];
    let mut state = initial;
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(), accepted(rows@,step,initial,i as int,states),
            states[i as int] == state,
            forall|s:S, row:&T| step.requires((s,row)),
        decreases rows.len() - i,
    {
        let next = step(state,&rows[i])?;
        assert(step.ensures((state,&rows@[i as int]), Ok::<S,E>(next)));
        proof {
            let extended = states.push(next);
            assert forall|j:int| 0 <= j <= i implies step.ensures((extended[j], &rows@[j]),
                Ok::<S,E>(#[trigger] extended[j+1])) by {
                if j < i { assert(extended[j+1] == states[j+1]); }
            }
            states = extended;
        }
        state = next;
        i += 1;
    }
    Ok(())
}

fn requirements<T,F: FnOnce() -> Result<Vec<T>,String>>(exact: bool, declared: bool, decode: F)
    -> (out: Result<Vec<T>,String>)
    requires !exact && declared ==> decode.requires(()),
    ensures if exact { out is Err && out->Err_0@ == "unexpected expected_version in v5 tool declaration"@ }
        else if !declared { out is Ok && out->Ok_0.len() == 0 }
        else { (decode.ensures((),out) && (out is Err || out->Ok_0.len() > 0)) ||
            (out is Err && out->Err_0@ == "version_requirements must be nonempty when declared"@ &&
                exists|v:Vec<T>| #[trigger] decode.ensures((),Ok::<Vec<T>,String>(v)) && v.len() == 0) },
{
    if exact { return Err("unexpected expected_version in v5 tool declaration".to_string()); }
    if !declared { return Ok(Vec::new()); }
    let rows = decode()?;
    if rows.is_empty() { return Err("version_requirements must be nonempty when declared".to_string()); }
    Ok(rows)
}

/// One extra byte distinguishes EOF at the limit from a valid-looking prefix.
fn read_query<F: FnOnce(u64) -> Result<Vec<u8>,String>>(read: F)
    -> (out: Result<Vec<u8>,String>)
    requires read.requires((67_108_865u64,)),
    ensures match out {
        Ok(bytes) => bytes.len() <= 67_108_864 && read.ensures((67_108_865u64,),Ok(bytes)),
        Err(e) => read.ensures((67_108_865u64,),Err(e)) ||
            (e@ == "tool-version-v1 input exceeds 64 MiB"@ &&
                exists|bytes:Vec<u8>| #[trigger] read.ensures((67_108_865u64,),Ok(bytes))
                    && bytes.len() > 67_108_864),
    },
{
    let limit: usize = 64 * 1024 * 1024;
    let bytes = read(limit as u64 + 1)?;
    assert(read.ensures((67_108_865u64,),Ok::<Vec<u8>,String>(bytes)));
    if bytes.len() > limit {
        return Err("tool-version-v1 input exceeds 64 MiB".to_string());
    }
    Ok(bytes)
}
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use adapter::{check, serve, validate};

#[cfg(not(verus_keep_ghost))]
mod adapter {
    use serde::Deserialize;
    use serde_json::Value;
    use std::{
        collections::BTreeSet,
        io::{Read, Write},
    };

    use super::{Rejection, Version};

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Requirement {
        consumer: String,
        feature: String,
        minimum: String,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Query {
        requirements: Vec<Requirement>,
        consumers: Vec<String>,
        stdout: String,
    }

    // verus-boundary f7cd4e332fc8a372b91b9b4732d93ec7291b8200f125856db3a3c026e9135c85 Split on ASCII dots and parse u64 with Rust. decimal checks canonical fields and components enforces exact arity and order.
    fn triple(text: &str) -> Option<Version> {
        let mut fields = text.split('.');
        let mut next = || {
            let part = fields.next()?;
            if !super::decimal(part.as_bytes(), true) {
                return None;
            }
            part.parse::<u64>().ok()
        };
        super::components(next(), next(), next(), fields.next().is_some())
    }

    // Accept a release token alone, after a tool name, or after "git version".
    // Metadata such as "(Apple Git-154)" cannot supply a second release.
    // verus-boundary 88f4d47d520ed8a7a32b6d5d9d927ecb2e57103f45fe6dc042ad5e767a55fcc5 Adapt native Bash delimiters, metadata and ASCII word splitting to decimal and release_token before triple.
    fn observed(stdout: &str) -> Option<Version> {
        let text = stdout.trim();
        // Bash prints licensing text after its release and build number.
        if let Some(bash) = text.strip_prefix("GNU bash, version ") {
            let (release, build) = bash.lines().next()?.split_once('(')?;
            let (number, target) = build.split_once(")-release (")?;
            if !super::decimal(number.as_bytes(), false) || target.strip_suffix(')')?.is_empty() {
                return None;
            }
            return triple(release);
        }
        if text.contains(['\r', '\n']) {
            return None;
        }
        let main = match text.split_once(" (") {
            Some((head, meta)) if meta.ends_with(')') && !meta.contains('.') => head,
            Some(_) => return None,
            None => text,
        };
        let mut words = main.split_ascii_whitespace();
        let first = words.next()?;
        let token = super::release_token(
            first,
            words.next(),
            words.next(),
            words.next().is_some(),
            first.starts_with(|c: char| c.is_ascii_alphabetic()) && !first.contains('.'),
        )?;
        triple(token.strip_prefix('v').unwrap_or(token))
    }

    // verus-boundary ba44707d87b310520ccff69be03643ca6e7d16a9d71db81b2e7b85d15477ac97 Supply Rust Unicode whitespace and control observations to valid_name.
    fn consumer_valid(consumer: &str) -> bool {
        super::valid_name(
            consumer.is_empty(),
            consumer.contains(char::is_whitespace),
            consumer.contains(char::is_control),
        )
    }

    // verus-boundary f90da96318563d0aeeb2a813477e5a07452e896d266fb319b0c30f2c1c351057 Thread the native set of consumer and feature pairs through check_rows. feature checks syntax and selection before comparing the lazy observation. Format the original error.
    fn evaluate(rows: &[Requirement], consumers: &[&str], stdout: &str) -> Result<(), String> {
        super::check_rows(consumers, (), |(), c| {
            if consumer_valid(c) {
                Ok(())
            } else {
                Err("invalid selected version consumer".to_string())
            }
        })?;
        let actual = std::cell::LazyCell::new(|| observed(stdout));
        super::check_rows(rows, BTreeSet::new(), |mut seen, row| {
            let Requirement {
                consumer,
                feature,
                minimum,
            } = row;
            let valid = consumer_valid(consumer)
                && super::valid_name(
                    feature.is_empty(),
                    feature.trim() != feature,
                    feature.contains(char::is_control),
                )
                && seen.insert((consumer, feature));
            super::feature(
                triple(minimum),
                valid,
                consumers,
                consumer,
                || *actual,
            )
            .map_err(|reason| match reason {
                Rejection::Minimum => {
                    format!("invalid minimum {minimum:?} for {consumer:?} feature {feature:?}")
                }
                Rejection::Declaration => format!(
                    "invalid or duplicate version requirement for {consumer:?} feature {feature:?}"
                ),
                Rejection::Unavailable => format!(
                    "consumer {consumer:?} feature {feature:?} requires minimum {minimum}, observed {stdout:?}"
                ),
            })?;
            Ok(seen)
        })
    }

    // verus-boundary 2e26680e12c1b0aa3d402f56ae6decece49a6d55223d899db94c06ae616b5cd4 Supply JSON key presence and typed decoding to the declaration check. An absent list differs from an explicitly empty one.
    fn requirements(tool: &Value) -> Result<Vec<Requirement>, String> {
        super::requirements(
            tool.get("expected_version").is_some(),
            tool.get("version_requirements").is_some(),
            || {
                serde_json::from_value(tool["version_requirements"].clone())
                    .map_err(|error| format!("invalid version_requirements: {error}"))
            },
        )
    }

    // verus-boundary ae5b286c8e55a205fbba944737d821d1a29846d08218c2cf335e136adc9266cd Check all tool declarations with no selected consumer or version observation.
    pub(crate) fn validate(tool: &Value) -> Result<(), String> {
        evaluate(&requirements(tool)?, &[], "")
    }

    // verus-boundary b32fdc277d001a3b4a66a3e80b55f8b42b8482c96140b3f1eccea388d3a99382 Bind the selected operation and actual stdout to the shared evaluator.
    pub(crate) fn check(tool: &Value, consumer: &str, stdout: &str) -> Result<(), String> {
        evaluate(&requirements(tool)?, &[consumer], stdout)
    }

    // verus-boundary 5daa19a8bd41c2f36f785a695f257cdcd2fa4a68894b45b14b43aef02ddd4f51 Bind Read::take to read_query, decode the admitted bytes and write success after evaluating the selected consumers and original stdout.
    pub(crate) fn serve(input: impl Read, output: impl Write) -> Result<(), String> {
        let bytes = super::read_query(|limit| {
            let mut bytes = Vec::new();
            input
                .take(limit)
                .read_to_end(&mut bytes)
                .map_err(|e| e.to_string())?;
            Ok(bytes)
        })?;
        let query: Query = crate::decode(&bytes)?;
        let consumers = query
            .consumers
            .iter()
            .map(String::as_str)
            .collect::<Vec<_>>();
        evaluate(&query.requirements, &consumers, &query.stdout)?;
        serde_json::to_writer(output, &serde_json::json!({"ok":true})).map_err(|e| e.to_string())
    }
}
