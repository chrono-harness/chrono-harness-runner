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

    type Version = (u64, u64, u64);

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

    fn triple(text: &str) -> Option<Version> {
        let mut fields = text.split('.').map(|part| {
            if (part.len() > 1 && part.starts_with('0'))
                || !part.bytes().all(|b| b.is_ascii_digit())
            {
                return None;
            }
            part.parse::<u64>().ok()
        });
        let version = (fields.next()??, fields.next()??, fields.next()??);
        fields.next().is_none().then_some(version)
    }

    // Accept a release token alone, after a tool name, or after "git version".
    // Metadata such as "(Apple Git-154)" cannot supply a second release.
    fn observed(stdout: &str) -> Option<Version> {
        let text = stdout.trim();
        // Bash prints licensing text after its release and build number.
        if let Some(bash) = text.strip_prefix("GNU bash, version ") {
            let (release, build) = bash.lines().next()?.split_once('(')?;
            let (number, target) = build.split_once(")-release (")?;
            if number.is_empty()
                || !number.bytes().all(|b| b.is_ascii_digit())
                || target.strip_suffix(')')?.is_empty()
            {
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
        let token = match (words.next(), words.next(), words.next()) {
            (None, None, None) => first,
            (Some(version), None, None)
                if first.starts_with(|c: char| c.is_ascii_alphabetic()) && !first.contains('.') =>
            {
                version
            }
            (Some("version"), Some(version), None) if first == "git" => version,
            _ => return None,
        };
        triple(token.strip_prefix('v').unwrap_or(token))
    }

    fn consumer_valid(consumer: &str) -> bool {
        !consumer.is_empty()
            && !consumer.contains(char::is_whitespace)
            && !consumer.contains(char::is_control)
    }

    fn evaluate(rows: &[Requirement], consumers: &[&str], stdout: &str) -> Result<(), String> {
        if consumers.iter().any(|c| !consumer_valid(c)) {
            return Err("invalid selected version consumer".into());
        }
        let mut seen = BTreeSet::new();
        let actual = std::cell::LazyCell::new(|| observed(stdout));
        for row in rows {
            let Requirement {
                consumer,
                feature,
                minimum,
            } = row;
            let minimum_version = triple(minimum).ok_or_else(|| {
                format!("invalid minimum {minimum:?} for {consumer:?} feature {feature:?}")
            })?;
            if !consumer_valid(consumer)
                || feature.is_empty()
                || feature.trim() != feature
                || feature.contains(char::is_control)
                || !seen.insert((consumer, feature))
            {
                return Err(format!(
                    "invalid or duplicate version requirement for {consumer:?} feature {feature:?}"
                ));
            }
            if consumers.contains(&consumer.as_str())
                && !actual.is_some_and(|version| super::at_least(version, minimum_version))
            {
                return Err(format!(
                    "consumer {consumer:?} feature {feature:?} requires minimum {minimum}, observed {stdout:?}"
                ));
            }
        }
        Ok(())
    }

    fn requirements(tool: &Value) -> Result<Vec<Requirement>, String> {
        if tool.get("expected_version").is_some() {
            return Err("unexpected expected_version in v5 tool declaration".into());
        }
        let Some(rows) = tool.get("version_requirements") else {
            return Ok(vec![]);
        };
        let rows: Vec<Requirement> = serde_json::from_value(rows.clone())
            .map_err(|error| format!("invalid version_requirements: {error}"))?;
        if rows.is_empty() {
            return Err("version_requirements must be nonempty when declared".into());
        }
        Ok(rows)
    }

    pub(crate) fn validate(tool: &Value) -> Result<(), String> {
        evaluate(&requirements(tool)?, &[], "")
    }

    pub(crate) fn check(tool: &Value, consumer: &str, stdout: &str) -> Result<(), String> {
        evaluate(&requirements(tool)?, &[consumer], stdout)
    }

    pub(crate) fn serve(input: impl Read, output: impl Write) -> Result<(), String> {
        let mut bytes = Vec::new();
        input
            .take(64 * 1024 * 1024 + 1)
            .read_to_end(&mut bytes)
            .map_err(|e| e.to_string())?;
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
