//! Human console projection of already completed reports; never a verdict producer.
#[cfg(verus_keep_ghost)]
use super::identifiers;
#[cfg(not(verus_keep_ghost))]
use crate::verified_identifiers as identifiers;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn original_locator<'a>(retained: Option<&'a str>, report_path: Option<&'a str>) -> (locator: Option<&'a str>)
    ensures locator == match retained { Some(path) => Some(path), None => report_path },
{
    match retained { Some(path) => Some(path), None => report_path }
}

pub fn display_operation(status: &str) -> (show: bool)
    ensures show == (status@ == "failed"@ || status@ == "error"@ || status@ == "blocked"@),
{
    identifiers::equal_text(status, "failed") || identifiers::equal_text(status, "error")
        || identifiers::equal_text(status, "blocked")
}

/// Other errors may contain the entire process, including private output.
pub(crate) fn diagnosis(error: Option<&str>) -> (out: &str)
    ensures out@ == match error {
        Some(s) if s@ == "E_VERUS_RESULT: process execution failed"@
            || s@ == "E_VERUS_RESULT: nonzero process exit"@
            || s@ == "E_VERUS_RESULT: verifier arguments rejected"@
            || s@ == "E_VERUS_RESULT: proof errors reported"@
            || s@ == "E_VERUS_RESULT: missing or malformed typed report"@
            || s@ == "E_VERUS_RESULT: incomplete, failed or mismatched verification"@ => s@,
        _ => "see original"@,
    },
{
    if let Some(s) = error {
        if s == "E_VERUS_RESULT: process execution failed"
            || s == "E_VERUS_RESULT: nonzero process exit"
            || s == "E_VERUS_RESULT: verifier arguments rejected"
            || s == "E_VERUS_RESULT: proof errors reported"
            || s == "E_VERUS_RESULT: missing or malformed typed report"
            || s == "E_VERUS_RESULT: incomplete, failed or mismatched verification" {
            return s;
        }
    }
    "see original"
}

const LIMIT: usize = 12;

/// Each row comes from a distinct entry or field in the in-memory report.
fn take_row(total: &mut usize) -> (show: bool)
    requires *old(total) < usize::MAX,
    ensures *final(total) == *old(total) + 1, show == (*old(total) < LIMIT),
{
    *total += 1;
    *total <= LIMIT
}

/// A compressed report needs expansion only when it supplies missing failure details.
pub(crate) fn recover_tests(code: u8, present: bool, fields: &[String]) -> (recover: bool)
    ensures recover == (code != 0 && !present
        && exists|i: int| 0 <= i < fields.len() && #[trigger] fields@[i]@ == "tests"@),
{
    if code == 0 || present { return false; }
    let mut i = 0usize;
    while i < fields.len()
        invariant i <= fields.len(), code != 0, !present,
            forall|k: int| 0 <= k < i ==> #[trigger] fields@[k]@ != "tests"@,
        decreases fields.len() - i,
    {
        if identifiers::equal_text(fields[i].as_str(), "tests") {
            assert(exists|k: int| 0 <= k < fields.len() && #[trigger] fields@[k]@ == "tests"@) by {
                assert(fields@[i as int]@ == "tests"@);
            }
            return true;
        }
        i += 1;
    }
    false
}
}

#[cfg(not(verus_keep_ghost))]
/// Keep identifying text on one line, including when a diagnostic embeds evidence.
pub(crate) fn brief(text: &str) -> String {
    let mut chars = text.chars();
    let mut out: String = chars
        .by_ref()
        .take(240)
        .map(|c| if c.is_control() { ' ' } else { c })
        .collect();
    if chars.next().is_some() {
        out.push_str("… [text omitted; see original]");
    }
    out
}

// Deserialize only presentation fields from the existing serialized report.
// Serde skips the streams/graphs, so wrapping accepted evidence in a report
// cannot introduce a second verdict-bearing recursion limit.
#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize)]
struct Report {
    status: Option<String>,
    response: Option<Response>,
    tests: Option<Operations>,
    #[serde(default)]
    derived_fields: Vec<String>,
    retained_report: Option<String>,
    report_path: Option<String>,
    transport_failure: Option<String>,
    findings: Option<Vec<crate::wire::Finding>>,
    #[serde(default)]
    judges: Vec<Judge>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize)]
struct Operations {
    #[serde(default)]
    executed: Vec<Operation>,
    #[serde(default)]
    blocked: Vec<Operation>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize)]
struct Operation {
    status: String,
    operation: String,
    error: Option<String>,
    receipt: Option<Receipt>,
    original: Option<Original>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize)]
struct Receipt {
    process: Process,
}
#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize)]
struct Process {
    exit_code: i32,
    exit_signal: Option<i32>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize)]
struct Original {
    path: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize)]
struct Response {
    status: Option<String>,
    #[serde(default)]
    results: Vec<ResultRow>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize)]
struct ResultRow {
    id: String,
    status: String,
    cause: String,
}
#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize)]
struct Judge {
    id: String,
    state: String,
    transport_failure: Option<String>,
    blocked_by: Option<Vec<String>>,
    response: Option<Response>,
    response_from_stdout: Option<String>,
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn error_cause(error: &str) -> String {
    // A retained-process publication failure is already the lossless error
    // envelope.  Keep its embedded process receipt intact so callers can
    // recover the original stdout/stderr bytes, exit code, and identity even
    // when the human-facing check path fails before a report is published.
    if error.starts_with("E_PROCESS_EVIDENCE: ") {
        return error.to_owned();
    }
    if let Some(text) = error.strip_prefix("E_GIT_FACTS: ") {
        if let Ok(observation) = crate::json(text.as_bytes()) {
            if let Some(message) = observation["message"].as_str() {
                return format!(
                    "E_GIT_FACTS: {} [observation omitted; see original]",
                    brief(message)
                );
            }
        }
    }
    brief(error)
}

#[cfg(not(verus_keep_ghost))]
#[derive(serde::Deserialize)]
struct Locator {
    retained_report: Option<serde_json::Value>,
    report_path: Option<serde_json::Value>,
}

#[cfg(not(verus_keep_ghost))]
/// Preserve the completed check's exit code when only its human projection is
/// malformed. The published report remains the sole locator authority.
pub(crate) fn projection_fallback(code: u8, text: &str, error: &str) -> String {
    let mut out = format!(
        "check projection unavailable (exit {code}): {}\n",
        brief(error)
    );
    let locator = serde_json::from_str::<Locator>(text).ok();
    match locator.as_ref().and_then(|l| {
        original_locator(
            l.retained_report
                .as_ref()
                .and_then(serde_json::Value::as_str),
            l.report_path.as_ref().and_then(serde_json::Value::as_str),
        )
    }) {
        Some(path) => out.push_str(&format!("Original report: {path}\n")),
        None => out.push_str("Original report locator unavailable in serialized result.\n"),
    }
    out
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn producer_cause(stderr: &str, stdout: &str) -> String {
    // The local producer's established error envelope puts its identifying
    // error beside process receipts. Read only that field, never the receipts.
    if let Some(text) = stderr.strip_prefix("E_WORKTREE_INPUTS: ") {
        if let Ok(report) = crate::json(text.as_bytes()) {
            if report["schema"] == "chrono-worktree-report/v1" {
                if let Some(error) = report["error"].as_str() {
                    return format!(
                        "E_WORKTREE_INPUTS: {} [producer report omitted; see original]",
                        error_cause(error)
                    );
                }
            }
        }
    }
    brief(if stderr.is_empty() { stdout } else { stderr })
}

#[cfg(not(verus_keep_ghost))]
pub fn completed(code: u8, text: &str) -> Result<String, String> {
    let mut report: Report = serde_json::from_str(text).map_err(|e| e.to_string())?;
    let expanded_tests = recover_tests(code, report.tests.is_some(), &report.derived_fields);
    if expanded_tests {
        let mut expanded = crate::full::expand_scoped_report(crate::json(text.as_bytes())?)?;
        report.tests =
            serde_json::from_value(expanded["tests"].take()).map_err(|e| e.to_string())?;
    }
    let path = original_locator(
        report.retained_report.as_deref(),
        report.report_path.as_deref(),
    )
    .ok_or("completed short check has no original report path")?;
    let status = report
        .status
        .as_deref()
        .or_else(|| report.response.as_ref().and_then(|r| r.status.as_deref()))
        .unwrap_or("unavailable");
    let mut out = format!("check: {} (exit {code})\n", brief(status));
    let mut total = 0usize;
    let mut row = |parts: &[&str]| {
        for (i, part) in parts.iter().enumerate() {
            if i != 0 {
                out.push_str(" | ");
            }
            out.push_str(&brief(part));
        }
        out.push('\n');
    };
    if let Some(tests) = &report.tests {
        for (group, operations) in [("executed", &tests.executed), ("blocked", &tests.blocked)] {
            for (index, op) in operations.iter().enumerate() {
                if !display_operation(&op.status) || !take_row(&mut total) {
                    continue;
                }
                let exit = match &op.receipt {
                    Some(receipt) => match receipt.process.exit_signal {
                        Some(signal) => format!("signal {signal}"),
                        None => format!("exit {}", receipt.process.exit_code),
                    },
                    None if op.status == "blocked" => "not run".into(),
                    None => "no process receipt".into(),
                };
                let pointer;
                let locator = match op
                    .original
                    .as_ref()
                    .map(|original| original.path.as_str())
                    .filter(|p| !p.is_empty() && p.len() <= 240 && !p.chars().any(char::is_control))
                {
                    Some(path) => path,
                    None => {
                        let prefix = if expanded_tests {
                            "expand-scoped-report "
                        } else {
                            ""
                        };
                        pointer = format!("{prefix}/tests/{group}/{index}");
                        &pointer
                    }
                };
                row(&[
                    &op.status,
                    &op.operation,
                    &exit,
                    locator,
                    diagnosis(op.error.as_deref()),
                ]);
            }
        }
    }
    if let Some(failure) = report
        .transport_failure
        .as_deref()
        .filter(|_| take_row(&mut total))
    {
        row(&["transport", failure]);
    }
    for judge in &report.judges {
        if let Some(failure) = judge
            .transport_failure
            .as_deref()
            .filter(|_| take_row(&mut total))
        {
            row(&["transport", &judge.id, failure]);
        }
        if judge.state == "blocked" {
            if !take_row(&mut total) {
                continue;
            }
            let mut cause = judge
                .blocked_by
                .as_ref()
                .map(|ids| {
                    ids.iter()
                        .take(3)
                        .map(|id| brief(id))
                        .collect::<Vec<_>>()
                        .join(", ")
                })
                .unwrap_or_default();
            if let Some(ids) = judge.blocked_by.as_ref().filter(|ids| ids.len() > 3) {
                cause.push_str(&format!(" [+{} blockers in original]", ids.len() - 3));
            }
            row(&["blocked", &judge.id, &cause]);
        } else if let Some(status @ ("warn" | "fail" | "error")) = judge
            .response
            .as_ref()
            .and_then(|r| r.status.as_deref())
            .or(judge.response_from_stdout.as_deref())
        {
            if take_row(&mut total) {
                row(&["judge", &judge.id, status]);
            }
        }
    }
    if let Some(findings) = &report.findings {
        for finding in findings {
            if !take_row(&mut total) {
                continue;
            }
            let location = finding
                .delta_refs
                .first()
                .map(String::as_str)
                .unwrap_or("unavailable");
            let mut more = String::new();
            if finding.delta_refs.len() > 1 {
                more.push_str(&format!(
                    " [+{} refs in original]",
                    finding.delta_refs.len() - 1
                ));
            }
            if !finding.causes.is_empty() {
                more.push_str(&format!(" [{} causes in original]", finding.causes.len()));
            }
            row(&[
                &finding.level,
                &finding.code,
                &finding.message,
                &format!("{}{more}", brief(location)),
            ]);
        }
    }
    if let Some(response) = &report.response {
        for result in &response.results {
            if display_operation(&result.status) && take_row(&mut total) {
                row(&[&result.status, &result.id, &result.cause]);
            }
        }
    }
    if total > LIMIT {
        let omitted = total - LIMIT;
        out.push_str(&format!(
            "{omitted} diagnostic rows omitted; see original report.\n"
        ));
    }
    // This is the exact published immutable path, not a synthesized report.
    out.push_str(&format!("Original report: {path}\n"));
    Ok(out)
}
