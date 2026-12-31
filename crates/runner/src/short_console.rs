//! Human console projection of already completed reports; never a verdict producer.
#[cfg(verus_keep_ghost)]
use super::identifiers;
#[cfg(not(verus_keep_ghost))]
use crate::verified_identifiers as identifiers;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
pub fn original_locator<'a>(retained: Option<&'a str>, report_path: Option<&'a str>) -> (locator: Option<&'a str>)
    ensures locator == match retained { Some(path) => Some(path), None => report_path },
{
    match retained { Some(path) => Some(path), None => report_path }
}

/// A presentation failure changes only the console text.
pub(crate) fn complete_projection<'a, F: FnOnce(u8, &'a str, String) -> String>(
    code: u8, report: &'a str, projection: Result<String, String>, fallback: F,
) -> (out: (u8, String))
    requires projection is Err ==> fallback.requires((code, report, projection->Err_0)),
    ensures out.0 == code,
        match projection {
            Ok(console) => out.1 == console,
            Err(error) => fallback.ensures((code, report, error), out.1),
        },
{
    match projection {
        Ok(console) => (code, console),
        Err(error) => (code, fallback(code, report, error)),
    }
}

pub(crate) fn fallback_text(
    header: String, error: &str, retained: Option<&str>, report_path: Option<&str>,
) -> (out: String)
    ensures out@ == header@ + summary(error@) + "\n"@
        + match retained {
            Some(path) => "Original report: "@ + path@ + "\n"@,
            None => match report_path {
                Some(path) => "Original report: "@ + path@ + "\n"@,
                None => "Original report locator unavailable in serialized result.\n"@,
            },
        },
{
    let mut out = header;
    out.push_str(brief(error).as_str());
    out.push_str("\n");
    match original_locator(retained, report_path) {
        Some(path) => {
            let ghost prefix = out@;
            out.push_str("Original report: ");
            out.push_str(path);
            out.push_str("\n");
            assert(out@ =~= prefix + ("Original report: "@ + path@ + "\n"@));
        },
        None => out.push_str("Original report locator unavailable in serialized result.\n"),
    }
    out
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

// Unicode General_Category=Cc covers C0, DEL and C1.
pub(crate) open spec fn control(c: char) -> bool {
    (c as int) < 32 || 127 <= (c as int) <= 159
}

fn is_control(c: char) -> (yes: bool)
    ensures yes == control(c),
{
    let code = c as u32;
    code < 32 || (127 <= code && code <= 159)
}

// Descriptions are bounded by Unicode scalar count. A path is usable only
// when the entire original fits the byte limit and needs no substitution.
fn inline_original(path: &str) -> (show: bool)
    ensures show == (0 < path.spec_bytes().len() <= 240
        && forall|i: int| 0 <= i < path@.len() ==> !control(#[trigger] path@[i])),
{
    let bytes = path.as_bytes().len();
    if bytes == 0 || bytes > 240 { return false; }
    let mut chars = path.chars();
    let ghost mut i = 0int;
    loop
        invariant
            0 < path.spec_bytes().len() <= 240,
            0 <= i <= path@.len(), chars.remaining() == path@.skip(i),
            forall|k: int| 0 <= k < i ==> !control(#[trigger] path@[k]),
        decreases path@.len() - i,
    {
        match chars.next() {
            None => return true,
            Some(c) => {
                assert(c == path@[i]);
                if is_control(c) { return false; }
                proof {
                    path@.lemma_seq_skip_skip(i);
                    i = i + 1;
                    assert(chars.remaining() =~= path@.skip(i));
                }
            },
        }
    }
}

pub(crate) open spec fn cleaned(s: Seq<char>) -> Seq<char> {
    s.map_values(|c: char| if control(c) { ' ' } else { c })
}

pub(crate) open spec fn summary(s: Seq<char>) -> Seq<char> {
    if s.len() <= 240 { cleaned(s) }
    else { cleaned(s.take(240)) + "… [text omitted; see original]"@ }
}

/// Consume at most 241 characters, even for a large embedded diagnostic.
pub(crate) fn brief(text: &str) -> (out: String)
    ensures out@ == summary(text@),
{
    let mut chars = text.chars();
    let mut out = String::new();
    let mut i = 0usize;
    while i < 240
        invariant
            i <= 240, i <= text@.len(), chars.remaining() == text@.skip(i as int),
            out@ == cleaned(text@.take(i as int)),
        decreases 240 - i,
    {
        let c = match chars.next() {
            None => {
                assert(text@.take(i as int) =~= text@);
                return out;
            },
            Some(c) => c,
        };
        assert(c == text@[i as int]);
        out.push(if is_control(c) { ' ' } else { c });
        proof {
            text@.lemma_seq_skip_skip(i as int);
            assert(chars.remaining() =~= text@.skip(i + 1));
            assert(out@ =~= cleaned(text@.take(i + 1)));
        }
        i += 1;
    }
    if chars.next().is_some() {
        out.push_str("… [text omitted; see original]");
    } else {
        assert(text@.take(240) =~= text@);
    }
    out
}

/// Strip only the exact tag and separator before decoding a producer payload.
fn payload<'a>(text: &'a str, tag: &str) -> (out: Option<&'a [u8]>)
    ensures ({
        let n = tag.spec_bytes().len() as int;
        let bytes = text.spec_bytes();
        if n <= bytes.len() && bytes.take(n) == tag.spec_bytes() {
            out is Some && out.unwrap()@ == bytes.skip(n)
        } else { out is None }
    }),
{
    let bytes = text.as_bytes();
    let prefix = tag.as_bytes();
    if bytes.len() >= prefix.len() && identifiers::equal_bytes(&bytes[..prefix.len()], prefix) {
        Some(&bytes[prefix.len()..])
    } else { None }
}

/// The publication failure itself may be the only surviving process receipt.
fn present_error(error: &str, message: Option<&str>) -> (out: String)
    ensures ({
        let tag = "E_PROCESS_EVIDENCE: ".spec_bytes();
        let bytes = error.spec_bytes();
        out@ == if bytes.len() >= tag.len() && bytes.take(tag.len() as int) == tag {
            error@
        } else {
            match message {
                Some(s) => "E_GIT_FACTS: "@ + summary(s@) + " [observation omitted; see original]"@,
                None => summary(error@),
            }
        }
    }),
{
    if payload(error,"E_PROCESS_EVIDENCE: ").is_some() { return error.to_owned(); }
    if let Some(s) = message {
        let mut out = "E_GIT_FACTS: ".to_owned();
        out.push_str(brief(s).as_str());
        out.push_str(" [observation omitted; see original]");
        out
    } else { brief(error) }
}

/// Resolve a nested cause only for the Worktree report schema.
fn present_producer<'a, F: FnOnce(&'a str) -> String>(
    stderr: &str, stdout: &str, schema: Option<&str>, error: Option<&'a str>, resolve: F,
) -> (out: String)
    requires forall|s: &'a str| resolve.requires((s,)),
    ensures match (schema,error) {
        (Some(v),Some(e)) if v@ == "chrono-worktree-report/v1"@ =>
            exists|cause: String| #[trigger] resolve.ensures((e,),cause)
                && out@ == "E_WORKTREE_INPUTS: "@ + cause@ + " [producer report omitted; see original]"@,
        _ => out@ == summary(if stderr@.len() == 0 { stdout@ } else { stderr@ }),
    },
{
    if let (Some(v), Some(e)) = (schema,error) {
        if identifiers::equal_text(v,"chrono-worktree-report/v1") {
            let mut out = "E_WORKTREE_INPUTS: ".to_owned();
            out.push_str(resolve(e).as_str());
            out.push_str(" [producer report omitted; see original]");
            return out;
        }
    }
    brief(if stderr.is_empty() { stdout } else { stderr })
}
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
// verus-boundary 958db0c2a089f6244e3774745b11c878fbe6285f65ccc3ddf6864b0381a56752 Read the Git message with Serde and pass it and the original error to present_error.
pub(crate) fn error_cause(error: &str) -> String {
    let observation = payload(error, "E_GIT_FACTS: ").and_then(|bytes| crate::json(bytes).ok());
    present_error(
        error,
        observation.as_ref().and_then(|v| v["message"].as_str()),
    )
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
// verus-boundary eb013d30589c0200860e9ab88ff3ee9fb87dd10647193097207fbed533d8168e Supply the native exit label and decoded string fields from the published report to fallback_text.
pub(crate) fn projection_fallback(code: u8, text: &str, error: &str) -> String {
    let locator = serde_json::from_str::<Locator>(text).ok();
    let (retained, report_path) = locator.as_ref().map_or((None, None), |locator| {
        (
            locator
                .retained_report
                .as_ref()
                .and_then(serde_json::Value::as_str),
            locator
                .report_path
                .as_ref()
                .and_then(serde_json::Value::as_str),
        )
    });
    fallback_text(
        format!("check projection unavailable (exit {code}): "),
        error,
        retained,
        report_path,
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 16011dda7d6881387c6f9dab1f331db435b2afa6608eae064ba52fbe527b7233 Read schema and error with Serde and supply both streams and the nested error decoder to present_producer.
pub(crate) fn producer_cause(stderr: &str, stdout: &str) -> String {
    let report = payload(stderr, "E_WORKTREE_INPUTS: ").and_then(|bytes| crate::json(bytes).ok());
    present_producer(
        stderr,
        stdout,
        report.as_ref().and_then(|v| v["schema"].as_str()),
        report.as_ref().and_then(|v| v["error"].as_str()),
        error_cause,
    )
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
                    .filter(|p| inline_original(p))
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
