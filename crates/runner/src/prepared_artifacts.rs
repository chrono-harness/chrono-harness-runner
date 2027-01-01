//! Addressed short preparation originals and the selected native upload contract.
#[cfg(verus_keep_ghost)]
use super::prepared::Action;
#[cfg(verus_keep_ghost)]
use super::{identifiers, units};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
pub(crate) fn provider_by_source<T, Local, Native>(
    source: &str, local: Local, native: Native,
) -> (out: Result<T, String>)
    where Local: FnOnce() -> T, Native: FnOnce() -> Result<T, String>,
    requires source@ == "local"@ ==> local.requires(()),
        source@ != "local"@ ==> native.requires(()),
    ensures if source@ == "local"@ { out is Ok && local.ensures((), out->Ok_0) }
        else { native.ensures((), out) },
{
    if identifiers::equal_text(source, "local") { Ok(local()) } else { native() }
}

pub open spec fn provider_config_at(argv: Seq<String>, index: int) -> bool {
    0 <= index && index + 1 < argv.len() && argv[index]@ == "--config"@
}

pub open spec fn ambiguous_provider_config(argv: Seq<String>) -> bool {
    exists|i: int, j: int| i < j && #[trigger] provider_config_at(argv, i) && #[trigger] provider_config_at(argv, j)
}

pub(crate) fn provider_config(offered: Option<&Action>) -> (out: Result<&str, String>)
    ensures if offered is None { out is Err && out->Err_0@ == "native input binding missing"@ }
        else { match out {
            Ok(path) => exists|i: int| #[trigger] provider_config_at(offered.unwrap().argv@, i)
                && path@ == offered.unwrap().argv@[i + 1]@
                && (forall|j: int| #[trigger] provider_config_at(offered.unwrap().argv@, j) ==> j == i),
            Err(error) => error@ == "native producer requires one explicit provider --config"@
                && ((forall|j: int| !#[trigger] provider_config_at(offered.unwrap().argv@, j))
                    || ambiguous_provider_config(offered.unwrap().argv@)),
        } },
{
    let Some(action) = offered else { return Err("native input binding missing".to_string()); };
    let argv = &action.argv;
    assert(offered == Some(action));
    let mut found: Option<usize> = None;
    let mut i = 0;
    while i < argv.len()
        invariant i <= argv.len(), offered == Some(action), argv == &action.argv,
            match found { Some(index) => index < i && provider_config_at(argv@, index as int), None => true },
            forall|j: int| 0 <= j < i && #[trigger] provider_config_at(argv@, j) ==> found == Some(j as usize),
        decreases argv.len() - i,
    {
        if i + 1 < argv.len() && identifiers::equal_text(argv[i].as_str(), "--config") {
            assert(provider_config_at(argv@, i as int));
            if let Some(index) = found {
                assert(ambiguous_provider_config(offered.unwrap().argv@)) by {
                    assert(provider_config_at(offered.unwrap().argv@, index as int));
                    assert(provider_config_at(offered.unwrap().argv@, i as int));
                    assert(index < i);
                }
                return Err("native producer requires one explicit provider --config".to_string());
            }
            found = Some(i);
        }
        i += 1;
    }
    match found {
        Some(i) => Ok(argv[i + 1].as_str()),
        None => Err("native producer requires one explicit provider --config".to_string()),
    }
}

pub(crate) enum ProviderSettings<'a> {
    Unit(&'a str),
    Collection { standalone: bool },
    Whole,
    ScopedWhole,
}

pub(crate) fn provider_settings<'a>(schema: Option<&str>, all: bool, unit: Option<&'a str>)
    -> (out: Result<ProviderSettings<'a>, String>)
    ensures if schema is Some && (schema.unwrap()@ == "chrono-github-units/v1"@
        || schema.unwrap()@ == "chrono-github-units/v2"@) {
        match unit {
            Some(unit) => out == Ok::<ProviderSettings, String>(ProviderSettings::Unit(unit)),
            None => out == Ok::<ProviderSettings, String>(ProviderSettings::Collection {
                standalone: all && schema.unwrap()@ == "chrono-github-units/v2"@,
            }),
        }
    } else if schema is Some && schema.unwrap()@ == "chrono-github-ci/v4"@ && all {
        out is Ok && out->Ok_0 is Whole
    } else if schema is Some && schema.unwrap()@ == "chrono-github-full-ci/v2"@ {
        out is Ok && out->Ok_0 is ScopedWhole
    } else { out is Err && out->Err_0@ == "unsupported native short provider/scope"@ },
{
    if let Some(schema) = schema {
        let v2 = identifiers::equal_text(schema, "chrono-github-units/v2");
        if v2 || identifiers::equal_text(schema, "chrono-github-units/v1") {
            return match unit {
                Some(unit) => Ok(ProviderSettings::Unit(unit)),
                None => Ok(ProviderSettings::Collection { standalone: all && v2 }),
            };
        }
        if all && identifiers::equal_text(schema, "chrono-github-ci/v4") { return Ok(ProviderSettings::Whole); }
        if identifiers::equal_text(schema, "chrono-github-full-ci/v2") { return Ok(ProviderSettings::ScopedWhole); }
    }
    Err("unsupported native short provider/scope".to_string())
}

fn native_directory<'a, Check, Owner>(offered: Option<&'a str>, check: Check, owned: Owner)
    -> (out: Result<&'a str, String>)
    where Check: FnOnce(&'a str) -> Result<(), String>, Owner: FnOnce(&'a str) -> Result<bool, String>,
    requires offered is Some ==> check.requires((offered.unwrap(),)),
        offered is Some && check.ensures((offered.unwrap(),), Ok::<(), String>(()))
            ==> owned.requires((offered.unwrap(),)),
    ensures match offered {
        None => out is Err && out->Err_0@ == "selected native artifact_directory missing"@,
        Some(dir) => (out is Err && check.ensures((dir,), Err::<(), String>(out->Err_0)))
            || (check.ensures((dir,), Ok::<(), String>(())) && exists|ready: Result<bool, String>|
                #[trigger] owned.ensures((dir,), ready) && match ready {
                    Err(e) => out == Err::<&str, String>(e),
                    Ok(false) => out is Err && out->Err_0@ == "native upload directory lacks declared artifact ownership"@,
                    Ok(true) => out == Ok::<&str, String>(dir),
                }),
    },
{
    let Some(dir) = offered else { return Err("selected native artifact_directory missing".to_string()); };
    check(dir)?;
    let ready = owned(dir);
    assert(owned.ensures((dir,), ready));
    if !ready? { return Err("native upload directory lacks declared artifact ownership".to_string()); }
    Ok(dir)
}

fn offered_profile<'a, Check>(
    regular: &'a str, standalone: Option<Option<&'a str>>, check: Check,
) -> (out: Result<&'a str, String>)
    where Check: FnOnce(&'a str) -> Result<(), String>,
    requires standalone is Some && standalone.unwrap() is Some ==> check.requires((standalone.unwrap().unwrap(),)),
    ensures match standalone {
        None => out == Ok::<&str, String>(regular),
        Some(None) => out is Err && out->Err_0@ == "invalid standalone_profile"@,
        Some(Some(path)) => (out is Err && check.ensures((path,), Err::<(), String>(out->Err_0)))
            || (check.ensures((path,), Ok::<(), String>(())) && if
                units::byte_prefix(path.spec_bytes(), ".chrono-harness/".spec_bytes()) && !units::state_prefix(path) {
                out == Ok::<&str, String>(path)
            } else { out is Err && out->Err_0@ == "standalone profile must be a host policy"@ }),
    },
{
    let Some(option) = standalone else { return Ok(regular); };
    let Some(path) = option else { return Err("invalid standalone_profile".to_string()); };
    check(path)?;
    if !units::literal_prefix(path.as_bytes(), ".chrono-harness/".as_bytes())
        || units::literal_prefix(path.as_bytes(), ".chrono-harness/state/".as_bytes()) {
        return Err("standalone profile must be a host policy".to_string());
    }
    Ok(path)
}

pub(crate) open spec fn upload_contains(rows: Seq<Original>, directory: Option<&str>) -> bool {
    directory is None || forall|i: int| 0 <= i < rows.len() ==>
        units::byte_prefix(vstd::utf8::encode_utf8((#[trigger] rows[i]).path@), directory.unwrap().spec_bytes())
}

/// The selected upload directory constrains each original's complete path.
pub(crate) fn originals_in_upload(rows: &[Original], directory: Option<&str>) -> (out: Result<(), String>)
    ensures if upload_contains(rows@, directory) { out == Ok::<(), String>(()) }
        else { out is Err && out->Err_0@ == "original evidence outside selected native upload root"@ },
{
    let Some(dir) = directory else { return Ok(()); };
    assert(directory == Some(dir));
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(), directory == Some(dir),
            forall|j: int| 0 <= j < i ==>
                units::byte_prefix(vstd::utf8::encode_utf8((#[trigger] rows@[j]).path@), dir.spec_bytes()),
        decreases rows.len() - i,
    {
        if !units::literal_prefix(rows[i].path.as_str().as_bytes(), dir.as_bytes()) {
            assert(!units::byte_prefix(vstd::utf8::encode_utf8(rows@[i as int].path@), dir.spec_bytes()));
            assert(!upload_contains(rows@, directory)) by {
                if upload_contains(rows@, directory) {
                    assert(units::byte_prefix(vstd::utf8::encode_utf8(rows@[i as int].path@), dir.spec_bytes()));
                }
            }
            return Err("original evidence outside selected native upload root".to_string());
        }
        i += 1;
    }
    Ok(())
}

fn preparation_directory(upload: Option<&str>) -> (out: String)
    ensures out@ == match upload {
        Some(path) => path@ + "preparation/"@,
        None => ".chrono-harness/state/preparation/"@,
    },
{
    match upload {
        Some(path) => {
            let mut directory = path.to_owned();
            directory.push_str("preparation/");
            directory
        },
        None => ".chrono-harness/state/preparation/".to_owned(),
    }
}

pub enum LocalOriginal<F> { Created(F), Present }

pub fn write_local_original<'a, F, Write, Read>(
    opened: Result<LocalOriginal<F>, String>, bytes: &'a [u8], write: Write, read: Read,
) -> (out: Result<(), String>)
    where Write: FnOnce(F, &'a [u8]) -> Result<(), String>, Read: FnOnce() -> Result<Vec<u8>, String>,
    requires opened is Ok && opened->Ok_0 is Created ==> write.requires((opened->Ok_0->Created_0, bytes)),
        opened is Ok && opened->Ok_0 is Present ==> read.requires(()),
    ensures match opened {
        Err(error) => out == Err::<(), String>(error),
        Ok(LocalOriginal::Created(file)) => write.ensures((file, bytes), out),
        Ok(LocalOriginal::Present) => exists|seen: Result<Vec<u8>, String>|
            #[trigger] read.ensures((), seen) && match seen {
                Err(error) => out == Err::<(), String>(error),
                Ok(original) => if original@ == bytes@ { out == Ok::<(), String>(()) }
                    else { out is Err && out->Err_0@ == "addressed original bytes mismatch"@ },
            },
    },
{
    match opened? {
        LocalOriginal::Created(file) => write(file, bytes),
        LocalOriginal::Present => {
            let seen = read();
            assert(read.ensures((), seen));
            let original = seen?;
            if !identifiers::equal_bytes(original.as_slice(), bytes) {
                Err("addressed original bytes mismatch".to_string())
            } else { Ok(()) }
        },
    }
}

/// Read back the original address after either the retained publication or the
/// local writer succeeds. A failed managed publication cannot enter the local writer.
pub fn keep_addressed_original<'a, T, Publish, Local, Observe>(
    path: &'a str, bytes: &'a [u8], publish: Publish, local: Local, observe: Observe,
) -> (out: Result<T, String>)
    where Publish: FnOnce(&'a str, &'a [u8]) -> Result<bool, String>,
        Local: FnOnce(&'a str, &'a [u8]) -> Result<(), String>,
        Observe: FnOnce(&'a str) -> Result<T, String>,
    requires publish.requires((path, bytes)),
        publish.ensures((path, bytes), Ok::<bool, String>(false)) ==> local.requires((path, bytes)),
        publish.ensures((path, bytes), Ok::<bool, String>(true))
            || (publish.ensures((path, bytes), Ok::<bool, String>(false))
                && local.ensures((path, bytes), Ok::<(), String>(())))
            ==> observe.requires((path,)),
    ensures exists|published: Result<bool, String>| #[trigger] publish.ensures((path, bytes), published)
        && match published {
            Err(error) => out == Err::<T, String>(error),
            Ok(true) => observe.ensures((path,), out),
            Ok(false) => (out is Err && local.ensures((path, bytes), Err::<(), String>(out->Err_0)))
                || (local.ensures((path, bytes), Ok::<(), String>(())) && observe.ensures((path,), out)),
        },
{
    let published = publish(path, bytes);
    assert(publish.ensures((path, bytes), published));
    if !published? { local(path, bytes)?; }
    observe(path)
}

/// Oversized original bytes cannot reach the digest comparison.
pub fn bounded_original<F>(length: usize, digest_matches: F) -> (valid: bool)
    where F: FnOnce() -> bool,
    requires length <= 67108864 ==> digest_matches.requires(()),
    ensures if length > 67108864 { !valid } else { digest_matches.ensures((), valid) },
{
    length <= 67108864 && digest_matches()
}

#[verifier::prophetic]
pub(crate) open spec fn read_prefix<'a, S, I, R>(
    rows: &'a [Original], count: nat, initial: S, state: S, insert: I, read: R,
) -> bool
    where I: Fn(S, &'a String) -> (S, bool), R: Fn(S, &'a Original) -> Result<S, String>,
    decreases count,
{
    if count == 0 {
        initial == state
    } else {
        let row = &rows[count - 1];
        exists|before: S, marked: S|
            #[trigger] insert.ensures((before, &row.path), (marked, true))
            && #[trigger] read.ensures((marked, row), Ok(state))
            && read_prefix(rows, (count - 1) as nat, initial, before, insert, read)
    }
}

/// Record each complete path before reading that row. Preserve the first failing operation.
pub(crate) fn read_declared<'a, S, I, R>(rows: &'a [Original], initial: S, insert: I, read: R)
    -> (out: Result<(), String>)
    where I: Fn(S, &'a String) -> (S, bool), R: Fn(S, &'a Original) -> Result<S, String>,
    requires forall|s: S, path: &'a String| insert.requires((s, path)),
        forall|s: S, row: &'a Original| read.requires((s, row)),
    ensures match out {
        Ok(()) => exists|s: S| #[trigger] read_prefix(rows, rows.len() as nat, initial, s, insert, read),
        Err(e) => exists|i: nat, s: S|
            i < rows.len() && #[trigger] read_prefix(rows, i, initial, s, insert, read)
            && (exists|marked: S, fresh: bool|
                #[trigger] insert.ensures((s, &rows[i as int].path), (marked, fresh))
                && if fresh { read.ensures((marked, &rows[i as int]), Err(e)) }
                    else { e@ == "duplicate original evidence path"@ }),
    },
{
    let mut i = 0;
    let mut state = initial;
    assert(read_prefix(rows, 0, initial, state, insert, read));
    while i < rows.len()
        invariant i <= rows.len(), read_prefix(rows, i as nat, initial, state, insert, read),
            forall|s: S, path: &'a String| insert.requires((s, path)),
            forall|s: S, row: &'a Original| read.requires((s, row)),
        decreases rows.len() - i,
    {
        let row = &rows[i];
        let (marked, fresh) = insert(state, &row.path);
        assert(insert.ensures((state, &row.path), (marked, fresh)));
        if !fresh { return Err("duplicate original evidence path".to_string()); }
        let next = read(marked, row)?;
        assert(read.ensures((marked, row), Ok(next)));
        assert(read_prefix(rows, (i + 1) as nat, initial, next, insert, read)) by {
            reveal_with_fuel(read_prefix, 2);
        }
        state = next;
        i += 1;
    }
    Ok(())
}

pub(crate) open spec fn listed(rows: Seq<Original>, path: Seq<char>, hash: Seq<char>) -> bool {
    exists|i: int| 0 <= i < rows.len() && (#[trigger] rows[i]).path@ == path && rows[i].sha256@ == hash
}

/// A declaration must bind both fields of one original.
pub(crate) fn declared_original(rows: &[Original], wanted: &Original) -> (found: bool)
    ensures found == listed(rows@, wanted.path@, wanted.sha256@),
{
    let mut i = 0;
    while i < rows.len()
        invariant i <= rows.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] rows@[j]).path@ != wanted.path@
                || rows@[j].sha256@ != wanted.sha256@,
        decreases rows.len() - i,
    {
        if identifiers::equal_text(rows[i].path.as_str(), wanted.path.as_str())
            && identifiers::equal_text(rows[i].sha256.as_str(), wanted.sha256.as_str()) {
            return true;
        }
        i += 1;
    }
    false
}

/// Missing or unlisted reports stop validation before any context decoding.
pub(crate) fn required_report(rows: &[Original], path: Option<&str>, digest: Option<&str>)
    -> (out: Result<Original, String>)
    ensures match path {
        None => out matches Err(e) && e@ == "original producer report missing"@,
        Some(p) => match digest {
            None => out matches Err(e) && e@ == "original producer report digest missing"@,
            Some(h) => if listed(rows@, p@, h@) {
                out matches Ok(row) && row.path@ == p@ && row.sha256@ == h@
            } else {
                out matches Err(e) && e@ == "producer report missing from original evidence closure"@
            },
        },
    },
{
    let Some(p) = path else { return Err("original producer report missing".to_string()); };
    let Some(h) = digest else { return Err("original producer report digest missing".to_string()); };
    let row = Original { path: p.to_string(), sha256: h.to_string() };
    if declared_original(rows, &row) { Ok(row) }
    else { Err("producer report missing from original evidence closure".to_string()) }
}

/// All references must match complete declared originals, including the final reference.
pub(crate) fn check_references(rows: &[Original], refs: &[Original]) -> (out: Result<(), String>)
    ensures out.is_ok() == (forall|i: int| 0 <= i < refs.len() ==>
        listed(rows@, (#[trigger] refs@[i]).path@, refs@[i].sha256@)),
        out matches Err(e) ==> e@ == "producer original evidence closure incomplete"@,
{
    let mut i = 0;
    while i < refs.len()
        invariant i <= refs.len(), forall|j: int| 0 <= j < i ==>
            listed(rows@, (#[trigger] refs@[j]).path@, refs@[j].sha256@),
        decreases refs.len() - i,
    {
        if !declared_original(rows, &refs[i]) {
            return Err("producer original evidence closure incomplete".to_string());
        }
        i += 1;
    }
    Ok(())
}

/// Read only a declared original. Check raw identity before decoding the document.
pub(crate) fn check_context<'a, R, H, D>(
    listed: bool, original: &'a Original, raw: &'a [u8], semantic: &str, read: R, hash: H, digest: D,
) -> (out: Result<(), String>)
    where R: FnOnce(&'a Original) -> Result<Vec<u8>, String>,
        H: FnOnce(&'a [u8]) -> String, D: FnOnce(&'a [u8]) -> Result<String, String>,
    requires listed ==> read.requires((original,)),
        forall|v: Vec<u8>| listed && #[trigger] read.ensures((original,), Ok(v)) && v@ == raw@
            ==> hash.requires((raw,)),
        forall|v: Vec<u8>, h: String| listed && #[trigger] read.ensures((original,), Ok(v)) && v@ == raw@
            && #[trigger] hash.ensures((raw,), h) && h@ == original.sha256@ ==> digest.requires((raw,)),
    ensures ({
        let wrong = out matches Err(e) && e@ == "prepared context raw/semantic identity mismatch"@;
        if !listed { wrong } else {
            (out matches Err(e) && read.ensures((original,), Err(e))) ||
            exists|v: Vec<u8>| #[trigger] read.ensures((original,), Ok(v)) && (
                if v@ != raw@ { wrong } else {
                    exists|h: String| #[trigger] hash.ensures((raw,), h) && (
                        if h@ != original.sha256@ { wrong } else {
                            (out matches Err(e) && digest.ensures((raw,), Err(e))) ||
                            (exists|id: String| #[trigger] digest.ensures((raw,), Ok(id))
                                && if id@ == semantic@ { out is Ok } else { wrong })
                        })
                })
        }
    }),
{
    if listed {
        let bytes = read(original)?;
        assert(read.ensures((original,), Ok(bytes)));
        if identifiers::equal_bytes(bytes.as_slice(), raw) {
            let h = hash(raw);
            assert(hash.ensures((raw,), h));
            if identifiers::equal_text(h.as_str(), original.sha256.as_str()) {
                let id = digest(raw)?;
                assert(digest.ensures((raw,), Ok(id)));
                if identifiers::equal_text(id.as_str(), semantic) { return Ok(()); }
            }
        }
    }
    Err("prepared context raw/semantic identity mismatch".to_string())
}

/// No later read can replace an earlier error. Advance the same reader through
/// the optional context before decoding the producer's report.
pub(crate) fn verify_originals<S, C, P, V, F>(
    reads: Result<(), String>, report: P, context: Option<C>, reader: S, verify: V, finish: F,
) -> (out: Result<(), String>)
    where P: FnOnce() -> Result<Original, String>,
        V: FnOnce(S, C) -> Result<S, String>, F: FnOnce(S, Original) -> Result<(), String>,
    requires reads is Ok ==> report.requires(()),
        forall|c: C, r: Original| reads is Ok && #[trigger] report.ensures((), Ok(r)) && context == Some(c)
            ==> #[trigger] verify.requires((reader, c)),
        forall|r: Original| reads is Ok && #[trigger] report.ensures((), Ok(r)) && context is None
            ==> finish.requires((reader, r)),
        forall|c: C, s: S, r: Original| reads is Ok && #[trigger] report.ensures((), Ok(r))
            && context == Some(c) && #[trigger] verify.ensures((reader, c), Ok(s))
            ==> finish.requires((s, r)),
    ensures match reads {
        Err(e) => out == Err::<(), String>(e),
        Ok(()) => (out matches Err(e) && report.ensures((), Err(e)))
            || exists|r: Original| #[trigger] report.ensures((), Ok(r)) && match context {
                None => finish.ensures((reader, r), out),
                Some(c) => (out matches Err(e) && verify.ensures((reader, c), Err(e)))
                    || exists|s: S| #[trigger] verify.ensures((reader, c), Ok(s))
                        && finish.ensures((s, r), out),
            },
    },
{
    reads?;
    let r = report()?;
    assert(report.ensures((), Ok(r)));
    if let Some(c) = context {
        let next = verify(reader, c)?;
        assert(verify.ensures((reader, c), Ok(next)));
        finish(next, r)
    } else {
        finish(reader, r)
    }
}

/// The observation mismatch has priority over deserializing the reference list.
pub(crate) fn check_observation<F>(same: bool, references: F) -> (out: Result<(), String>)
    where F: FnOnce() -> Result<(), String>,
    requires same ==> references.requires(()),
    ensures if same { references.ensures((), out) }
        else { out matches Err(e) && e@ == "current observation differs from original producer report"@ },
{
    if !same { return Err("current observation differs from original producer report".to_string()); }
    references()
}
}
#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use std::io::Write;

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NativeArtifacts {
    pub config_path: String,
    pub config_sha256: String,
    pub directory: String,
}
verus! {
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct Original {
    pub path: String,
    pub sha256: String,
}
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ArtifactTransport {
    pub source_directory: String,
    pub directory: String,
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 4187c9664b0d549436aee91b26572521aa42c00c5a342d54454d021e40086fc8 Supply the native path diagnostic and upload-specific error to artifact_directory.
fn directory(path: &str) -> Result<(), String> {
    units::artifact_directory(
        path,
        units::artifact_path(path),
        "artifact directory must end /",
    )
}
/// Public upload lookup for consumers that do not need the selected profile.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 5738f425ae45232882a430c6dbb0fb17f107da0d1885d0700c86d9a1dda0b277 Pass the original source and the native declaration lookup to provider_by_source and project the selected artifact contract.
pub fn native_artifacts(
    root: &Path,
    cfg: &Value,
    source: &str,
    selection: &Selection,
) -> Result<Option<NativeArtifacts>, String> {
    provider_by_source(
        source,
        || None,
        || {
            native_policy(root, cfg, &declaration(cfg)?, source, selection)
                .map(|(_, artifacts)| artifacts)
        },
    )
}
/// Resolve the declared CI action's existing provider selection, never a host-wide upload fallback.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 69733dcb02c475d87896d7b688bcecbe4de89e2fa23ce6da00b169a3f6d7fe00 Read the selected provider file and project its actual schema, scope, path, ownership rows and optional standalone profile into the verified provider and directory decisions.
pub(super) fn native_policy(
    root: &Path,
    cfg: &Value,
    c: &Canonical,
    source: &str,
    selection: &Selection,
) -> Result<(String, Option<NativeArtifacts>), String> {
    provider_by_source(
        source,
        || (c.profile.clone(), None),
        || {
            let path = provider_config(c.inputs.ci.as_ref())?;
            relative_path(path)?;
            let raw = fs::read(no_symlink_parents(root, path)?).map_err(|e| e.to_string())?;
            let provider = crate::json(&raw)?;
            let route = provider_settings(
                provider["schema"].as_str(),
                *selection == Selection::All,
                match selection {
                    Selection::Unit { unit } => Some(unit.as_str()),
                    _ => None,
                },
            )?;
            let (settings, standalone) = match route {
                ProviderSettings::Unit(unit) => (&provider["units"][unit], false),
                ProviderSettings::Collection { standalone } => {
                    (&provider["collection"], standalone)
                }
                ProviderSettings::Whole => (&provider, false),
                ProviderSettings::ScopedWhole => {
                    let scope: Option<crate::units::Scope> = serde_json::from_value(
                        provider.get("scope").cloned().unwrap_or(Value::Null),
                    )
                    .map_err(|e| e.to_string())?;
                    if !selection.matches(&scope) {
                        return Err("full provider scope differs from short selection".into());
                    }
                    (&provider, false)
                }
            };
            let dir =
                native_directory(settings["artifact_directory"].as_str(), directory, |dir| {
                    Ok(cfg["artifacts"]
                        .as_array()
                        .ok_or("artifacts missing")?
                        .iter()
                        .any(|row| {
                            request_artifact(dir, row["path"].as_str(), row["tracked"] == false)
                        }))
                })?;
            let offered = if standalone {
                provider.get("standalone_profile").map(Value::as_str)
            } else {
                None
            };
            let profile = offered_profile(&c.profile, offered, relative_path)?;
            Ok((
                profile.to_owned(),
                Some(NativeArtifacts {
                    config_path: path.into(),
                    config_sha256: sha256(&raw),
                    directory: dir.into(),
                }),
            ))
        },
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 40f7031364bc0bb2dc2a36669f58a1e26bd8ed835b8dd8726cdcbba03e577364 Borrow the upload directory from the original request, preserving absence for preparation_directory.
pub fn retention_directory(req: &InputRequest) -> String {
    preparation_directory(req.native_artifacts.as_ref().map(|a| a.directory.as_str()))
}
#[cfg(not(verus_keep_ghost))]
pub fn original(root: &Path, path: &str) -> Result<Original, String> {
    units::artifact_path(path)?;
    Ok(Original {
        path: path.into(),
        sha256: file_identity(&no_symlink_parents(root, path)?)?.0,
    })
}
/// Reuse exact original bytes in the selected evidence owner; no recursive evidence duplication.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 64f2c4f9c71680e39f4cc54df1e0cc519c80d0a10fb7d4e2ce4454eefc491613 Supply the content address, retained publisher, native create-new observation and actual file reads and writes to keep_addressed_original and write_local_original.
pub fn retain_original(
    root: &Path,
    dir: &str,
    prefix: &str,
    bytes: &[u8],
) -> Result<Original, String> {
    directory(dir)?;
    units::id(prefix)?;
    let digest = sha256(bytes);
    let path = format!("{dir}{prefix}-{digest}.json");
    keep_addressed_original(
        &path,
        bytes,
        |path, bytes| {
            crate::retained_artifacts::retention::publish_pending_original(
                root,
                "check-original",
                path,
                bytes,
                serde_json::json!({"kind":"addressed-original","sha256":digest,"length":bytes.len()}),
            )
        },
        |path, bytes| {
            let target = no_symlink_parents(root, path)?;
            fs::create_dir_all(target.parent().ok_or("original parent")?)
                .map_err(|e| e.to_string())?;
            let opened = match fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&target)
            {
                Ok(file) => Ok(LocalOriginal::Created(file)),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                    Ok(LocalOriginal::Present)
                }
                Err(e) => Err(e.to_string()),
            };
            write_local_original(
                opened,
                bytes,
                |mut file, bytes| file.write_all(bytes).map_err(|e| e.to_string()),
                || fs::read(&target).map_err(|e| e.to_string()),
            )
        },
        |path| original(root, path),
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 454045255f0414122731f1b2c93da4e6923a257e8d297955d3f20f38879a5673 Project the public Original path to storage_path without interpreting the digest as a path.
pub fn original_path(
    o: &Original,
    transport: Option<&ArtifactTransport>,
) -> Result<String, String> {
    storage_path(&o.path, transport)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1973a92f05cca3d031c29f3ab94159d9946b1fea8663e00aa2d60940a8379ca2 Supply the two wire directories in source and destination order and the native path diagnostics to mapped_path.
pub(crate) fn storage_path(
    path: &str,
    transport: Option<&ArtifactTransport>,
) -> Result<String, String> {
    units::mapped_path(
        path,
        transport.map(|t| (t.source_directory.as_str(), t.directory.as_str())),
        units::artifact_path,
        relative_path,
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary f64eb28abda79e43482337da6e8a517b37a72115509fb9df73ce9a3f92fa57a7 Bind the transported path, lease, metadata and SHA-256 of bounded_input's bytes to check_digest.
pub fn read_original(
    root: &Path,
    o: &Original,
    transport: Option<&ArtifactTransport>,
) -> Result<Vec<u8>, String> {
    use crate::retained_artifacts::retention_command::{bounded_input, read_file};
    let path = original_path(o, transport)?;
    let _use = crate::retained_artifacts::retention::read_guard(root, &path)?;
    let target = no_symlink_parents(root, &path)?;
    let meta = fs::symlink_metadata(&target)
        .map_err(|e| format!("missing original evidence {path}: {e}"))?;
    let raw = bounded_input(
        meta.is_file(),
        meta.len(),
        64 * 1024 * 1024,
        ("original evidence is not a bounded regular file", ""),
        ("original evidence digest mismatch: ", &path),
        |max| read_file(&target, max),
    )?;
    crate::scoped_report::check_digest(&sha256(&raw), &o.sha256)
        .map_err(|()| format!("original evidence digest mismatch: {path}"))?;
    Ok(raw)
}
/// Resolve a short-check response without replacing the observed stdout or its digest.
#[cfg(not(verus_keep_ghost))]
// verus-boundary d59e43f89955d9b2b64c5da5975e01e19a96e63fdb054b6f27f57ae6696ea220 Decode the offered envelope and its content-addressed original, passing the observations to the production length and identity checks.
pub fn response_original(
    root: &Path,
    request: &crate::Request,
    response: &crate::Response,
    exit: i32,
) -> Result<Option<(String, crate::Response)>, String> {
    crate::validate_response_protocol(response, &request.request_id, exit, &request.protocol)?;
    let marked = |r: &crate::Response| r.results.iter().any(|v| v.id == "ci.response-original");
    let Some(reference) = response.evidence.get("response_original") else {
        if marked(response) {
            return Err("missing CI response original declaration".into());
        }
        return Ok(None);
    };
    let observation = &request.observations;
    let directory = observation["git_facts_directory"]
        .as_str()
        .ok_or("missing response directory")?;
    let registration: InputRequest =
        serde_json::from_value(observation["preparation"]["request"].clone())
            .map_err(|e| e.to_string())?;
    let digest = reference["sha256"]
        .as_str()
        .ok_or("missing response digest")?;
    let length = reference["length"]
        .as_u64()
        .ok_or("missing response length")?;
    let path = format!("{directory}ci-response-{digest}.json");
    let result = &response.results[0];
    let unique = response.results.len() == 1
        && result.id == "ci.response-original"
        && result.cause == "See evidence.response_original."
        && result.exit_code.is_none()
        && result.status == response.status
        && response.evidence
            == json!({"response_original":{"path":path,"sha256":digest,"length":length}});
    if !crate::verified_limits::addressed_response(
        observation["ci_response_original"] == "chrono-ci-response/v1",
        unique,
        directory == retention_directory(&registration) && crate::wire::is_digest(digest),
        length,
        observation["git_facts_output_limit_bytes"]
            .as_u64()
            .unwrap_or(0),
    ) {
        return Err("invalid CI response original declaration".into());
    }
    let original = Original {
        path,
        sha256: digest.into(),
    };
    let raw = read_original(root, &original, None)?;
    let full: crate::Response = decode(&raw)?;
    crate::validate_response_protocol(&full, &request.request_id, exit, &request.protocol)?;
    if !crate::verified_limits::original_response_matches(
        raw.len(),
        length,
        raw.last() == Some(&b'\n'),
        full.status == response.status,
        full.evidence.get("response_original").is_some() || marked(&full),
    ) {
        return Err("CI response original differs from receipt".into());
    }
    Ok(Some((original.path, full)))
}

/// Validate the addressed Git observations before publishing their path.
#[cfg(not(verus_keep_ghost))]
pub fn git_facts_original(
    root: &Path,
    directory: Option<&str>,
    evidence: &Value,
) -> Result<Option<String>, String> {
    let Some(value) = evidence.get("git_facts_original") else {
        return Ok(None);
    };
    let directory = directory.ok_or("Git facts original requires a prepared directory")?;
    if evidence.get("git_facts").is_some() {
        return Err("judge returned both inline and addressed Git facts".into());
    }
    let original: Original = serde_json::from_value(value.clone()).map_err(|e| e.to_string())?;
    if !crate::wire::is_digest(&original.sha256)
        || original.path != format!("{directory}git-facts-{}.json", original.sha256)
    {
        return Err("Git facts original differs from the declared content address".into());
    }
    read_original(root, &original, None)?;
    Ok(Some(original.path))
}

#[cfg(not(verus_keep_ghost))]
fn read_binding_original(
    root: &Path,
    original: &Original,
    transport: Option<&ArtifactTransport>,
    artifacts: Option<&Value>,
) -> Result<Vec<u8>, String> {
    if let Some(artifacts) = artifacts {
        units::artifact_path(&original.path)?;
        let raw = crate::retained_artifacts::bytes(root, artifacts, &original.path, transport)?;
        if sha256(&raw) != original.sha256 {
            return Err("retained preparation original digest mismatch".into());
        }
        Ok(raw)
    } else {
        read_original(root, original, transport)
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary f110d239453e145620adb5094ffddf9ddde2bebbb1af4a79cd98d9d452a9c321 Bind the host root and optional transport to the filesystem reader shared by the preparation consumers.
pub fn validate_originals(
    root: &Path,
    p: &PreparedCheck,
    transport: Option<&ArtifactTransport>,
) -> Result<(), String> {
    validate_originals_with_reader(p, &mut |o| read_original(root, o, transport))
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 138f1610a58b40df5aa26225e0f43be2647369dbc56bb8ae4e118dec25fd5c88 Supply BTreeSet freshness, original reads, hashes and serde JSON projections to the ordered checks. Missing reference lists decode as empty, malformed lists propagate their decoder error.
fn validate_originals_with_reader(
    p: &PreparedCheck,
    read: &mut impl FnMut(&Original) -> Result<Vec<u8>, String>,
) -> Result<(), String> {
    let reads = read_declared(
        &p.originals,
        (BTreeSet::new(), &mut *read),
        |(mut paths, reader), path| {
            let fresh = paths.insert(path);
            ((paths, reader), fresh)
        },
        |(paths, reader), row| {
            reader(row)?;
            Ok((paths, reader))
        },
    );
    verify_originals(
        reads,
        || {
            required_report(
                &p.originals,
                p.evidence["report_path"].as_str(),
                p.evidence["report_sha256"].as_str(),
            )
        },
        p.context.as_ref(),
        read,
        |read, c| {
            let o = Original {
                path: c.path.clone(),
                sha256: c.sha256.clone(),
            };
            check_context(
                declared_original(&p.originals, &o),
                &o,
                &c.raw,
                &c.semantic_digest,
                &mut *read,
                sha256,
                |raw| wire::digest(&crate::json(raw)?),
            )?;
            Ok(read)
        },
        |read, report| {
            let evidence = crate::json(&read(&report)?)?;
            check_observation(
                evidence.get("current_observation") == p.evidence.get("current_observation"),
                || {
                    let refs: Vec<Original> = evidence
                        .get("originals")
                        .map(|v| serde_json::from_value(v.clone()))
                        .transpose()
                        .map_err(|e| e.to_string())?
                        .unwrap_or_default();
                    check_references(&p.originals, &refs)
                },
            )
        },
    )
}
/// Offline native consumers retain original observation identities and resolve only addressed artifact paths.
#[cfg(not(verus_keep_ghost))]
pub fn validate_portable_binding(
    root: &Path,
    binding: &Value,
    transport: Option<&ArtifactTransport>,
) -> Result<(), String> {
    validate_retained_binding(root, binding, transport, None)
}
#[cfg(not(verus_keep_ghost))]
pub fn validate_retained_binding(
    root: &Path,
    binding: &Value,
    transport: Option<&ArtifactTransport>,
    artifacts: Option<&Value>,
) -> Result<(), String> {
    validate_portable_binding_with_reader(root, binding, transport, |o| {
        read_binding_original(root, o, transport, artifacts)
    })
}

/// The preparation owner makes exactly the same typed reads during native
/// acquisition and offline verification. The reader only supplies original
/// bytes; it never discovers a closure or grants semantic acceptance.
#[cfg(not(verus_keep_ghost))]
pub fn validate_portable_binding_with_reader(
    root: &Path,
    binding: &Value,
    transport: Option<&ArtifactTransport>,
    mut read: impl FnMut(&Original) -> Result<Vec<u8>, String>,
) -> Result<(), String> {
    let mut read = |o: &Original| -> Result<Vec<u8>, String> {
        original_path(o, transport)?;
        let raw = read(o)?;
        if !bounded_original(raw.len(), || sha256(&raw) == o.sha256) {
            return Err(format!(
                "original evidence digest/limit mismatch: {}",
                o.path
            ));
        }
        Ok(raw)
    };
    let req: InputRequest =
        serde_json::from_value(binding["request"].clone()).map_err(|e| e.to_string())?;
    let p: PreparedCheck =
        serde_json::from_value(binding["result"].clone()).map_err(|e| e.to_string())?;
    let (_, _, cfg, _) = crate::facts_configs::load(root, &req.host_config)?;
    let c = declaration(&cfg)?;
    let (profile, artifacts) = native_policy(root, &cfg, &c, &req.source, &req.selection)?;
    if req.profile != profile
        || req.initial_profile.as_ref().map(|p| p.path.as_str()) != c.initial_profile.as_deref()
    {
        return Err("portable preparation profile binding mismatch".into());
    }
    if artifacts != req.native_artifacts {
        return Err("producer/upload contract mismatch".into());
    }
    if let Some(t) = transport {
        if req
            .native_artifacts
            .as_ref()
            .is_none_or(|a| a.directory != t.source_directory)
        {
            return Err("original upload/transport root mismatch".into());
        }
    }
    validate_result_identity(&req, &p)?;
    if p.initial {
        validate_initial_contract(root, &req)?;
    }
    for (path, hash) in [
        (&req.host_config, &req.host_config_sha256),
        (&req.effective_config, &req.effective_config_sha256),
        (&req.profile, &req.profile_sha256),
    ] {
        if file_identity(&no_symlink_parents(root, path)?)?.0 != *hash {
            return Err("portable preparation policy identity mismatch".into());
        }
    }
    if let Some(p) = &req.initial_profile {
        if file_identity(&no_symlink_parents(root, &p.path)?)?.0 != p.sha256 {
            return Err("portable initial profile identity mismatch".into());
        }
    }
    originals_in_upload(
        &p.originals,
        req.native_artifacts.as_ref().map(|a| a.directory.as_str()),
    )?;
    validate_originals_with_reader(&p, &mut read)?;
    let refs: Vec<Original> =
        serde_json::from_value(binding["receipts"].clone()).map_err(|e| e.to_string())?;
    if refs.len() != receipt_count(req.source == "local", req.selection == Selection::Collect) {
        return Err("short producer receipt count mismatch".into());
    }
    for (index, o) in refs.iter().enumerate() {
        if req
            .native_artifacts
            .as_ref()
            .is_some_and(|a| !o.path.starts_with(&a.directory))
        {
            return Err("acquisition outside selected native upload root".into());
        }
        let r = crate::json(&read(o)?)?;
        let request: InputRequest =
            serde_json::from_value(r["request"].clone()).map_err(|e| e.to_string())?;
        let process: ProcessResult =
            serde_json::from_value(r["process"].clone()).map_err(|e| e.to_string())?;
        let result: PreparedCheck = decode(&process.stdout_bytes)?;
        validate_result_identity(&request, &result)?;
        let c = declaration(&cfg)?;
        let expected = receipt_producer(
            req.source == "local",
            index,
            &c.inputs.local,
            c.inputs.ci.as_ref(),
        )
        .ok_or("missing CI binding")?;
        if r["action"] != serde_json::to_value(expected).map_err(|e| e.to_string())?
            || request.native_artifacts != req.native_artifacts
            || process.stdout != String::from_utf8_lossy(&process.stdout_bytes)
            || process.stderr != String::from_utf8_lossy(&process.stderr_bytes)
        {
            return Err("original acquisition binding mismatch".into());
        }
        if process.stdin_sha256 != sha256(&serde_json::to_vec(&request).map_err(|e| e.to_string())?)
            || process.stdout_sha256 != sha256(&process.stdout_bytes)
            || process.stderr_sha256 != sha256(&process.stderr_bytes)
            || process.failure.is_some()
            || process.exit_code != 0
            || result.request_sha256 != process.stdin_sha256
        {
            return Err("original acquisition transport mismatch".into());
        }
        validate_originals_with_reader(&result, &mut read)?;
        if index + 1 == refs.len()
            && (r["request"] != binding["request"]
                || crate::json(&process.stdout_bytes)? != binding["result"])
        {
            return Err("short final producer result mismatch".into());
        }
    }
    Ok(())
}
