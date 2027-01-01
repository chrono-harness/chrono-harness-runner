//! Git 事实读取的声明与可选预期；实际文件／进程观察归适配器。
#[cfg(all(verus_keep_ghost, not(feature = "linked-identifiers")))]
pub use crate::verified_status::identifiers;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(all(verus_keep_ghost, feature = "linked-identifiers"))]
pub extern crate chrono_identifiers as identifiers;
#[cfg(not(verus_keep_ghost))]
use crate::verified_identifiers as identifiers;

#[cfg(verus_keep_ghost)]
#[path = "input_file.rs"]
pub mod input_file;
#[cfg(not(verus_keep_ghost))]
pub use crate::input_file;

#[cfg(verus_keep_ghost)]
#[path = "facts_inputs.rs"]
mod facts_inputs;
#[cfg(not(verus_keep_ghost))]
pub use crate::facts_inputs::{GuardObserver, observe_declared_guard};
#[cfg(verus_keep_ghost)]
pub use facts_inputs::{GuardObserver, observe_declared_guard};

#[cfg(all(verus_keep_ghost, not(feature = "linked-identifiers")))]
pub use crate::verified_status::paths;
#[cfg(all(verus_keep_ghost, feature = "linked-identifiers"))]
#[path = "verified_paths.rs"]
pub mod paths;
#[cfg(not(verus_keep_ghost))]
use crate::verified_paths as paths;

#[cfg(verus_keep_ghost)]
#[path = "finding_registry.rs"]
pub(crate) mod finding_registry;
#[cfg(not(verus_keep_ghost))]
pub use crate::finding_registry::{BoundGitCommand, RecordedGitCommand};
#[cfg(verus_keep_ghost)]
pub use finding_registry::{BoundGitCommand, RecordedGitCommand};

#[cfg(verus_keep_ghost)]
#[path = "invocation_query.rs"]
pub(crate) mod invocation_query;
#[cfg(verus_keep_ghost)]
#[path = "tool_version.rs"]
pub mod tool_version;
#[cfg(not(verus_keep_ghost))]
pub use crate::tool_version::at_least;
#[cfg(verus_keep_ghost)]
pub use tool_version::at_least;
#[cfg(verus_keep_ghost)]
#[path = "facts_configs.rs"]
pub(crate) mod selector_admission;
#[cfg(not(verus_keep_ghost))]
pub use crate::invocation_query::validate_local_preparation;
#[cfg(verus_keep_ghost)]
pub use invocation_query::validate_local_preparation;

verus! {

pub enum GitConfigSchema {
    Direct,
    V1,
    V2,
    V3,
    Unsupported,
}

impl GitConfigSchema {
    pub fn is_selector(&self) -> (valid: bool)
        ensures valid == (self is V1 || self is V2 || self is V3),
    {
        matches!(self, Self::V1 | Self::V2 | Self::V3)
    }

    pub fn has_identity(&self) -> (valid: bool)
        ensures valid == (self is V2 || self is V3),
    {
        matches!(self, Self::V2 | Self::V3)
    }

    pub fn has_registry_path(&self) -> (valid: bool)
        ensures valid == (self is V3),
    {
        matches!(self, Self::V3)
    }
}

pub open spec fn text_has_prefix(text: &str, prefix: &str) -> bool {
    text.spec_bytes().len() >= prefix.spec_bytes().len()
        && text.spec_bytes().take(prefix.spec_bytes().len() as int) == prefix.spec_bytes()
}

fn has_prefix(text: &str, prefix: &str) -> (valid: bool)
    ensures valid == text_has_prefix(text, prefix),
{
    let bytes = text.as_bytes();
    let prefix = prefix.as_bytes();
    bytes.len() >= prefix.len() && identifiers::equal_bytes(&bytes[0..prefix.len()], prefix)
}

pub fn request_header(schema: &str, source: &str, absolute_root: bool, expected_schema: &str) -> (ok: bool)
    ensures ok == (schema@ == expected_schema@ && (source@ == "local"@ || source@ == "ci"@) && absolute_root),
{
    identifiers::equal_text(schema, expected_schema)
        && (identifiers::equal_text(source, "local") || identifiers::equal_text(source, "ci"))
        && absolute_root
}

pub fn select_request_profile<'a>(regular: &'a str, configured: Option<&'a str>, initial: bool, standalone: bool)
    -> (out: Result<&'a str, &'static str>)
    ensures
        out == match (initial, configured) {
            (true, Some(special)) => if standalone { Ok::<&str,&str>(special) }
                else { Err::<&str,&str>("initial inventory requires the standalone bare check") },
            _ => Ok::<&str,&str>(regular),
        },
{
    if initial {
        if let Some(special) = configured {
            if !standalone { return Err("initial inventory requires the standalone bare check"); }
            return Ok(special);
        }
    }
    Ok(regular)
}

pub enum RequestPolicyError<'a, E> {
    Relative(&'a str),
    Location,
    Drift(&'a str),
    Read(E),
}

pub open spec fn policy_location(path: &str) -> bool {
    text_has_prefix(path, ".chrono-harness/") && !text_has_prefix(path, ".chrono-harness/state/")
}

pub open spec fn acceptable_request_path(path: &str) -> bool {
    paths::relative_path(path.spec_bytes()) && policy_location(path)
}

#[verifier::prophetic]
pub open spec fn matching_observed_file<'a,E,F: Fn(&'a str) -> Result<String,E>>(read:F, file:(&'a str,&'a str)) -> bool {
    exists|s:String| #[trigger] read.ensures((file.0,), Ok::<String,E>(s)) && s@ == file.1@
}

#[verifier::prophetic]
pub open spec fn observed_file_failure<'a,E,F: Fn(&'a str) -> Result<String,E>>(
    read:F, error:RequestPolicyError<'a,E>, file:(&'a str,&'a str),
) -> bool {
    match error {
        RequestPolicyError::Drift(p) => file.0 == p && exists|s:String|
            #[trigger] read.ensures((p,),Ok::<String,E>(s)) && s@ != file.1@,
        RequestPolicyError::Read(e) => read.ensures((file.0,),Err::<String,E>(e)),
        _ => false,
    }
}

/// File identities are observations of the host. All locations must pass before the first read.
pub fn request_files<'a, E, F>(files: &[(&'a str, &'a str)], read: F)
    -> (out: Result<(), RequestPolicyError<'a, E>>)
    where F: Fn(&'a str) -> Result<String, E>,
    requires forall|p: &'a str| read.requires((p,)),
    ensures
        match out {
            Ok(()) => forall|k: int| 0 <= k < files.len() ==> acceptable_request_path(files@[k].0)
                && matching_observed_file(read, #[trigger] files@[k]),
            Err(RequestPolicyError::Relative(p)) => exists|position:int| 0 <= position < files.len()
                && files@[position].0 == p && !paths::relative_path(p.spec_bytes())
                && forall|k:int| 0 <= k < position ==> acceptable_request_path(files@[k].0),
            Err(RequestPolicyError::Location) => exists|position:int| 0 <= position < files.len()
                && paths::relative_path(files@[position].0.spec_bytes()) && !policy_location(files@[position].0)
                && forall|k:int| 0 <= k < position ==> acceptable_request_path(files@[k].0),
            Err(other) => (forall|k:int| 0 <= k < files.len() ==> acceptable_request_path(files@[k].0))
                && exists|position:int| 0 <= position < files.len()
                    && (forall|k:int| 0 <= k < position ==> matching_observed_file(read, #[trigger] files@[k]))
                    && #[trigger] observed_file_failure(read,other,files@[position]),
        },
{
    let mut i = 0;
    while i < files.len()
        invariant i <= files.len(), forall|k:int| 0 <= k < i ==> acceptable_request_path(files@[k].0),
        decreases files.len() - i,
    {
        let path = files[i].0;
        if !paths::valid_relative_path(path.as_bytes()) { return Err(RequestPolicyError::Relative(path)); }
        if !has_prefix(path, ".chrono-harness/") || has_prefix(path, ".chrono-harness/state/") {
            return Err(RequestPolicyError::Location);
        }
        i += 1;
    }
    let mut i = 0;
    while i < files.len()
        invariant i <= files.len(), forall|p: &'a str| read.requires((p,)),
            forall|k:int| 0 <= k < files.len() ==> acceptable_request_path(files@[k].0),
            forall|k:int| 0 <= k < i ==> matching_observed_file(read, #[trigger] files@[k]),
        decreases files.len() - i,
    {
        let (path, expected) = files[i];
        let observed = match read(path) {
            Ok(value) => value,
            Err(e) => {
                let error = RequestPolicyError::Read(e);
                assert(observed_file_failure(read, error, files@[i as int]));
                return Err(error);
            }
        };
        if !identifiers::equal_text(observed.as_str(), expected) {
            let error = RequestPolicyError::Drift(path);
            assert(observed_file_failure(read, error, files@[i as int]));
            return Err(error);
        }
        assert(matching_observed_file(read, files@[i as int]));
        i += 1;
    }
    Ok(())
}

pub fn selected_request_identity(path: &str, expected_path: &str, digest: &str, expected_digest: &str)
    -> (ok: bool)
    ensures ok == (path@ == expected_path@ && digest@ == expected_digest@),
{
    identifiers::equal_text(path, expected_path) && identifiers::equal_text(digest, expected_digest)
}

pub fn request_profiles(regular: &str, expected: &str, initial: Option<&str>, wanted: Option<&str>)
    -> (out: Result<(), &'static str>)
    ensures out == if regular@ != expected@ { Err::<(),&str>("check input profile disagrees with binding") }
        else if !(match (initial,wanted) { (Some(a),Some(b)) => a@ == b@, (None,None) => true, _ => false }) { Err::<(),&str>("initial profile disagrees with binding") } else { Ok::<(),&str>(()) },
{
    if !identifiers::equal_text(regular, expected) { return Err("check input profile disagrees with binding"); }
    let same = match (initial,wanted) {
        (Some(a),Some(b)) => identifiers::equal_text(a,b), (None,None) => true, _ => false,
    };
    if same { Ok(()) } else { Err("initial profile disagrees with binding") }
}

pub open spec fn git_config_schema(schema: Option<&str>) -> GitConfigSchema {
    match schema {
        None => GitConfigSchema::Direct,
        Some(text) => {
            if text@ == "chrono-git-configs/v1"@ { GitConfigSchema::V1 }
            else if text@ == "chrono-git-configs/v2"@ { GitConfigSchema::V2 }
            else if text@ == "chrono-git-configs/v3"@ { GitConfigSchema::V3 }
            else if text_has_prefix(text, "chrono-git-configs/") {
                GitConfigSchema::Unsupported
            } else { GitConfigSchema::Direct }
        },
    }
}

/// 完整版本先于家族前缀；缺失或非文本观察使用直接配置分支。
pub fn classify_git_config_schema(schema: Option<&str>) -> (out: GitConfigSchema)
    ensures out == git_config_schema(schema),
{
    let Some(text) = schema else { return GitConfigSchema::Direct; };
    if identifiers::equal_text(text, "chrono-git-configs/v1") { GitConfigSchema::V1 }
    else if identifiers::equal_text(text, "chrono-git-configs/v2") { GitConfigSchema::V2 }
    else if identifiers::equal_text(text, "chrono-git-configs/v3") { GitConfigSchema::V3 }
    else if has_prefix(text, "chrono-git-configs/") {
        GitConfigSchema::Unsupported
    } else { GitConfigSchema::Direct }
}

pub fn admit_selector_object(fields: Option<usize>, has_platforms: bool)
    -> (out: Result<(), &'static str>)
    ensures match out {
        Ok(()) => fields == Some(2usize) && has_platforms,
        Err(error) => if fields.is_none() {
            error@ == "Git config selector object required"@
        } else {
            (fields != Some(2usize) || !has_platforms)
                && error@ == "Git config selector requires only schema and platforms"@
        },
    },
{
    match fields {
        None => Err("Git config selector object required"),
        Some(2) if has_platforms => Ok(()),
        Some(_) => Err("Git config selector requires only schema and platforms"),
    }
}

pub fn admit_selector_platforms<T>(object: Option<(&T, usize)>)
    -> (out: Result<&T, &'static str>)
    ensures match out {
        Ok(platforms) => match object {
            Some((original, count)) => count > 0 && platforms == original,
            None => false,
        },
        Err(error) => (match object { Some((_, count)) => count == 0, None => true })
            && error@ == "Git config selector requires nonempty platforms"@,
    },
{
    match object {
        Some((platforms, count)) if count > 0 => Ok(platforms),
        _ => Err("Git config selector requires nonempty platforms"),
    }
}

/// 标准 trim 只提供原观察；非空与完整文本一致性由本函数判定。
pub fn admit_selector_platform_name(name: &str, trimmed: &str)
    -> (out: Result<(), &'static str>)
    ensures match out {
        Ok(()) => name@.len() > 0 && name@ == trimmed@,
        Err(error) => (name@.len() == 0 || name@ != trimmed@)
            && error@ == "Git config selector platform must be nonempty and literal"@,
    },
{
    if name.is_empty() || !identifiers::equal_text(name, trimmed) {
        Err("Git config selector platform must be nonempty and literal")
    } else { Ok(()) }
}

pub fn admit_selector_bytes(actual: &[u8], captured: &[u8])
    -> (out: Result<(), &'static str>)
    ensures match out {
        Ok(()) => actual@ == captured@,
        Err(error) => actual@ != captured@
            && error@ == "Git config selector changed"@,
    },
{
    if identifiers::equal_bytes(actual, captured) { Ok(()) }
    else { Err("Git config selector changed") }
}

/// 相对路径由现有路径准入负责；这里先判宿主范围，再拒绝目标指向入口自身。
pub fn admit_selector_host_path(path: &str, entry: Option<&str>)
    -> (out: Result<(), &'static str>)
    ensures match out {
        Ok(()) => text_has_prefix(path, ".chrono-harness/")
            && match entry { None => true, Some(origin) => origin@ != path@ },
        Err(error) => if !text_has_prefix(path, ".chrono-harness/") {
            error@ == "Git config selector paths must reside in .chrono-harness/"@
        } else {
            (exists|origin: &str| entry == Some(origin) && origin@ == path@)
                && error@ == "Git config selector cannot select itself"@
        },
    },
{
    if !has_prefix(path, ".chrono-harness/") {
        return Err("Git config selector paths must reside in .chrono-harness/");
    }
    if let Some(origin) = entry {
        if identifiers::equal_text(origin, path) {
            return Err("Git config selector cannot select itself");
        }
    }
    Ok(())
}

/// 动态非法路径保留完整原文；固定错误只转交原消息。
pub enum SelectorPathError<'a> {
    InvalidRelative(&'a str),
    Message(&'static str),
}

pub open spec fn selector_path_failure(error: SelectorPathError) -> (bool, Seq<char>) {
    match error {
        SelectorPathError::InvalidRelative(path) => (true, path@),
        SelectorPathError::Message(message) => (false, message@),
    }
}

pub open spec fn selector_path_result(out: Result<(), SelectorPathError>)
    -> Option<(bool, Seq<char>)>
{
    match out { Ok(()) => None, Err(error) => Some(selector_path_failure(error)) }
}

impl SelectorPathError<'_> {
    pub fn render<F: Fn(&str) -> String>(self, invalid: F) -> (out: String)
        requires match self {
            Self::InvalidRelative(path) => invalid.requires((path,)),
            Self::Message(_) => true,
        },
        ensures match self {
            Self::InvalidRelative(path) => invalid.ensures((path,), out),
            Self::Message(message) => out@ == message@,
        },
    {
        match self {
            Self::InvalidRelative(path) => invalid(path),
            Self::Message(message) => message.to_owned(),
        }
    }
}

pub open spec fn complete_selector_host_error(path: &str, entry: Option<&str>)
    -> Option<(bool, Seq<char>)>
{
    if !paths::relative_path(path.spec_bytes()) {
        Some((true, path@))
    } else if !text_has_prefix(path, ".chrono-harness/") {
        Some((false, "Git config selector paths must reside in .chrono-harness/"@))
    } else if match entry { Some(origin) => origin@ == path@, None => false } {
        Some((false, "Git config selector cannot select itself"@))
    } else { None }
}

/// 先判相对词法路径，再判宿主范围，最后拒绝入口自身。
pub fn admit_complete_selector_host_path<'a>(path: &'a str, entry: Option<&str>)
    -> (out: Result<(), SelectorPathError<'a>>)
    ensures selector_path_result(out) == complete_selector_host_error(path, entry),
{
    if !paths::valid_relative_path(path.as_bytes()) {
        return Err(SelectorPathError::InvalidRelative(path));
    }
    match admit_selector_host_path(path, entry) {
        Ok(()) => Ok(()),
        Err(message) => Err(SelectorPathError::Message(message)),
    }
}

/// JSON 适配器只交付原数组长度及当前行 registry_path 的原文本观察。
pub trait SelectorRegistryRows<'a> {
    spec fn registry_paths(&self) -> Seq<Option<&'a str>>;
    fn len(&self) -> (count: usize)
        ensures count == self.registry_paths().len();
    fn registry_path(&self, index: usize) -> (path: Option<&'a str>)
        requires index < self.registry_paths().len(),
        ensures path == self.registry_paths()[index as int];
}

pub open spec fn identity_registry_path_error(observed: Option<&str>, targets: Seq<&str>)
    -> Option<(bool, Seq<char>)>
{
    match observed {
        None => Some((false, "Git selector registry_path required"@)),
        Some(path) => match complete_selector_host_error(path, None) {
            Some(error) => Some(error),
            None => if exists|i: int| 0 <= i < targets.len() && targets[i]@ == path@ {
                None
            } else {
                Some((false, "Git selector registry_path must name a registered policy target"@))
            },
        },
    }
}

pub fn admit_identity_registry_path<'a>(observed: Option<&'a str>, targets: &[&str])
    -> (out: Result<(), SelectorPathError<'a>>)
    ensures selector_path_result(out) == identity_registry_path_error(observed, targets@),
{
    let path = match identity_registry_path(observed) {
        Ok(path) => path,
        Err(message) => { return Err(SelectorPathError::Message(message)); },
    };
    match admit_complete_selector_host_path(path, None) {
        Ok(()) => {},
        Err(error) => { return Err(error); },
    }
    match admit_identity_registry_target(path, targets) {
        Ok(()) => Ok(()),
        Err(message) => Err(SelectorPathError::Message(message)),
    }
}

pub open spec fn selector_registry_prefix(
    rows: Seq<Option<&str>>, targets: Seq<&str>, count: int,
) -> bool {
    0 <= count <= rows.len()
        && forall|i: int| 0 <= i < count ==>
            (#[trigger] identity_registry_path_error(rows[i], targets)).is_none()
}

pub open spec fn selector_registry_failure_at(
    rows: Seq<Option<&str>>, targets: Seq<&str>, index: int, error: (bool, Seq<char>),
) -> bool {
    0 <= index < rows.len() && selector_registry_prefix(rows, targets, index)
        && identity_registry_path_error(rows[index], targets) == Some(error)
}

/// 非 v3 不遍历；v3 全部成功，或返回第一个不合格行的完整错误。
pub fn validate_identity_registry_paths<'a, R: SelectorRegistryRows<'a>>(
    version3: bool, rows: &R, targets: &[&str],
) -> (out: Result<(), SelectorPathError<'a>>)
    ensures if !version3 { out is Ok } else {
        match out {
            Ok(()) => selector_registry_prefix(rows.registry_paths(), targets@,
                rows.registry_paths().len() as int),
            Err(error) => exists|i: int| #[trigger] selector_registry_failure_at(
                rows.registry_paths(), targets@, i, selector_path_failure(error)),
        }
    },
{
    if !version3 { return Ok(()); }
    let count = rows.len();
    let mut i = 0;
    while i < count
        invariant version3, count == rows.registry_paths().len(), i <= count,
            selector_registry_prefix(rows.registry_paths(), targets@, i as int),
        decreases count - i,
    {
        match admit_identity_registry_path(rows.registry_path(i), targets) {
            Ok(()) => {},
            Err(error) => {
                assert(selector_registry_failure_at(rows.registry_paths(), targets@,
                    i as int, selector_path_failure(error)));
                return Err(error);
            },
        }
        assert forall|j: int| 0 <= j < i + 1 implies
            (#[trigger] identity_registry_path_error(rows.registry_paths()[j], targets@)).is_none() by {
            if j < i { assert(identity_registry_path_error(rows.registry_paths()[j], targets@).is_none()); }
        }
        i += 1;
    }
    Ok(())
}

/// An old coordinator contributes local source facts, never an executable binding.
pub fn historical_source_root(protection: bool, version: Option<u64>, schema_present: bool)
    -> (historical: bool)
    ensures historical == (protection && !schema_present &&
        (version == Some(3u64) || version == Some(4u64))),
{
    protection && !schema_present && matches!(version, Some(3 | 4))
}

/// A selector may resolve v5 or historical v3/v4, never another selector.
pub fn admit_git_selector_target(version: Option<u64>, schema_present: bool)
    -> (out: Result<(), &'static str>)
    ensures match out {
        Ok(()) => !schema_present && (version == Some(3u64) || version == Some(4u64) || version == Some(5u64)),
        Err(message) => (schema_present || (version != Some(3u64) && version != Some(4u64) && version != Some(5u64)))
            && message@ == "Git config selector requires a direct v5 policy or historical v3/v4 data, never another selector"@,
    },
{
    if !schema_present && matches!(version, Some(3 | 4 | 5)) { Ok(()) }
    else { Err("Git config selector requires a direct v5 policy or historical v3/v4 data, never another selector") }
}

pub open spec fn required_text_matches(observed: Option<&str>, expected: &str) -> bool {
    match observed {
        Some(text) => text@ == expected@,
        None => false,
    }
}

fn matches_required(observed: Option<&str>, expected: &str) -> (valid: bool)
    ensures valid == required_text_matches(observed, expected),
{
    match observed {
        Some(text) => identifiers::equal_text(text, expected),
        None => false,
    }
}

/// The read error is already a native diagnostic. Only the resolver's
/// failure belongs to the entry document, even when it read a second file.
pub fn resolve_local<T,F>(entry:&str, bytes:Result<Vec<u8>,String>, resolve:F)
    -> (out:Result<T,String>)
    where F:FnOnce(&str,Vec<u8>)->Result<T,String>,
    requires bytes is Ok ==> resolve.requires((entry,bytes->Ok_0)),
    ensures match bytes {
        Err(e) => out == Err::<T,String>(e),
        Ok(data) => match out {
            Ok(value) => resolve.ensures((entry,data),Ok::<T,String>(value)),
            Err(message) => exists|cause:String|
                #[trigger] resolve.ensures((entry,data),Err::<T,String>(cause))
                    && message@ == entry@ + ": "@ + cause@,
        },
    },
{
    let data = bytes?;
    match resolve(entry,data) {
        Ok(value) => Ok(value),
        Err(cause) => Err(local_diagnostic(entry,cause.as_str())),
    }
}

fn local_diagnostic(path:&str, cause:&str) -> (message:String)
    ensures message@ == path@ + ": "@ + cause@,
{
    let mut message = path.to_owned();
    message.push_str(": ");
    message.push_str(cause);
    message
}

pub open spec fn ci_profile(schema: Option<&str>) -> bool {
    required_text_matches(schema, "chrono-ci-check/v1")
        || required_text_matches(schema, "chrono-ci-check/v2")
        || required_text_matches(schema, "chrono-ci-check/v3")
}

pub(crate) fn is_ci_profile(schema: Option<&str>) -> (valid: bool)
    ensures valid == ci_profile(schema),
{
    matches_required(schema, "chrono-ci-check/v1")
        || matches_required(schema, "chrono-ci-check/v2")
        || matches_required(schema, "chrono-ci-check/v3")
}

pub open spec fn delegated_profile(schema:Option<&str>, initial:&str) -> bool {
    required_text_matches(schema,initial) || ci_profile(schema)
}

/// Check the command before the report path. Only a usable path may
/// reach the profile's publication policy.
pub(crate) fn check_ci_profile<C,I,P>(
    schema: &str, path: &str, command: C, invalid: I, publication: P,
) -> (out: Result<(),String>)
    where C: FnOnce() -> Result<(),String>, I: FnOnce(&str) -> String,
          P: FnOnce() -> Result<(),String>,
    requires
        ci_profile(Some(schema)) ==> command.requires(()),
        ci_profile(Some(schema)) && command.ensures((), Ok::<(),String>(()))
            && !paths::relative_path(path.spec_bytes()) ==> invalid.requires((path,)),
        ci_profile(Some(schema)) && command.ensures((), Ok::<(),String>(()))
            && paths::host_state_path(path.spec_bytes()) ==> publication.requires(()),
    ensures if !ci_profile(Some(schema)) {
        out matches Err(e) && e@ == "expected a chrono-ci-check/v1, v2, or v3 profile"@
    } else {
        (out is Err && command.ensures((), out)) ||
        (command.ensures((), Ok::<(),String>(())) &&
            if !paths::relative_path(path.spec_bytes()) {
                out is Err && invalid.ensures((path,),out->Err_0)
            } else if !paths::host_state_path(path.spec_bytes()) {
                out matches Err(e) && e@ == "report_path must reside in .chrono-harness/state/"@
            } else {
                publication.ensures((),out)
            })
    },
{
    if !is_ci_profile(Some(schema)) {
        return Err("expected a chrono-ci-check/v1, v2, or v3 profile".to_string());
    }
    command()?;
    if !paths::valid_host_state_path(path.as_bytes()) {
        if !paths::valid_relative_path(path.as_bytes()) { return Err(invalid(path)); }
        return Err("report_path must reside in .chrono-harness/state/".to_string());
    }
    publication()
}

/// These profiles have their own validators. Other documents must pass
/// current policy validation with the selected path in any diagnostic.
pub fn admit_local_profile<F>(entry:&str, selected:&str, schema:Option<&str>, initial:&str, current:F)
    -> (out:Result<(),String>)
    where F:FnOnce()->Result<(),String>,
    requires !required_text_matches(schema,"chrono-initial-check/v1") && !delegated_profile(schema,initial)
        ==> current.requires(()),
    ensures if required_text_matches(schema,"chrono-initial-check/v1") {
        out matches Err(e) && e@ == entry@ + ".schema: migrate initial profile to chrono-initial-check/v2"@
    } else if delegated_profile(schema,initial) {
        out == Ok::<(),String>(())
    } else {
        match out {
            Ok(()) => current.ensures((),Ok::<(),String>(())),
            Err(e) => exists|cause:String| #[trigger] current.ensures((),Err::<(),String>(cause))
                && e@ == selected@ + ": "@ + cause@,
        }
    },
{
    if matches_required(schema,"chrono-initial-check/v1") {
        let mut message = entry.to_owned();
        message.push_str(".schema: migrate initial profile to chrono-initial-check/v2");
        return Err(message);
    }
    if matches_required(schema,initial) || is_ci_profile(schema) {
        return Ok(());
    }
    match current() {
        Ok(value) => Ok(value),
        Err(cause) => {
            let message = local_diagnostic(selected,cause.as_str());
            assert(current.ensures((),Err::<(),String>(cause)));
            assert(exists|reason:String| #[trigger] current.ensures((),Err::<(),String>(reason))
                && message@ == selected@ + ": "@ + reason@);
            Err(message)
        },
    }
}

pub fn checked_value<T,E,V>(opened:Result<T,E>, verify:V) -> (out:Result<T,E>)
    where V:FnOnce(&T)->Result<(),E>,
    requires opened is Ok ==> verify.requires((&(opened->Ok_0),)),
    ensures match opened {
        Err(e) => out == Err::<T,E>(e),
        Ok(value) => match out {
            Ok(v) => v == value && verify.ensures((&value,),Ok::<(),E>(())),
            Err(e) => verify.ensures((&value,),Err::<(),E>(e)),
        },
    },
{
    let value = opened?;
    verify(&value)?;
    Ok(value)
}

pub(crate) mod unit {
    use super::{GitConfigSchema, identifiers, matches_required};
    #[cfg(verus_keep_ghost)]
    use super::required_text_matches;
    #[cfg(verus_keep_ghost)]
    use vstd::prelude::*;

    /// A unit describes the original source platform even when the collector
    /// runs elsewhere. Keep the executable identity separate from the selector.
    pub struct UnitBinding<'a> {
        pub platform: &'a str,
        pub digest: &'a str,
        pub selected: &'a str,
        pub program: &'a str,
    }

    #[cfg_attr(not(verus_keep_ghost), derive(Clone, Copy))]
    pub struct RegistryTarget<'a> {
        pub path: &'a str,
        pub platform: Option<&'a str>,
    }

    /// Direct policies preserve the entry untouched. Only recognized selectors
    /// may open another file, and only v3 carries a separate registry path.
    pub(crate) fn resolve_document<T,S,F>(
        entry: &str, bytes: Vec<u8>, document: T, schema: GitConfigSchema, select: F,
    ) -> (out: Result<(String,Vec<u8>,T,Option<S>),String>)
        where F: FnOnce(&str,Vec<u8>,T,bool,bool) -> Result<(String,Vec<u8>,T,Option<S>),String>,
        requires (schema is V1 || schema is V2 || schema is V3) ==>
            select.requires((entry,bytes,document,schema is V2 || schema is V3,schema is V3)),
        ensures match schema {
            GitConfigSchema::Direct => out matches Ok((path,data,value,None))
                && path@ == entry@ && data == bytes && value == document,
            GitConfigSchema::Unsupported => out matches Err(e) && e@ == "unsupported Git config selector schema"@,
            _ => select.ensures((entry,bytes,document,schema is V2 || schema is V3,schema is V3),out),
        },
    {
        match schema.admit_selector() {
            Err(e) => Err(e.to_string()),
            Ok(false) => Ok((entry.to_string(),bytes,document,None)),
            Ok(true) => select(entry,bytes,document,schema.has_identity(),schema.has_registry_path()),
        }
    }

    /// A supplied platform is authoritative, even when there is no such host.
    pub(crate) fn select_host<'a,H,F>(local: &'a str, source: Option<&'a str>, lookup: F)
        -> (out: Result<(&'a str,H),String>)
        where F: FnOnce(&'a str) -> Option<H>,
        requires lookup.requires((match source { Some(p) => p, None => local },)),
        ensures ({
            let name = match source { Some(p) => p, None => local };
            match out {
                Ok((platform,host)) => platform == name && lookup.ensures((name,),Some(host)),
                Err(e) => lookup.ensures((name,),None)
                    && e@ == "Git config selector has no registered platform "@ + name@,
            }
        }),
    {
        let platform = match source { Some(p) => p, None => local };
        match lookup(platform) {
            Some(host) => Ok((platform,host)),
            None => {
                let mut message = "Git config selector has no registered platform ".to_string();
                message.push_str(platform);
                Err(message)
            },
        }
    }

    pub(crate) struct PolicyTarget<'a> {
        pub path: &'a str,
        pub binding: Option<(&'a str,&'a str)>,
        pub registry: Option<&'a str>,
    }

    /// The reader fixes the policy path. The historical row supplies the
    /// digest and (for v3) the independent registry path, never a fallback.
    pub(crate) fn bound_policy<'a,F>(
        platform: &str, identities: bool, v3: bool, plain: Option<&'a str>,
        program: Option<&'a str>, bound: Option<&'a str>, lookup: F,
    ) -> (out: Result<PolicyTarget<'a>,String>)
        where F: FnOnce(&'a str) -> Option<(&'a str,Option<&'a str>)>,
        requires identities && program is Some && bound is Some ==> lookup.requires((bound.unwrap(),)),
        ensures if !identities {
            match plain {
                None => out matches Err(e) && e@ == "Git config selector path required"@,
                Some(path) => out matches Ok(t) && t.path == path && t.binding == None && t.registry == None,
            }
        } else {
            match (program,bound) {
                (None,_) => out matches Err(e) && e@ == "Git selector program required"@,
                (_,None) => out matches Err(e)
                    && e@ == "migrate active Git selector to chrono-git-configs/v1 (platform paths)"@,
                (Some(exe),Some(path)) => match out {
                    Err(e) => lookup.ensures((path,),None)
                        && e@ == "Git config selector has no bound registry policy path for "@
                            + platform@ + ": "@ + path@,
                    Ok(t) => t.path == path && (exists|digest:&str, registry:Option<&str>|
                        #[trigger] lookup.ensures((path,),Some((digest,registry)))
                            && t.binding == Some((exe,digest))
                            && t.registry == (if v3 { registry } else { None })),
                },
            }
        },
    {
        if !identities {
            let Some(path) = plain else { return Err("Git config selector path required".to_string()); };
            return Ok(PolicyTarget { path, binding:None, registry:None });
        }
        let Some(exe) = program else { return Err("Git selector program required".to_string()); };
        let Some(path) = bound else {
            return Err("migrate active Git selector to chrono-git-configs/v1 (platform paths)".to_string());
        };
        let Some((digest,registry)) = lookup(path) else {
            let mut message = "Git config selector has no bound registry policy path for ".to_string();
            message.push_str(platform);
            message.push_str(": ");
            message.push_str(path);
            return Err(message);
        };
        assert(lookup.ensures((path,),Some((digest,registry))));
        Ok(PolicyTarget { path, binding:Some((exe,digest)), registry:if v3 { registry } else { None } })
    }

    /// The single reader owns the endpoint. Parsing must consume precisely
    /// the bytes it returned, and the caller retains the same original.
    pub(crate) fn read_policy<T,R,D>(path: &str, read: R, decode: D)
        -> (out: Result<(Vec<u8>,T),String>)
        where R: FnOnce(&str) -> Result<Vec<u8>,String>, D: FnOnce(&Vec<u8>) -> Result<T,String>,
        requires read.requires((path,)),
            forall|data:Vec<u8>| #[trigger] read.ensures((path,),Ok(data)) ==> decode.requires((&data,)),
        ensures match out {
            Ok((bytes,value)) => read.ensures((path,),Ok(bytes)) && decode.ensures((&bytes,),Ok(value)),
            Err(e) => read.ensures((path,),Err(e)) || (exists|data:Vec<u8>|
                #[trigger] read.ensures((path,),Ok(data)) && decode.ensures((&data,),Err(e))),
        },
    {
        let bytes = read(path)?;
        assert(read.ensures((path,),Ok(bytes)));
        let value = decode(&bytes)?;
        Ok((bytes,value))
    }

    /// A nested or unsupported document is rejected before inspecting any
    /// historical links. A plain platform path has no executable identity.
    pub(crate) fn validate_policy<'a,F>(
        version: Option<u64>, has_schema: bool, binding: Option<(&'a str,&'a str)>, verify: F,
    ) -> (out: Result<(),String>)
        where F: FnOnce(&'a str,&'a str) -> Result<(),String>,
        requires !has_schema && (version == Some(3u64) || version == Some(4u64) || version == Some(5u64))
            && binding is Some ==> verify.requires(binding.unwrap()),
        ensures if has_schema || (version != Some(3u64) && version != Some(4u64) && version != Some(5u64)) {
            out matches Err(e) && e@ == "Git config selector requires a direct v5 policy or historical v3/v4 data, never another selector"@
        } else {
            match binding { None => out.is_ok(), Some(pair) => verify.ensures(pair,out) }
        },
    {
        if let Err(e) = super::admit_git_selector_target(version,has_schema) { return Err(e.to_string()); }
        match binding {
            None => Ok(()),
            Some((program,digest)) => verify(program,digest),
        }
    }

    /// The native iterator supplies declarations in map order. A successful
    /// walk must consume the entire declared length, never just the local row.
    #[verifier::prophetic]
    pub(crate) open spec fn platforms_prefix<I,F:Fn(I)->(I,Result<(),String>)>(
        initial:I, states:Seq<I>, check:F,
    ) -> bool {
        states.len() > 0 && states[0] == initial
            && forall|j:int| 0 <= j < states.len()-1 ==>
                #[trigger] check.ensures((states[j],),(states[j+1],Ok::<(),String>(())))
    }

    pub(crate) fn check_platforms<I,F>(initial:I, count:usize, check:F)
        -> (out:Result<(),String>)
        where F:Fn(I)->(I,Result<(),String>),
        requires forall|s:I| check.requires((s,)),
        ensures exists|states:Seq<I>| #[trigger] platforms_prefix(initial,states,check)
            && match out {
                Ok(()) => states.len() == count+1,
                Err(e) => states.len() <= count && (exists|next:I|
                    #[trigger] check.ensures((states.last(),),(next,Err::<(),String>(e)))),
            },
    {
        let mut cursor = initial;
        let ghost mut states = seq![initial];
        let mut i = 0;
        while i < count
            invariant
                i <= count, states.len() == i+1, cursor == states.last(),
                platforms_prefix(initial,states,check),
                forall|s:I| check.requires((s,)),
            decreases count - i,
        {
            let (next,verdict) = check(cursor);
            assert(check.ensures((cursor,),(next,verdict)));
            if let Err(e) = verdict {
                assert(exists|s:I| #[trigger] check.ensures((states.last(),),(s,Err::<(),String>(e))));
                return Err(e);
            }
            proof {
                let after = states.push(next);
                assert(verdict is Ok);
                assert(verdict->Ok_0 == ());
                assert(verdict == Ok::<(),String>(()));
                assert forall|j:int| 0 <= j < after.len()-1 implies
                    #[trigger] check.ensures((after[j],),(after[j+1],Ok::<(),String>(()))) by {
                    if j < i { assert(check.ensures((states[j],),(states[j+1],Ok::<(),String>(())))); }
                }
                states = after;
            }
            cursor = next;
            i += 1;
        }
        Ok(())
    }

    /// Walk in declaration order. The validation for a later target must
    /// never replace an earlier invalid path, including on unused platforms.
    pub(crate) fn check_paths<'a>(entry: &str, paths: &[&'a str])
        -> (out: Result<(),super::SelectorPathError<'a>>)
        ensures match out {
            Ok(()) => forall|i:int| 0 <= i < paths.len() ==>
                super::complete_selector_host_error(#[trigger] paths@[i],Some(entry)).is_none(),
            Err(e) => exists|i:int| 0 <= i < paths.len()
                && super::complete_selector_host_error(#[trigger] paths@[i],Some(entry)) == Some(super::selector_path_failure(e))
                && forall|j:int| 0 <= j < i ==>
                    super::complete_selector_host_error(#[trigger] paths@[j],Some(entry)).is_none(),
        },
    {
        let mut i = 0;
        while i < paths.len()
            invariant i <= paths.len(),
                forall|j:int| 0 <= j < i ==>
                    super::complete_selector_host_error(#[trigger] paths@[j],Some(entry)).is_none(),
            decreases paths.len() - i,
        {
            if let Err(e) = super::admit_complete_selector_host_path(paths[i],Some(entry)) {
                assert(super::complete_selector_host_error(paths@[i as int],Some(entry))
                    == Some(super::selector_path_failure(e)));
                return Err(e);
            }
            i += 1;
        }
        Ok(())
    }

    pub(crate) fn platform_paths<'a,F>(
        name: &str, trimmed: &str, plain: Option<&'a str>, identities: bool, v3: bool, rows: F,
    ) -> (out: Result<Vec<&'a str>,String>)
        where F: FnOnce(bool) -> Result<Vec<&'a str>,String>,
        requires name@.len() > 0 && name@ == trimmed@ && identities ==> rows.requires((v3,)),
        ensures if name@.len() == 0 || name@ != trimmed@ {
            out matches Err(e) && e@ == "Git config selector platform must be nonempty and literal"@
        } else if identities {
            rows.ensures((v3,),out)
        } else {
            match plain {
                Some(path) => out matches Ok(v) && v.len() == 1 && v@[0] == path,
                None => out matches Err(e) && e@ == "Git config selector path required"@,
            }
        },
    {
        if let Err(e) = super::admit_selector_platform_name(name,trimmed) { return Err(e.to_string()); }
        if identities { return rows(v3); }
        let Some(path) = plain else { return Err("Git config selector path required".to_string()); };
        let mut paths = Vec::new();
        paths.push(path);
        Ok(paths)
    }

    pub(crate) struct Selection<T> {
        pub path: String,
        pub bytes: Vec<u8>,
        pub observation: T,
        pub registry_path: String,
    }

    /// Keep the effective document independent from the registry path. Only
    /// a declared registry path should also be written into the observation.
    pub(crate) fn delivery<'a,T,S,F>(
        entry: &str, original: Vec<u8>, selected: &'a str, registry: Option<&'a str>,
        data: Vec<u8>, config: T, observation: S, insert: F,
    ) -> (out: (String,Vec<u8>,T,Option<Selection<S>>))
        where F: FnOnce(S,&str,&'a str) -> S,
        requires registry is Some ==> insert.requires((observation,"registry_path",registry.unwrap())),
        ensures out.0@ == selected@ && out.1 == data && out.2 == config,
            out.3 matches Some(s) && s.path@ == entry@ && s.bytes == original && match registry {
                None => s.registry_path@ == selected@ && s.observation == observation,
                Some(path) => s.registry_path@ == path@
                    && insert.ensures((observation,"registry_path",path),s.observation),
            },
    {
        let (registry_path,observation) = match registry {
            Some(path) => (path,insert(observation,"registry_path",path)),
            None => (selected,observation),
        };
        let selection = Selection { path:entry.to_string(), bytes:original,
            observation, registry_path:registry_path.to_string() };
        (selected.to_string(),data,config,Some(selection))
    }

    pub(crate) fn unit_binding<'a>(
        platform: Option<&'a str>, digest: Option<&'a str>, path: Option<&'a str>, program: Option<&'a str>,
    ) -> (out: Result<UnitBinding<'a>, &'static str>)
        ensures match (platform, digest, path, program) {
            (None, _, _, _) => out == Err::<UnitBinding, &str>("unit selector platform missing"),
            (_, None, _, _) => out == Err::<UnitBinding, &str>("unit Git digest missing"),
            (_, _, None, _) => out == Err::<UnitBinding, &str>("unit configuration path missing"),
            (_, _, _, None) => out == Err::<UnitBinding, &str>("unit Git program missing"),
            (Some(platform), Some(digest), Some(selected), Some(program)) =>
                out == Ok::<UnitBinding, &str>(UnitBinding { platform, digest, selected, program }),
        },
    {
        let Some(platform) = platform else { return Err("unit selector platform missing"); };
        let Some(digest) = digest else { return Err("unit Git digest missing"); };
        let Some(selected) = path else { return Err("unit configuration path missing"); };
        let Some(program) = program else { return Err("unit Git program missing"); };
        Ok(UnitBinding { platform, digest, selected, program })
    }

    /// A direct policy has no platform selection. V1 uses the source platform
    /// if given. Only V2/V3 look up the unique captured policy path.
    pub enum CapturedRoute<'a> {
        Direct,
        Resolve(Option<RegistryTarget<'a>>),
    }

    pub(crate) fn captured_route<'a,F>(
        path: &'a str, schema: Option<GitConfigSchema>, source: Option<Option<&'a str>>,
        local: &'a str, lookup: F,
    ) -> (out: Result<CapturedRoute<'a>,String>)
        where F: FnOnce(&'a str, bool) -> Result<&'a str,String>,
        requires forall|p: &'a str, v: bool| lookup.requires((p,v)),
        ensures match schema {
            None => out matches Err(e) && e@ == "missing configuration entry"@,
            Some(GitConfigSchema::Unsupported) =>
                out matches Err(e) && e@ == "unsupported Git config selector schema"@,
            Some(GitConfigSchema::Direct) => if source.is_some() {
                out matches Err(e) && e@ == "direct registry has no platform selection"@
            } else { out matches Ok(CapturedRoute::Direct) },
            Some(s) => if source == Some(None) {
                out matches Err(e) && e@ == "source registry platform missing"@
            } else {
                let p = match source { Some(Some(name)) => name, _ => local };
                if s is V1 {
                    if source.is_none() { out matches Ok(CapturedRoute::Resolve(None)) }
                    else { out matches Ok(CapturedRoute::Resolve(Some(t)))
                        && t.platform == Some(p) && t.path == path }
                } else {
                    match out {
                        Err(e) => lookup.ensures((p,s is V3),Err(e)),
                        Ok(CapturedRoute::Resolve(Some(t))) => t.platform == Some(p)
                            && lookup.ensures((p,s is V3),Ok(t.path)),
                        _ => false,
                    }
                }
            },
        },
    {
        let Some(s) = schema else { return Err("missing configuration entry".to_string()); };
        match s.admit_selector() {
            Err(e) => return Err(e.to_string()),
            Ok(false) => {
                if source.is_some() { return Err("direct registry has no platform selection".to_string()); }
                return Ok(CapturedRoute::Direct);
            },
            Ok(true) => (),
        }
        let platform = match source {
            Some(Some(name)) => name,
            Some(None) => return Err("source registry platform missing".to_string()),
            None => local,
        };
        let target = if s.has_identity() {
            let selected = lookup(platform, s.has_registry_path())?;
            Some(RegistryTarget { path: selected, platform: Some(platform) })
        } else if source.is_some() {
            Some(RegistryTarget { path, platform: Some(platform) })
        } else { None };
        Ok(CapturedRoute::Resolve(target))
    }

    pub struct CapturedIdentity<T> {
        pub entry_path: String,
        pub effective_path: String,
        pub selection: Option<T>,
    }

    #[verifier::prophetic]
    pub open spec fn identity_delivery<T,F: FnOnce(&T,&T) -> bool>(
        entry: &str, resolved: Result<(String,Option<T>),String>,
        source: Option<&T>, equal: F, out: Result<CapturedIdentity<T>,String>,
    ) -> bool {
        match resolved {
            Err(e) => out == Err::<CapturedIdentity<T>,String>(e),
            Ok((path,observed)) => match out {
                Ok(id) => id.entry_path@ == entry@ && id.effective_path == path
                    && id.selection == observed && match source {
                        None => true,
                        Some(original) => observed matches Some(actual)
                            && equal.ensures((&actual,original),true),
                    },
                Err(e) => e@ == "captured registry differs from supplied source selection"@
                    && (source matches Some(original) && match observed {
                        None => true,
                        Some(actual) => equal.ensures((&actual,original),false),
                    }),
            },
        }
    }

    pub(crate) fn reconstruct_identity<'a,T,R,F>(
        entry: &str, route: Result<CapturedRoute<'a>,String>, source: Option<&T>,
        resolve: R, equal: F,
    ) -> (out: Result<CapturedIdentity<T>,String>)
        where R: FnOnce(Option<RegistryTarget<'a>>) -> Result<(String,Option<T>),String>,
              F: FnOnce(&T,&T) -> bool,
        requires
            forall|t:Option<RegistryTarget<'a>>| resolve.requires((t,)),
            forall|x:&T,y:&T| equal.requires((x,y)),
            route matches Ok(CapturedRoute::Direct) ==> source.is_none(),
        ensures match route {
            Err(e) => out == Err::<CapturedIdentity<T>,String>(e),
            Ok(CapturedRoute::Direct) => out matches Ok(id) && id.entry_path@ == entry@
                && id.effective_path@ == entry@ && id.selection.is_none(),
            Ok(CapturedRoute::Resolve(t)) =>
                exists|r:Result<(String,Option<T>),String>| #[trigger] resolve.ensures((t,),r)
                    && identity_delivery(entry,r,source,equal,out),
        },
    {
        let target = match route? {
            CapturedRoute::Direct => return Ok(CapturedIdentity {
                entry_path: entry.to_string(), effective_path: entry.to_string(), selection: None,
            }),
            CapturedRoute::Resolve(target) => target,
        };
        let resolved = resolve(target);
        let result = deliver_identity(entry,resolved,source,equal);
        proof { assert(resolve.ensures((target,),resolved)); }
        result
    }

    fn deliver_identity<T,F>(
        entry: &str, resolved: Result<(String,Option<T>),String>,
        source: Option<&T>, equal: F,
    ) -> (out: Result<CapturedIdentity<T>,String>)
        where F: FnOnce(&T,&T) -> bool,
        requires forall|x:&T,y:&T| equal.requires((x,y)),
        ensures identity_delivery(entry,resolved,source,equal,out),
    {
        let (effective_path,selection) = resolved?;
        if let Some(original) = source {
            let matches = match selection.as_ref() {
                None => false,
                Some(actual) => equal(actual,original),
            };
            if !matches {
                return Err("captured registry differs from supplied source selection".to_string());
            }
        }
        Ok(CapturedIdentity { entry_path: entry.to_string(), effective_path, selection })
    }

    pub struct UnitSelector<'a> {
        pub schema: GitConfigSchema,
        pub entry: &'a str,
        pub digest: &'a str,
        pub observed_schema: Option<&'a str>,
        pub observed_entry: Option<&'a str>,
        pub observed_digest: Option<&'a str>,
        pub platform_path: Option<&'a str>,
        pub platform_program: Option<&'a str>,
    }

    pub open spec fn unit_origin_matches(s: &UnitSelector) -> bool {
        (s.schema is V1 || s.schema is V2 || s.schema is V3)
            && required_text_matches(s.observed_schema, "chrono-git-config-selection/v1")
            && required_text_matches(s.observed_entry, s.entry)
            && required_text_matches(s.observed_digest, s.digest)
    }

    // A present, non-string registry_path (including JSON null) never equals
    // the absent field of a two-column selector row.
    pub open spec fn unit_row_result<'a>(
        u: &UnitBinding<'a>, registry: Option<Option<&'a str>>,
        row: Result<Option<(&str, Option<&str>)>, String>, out: Result<RegistryTarget<'a>, String>,
    ) -> bool {
        match row {
            Err(e) => out == Err::<RegistryTarget, String>(e),
            Ok(None) => out matches Err(e) && e@ == "unit Git digest is not registered"@,
            Ok(Some((path, declared))) => {
                if path@ == u.selected@ && (match (registry, declared) {
                    (None, None) => true,
                    (Some(Some(a)), Some(b)) => a@ == b@,
                    _ => false,
                }) {
                    out == Ok::<RegistryTarget, String>(RegistryTarget {
                        platform: Some(u.platform),
                        path: match registry { Some(Some(p)) => p, _ => u.selected },
                    })
                } else {
                    out matches Err(e) && e@ == "unit Git digest or configuration path differs from its candidate row"@
                }
            }
        }
    }

    /// Only an identity selector with a matching program may read the validated
    /// rows. The effective registry can differ from the executable policy.
    pub(crate) fn resolve_unit_target<'a,'r,F>(
        u: UnitBinding<'a>, s: UnitSelector, registry: Option<Option<&'a str>>, lookup: F,
    ) -> (out: Result<RegistryTarget<'a>, String>)
        where F: FnOnce(&'a str, bool) -> Result<Option<(&'r str, Option<&'r str>)>, String>,
        requires lookup.requires((u.digest, s.schema is V3)),
        ensures if !unit_origin_matches(&s) {
            out matches Err(e) && e@ == "unit Git binding differs from the fixed candidate selector"@
        } else if s.schema is V1 {
            if registry.is_none() && required_text_matches(s.platform_path, u.selected) {
                out == Ok::<RegistryTarget, String>(RegistryTarget { path: u.selected, platform: Some(u.platform) })
            } else {
                out matches Err(e) && e@ == "unit configuration path differs from its candidate platform"@
            }
        } else if !required_text_matches(s.platform_program, u.program) {
            out matches Err(e) && e@ == "unit Git binding differs from the fixed candidate selector"@
        } else {
            exists|row: Result<Option<(&'r str, Option<&'r str>)>, String>|
                #[trigger] lookup.ensures((u.digest, s.schema is V3), row)
                    && unit_row_result(&u, registry, row, out)
        },
    {
        if !s.schema.is_selector()
            || !matches_required(s.observed_schema, "chrono-git-config-selection/v1")
            || !matches_required(s.observed_entry, s.entry)
            || !matches_required(s.observed_digest, s.digest)
        {
            return Err("unit Git binding differs from the fixed candidate selector".to_string());
        }
        if matches!(s.schema, GitConfigSchema::V1) {
            if !matches_required(s.platform_path, u.selected) || registry.is_some() {
                return Err("unit configuration path differs from its candidate platform".to_string());
            }
            return Ok(RegistryTarget { path: u.selected, platform: Some(u.platform) });
        }
        if !matches_required(s.platform_program, u.program) {
            return Err("unit Git binding differs from the fixed candidate selector".to_string());
        }
        let row = lookup(u.digest, s.schema.has_registry_path());
        let Some((path, declared)) = row? else {
            return Err("unit Git digest is not registered".to_string());
        };
        let same = match (registry, declared) {
            (None, None) => true,
            (Some(Some(a)), Some(b)) => identifiers::equal_text(a, b),
            _ => false,
        };
        if !identifiers::equal_text(path, u.selected) || !same {
            return Err("unit Git digest or configuration path differs from its candidate row".to_string());
        }
        let target = match registry { Some(Some(p)) => p, _ => u.selected };
        Ok(RegistryTarget { path: target, platform: Some(u.platform) })
    }
}

pub open spec fn binding_text_present(observed: Option<&str>) -> bool {
    match observed { Some(text) => text@.len() > 0, None => false }
}

fn has_binding_text(observed: Option<&str>) -> (present: bool)
    ensures present == binding_text_present(observed),
{
    match observed { Some(text) => !text.is_empty(), None => false }
}

/// 缺失和空文本使用原字段名诊断；成功保留完整原切片。
pub struct MissingBindingText<'a> {
    pub prefix: &'static str,
    pub field: &'a str,
}

pub fn required_binding_text<'a, 'f>(observed: Option<&'a str>, field: &'f str)
    -> (out: Result<&'a str, MissingBindingText<'f>>)
    ensures match out {
        Ok(text) => observed == Some(text) && text@.len() > 0,
        Err(message) => !binding_text_present(observed)
            && message.prefix@ == "missing "@ && message.field@ == field@,
    },
{
    if has_binding_text(observed) { return Ok(observed.unwrap()); }
    Err(MissingBindingText { prefix: "missing ", field })
}

/// 目标策略必须声明执行物；缺声明先于任一字段不匹配。
pub fn admit_selector_binding(
    program: &str,
    digest: &str,
    tool: Option<&str>,
    input: Option<(Option<&str>, Option<&str>)>,
) -> (out: Result<(), &'static str>)
    ensures match input {
        None => out == Err::<(), &'static str>("Git identity selector requires a declared executable input"),
        Some((location, sha256)) => {
            if required_text_matches(tool, program) && required_text_matches(location, program)
                && required_text_matches(sha256, digest)
            {
                out == Ok::<(), &'static str>(())
            } else {
                out == Err::<(), &'static str>("Git config selector identity differs from selected policy binding")
            }
        },
    },
{
    let Some((location, sha256)) = input else {
        return Err("Git identity selector requires a declared executable input");
    };
    if matches_required(tool, program) && matches_required(location, program)
        && matches_required(sha256, digest)
    {
        Ok(())
    } else {
        Err("Git config selector identity differs from selected policy binding")
    }
}

pub fn valid_link(schema: u64, tool: bool, _input: bool, unknown: bool) -> (valid: bool)
    ensures valid <==> (schema == 5 && tool && !unknown),
{
    schema == 5 && tool && !unknown
}

/// 有序集合的外部接口只观察完整文本的成员与插入。
pub trait SelectorSeen<'a> {
    spec fn seen(&self) -> Set<Seq<char>>;

    fn record(&mut self, text: &'a str) -> (fresh: bool)
        ensures final(self).seen() == old(self).seen().insert(text@),
            fresh == !old(self).seen().contains(text@);
}

pub struct SelectorRow<'a> {
    pub fields: Option<usize>,
    pub digest: Option<&'a str>,
    pub path_present: bool,
    pub path: Option<&'a str>,
    pub registry_path_present: bool,
}

pub open spec fn identity_row_shape(row: &SelectorRow, v3: bool) -> bool {
    row.fields == Some(if v3 { 3usize } else { 2usize })
        && row.path_present && (!v3 || row.registry_path_present)
}

pub open spec fn identity_row_error(
    row: &SelectorRow, v3: bool, hashes: Set<Seq<char>>, paths: Set<Seq<char>>,
) -> Option<Seq<char>> {
    if row.fields.is_none() {
        Some("Git selector configuration object required"@)
    } else if !matches!(row.digest, Some(text) if identifiers::digest_format(text.spec_bytes())) {
        Some("Git selector configuration digest required"@)
    } else if !identity_row_shape(row, v3) || hashes.contains(row.digest.unwrap()@) {
        Some("Git selector configuration requires a unique digest/path and the declared v3 registry_path only"@)
    } else {
        match row.path {
            None => Some("Git selector configuration path required"@),
            Some(path) => if paths.contains(path@) {
                Some("Git selector configuration paths must be unique"@)
            } else { None },
        }
    }
}

pub open spec fn identity_row_hashes(
    row: &SelectorRow, v3: bool, hashes: Set<Seq<char>>,
) -> Set<Seq<char>> {
    if identity_row_shape(row, v3)
        && matches!(row.digest, Some(text) if identifiers::digest_format(text.spec_bytes()))
    { hashes.insert(row.digest.unwrap()@) } else { hashes }
}

pub fn admit_identity_row<'a, S: SelectorSeen<'a>>(
    row: SelectorRow<'a>, v3: bool, hashes: &mut S, paths: &mut S,
) -> (out: Result<&'a str, &'static str>)
    ensures final(hashes).seen() == identity_row_hashes(&row, v3, old(hashes).seen()),
    match out {
        Ok(path) => row.path == Some(path)
            && identity_row_error(&row, v3, old(hashes).seen(), old(paths).seen()).is_none()
            && final(paths).seen() == old(paths).seen().insert(path@),
        Err(error) => identity_row_error(&row, v3, old(hashes).seen(), old(paths).seen()) == Some(error@)
            && final(paths).seen() == old(paths).seen(),
    },
{
    if row.fields.is_none() {
        return Err("Git selector configuration object required");
    }
    let Some(digest) = row.digest else {
        return Err("Git selector configuration digest required");
    };
    if !identifiers::valid_digest_text(digest) {
        return Err("Git selector configuration digest required");
    }
    if row.fields != Some(if v3 { 3 } else { 2 })
        || !row.path_present || (v3 && !row.registry_path_present)
        || !hashes.record(digest)
    {
        return Err("Git selector configuration requires a unique digest/path and the declared v3 registry_path only");
    }
    let Some(path) = row.path else {
        return Err("Git selector configuration path required");
    };
    if !paths.record(path) {
        return Err("Git selector configuration paths must be unique");
    }
    Ok(path)
}

/// JSON 适配器只交付原数组的长度及指定行的原字段观察。
pub trait SelectorRows<'a> {
    spec fn rows(&self) -> Seq<SelectorRow<'a>>;

    fn len(&self) -> (count: usize)
        ensures count == self.rows().len();

    fn row(&self, index: usize) -> (observed: SelectorRow<'a>)
        requires index < self.rows().len(),
        ensures observed == self.rows()[index as int];
}

pub open spec fn identity_prefix_hashes(rows: Seq<SelectorRow>, count: int) -> Set<Seq<char>>
    decreases count,
{
    if count <= 0 { Set::empty() }
    else {
        let previous = identity_prefix_hashes(rows, count - 1);
        match rows[count - 1].digest {
            Some(text) => previous.insert(text@),
            None => previous,
        }
    }
}

pub open spec fn identity_prefix_paths(rows: Seq<SelectorRow>, count: int) -> Set<Seq<char>>
    decreases count,
{
    if count <= 0 { Set::empty() }
    else {
        let previous = identity_prefix_paths(rows, count - 1);
        match rows[count - 1].path {
            Some(text) => previous.insert(text@),
            None => previous,
        }
    }
}

pub open spec fn identity_prefix_valid(rows: Seq<SelectorRow>, v3: bool, count: int) -> bool {
    0 <= count <= rows.len()
        && forall|i: int| 0 <= i < count ==> #[trigger] identity_row_error(
            &rows[i], v3, identity_prefix_hashes(rows, i), identity_prefix_paths(rows, i),
        ) == None::<Seq<char>>
}

pub open spec fn identity_failure_at(
    rows: Seq<SelectorRow>, v3: bool, index: int, error: Seq<char>,
) -> bool {
    0 <= index < rows.len() && identity_prefix_valid(rows, v3, index)
        && identity_row_error(&rows[index], v3,
            identity_prefix_hashes(rows, index), identity_prefix_paths(rows, index),
        ) == Some(error)
}

pub open spec fn identity_walk_failure(
    rows: Seq<SelectorRow>, v3: bool, hashes: Set<Seq<char>>, paths: Set<Seq<char>>,
    error: Seq<char>,
) -> bool {
    exists|i: int| #[trigger] identity_failure_at(rows, v3, i, error)
        && hashes == identity_row_hashes(&rows[i], v3, identity_prefix_hashes(rows, i))
        && paths == identity_prefix_paths(rows, i)
}

/// 按原顺序收集全部目标；失败精确对应首个不合格行及该行产生的集合状态。
pub fn collect_identity_paths<'a, R: SelectorRows<'a>, S: SelectorSeen<'a>>(
    rows: &R, v3: bool, hashes: &mut S, paths: &mut S,
) -> (out: Result<Vec<&'a str>, &'static str>)
    requires old(hashes).seen() == Set::<Seq<char>>::empty(),
        old(paths).seen() == Set::<Seq<char>>::empty(),
    ensures match out {
        Ok(collected) => identity_prefix_valid(rows.rows(), v3, rows.rows().len() as int)
            && collected@.len() == rows.rows().len()
            && (forall|i: int| 0 <= i < collected@.len() ==>
                rows.rows()[i].path == Some(#[trigger] collected@[i]))
            && final(hashes).seen() == identity_prefix_hashes(rows.rows(), rows.rows().len() as int)
            && final(paths).seen() == identity_prefix_paths(rows.rows(), rows.rows().len() as int),
        Err(error) => identity_walk_failure(rows.rows(), v3, final(hashes).seen(), final(paths).seen(), error@),
    },
{
    let count = rows.len();
    let mut collected = Vec::new();
    let mut i = 0;
    while i < count
        invariant i <= count, count == rows.rows().len(),
            identity_prefix_valid(rows.rows(), v3, i as int),
            collected@.len() == i,
            forall|j: int| 0 <= j < i ==>
                rows.rows()[j].path == Some(#[trigger] collected@[j]),
            hashes.seen() == identity_prefix_hashes(rows.rows(), i as int),
            paths.seen() == identity_prefix_paths(rows.rows(), i as int),
        decreases count - i,
    {
        let observed = rows.row(i);
        let ghost before_hashes = hashes.seen();
        let ghost before_paths = paths.seen();
        match admit_identity_row(observed, v3, hashes, paths) {
            Ok(path) => {
                proof {
                    assert(identity_row_error(&rows.rows()[i as int], v3,
                        before_hashes, before_paths).is_none());
                    assert(identity_row_shape(&rows.rows()[i as int], v3));
                    assert(match rows.rows()[i as int].digest {
                        Some(text) => identifiers::digest_format(text.spec_bytes()),
                        None => false,
                    });
                }
                collected.push(path);
            },
            Err(error) => {
                assert(identity_failure_at(rows.rows(), v3, i as int, error@));
                assert(hashes.seen() == identity_row_hashes(&rows.rows()[i as int], v3,
                    identity_prefix_hashes(rows.rows(), i as int)));
                assert(paths.seen() == identity_prefix_paths(rows.rows(), i as int));
                assert(identity_walk_failure(rows.rows(), v3, hashes.seen(), paths.seen(), error@));
                return Err(error);
            },
        }
        i += 1;
    }
    Ok(collected)
}

/// 只观察捕获的快照是否包含完整路径，不选择目标或读取现役执行物。
pub trait RegistryMembership {
    spec fn has_path(&self, path: &str) -> bool;

    fn contains_path(&self, path: &str) -> (present: bool)
        ensures present == self.has_path(path);
}

/// The reader has a commit-specific cache. Visit valid paths in request
/// order and retain each uncached path only on its first occurrence.
pub open spec fn blob_keys(paths: Seq<String>, n: int) -> Set<Seq<char>>
    decreases n,
{
    if n <= 0 { Set::empty() }
    else { blob_keys(paths, n - 1).insert(paths[n - 1]@) }
}

pub open spec fn valid_reads(paths: Seq<String>, reads: Seq<&str>, n: int) -> bool {
    reads.len() == n && 0 <= n <= paths.len() &&
        forall|j:int| 0 <= j < n ==> (#[trigger] reads[j])@ == paths[j]@
            && paths::relative_path(reads[j].spec_bytes())
}

/// Cache selection coalesces repeats. The public reader must reject
/// them even when its caller skipped cache selection.
pub open spec fn distinct_reads(paths:Seq<String>, reads:Seq<&str>, n:int) -> bool {
    valid_reads(paths,reads,n) && forall|j:int| 0 <= j < n ==>
        !blob_keys(paths,j).contains((#[trigger] reads[j])@)
}

pub open spec fn registry_path_failure(paths:Seq<String>, i:int, error:SelectorPathError) -> bool {
    match error {
        SelectorPathError::InvalidRelative(p) =>
            p@ == paths[i]@ && !paths::relative_path(p.spec_bytes()),
        SelectorPathError::Message(m) =>
            m@ == "duplicate registered blob path"@ && blob_keys(paths,i).contains(paths[i]@),
    }
}

pub fn registry_paths<'a,S:SelectorSeen<'a>>(paths:&'a [String], seen:&mut S)
    -> (out:Result<(),SelectorPathError<'a>>)
    requires old(seen).seen() == Set::<Seq<char>>::empty(),
    ensures match out {
        Ok(()) => final(seen).seen() == blob_keys(paths@,paths.len() as int)
            && exists|r:Seq<&str>| #[trigger] distinct_reads(paths@,r,paths.len() as int),
        Err(error) => exists|i:int,r:Seq<&str>| #![trigger distinct_reads(paths@,r,i)]
            0 <= i < paths.len() && distinct_reads(paths@,r,i) && final(seen).seen() == blob_keys(paths@,i)
            && registry_path_failure(paths@,i,error)
    },
{
    let mut i = 0;
    let ghost mut read = Seq::<&str>::empty();
    while i < paths.len()
        invariant i <= paths.len(), seen.seen() == blob_keys(paths@,i as int),
            distinct_reads(paths@,read,i as int),
        decreases paths.len() - i,
    {
        let path = paths[i].as_str();
        if !paths::valid_relative_path(path.as_bytes()) {
            return Err(SelectorPathError::InvalidRelative(path));
        }
        if !seen.record(path) {
            assert(blob_keys(paths@,i as int).insert(path@) =~= blob_keys(paths@,i as int));
            return Err(SelectorPathError::Message("duplicate registered blob path"));
        }
        proof {
            assert(distinct_reads(paths@,read.push(path),i+1));
            read = read.push(path);
        }
        i += 1;
    }
    Ok(())
}

pub open spec fn missing_reads<M:RegistryMembership>(
    paths: Seq<String>, reads: Seq<&str>, cache:&M,
) -> Seq<Seq<char>>
    decreases reads.len(),
{
    if reads.len() == 0 { Seq::empty() }
    else {
        let s = reads.last();
        let before = missing_reads(paths, reads.drop_last(), cache);
        if blob_keys(paths, reads.len()-1).contains(s@) || cache.has_path(s) { before }
        else { before.push(s@) }
    }
}

pub fn missing_blob_paths<'a, M: RegistryMembership, S: SelectorSeen<'a>>(
    paths: &'a [String], cache: &M, seen: &mut S,
) -> (out: Result<Vec<String>, &'a str>)
    requires old(seen).seen() == Set::<Seq<char>>::empty(),
    ensures match out {
        Ok(rows) => final(seen).seen() == blob_keys(paths@,paths.len() as int)
            && exists|r:Seq<&str>| #[trigger] valid_reads(paths@,r,paths.len() as int)
                && rows@.map_values(|s:String| s@) == missing_reads(paths@,r,cache),
        Err(error) => !paths::relative_path(error.spec_bytes()) &&
            exists|i:int, r:Seq<&str>| 0 <= i < paths.len()
                && #[trigger] valid_reads(paths@,r,i)
                && error@ == paths@[i]@ && final(seen).seen() == blob_keys(paths@,i),
    },
{
    let mut pending: Vec<String> = Vec::new();
    let ghost mut read = Seq::<&str>::empty();
    assert(pending@.map_values(|s:String| s@) =~= Seq::<Seq<char>>::empty());
    let mut i = 0;
    while i < paths.len()
        invariant i <= paths.len(), seen.seen() == blob_keys(paths@,i as int),
            valid_reads(paths@,read,i as int),
            pending@.map_values(|s:String| s@) == missing_reads(paths@,read,cache),
        decreases paths.len() - i,
    {
        let path = paths[i].as_str();
        if !paths::valid_relative_path(path.as_bytes()) {
            return Err(path);
        }
        let ghost before = pending@.map_values(|s:String| s@);
        if seen.record(path) && !cache.contains_path(path) {
            pending.push(paths[i].clone());
            assert(pending@.map_values(|s:String| s@) =~= before.push(path@));
        }
        proof {
            assert(read.push(path).drop_last() =~= read);
            assert(valid_reads(paths@,read.push(path),i+1));
            read = read.push(path);
        }
        i += 1;
    }
    Ok(pending)
}

/// Transfer the exact selection to the bounded reader. Record each original
/// receipt in acquisition order only after the entire batch has succeeded.
pub fn acquire_selected<T,F,P>(
    pending: Result<Vec<String>,String>, limit: Option<usize>, fetch:F, publish:P,
) -> (out:Result<Vec<T>,String>)
    where F:FnOnce(Vec<String>,usize)->Result<Vec<T>,String>, P:Fn(usize,&T),
    requires
        pending is Ok && limit is Some ==> fetch.requires((pending->Ok_0,limit.unwrap())),
        forall|batch:Vec<T>,i:usize| pending is Ok && limit is Some
            && #[trigger] fetch.ensures((pending->Ok_0,limit.unwrap()),Ok::<Vec<T>,String>(batch))
            && i < batch.len() ==> #[trigger] publish.requires((i,&batch@[i as int])),
    ensures match pending {
        Err(e) => out == Err::<Vec<T>,String>(e),
        Ok(paths) => match limit {
            None => out matches Err(e) && e@ == "missing binding"@,
            Some(max) => fetch.ensures((paths,max),out)
                && (out is Ok ==> forall|i:usize| i < out->Ok_0.len() ==>
                    #[trigger] publish.ensures((i,&out->Ok_0@[i as int]),())),
        },
    },
{
    let paths = pending?;
    let Some(max) = limit else { return Err("missing binding".to_string()); };
    let batch = fetch(paths,max)?;
    let mut i = 0;
    while i < batch.len()
        invariant i <= batch.len(), fetch.ensures((paths,max),Ok::<Vec<T>,String>(batch)),
            forall|j:usize| j < batch.len() ==> #[trigger] publish.requires((j,&batch@[j as int])),
            forall|j:usize| j < i ==> #[trigger] publish.ensures((j,&batch@[j as int]),()),
        decreases batch.len() - i,
    {
        publish(i,&batch[i]);
        i += 1;
    }
    Ok(batch)
}

trait UniqueMatchRows {
    spec fn count(&self) -> nat;
    spec fn matches(&self, index: int) -> bool;

    fn len(&self) -> (count: usize)
        ensures count == self.count();

    fn matched(&self, index: usize) -> (present: bool)
        requires index < self.count(),
        ensures present == self.matches(index as int);
}

spec fn unique_match_index<R: UniqueMatchRows>(rows: &R, index: int) -> bool {
    0 <= index < rows.count() && rows.matches(index)
        && forall|j: int| 0 <= j < rows.count() && j != index ==> !#[trigger] rows.matches(j)
}

/// Historical policy errors distinguish an absent id from two matching rows.
/// Active bindings and captured path selection reject both in the same way.
enum Matches { Missing, One(usize), Ambiguous }

fn scan_matches<R: UniqueMatchRows>(rows: &R) -> (out: Matches)
    ensures match out {
        Matches::One(index) => unique_match_index(rows,index as int),
        Matches::Missing => forall|i:int| 0 <= i < rows.count() ==> !#[trigger] rows.matches(i),
        Matches::Ambiguous => exists|i:int,j:int| 0 <= i < j < rows.count()
            && #[trigger] rows.matches(i) && #[trigger] rows.matches(j),
    },
{
    let count = rows.len();
    let mut selected: Option<usize> = None;
    let mut i = 0;
    while i < count
        invariant i <= count, count == rows.count(),
            match selected { Some(s) => s < i, None => true },
            forall|j: int| 0 <= j < i ==>
                (#[trigger] rows.matches(j) == (selected == Some(j as usize))),
        decreases count - i,
    {
        if rows.matched(i) {
            if let Some(_first) = selected {
                assert(rows.matches(_first as int));
                return Matches::Ambiguous;
            }
            selected = Some(i);
        }
        i += 1;
    }
    match selected {
        Some(index) => Matches::One(index),
        None => Matches::Missing,
    }
}

fn unique_matching_index<R: UniqueMatchRows>(rows: &R) -> (out: Option<usize>)
    ensures match out {
        Some(index) => unique_match_index(rows, index as int),
        None => forall|i: int| !#[trigger] unique_match_index(rows, i),
    },
{
    match scan_matches(rows) {
        Matches::One(index) => Some(index),
        Matches::Missing => {
            assert forall|i:int| !#[trigger] unique_match_index(rows,i) by {
                if 0 <= i < rows.count() { assert(!rows.matches(i)); }
            }
            None
        },
        Matches::Ambiguous => {
            proof {
                let (i,j) = choose|i:int,j:int| 0 <= i < j < rows.count()
                    && #[trigger] rows.matches(i) && #[trigger] rows.matches(j);
                assert forall|k:int| !#[trigger] unique_match_index(rows,k) by {
                    if k == i { assert(rows.matches(j)); } else { assert(rows.matches(i)); }
                }
            }
            None
        },
    }
}

/// 外部 JSON 观察仅提供原数组长度及指定行的完整 id 文本。
pub trait BindingReferenceRows {
    spec fn count(&self) -> nat;
    spec fn id_at(&self, index: int) -> Option<&str>;

    fn len(&self) -> (count: usize)
        ensures count == self.count();

    fn id(&self, index: usize) -> (text: Option<&str>)
        requires index < self.count(),
        ensures text == self.id_at(index as int);
}

pub open spec fn binding_reference_matches<R: BindingReferenceRows>(
    rows: &R, index: int, id: &str,
) -> bool {
    match rows.id_at(index) { Some(text) => text@ == id@, None => false }
}

pub open spec fn unique_binding_reference_index<R: BindingReferenceRows>(
    rows: &R, id: &str, index: int,
) -> bool {
    0 <= index < rows.count() && binding_reference_matches(rows, index, id)
        && forall|j: int| 0 <= j < rows.count() && j != index ==>
            !#[trigger] binding_reference_matches(rows, j, id)
}

struct BindingMatches<'a, R: BindingReferenceRows> { rows: &'a R, id: &'a str }

impl<R: BindingReferenceRows> UniqueMatchRows for BindingMatches<'_, R> {
    spec fn count(&self) -> nat { self.rows.count() }
    spec fn matches(&self, index: int) -> bool {
        binding_reference_matches(self.rows, index, self.id)
    }
    fn len(&self) -> (n: usize)
        ensures n == self.rows.count(),
    { self.rows.len() }
    fn matched(&self, index: usize) -> (present: bool)
        ensures present == binding_reference_matches(self.rows, index as int, self.id),
    {
        match self.rows.id(index) {
            Some(text) => identifiers::equal_text(text, self.id),
            None => false,
        }
    }
}

pub open spec fn historical_result<R: BindingReferenceRows>(
    id: Option<&str>, rows: Option<&R>, out: Result<usize, &str>,
) -> bool {
    match (id, rows) {
        (None, _) => out == Err::<usize,&str>("missing historical reference"),
        (_, None) => out == Err::<usize,&str>("historical reference array"),
        (Some(key), Some(r)) => match out {
            Ok(i) => unique_binding_reference_index(r,key,i as int),
            Err(e) => (e == "missing historical reference"
                    && forall|i:int| 0 <= i < r.count() ==> !#[trigger] binding_reference_matches(r,i,key))
                || (e == "ambiguous historical reference"
                    && exists|i:int,j:int| 0 <= i < j < r.count()
                        && #[trigger] binding_reference_matches(r,i,key)
                        && #[trigger] binding_reference_matches(r,j,key)),
        },
    }
}

fn historical_reference<R: BindingReferenceRows>(id: Option<&str>, rows: Option<&R>)
    -> (out: Result<usize, &'static str>)
    ensures historical_result(id,rows,out),
{
    let Some(key) = id else { return Err("missing historical reference"); };
    let Some(r) = rows else { return Err("historical reference array"); };
    let observed = BindingMatches { rows: r, id: key };
    assert forall|i:int| #[trigger] observed.matches(i) == binding_reference_matches(r,i,key) by {}
    match scan_matches(&observed) {
        Matches::One(index) => {
            proof {
                reveal(unique_match_index);
                assert forall|i:int| 0 <= i < r.count() && i != index implies
                    !#[trigger] binding_reference_matches(r,i,key) by { assert(!observed.matches(i)); }
            }
            Ok(index)
        },
        Matches::Missing => {
            assert forall|i:int| 0 <= i < r.count() implies
                !#[trigger] binding_reference_matches(r,i,key) by { assert(!observed.matches(i)); }
            Err("missing historical reference")
        },
        Matches::Ambiguous => {
            proof {
                let (i,j) = choose|i:int,j:int| 0 <= i < j < observed.count()
                    && #[trigger] observed.matches(i) && #[trigger] observed.matches(j);
                assert(binding_reference_matches(r,i,key) && binding_reference_matches(r,j,key));
            }
            Err("ambiguous historical reference")
        },
    }
}

/// Resolve the tool first. An input error cannot replace a tool error.
pub fn historical_rows<R: BindingReferenceRows>(
    tool: Option<&str>, tools: Option<&R>, input: Option<&str>, inputs: Option<&R>,
) -> (out: Result<(usize,usize), &'static str>)
    ensures match out {
        Ok((i,j)) => historical_result(tool,tools,Ok(i)) && historical_result(input,inputs,Ok(j)),
        Err(e) => historical_result(tool,tools,Err(e))
            || ((exists|i:usize| #[trigger] historical_result(tool,tools,Ok(i)))
                && historical_result(input,inputs,Err(e))),
    },
{
    let i = match historical_reference(tool,tools) { Ok(i) => i, Err(e) => return Err(e) };
    let j = match historical_reference(input,inputs) { Ok(j) => j, Err(e) => return Err(e) };
    Ok((i,j))
}

/// 缺数组先报原错误；成功索引唯一且保留原位置，零项／多项均返回无唯一引用。
pub fn unique_binding_reference<R: BindingReferenceRows>(rows: Option<&R>, id: &str)
    -> (out: Result<Option<usize>, &'static str>)
    ensures
        out.is_err() == rows.is_none(),
        rows.is_none() ==> out == Err::<Option<usize>, &'static str>("binding collection must be array"),
        match out {
            Ok(selected) => match selected {
                Some(index) => unique_binding_reference_index(rows.unwrap(), id, index as int),
                None => forall|i: int| !#[trigger] unique_binding_reference_index(rows.unwrap(), id, i),
            },
            Err(_) => true,
        },
        match rows {
            Some(rows) => forall|i: usize| #[trigger] unique_binding_reference_index(rows, id, i as int)
                ==> out == Ok::<Option<usize>, &'static str>(Some(i)),
            None => true,
        },
{
    let Some(rows) = rows else { return Err("binding collection must be array"); };
    Ok(binding_reference_index(rows, id))
}

fn binding_reference_index<R: BindingReferenceRows>(rows: &R, id: &str) -> (selected: Option<usize>)
    ensures match selected {
        Some(index) => unique_binding_reference_index(rows, id, index as int),
        None => forall|i: int| !#[trigger] unique_binding_reference_index(rows, id, i),
    },
        forall|i: usize| #[trigger] unique_binding_reference_index(rows, id, i as int)
            ==> selected == Some(i),
{
    let observed = BindingMatches { rows, id };
    proof {
        reveal(unique_match_index);
        assert(observed.count() == rows.count());
        assert forall|i: int| #[trigger] observed.matches(i)
            == binding_reference_matches(rows, i, id) by {}
        assert forall|i: int| #[trigger] unique_match_index(&observed, i)
            == unique_binding_reference_index(rows, id, i) by {
            if unique_match_index(&observed, i) {
                assert forall|j: int| 0 <= j < rows.count() && j != i implies
                    !#[trigger] binding_reference_matches(rows, j, id) by {
                    assert(!observed.matches(j));
                }
            }
            if unique_binding_reference_index(rows, id, i) {
                assert forall|j: int| 0 <= j < observed.count() && j != i implies
                    !#[trigger] observed.matches(j) by {
                    assert(!binding_reference_matches(rows, j, id));
                }
            }
        }
    }
    let selected = unique_matching_index(&observed);
    proof {
        if selected.is_none() {
            assert forall|i: int| !#[trigger] unique_binding_reference_index(rows, id, i) by {
                assert(!unique_match_index(&observed, i));
            }
        }
        assert forall|i: usize| #[trigger] unique_binding_reference_index(rows, id, i as int)
            implies selected == Some(i) by {
            match selected {
                Some(actual) => {
                    assert(unique_binding_reference_index(rows, id, actual as int));
                    if actual != i {
                        assert(binding_reference_matches(rows, i as int, id));
                        assert(!binding_reference_matches(rows, i as int, id));
                    }
                },
                None => { assert(!unique_binding_reference_index(rows, id, i as int)); },
            }
        }
    }
    selected
}

struct CapturedMatches<'a, 'p, M: RegistryMembership> {
    paths: &'a [&'p str], values: &'a M,
}

impl<M: RegistryMembership> UniqueMatchRows for CapturedMatches<'_, '_, M> {
    spec fn count(&self) -> nat { self.paths@.len() }
    spec fn matches(&self, index: int) -> bool { self.values.has_path(self.paths@[index]) }
    fn len(&self) -> (n: usize)
        ensures n == self.paths@.len(),
    { self.paths.len() }
    fn matched(&self, index: usize) -> (present: bool)
        ensures present == self.values.has_path(self.paths@[index as int]),
    { self.values.contains_path(self.paths[index]) }
}

pub open spec fn unique_registry_index<M: RegistryMembership>(
    paths: Seq<&str>, values: &M, index: int,
) -> bool {
    0 <= index < paths.len() && values.has_path(paths[index])
        && forall|j: int| 0 <= j < paths.len() && j != index ==> !values.has_path(#[trigger] paths[j])
}

/// 从原登记路径中借出快照唯一包含的一项；缺失或歧义保持原错误。
pub fn select_captured_target<'a, M: RegistryMembership>(paths: &[&'a str], values: &M)
    -> (out: Result<&'a str, &'static str>)
    ensures match out {
        Ok(path) => exists|i: int| #[trigger] unique_registry_index(paths@, values, i)
            && paths@[i]@ == path@,
        Err(message) => message@ == "registry values require exactly one registered effective policy"@
            && forall|i: int| !#[trigger] unique_registry_index(paths@, values, i),
    },
{
    let message = "registry values require exactly one registered effective policy";
    let observed = CapturedMatches { paths, values };
    proof {
        reveal(unique_match_index);
        assert(observed.count() == paths@.len());
        assert forall|i: int| 0 <= i < paths@.len() implies #[trigger] observed.matches(i)
            == values.has_path(paths@[i]) by {}
        assert forall|i: int| #[trigger] unique_match_index(&observed, i)
            == unique_registry_index(paths@, values, i) by {
            if unique_match_index(&observed, i) {
                assert forall|j: int| 0 <= j < paths@.len() && j != i implies
                    !values.has_path(#[trigger] paths@[j]) by {
                    assert(!observed.matches(j));
                }
            }
            if unique_registry_index(paths@, values, i) {
                assert forall|j: int| 0 <= j < observed.count() && j != i implies
                    !#[trigger] observed.matches(j) by {
                    assert(!values.has_path(paths@[j]));
                }
            }
        }
    }
    let selected = unique_matching_index(&observed);
    match selected {
        Some(index) => {
            assert(unique_registry_index(paths@, values, index as int));
            Ok(paths[index])
        },
        None => {
            assert forall|j: int| !#[trigger] unique_registry_index(paths@, values, j) by {
                assert(!unique_match_index(&observed, j));
            }
            Err(message)
        },
    }
}

/// Decide the first invalid selector field before walking any configuration.
/// Only the native adapter classifies the program's platform-specific path.
pub open spec fn selector_header_error(
    fields: Option<usize>, has_program: bool, has_rows: bool,
    program: Option<&str>, absolute: bool, count: Option<nat>,
) -> Option<Seq<char>> {
    if fields.is_none() {
        Some("Git selector identity object required"@)
    } else if fields != Some(2usize) || !has_program || !has_rows {
        Some("Git selector identity requires only program and configurations"@)
    } else if !(program matches Some(text) && text@.len() > 0) {
        Some("Git selector program required"@)
    } else if !literal_program(program.unwrap(),absolute) {
        Some("Git selector program must be an absolute literal path"@)
    } else if count.is_none() || count == Some(0nat) {
        Some("Git selector requires nonempty configurations"@)
    } else {
        None
    }
}

pub open spec fn original_targets(rows: Seq<SelectorRow>, paths: Seq<&str>) -> bool {
    paths.len() == rows.len() && forall|i: int| 0 <= i < paths.len() ==>
        rows[i].path == Some(#[trigger] paths[i])
}

/// Shape, digest and path validation must finish before a v3 registry link
/// can refer to any declared target, including one further down the list.
pub open spec fn targets_result(
    rows: Seq<SelectorRow>, links: Seq<Option<&str>>, v3: bool,
    hashes:Set<Seq<char>>, seen:Set<Seq<char>>,
    out: Result<Vec<&str>,SelectorPathError>,
) -> bool {
    match out {
        Ok(paths) => identity_prefix_valid(rows,v3,rows.len() as int)
            && original_targets(rows,paths@)
            && (!v3 || selector_registry_prefix(links,paths@,links.len() as int)),
        Err(error) => {
            (match error {
                SelectorPathError::Message(m) => identity_walk_failure(rows,v3,hashes,seen,m@),
                SelectorPathError::InvalidRelative(_) => false,
            })
            || (v3 && identity_prefix_valid(rows,v3,rows.len() as int)
                && exists|targets:Seq<&str>,i:int| original_targets(rows,targets)
                    && #[trigger] selector_registry_failure_at(links,targets,i,selector_path_failure(error)))
        },
    }
}

pub fn checked_targets<'a,R,S>(
    fields:Option<usize>, has_program:bool, has_rows:bool,
    program:Option<&str>, absolute:bool, configurations:Option<&R>, v3:bool,
    hashes:&mut S, paths:&mut S,
) -> (out:Result<Vec<&'a str>, SelectorPathError<'a>>)
    where R: SelectorRows<'a> + SelectorRegistryRows<'a>, S:SelectorSeen<'a>,
    requires old(hashes).seen() == Set::<Seq<char>>::empty(),
        old(paths).seen() == Set::<Seq<char>>::empty(),
    ensures ({
        let count = match configurations {
            Some(r) => Some(r.rows().len()), None => None,
        };
        match selector_header_error(fields,has_program,has_rows,program,absolute,count) {
            Some(expected) => out matches Err(SelectorPathError::Message(m)) && m@ == expected,
            None => configurations matches Some(r) && targets_result(r.rows(),r.registry_paths(),v3,final(hashes).seen(),final(paths).seen(),out),
        }
    }),
{
    if let Err(msg) = admit_identity_object(fields,has_program,has_rows) {
        return Err(SelectorPathError::Message(msg));
    }
    if let Err(msg) = admit_identity_program(program,absolute) {
        return Err(SelectorPathError::Message(msg));
    }
    let supplied = match configurations {
        Some(r) => Some((r,SelectorRows::len(r))),
        None => None,
    };
    let rows = match admit_identity_configurations(supplied) {
        Ok(r) => r,
        Err(msg) => return Err(SelectorPathError::Message(msg)),
    };
    let targets = match collect_identity_paths(rows,v3,hashes,paths) {
        Err(msg) => return Err(SelectorPathError::Message(msg)),
        Ok(t) => t,
    };
    assert(original_targets(rows.rows(),targets@));
    if let Err(error) = validate_identity_registry_paths(v3,rows,&targets) {
        proof {
            let i = choose|i:int| #[trigger] selector_registry_failure_at(
                rows.registry_paths(),targets@,i,selector_path_failure(error));
            assert(selector_registry_failure_at(rows.registry_paths(),targets@,i,selector_path_failure(error)));
        }
        return Err(error);
    }
    Ok(targets)
}

pub fn admit_identity_object(fields: Option<usize>, program: bool, configurations: bool)
    -> (out: Result<(), &'static str>)
    ensures match out {
        Ok(()) => fields == Some(2usize) && program && configurations,
        Err(error) => if fields.is_none() {
            error@ == "Git selector identity object required"@
        } else {
            (fields != Some(2usize) || !program || !configurations)
                && error@ == "Git selector identity requires only program and configurations"@
        },
    },
{
    match fields {
        None => Err("Git selector identity object required"),
        Some(2) if program && configurations => Ok(()),
        Some(_) => Err("Git selector identity requires only program and configurations"),
    }
}

pub open spec fn literal_program(text: &str, absolute: bool) -> bool {
    absolute && forall|i: int| 0 <= i < text.spec_bytes().len() ==>
        (#[trigger] text.spec_bytes()[i] != 0 && text.spec_bytes()[i] != 10
            && text.spec_bytes()[i] != 13)
}

pub fn admit_identity_program(program: Option<&str>, absolute: bool)
    -> (out: Result<&str, &'static str>)
    ensures match out {
        Ok(text) => program == Some(text) && text@.len() > 0 && literal_program(text, absolute),
        Err(error) => if (match program { Some(text) => text@.len() > 0, None => false }) {
            !literal_program(program.unwrap(), absolute)
                && error@ == "Git selector program must be an absolute literal path"@
        } else { error@ == "Git selector program required"@ },
    },
{
    let Some(text) = program else { return Err("Git selector program required"); };
    if text.is_empty() { return Err("Git selector program required"); }
    if !absolute { return Err("Git selector program must be an absolute literal path"); }
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len()
        invariant i <= bytes.len(), absolute, program == Some(text), text@.len() > 0,
            bytes@ == text.spec_bytes(),
            forall|j: int| 0 <= j < i ==> (#[trigger] bytes[j] != 0
                && bytes[j] != 10 && bytes[j] != 13),
        decreases bytes.len() - i,
    {
        if bytes[i] == 0 || bytes[i] == 10 || bytes[i] == 13 {
            assert(!literal_program(text, absolute));
            return Err("Git selector program must be an absolute literal path");
        }
        i += 1;
    }
    Ok(text)
}

pub fn admit_identity_configurations<T>(rows: Option<(&T, usize)>)
    -> (out: Result<&T, &'static str>)
    ensures match out {
        Ok(actual) => match rows { Some((original, count)) => count > 0 && actual == original, None => false },
        Err(error) => (match rows { Some((_, count)) => count == 0, None => true })
            && error@ == "Git selector requires nonempty configurations"@,
    },
{
    match rows {
        Some((rows, count)) if count > 0 => Ok(rows),
        _ => Err("Git selector requires nonempty configurations"),
    }
}

pub fn identity_registry_path(path: Option<&str>) -> (out: Result<&str, &'static str>)
    ensures match out {
        Ok(actual) => path == Some(actual),
        Err(error) => path.is_none() && error@ == "Git selector registry_path required"@,
    },
{
    path.ok_or("Git selector registry_path required")
}

pub fn admit_identity_registry_target(path: &str, targets: &[&str])
    -> (out: Result<(), &'static str>)
    ensures match out {
        Ok(()) => exists|i: int| 0 <= i < targets.len() && targets@[i]@ == path@,
        Err(error) => (forall|i: int| 0 <= i < targets.len() ==> targets@[i]@ != path@)
            && error@ == "Git selector registry_path must name a registered policy target"@,
    },
{
    let mut i = 0;
    while i < targets.len()
        invariant i <= targets.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] targets@[j]@ != path@,
        decreases targets.len() - i,
    {
        if identifiers::equal_text(path, targets[i]) {
            assert(exists|j: int| 0 <= j < targets.len() && targets@[j]@ == path@);
            return Ok(());
        }
        i += 1;
    }
    Err("Git selector registry_path must name a registered policy target")
}

/// guard 的对象准入保留原来的字段数、完整 schema 和 inputs 键要求。
pub fn admit_git_guard_object(fields: Option<usize>, schema: Option<&str>, inputs: bool)
    -> (out: Result<(), &'static str>)
    ensures match out {
        Ok(()) => fields == Some(2usize)
            && required_text_matches(schema, "chrono-git-inputs/v1") && inputs,
        Err(message) => if fields.is_none() {
            message@ == "Git input guard must be an object"@
        } else {
            (fields != Some(2usize) || !required_text_matches(schema, "chrono-git-inputs/v1") || !inputs)
                && message@ == "Git input guard requires only schema chrono-git-inputs/v1 and inputs"@
        },
    },
{
    if fields.is_none() { return Err("Git input guard must be an object"); }
    if fields != Some(2usize) || !matches_required(schema, "chrono-git-inputs/v1") || !inputs {
        return Err("Git input guard requires only schema chrono-git-inputs/v1 and inputs");
    }
    Ok(())
}

pub fn git_guard_ids<T>(rows: Option<(&T, usize)>) -> (out: Result<&T, &'static str>)
    ensures match out {
        Ok(actual) => match rows { Some((original, count)) => actual == original && count > 0, None => false },
        Err(message) => (match rows { Some((_, count)) => count == 0, None => true })
            && message@ == "Git input guard requires nonempty inputs"@,
    },
{
    match rows {
        Some((rows, count)) if count > 0 => Ok(rows),
        _ => Err("Git input guard requires nonempty inputs"),
    }
}

pub fn git_guard_files<T>(rows: Option<&T>) -> (out: Result<&T, &'static str>)
    ensures match out {
        Ok(actual) => rows == Some(actual),
        Err(message) => rows.is_none() && message@ == "Git input guard requires file inputs"@,
    },
{
    rows.ok_or("Git input guard requires file inputs")
}

pub fn git_guard_id(id: Option<&str>) -> (out: Result<&str, &'static str>)
    ensures match out {
        Ok(actual) => id == Some(actual) && actual@.len() > 0,
        Err(message) => (match id { Some(text) => text@.len() == 0, None => true })
            && message@ == "invalid Git input ID"@,
    },
{
    match id {
        Some(text) if !text.is_empty() => Ok(text),
        _ => Err("invalid Git input ID"),
    }
}

/// 诊断片段由已证明分支产生；标准格式接口仅拼接这三个完整片段。
pub struct GitGuardError<'a> {
    pub prefix: &'static str,
    pub id: &'a str,
    pub suffix: &'static str,
}

pub fn git_guard_reference<'a, R: BindingReferenceRows>(rows: &R, id: &'a str, fresh: bool)
    -> (out: Result<usize, GitGuardError<'a>>)
    ensures match out {
        Ok(index) => fresh && unique_binding_reference_index(rows, id, index as int),
        Err(error) => error.id == id && error.suffix@ == ""@
            && if !fresh { error.prefix@ == "duplicate Git input "@ }
            else {
                (forall|i: int| !#[trigger] unique_binding_reference_index(rows, id, i))
                    && error.prefix@ == "missing/ambiguous Git input "@
            },
    },
        fresh ==> (forall|i: usize| #[trigger] unique_binding_reference_index(rows, id, i as int)
            ==> out == Ok::<usize, GitGuardError<'a>>(i)),
{
    if !fresh {
        return Err(GitGuardError { prefix: "duplicate Git input ", id, suffix: "" });
    }
    let selected = binding_reference_index(rows, id);
    match selected {
        Some(index) => {
            assert(unique_binding_reference_index(rows, id, index as int));
            assert forall|i: usize| #[trigger] unique_binding_reference_index(rows, id, i as int)
                implies i == index by {
                assert(selected == Some(i));
            }
            Ok(index)
        },
        None => {
            assert forall|i: int| !#[trigger] unique_binding_reference_index(rows, id, i) by {}
            Err(GitGuardError { prefix: "missing/ambiguous Git input ", id, suffix: "" })
        },
    }
}

pub fn git_guard_location(location: Option<&str>) -> (out: Result<&str, &'static str>)
    ensures match out {
        Ok(actual) => location == Some(actual) && actual@.len() > 0,
        Err(message) => (match location { Some(text) => text@.len() == 0, None => true })
            && message@ == "Git input location required"@,
    },
{
    match location {
        Some(text) if !text.is_empty() => Ok(text),
        _ => Err("Git input location required"),
    }
}

pub open spec fn git_guard_presence(presence: Option<&str>, digest_present: bool, digest: Option<&str>) -> bool {
    !digest_present && digest.is_none() && (required_text_matches(presence, "absent") || required_text_matches(presence, "present"))
}

pub fn admit_git_guard_presence<'a>(id: &'a str, presence: Option<&str>, digest_present: bool, digest: Option<&str>)
    -> (out: Result<(), GitGuardError<'a>>)
    ensures out.is_ok() == git_guard_presence(presence, digest_present, digest),
        match out {
            Err(error) => error.id == id && error.prefix@ == "Git input "@
                && error.suffix@ == " requires explicit presence without a digest"@,
            Ok(()) => true,
        },
{
    if !digest_present && digest.is_none() && (matches_required(presence, "absent") || matches_required(presence, "present"))
    { Ok(()) }
    else { Err(GitGuardError { prefix: "Git input ", id,
        suffix: " requires explicit presence without a digest" }) }
}

/// JSON provides the requested text, unmodified file and platform path observation.
/// Neither the adapter nor the file reader decides which rows to accept.
pub trait GuardRequest {
    spec fn text(&self) -> Option<&str>;
    fn requested(&self) -> (id: Option<&str>)
        ensures id == self.text();
}

pub struct GuardFields<'a> {
    pub location: Option<&'a str>,
    pub absolute: bool,
    pub presence: Option<&'a str>,
    pub digest_present: bool,
    pub digest: Option<&'a str>,
}

pub trait GuardFiles<'a,T>: BindingReferenceRows {
    spec fn observed(&self, i: int) -> GuardFields<'a>;
    spec fn original(&self, i: int) -> T;

    fn fields(&self, i: usize) -> (row: GuardFields<'a>)
        requires i < self.count(),
        ensures row == self.observed(i as int);

    fn copy_row(&self, i: usize) -> (row: T)
        requires i < self.count(),
        ensures row == self.original(i as int);
}

pub struct GuardHeader<'a,T> {
    pub fields: Option<usize>,
    pub schema: Option<&'a str>,
    pub inputs: bool,
    pub ids: Option<&'a Vec<T>>,
}

pub enum GuardFailure<'a> {
    Message(&'static str),
    Relative(&'a str),
    Input(GitGuardError<'a>),
}

impl GuardFailure<'_> {
    pub fn render<F: Fn(&str) -> String>(self, invalid: F) -> (out: String)
        requires match self {
            Self::Relative(path) => invalid.requires((path,)),
            _ => true,
        },
        ensures match self {
            Self::Message(message) => out@ == message@,
            Self::Relative(path) => invalid.ensures((path,), out),
            Self::Input(e) => out@ == e.prefix@ + e.id@ + e.suffix@,
        },
    {
        match self {
            Self::Message(message) => message.to_owned(),
            Self::Relative(path) => invalid(path),
            Self::Input(e) => {
                let mut message = e.prefix.to_owned();
                message.push_str(e.id);
                message.push_str(e.suffix);
                message
            },
        }
    }
}

pub open spec fn guard_message<T>(out: Result<T,GuardFailure>, expected: &str) -> bool {
    match out { Err(GuardFailure::Message(m)) => m@ == expected@, _ => false }
}

pub open spec fn guard_input_failure<T>(
    out: Result<T,GuardFailure>, prefix: &str, id: &str, suffix: &str,
) -> bool {
    match out {
        Err(GuardFailure::Input(e)) => e.prefix@ == prefix@ && e.id == id && e.suffix@ == suffix@,
        _ => false,
    }
}

pub open spec fn guard_file_result<'a,T,R:GuardFiles<'a,T>>(
    files: &R, index: int, id: &str, out: Result<T,GuardFailure>,
) -> bool {
    let row = files.observed(index);
    if !binding_text_present(row.location) {
        guard_message(out, "Git input location required")
    } else if !row.absolute && !paths::relative_path(row.location.unwrap().spec_bytes()) {
        out == Err::<T,GuardFailure>(GuardFailure::Relative(row.location.unwrap()))
    } else if !git_guard_presence(row.presence, row.digest_present, row.digest) {
        guard_input_failure(out, "Git input ", id, " requires explicit presence without a digest")
    } else {
        out == Ok::<T,GuardFailure>(files.original(index))
    }
}

pub open spec fn guard_choice<'a,T,R:GuardFiles<'a,T>>(
    files: &R, request: Option<&str>, seen: Set<Seq<char>>, out: Result<T,GuardFailure>,
) -> bool {
    if !binding_text_present(request) {
        guard_message(out, "invalid Git input ID")
    } else {
        let id = request.unwrap();
        if seen.contains(id@) {
            guard_input_failure(out, "duplicate Git input ", id, "")
        } else if exists|j:int| #[trigger] unique_binding_reference_index(files,id,j) {
            exists|j:int| #[trigger] unique_binding_reference_index(files,id,j)
                && guard_file_result(files,j,id,out)
        } else {
            guard_input_failure(out, "missing/ambiguous Git input ", id, "")
        }
    }
}

fn select_guard_file<'a,T,R:GuardFiles<'a,T>,S:SelectorSeen<'a>>(
    files: &R, request: Option<&'a str>, seen: &mut S,
) -> (out: Result<T,GuardFailure<'a>>)
    ensures guard_choice(files,request,old(seen).seen(),out),
        out.is_ok() ==> request.is_some() && final(seen).seen() == old(seen).seen().insert(request.unwrap()@),
{
    let id = match git_guard_id(request) {
        Ok(id) => id,
        Err(m) => return Err(GuardFailure::Message(m)),
    };
    let index = match git_guard_reference(files, id, seen.record(id)) {
        Ok(i) => i,
        Err(e) => return Err(GuardFailure::Input(e)),
    };
    assert(unique_binding_reference_index(files,id,index as int));
    let row = files.fields(index);
    let path = match git_guard_location(row.location) {
        Ok(path) => path,
        Err(m) => return Err(GuardFailure::Message(m)),
    };
    if !row.absolute && !paths::valid_relative_path(path.as_bytes()) {
        return Err(GuardFailure::Relative(path));
    }
    match admit_git_guard_presence(id, row.presence, row.digest_present, row.digest) {
        Err(e) => Err(GuardFailure::Input(e)),
        Ok(()) => Ok(files.copy_row(index)),
    }
}

pub open spec fn guard_keys<T:GuardRequest>(ids: Seq<T>, n: int) -> Set<Seq<char>>
    decreases n,
{
    if n <= 0 { Set::empty() }
    else {
        let earlier = guard_keys(ids, n-1);
        match ids[n-1].text() {
            Some(key) => earlier.insert(key@),
            None => earlier,
        }
    }
}

pub open spec fn guard_selected<'a,T:GuardRequest,R:GuardFiles<'a,T>>(
    files: &R, ids: Seq<T>, selected: Seq<T>,
) -> bool {
    selected.len() <= ids.len()
    && forall|j:int| 0 <= j < selected.len() ==> guard_choice(files, ids[j].text(),
        guard_keys(ids,j), Ok::<T,GuardFailure>(#[trigger] selected[j]))
}

pub open spec fn guard_walk<'a,T:GuardRequest,R:GuardFiles<'a,T>>(
    files: &R, ids: Seq<T>, out: Result<Option<Vec<T>>,GuardFailure>,
) -> bool {
    match out {
        Ok(Some(selected)) => selected@.len() == ids.len() && guard_selected(files,ids,selected@),
        Ok(None) => false,
        Err(e) => exists|prefix:Seq<T>| #[trigger] guard_selected(files,ids,prefix)
            && prefix.len() < ids.len() && guard_choice(files,ids[prefix.len() as int].text(),
                guard_keys(ids,prefix.len() as int),Err::<T,GuardFailure>(e)),
    }
}

pub open spec fn declaration_result<'a,T:GuardRequest,R:GuardFiles<'a,T>>(
    header: Option<GuardHeader<'a,T>>, files: Option<&R>, out: Result<Option<Vec<T>>,GuardFailure>,
) -> bool {
    match header {
        None => out == Ok::<Option<Vec<T>>,GuardFailure>(None),
        Some(h) => if h.fields.is_none() {
            guard_message(out, "Git input guard must be an object")
        } else if h.fields != Some(2usize) || !required_text_matches(h.schema, "chrono-git-inputs/v1") || !h.inputs {
            guard_message(out, "Git input guard requires only schema chrono-git-inputs/v1 and inputs")
        } else if h.ids.is_none() || h.ids.unwrap().len() == 0 {
            guard_message(out, "Git input guard requires nonempty inputs")
        } else if files.is_none() {
            guard_message(out, "Git input guard requires file inputs")
        } else {
            guard_walk(files.unwrap(),h.ids.unwrap()@,out)
        },
    }
}

/// Pass only the requested original rows, in order, or the first declaration error.
pub fn declare_guard<'a,T:GuardRequest,R:GuardFiles<'a,T>,S:SelectorSeen<'a>>(
    header: Option<GuardHeader<'a,T>>, files: Option<&R>, seen: &mut S,
) -> (out: Result<Option<Vec<T>>,GuardFailure<'a>>)
    requires old(seen).seen() == Set::<Seq<char>>::empty(),
    ensures declaration_result(header,files,out),
{
    let Some(h) = header else { return Ok(None); };
    if let Err(m) = admit_git_guard_object(h.fields, h.schema, h.inputs) {
        return Err(GuardFailure::Message(m));
    }
    let ids = match git_guard_ids(match h.ids { Some(v) => Some((v,v.len())), None => None }) {
        Ok(ids) => ids,
        Err(m) => return Err(GuardFailure::Message(m)),
    };
    let rows = match git_guard_files(files) {
        Ok(rows) => rows,
        Err(m) => return Err(GuardFailure::Message(m)),
    };
    collect_guard_files(ids,rows,seen)
}

fn collect_guard_files<'a,T:GuardRequest,R:GuardFiles<'a,T>,S:SelectorSeen<'a>>(
    ids: &'a Vec<T>, rows: &R, seen: &mut S,
) -> (out: Result<Option<Vec<T>>,GuardFailure<'a>>)
    requires old(seen).seen() == Set::<Seq<char>>::empty(),
    ensures guard_walk(rows,ids@,out),
{
    let mut selected = Vec::new();
    let mut i = 0;
    while i < ids.len()
        invariant i == selected@.len(), guard_selected(rows,ids@,selected@),
            seen.seen() == guard_keys(ids@, i as int),
        decreases ids.len() - i,
    {
        let id = ids[i].requested();
        match select_guard_file(rows, id, seen) {
            Ok(file) => {
                proof {
                    assert(guard_choice(rows, ids@[i as int].text(), guard_keys(ids@, i as int),
                        Ok::<T,GuardFailure>(file)));
                }
                selected.push(file);
            },
            Err(e) => {
                assert(guard_walk(rows,ids@,Err::<Option<Vec<T>>,GuardFailure>(e)));
                return Err(e);
            },
        }
        i += 1;
    }
    Ok(Some(selected))
}

pub open spec fn binding_version(schema: u64, present: bool, _null: bool, text: Option<&str>) -> bool {
    schema == 5 && !present && text.is_none()
}

pub fn valid_version(schema: u64, present: bool, _null: bool, text: Option<&str>) -> (valid: bool)
    ensures valid == binding_version(schema, present, _null, text),
{
    schema == 5 && !present && text.is_none()
}

pub open spec fn binding_tool_error(
    schema: u64, program: Option<&str>, version: (bool, bool, Option<&str>),
    resolution: Option<&str>, input: Option<(Option<&str>, Option<&str>, Option<&str>)>,
) -> Option<Seq<char>> {
    if !binding_text_present(program) { Some("missing program"@) }
    else if !binding_version(schema, version.0, version.1, version.2) {
        Some("facts_git requires v5 without expected_version"@)
    } else if !required_text_matches(resolution, "PATH-once") {
        Some("facts_git requires a PATH-once tool"@)
    } else {
        match input {
            None => None,
            Some((location, presence, digest)) => {
                if !binding_text_present(location) { Some("missing location"@) }
                else if !required_text_matches(presence, "present") || digest.is_some() {
                    Some("facts_git requires a present input without digest when declared"@)
                } else { None }
            },
        }
    }
}

/// 工具、版本、解析方式及可选输入按原顺序准入，返回第一个原诊断。
pub fn admit_binding_tool(
    schema: u64, program: Option<&str>, version: (bool, bool, Option<&str>),
    resolution: Option<&str>, input: Option<(Option<&str>, Option<&str>, Option<&str>)>,
) -> (out: Result<(), &'static str>)
    ensures match binding_tool_error(schema, program, version, resolution, input) {
        None => out.is_ok(),
        Some(expected) => match out { Err(message) => message@ == expected, Ok(()) => false },
    },
{
    if !has_binding_text(program) { return Err("missing program"); }
    if !valid_version(schema, version.0, version.1, version.2) {
        return Err("facts_git requires v5 without expected_version");
    }
    if !matches_required(resolution, "PATH-once") {
        return Err("facts_git requires a PATH-once tool");
    }
    if let Some((location, presence, digest)) = input {
        if !has_binding_text(location) { return Err("missing location"); }
        if !matches_required(presence, "present") || digest.is_some() {
            return Err("facts_git requires a present input without digest when declared");
        }
    }
    Ok(())
}

pub fn admit_binding_version_argv(count: usize) -> (out: Result<(), &'static str>)
    ensures out.is_ok() == (count > 0),
        match out {
            Err(message) => message@ == "facts_git requires version_argv"@,
            Ok(()) => true,
        },
{
    if count == 0 { Err("facts_git requires version_argv") } else { Ok(()) }
}

/// Missing keys and keys containing non-strings have different diagnostics.
pub struct BindingLink<'a> {
    pub fields: usize,
    pub tool: Option<Option<&'a str>>,
    pub input: Option<Option<&'a str>>,
    pub guard: bool,
}

pub open spec fn reference_result<R: BindingReferenceRows>(
    rows: Option<&R>, id: Option<&str>, key: &str, out: Result<usize, String>,
) -> bool {
    match out {
        Ok(index) => binding_text_present(id) && rows.is_some()
            && unique_binding_reference_index(rows.unwrap(), id.unwrap(), index as int),
        Err(e) => if !binding_text_present(id) { e@ == "missing "@ + key@ }
            else if rows.is_none() { e@ == "binding collection must be array"@ }
            else {
                e@ == "missing/ambiguous facts_git reference "@ + id.unwrap()@
                && forall|i: int| !#[trigger] unique_binding_reference_index(rows.unwrap(), id.unwrap(), i)
            },
    }
}

fn binding_row<R: BindingReferenceRows>(rows: Option<&R>, id: Option<&str>, key: &str)
    -> (out: Result<usize, String>)
    ensures reference_result(rows, id, key, out),
{
    let id = match required_binding_text(id, key) {
        Ok(id) => id,
        Err(e) => {
            let mut message = e.prefix.to_owned();
            message.push_str(e.field);
            return Err(message);
        },
    };
    match unique_binding_reference(rows, id) {
        Err(e) => Err(e.to_owned()),
        Ok(Some(i)) => Ok(i),
        Ok(None) => {
            let mut message = "missing/ambiguous facts_git reference ".to_owned();
            message.push_str(id);
            Err(message)
        },
    }
}

pub open spec fn binding_link_valid(schema: u64, link: BindingLink) -> bool {
    schema == 5 && link.tool.is_some()
        && link.fields == 1 + (if link.input.is_some() { 1int } else { 0 })
            + (if link.guard { 1int } else { 0 })
}

/// Resolve the tool before the optional input. Invalid configurations take
/// precedence over malformed links, which in turn precede reference errors.
pub fn binding_rows<R: BindingReferenceRows>(
    current: Result<(), String>, schema: u64, link: Option<BindingLink>,
    tools: Option<&R>, inputs: Option<&R>,
) -> (out: Result<(usize, Option<usize>), String>)
    ensures if let Err(e) = current { out == Err::<(usize, Option<usize>), String>(e) }
    else if link.is_none() {
        out.is_err() && (out->Err_0)@ == "missing facts_git object"@
    } else if !binding_link_valid(schema, link.unwrap()) {
        out.is_err() && (out->Err_0)@ ==
            "facts_git requires tool; only input and guard are optional in v5"@
    } else {
        let h = link.unwrap();
        let tool = h.tool.unwrap();
        match out {
            Ok((t, i)) => reference_result(tools, tool, "tool", Ok::<usize, String>(t)) &&
                match h.input {
                    None => i.is_none(),
                    Some(id) => i.is_some()
                        && reference_result(inputs, id, "input", Ok::<usize, String>(i.unwrap())),
                },
            Err(e) => reference_result(tools, tool, "tool", Err::<usize, String>(e)) ||
                (h.input.is_some() && reference_result(inputs, h.input.unwrap(), "input", Err::<usize, String>(e))
                    && exists|t: usize| #[trigger] reference_result(tools, tool, "tool", Ok::<usize, String>(t))),
        }
    },
{
    current?;
    let Some(h) = link else { return Err("missing facts_git object".to_owned()); };
    let allowed = 1usize + (if h.input.is_some() { 1usize } else { 0usize })
        + (if h.guard { 1usize } else { 0usize });
    if !valid_link(schema, h.tool.is_some(), h.input.is_some(), h.fields != allowed) {
        return Err("facts_git requires tool; only input and guard are optional in v5".to_owned());
    }
    let tool = binding_row(tools, h.tool.unwrap(), "tool")?;
    let input = match h.input {
        None => None,
        Some(id) => Some(binding_row(inputs, id, "input")?),
    };
    Ok((tool, input))
}

pub type ConfigFile<'a> = (&'a str, &'a [u8]);

/// Recheck the files in resolution order on the live host. The Git process
/// checks its own executable digest on launch, cached reads must check it here.
pub struct LiveBinding<'a,R,X,G> {
    pub selector: Option<ConfigFile<'a>>,
    pub config: ConfigFile<'a>,
    pub read: R,
    pub executable: X,
    pub guard: Option<G>,
}

#[verifier::prophetic]
pub open spec fn live_match<'a,R: Fn(&'a str) -> Result<Vec<u8>,String>>(
    read: R, file: ConfigFile<'a>,
) -> bool {
    exists|v: Vec<u8>| #[trigger] read.ensures((file.0,), Ok(v)) && v@ == file.1@
}

#[verifier::prophetic]
pub open spec fn live_failure<'a,R: Fn(&'a str) -> Result<Vec<u8>,String>>(
    read: R, file: ConfigFile<'a>, reason: &str, error: String,
) -> bool {
    read.ensures((file.0,), Err(error)) || (error@ == reason@ &&
        exists|v: Vec<u8>| #[trigger] read.ensures((file.0,), Ok(v)) && v@ != file.1@)
}

pub fn verify_live_binding<'a,R,X,G>(
    binding: Option<LiveBinding<'a,R,X,G>>, check_bytes: bool,
) -> (out: Result<(),String>)
    where R: Fn(&'a str) -> Result<Vec<u8>,String>, X: FnOnce(bool) -> Result<bool,String>,
        G: FnOnce() -> Result<(),String>,
    requires binding is Some ==> ({
        let b = binding.unwrap();
        let selected = b.selector is None || live_match(b.read,b.selector.unwrap());
        let configured = selected && live_match(b.read,b.config);
        &&& b.selector is Some ==> b.read.requires((b.selector.unwrap().0,))
        &&& selected ==> b.read.requires((b.config.0,))
        &&& configured ==> b.executable.requires((check_bytes,))
        &&& configured && b.executable.ensures((check_bytes,),Ok(true))
            && b.guard is Some ==> b.guard.unwrap().requires(())
    }),
    ensures match binding {
        None => out matches Err(e) && e@ == "missing binding"@,
        Some(b) => {
            let selected = b.selector is None || live_match(b.read,b.selector.unwrap());
            let configured = selected && live_match(b.read,b.config);
            let ready = configured && b.executable.ensures((check_bytes,),Ok(true));
            match out {
                Ok(()) => ready && (b.guard is None || b.guard.unwrap().ensures((),out)),
                Err(e) =>
                    (b.selector is Some && live_failure(b.read,b.selector.unwrap(),
                        "Git config selector changed",e)) ||
                    (selected && live_failure(b.read,b.config,"Git facts configuration changed",e)) ||
                    (configured && (b.executable.ensures((check_bytes,),Err(e)) ||
                        (b.executable.ensures((check_bytes,),Ok(false))
                            && e@ == "Git facts executable/input changed"@))) ||
                    (ready && b.guard is Some && b.guard.unwrap().ensures((),out)),
            }
        },
    },
{
    let Some(b) = binding else { return Err("missing binding".to_string()); };
    if let Some(file) = b.selector {
        let actual = (b.read)(file.0)?;
        if let Err(message) = admit_selector_bytes(&actual,file.1) {
            let error = message.to_string();
            assert(live_failure(b.read,file,"Git config selector changed",error));
            return Err(error);
        }
        assert(live_match(b.read,file));
    }
    let bytes = (b.read)(b.config.0)?;
    if !identifiers::equal_bytes(&bytes,b.config.1) {
        return Err("Git facts configuration changed".to_string());
    }
    assert(live_match(b.read,b.config));
    if !(b.executable)(check_bytes)? {
        return Err("Git facts executable/input changed".to_string());
    }
    if let Some(check) = b.guard { check()?; }
    Ok(())
}

#[verifier::prophetic]
pub open spec fn fixed_match<'a, F: Fn(&'a str, &'a str) -> Result<Vec<u8>, String>>(
    read: F, oid: &'a str, file: ConfigFile<'a>,
) -> bool {
    exists|bytes: Vec<u8>| #[trigger] read.ensures((oid,file.0), Ok(bytes)) && bytes@ == file.1@
}

#[verifier::prophetic]
pub open spec fn fixed_error<'a, F: Fn(&'a str, &'a str) -> Result<Vec<u8>, String>,
    D: Fn(&'static str) -> String>(
    read: F, oid: &'a str, file: ConfigFile<'a>, report: D, reason: &'static str, error: String,
) -> bool {
    read.ensures((oid,file.0), Err(error)) ||
        (report.ensures((reason,),error) && exists|bytes: Vec<u8>|
            #[trigger] read.ensures((oid,file.0),Ok(bytes)) && bytes@ != file.1@)
}

/// Verify the platform selector before trusting its target. Both observations
/// must refer to the requested candidate. A legacy reader has no such files.
pub fn verify_fixed_config<'a,F,D>(
    candidate: &'a str, binding: Option<(Option<ConfigFile<'a>>, ConfigFile<'a>)>,
    read: F, report: D,
) -> (out: Result<(),String>)
    where F: Fn(&'a str, &'a str) -> Result<Vec<u8>,String>, D: Fn(&'static str) -> String,
    requires
        forall|reason: &'static str| report.requires((reason,)),
        binding is Some && identifiers::oid(candidate.spec_bytes()) ==> ({
            let (selector, config) = binding.unwrap();
            &&& selector is Some ==> read.requires((candidate,selector.unwrap().0))
            &&& (selector is None || fixed_match(read,candidate,selector.unwrap()))
                ==> read.requires((candidate,config.0))
        }),
    ensures match binding {
        None => out is Ok,
        Some((selector, config)) => if !identifiers::oid(candidate.spec_bytes()) {
            out matches Err(e) && e@ == "expected full nonzero lowercase commit OID"@
        } else {
            let selected = selector is None || fixed_match(read,candidate,selector.unwrap());
            match out {
                Ok(()) => selected && fixed_match(read,candidate,config),
                Err(error) =>
                    (selector is Some && fixed_error(read,candidate,selector.unwrap(),report,
                        "Git config selector differs from fixed candidate",error)) ||
                    (selected && fixed_error(read,candidate,config,report,
                        "Git facts config differs from fixed candidate",error)),
            }
        },
    },
{
    let Some((selector,config)) = binding else { return Ok(()); };
    identifiers::full_oid(candidate)?;
    if let Some(file) = selector {
        let bytes = read(candidate,file.0)?;
        if !identifiers::equal_bytes(&bytes,file.1) {
            return Err(report("Git config selector differs from fixed candidate"));
        }
        assert(fixed_match(read,candidate,file));
    }
    let bytes = read(candidate,config.0)?;
    if !identifiers::equal_bytes(&bytes,config.1) {
        return Err(report("Git facts config differs from fixed candidate"));
    }
    assert(fixed_match(read,candidate,config));
    Ok(())
}

/// A supplied prior observation must name a lowercase SHA-256 digest.
pub(crate) fn prior_digest(prior: Option<Option<&str>>) -> (out: Result<Option<&str>, &'static str>)
    ensures match prior {
        None => out == Ok::<Option<&str>, &'static str>(None),
        Some(Some(digest)) if identifiers::digest_format(digest.spec_bytes()) =>
            out == Ok::<Option<&str>, &'static str>(Some(digest)),
        _ => out is Err && out->Err_0@ == "missing/mismatched request Git facts binding"@,
    },
{
    let Some(field) = prior else { return Ok(None); };
    if let Some(digest) = field {
        if identifiers::valid_digest_text(digest) {
            return Ok(Some(digest));
        }
    }
    Err("missing/mismatched request Git facts binding")
}

pub(crate) fn prior_schema(supported: bool) -> (out: Result<(), &'static str>)
    ensures
        supported ==> out is Ok,
        !supported ==> out is Err
            && out->Err_0@ == "unsupported request Git facts schema (requires chrono-git-facts/v2)"@,
{
    if supported {
        Ok(())
    } else {
        Err("unsupported request Git facts schema (requires chrono-git-facts/v2)")
    }
}

pub open spec fn prior_identity_keys() -> Seq<&'static str> {
    seq!["config_path", "config_sha256", "binding", "environment", "inputs", "selection"]
}

/// Stop comparing prior identity fields at the first mismatch.
pub(crate) fn first_prior_identity_mismatch<F>(equal: F) -> (out: Option<&'static str>)
    where F: Fn(&'static str) -> bool,
    requires forall|i: int| 0 <= i < prior_identity_keys().len()
        ==> #[trigger] equal.requires((prior_identity_keys()[i],)),
    ensures match out {
        None => forall|i: int| 0 <= i < prior_identity_keys().len()
            ==> equal.ensures((#[trigger] prior_identity_keys()[i],), true),
        Some(key) => exists|i: int|
            0 <= i < prior_identity_keys().len() && #[trigger] prior_identity_keys()[i] == key
            && equal.ensures((key,), false)
            && (forall|j: int| 0 <= j < i
                ==> equal.ensures((#[trigger] prior_identity_keys()[j],), true)),
    },
{
    let keys = ["config_path", "config_sha256", "binding", "environment", "inputs", "selection"];
    assert(keys@ =~= prior_identity_keys());
    let mut index = 0;
    while index < keys.len()
        invariant
            keys@ == prior_identity_keys(), index <= keys.len(),
            forall|i: int| 0 <= i < prior_identity_keys().len()
                ==> #[trigger] equal.requires((prior_identity_keys()[i],)),
            forall|j: int| 0 <= j < index
                ==> equal.ensures((#[trigger] keys@[j],), true),
        decreases keys.len() - index,
    {
        let key = keys[index];
        assert(equal.requires((prior_identity_keys()[index as int],)));
        let matches = equal(key);
        assert(equal.ensures((key,), matches));
        if !matches {
            return Some(key);
        }
        index += 1;
    }
    None
}

/// A rejected wire request cannot open the host's Git configuration.
pub fn validated_request<T,E,F>(valid: Result<(), E>, read: F) -> (out: Result<T,E>)
    where F: FnOnce() -> Result<T,E>,
    requires valid is Ok ==> read.requires(()),
    ensures match valid {
        Err(e) => out == Err::<T,E>(e),
        Ok(()) => read.ensures((),out),
    },
{
    valid?;
    read()
}

/// The protocol controls access to the original streams. Batch verification
/// also needs a bound reader. Sharing environments is a separate opt-in.
pub fn request_sources(encoding: Option<&str>, expected: &str, bound: bool,
    batches: Option<bool>, environment: Option<bool>) -> (plan: Option<(bool,bool)>)
    ensures plan == if encoding is Some && encoding->Some_0@ == expected@ {
        Some((bound && batches == Some(true), environment == Some(true)))
    } else { None },
{
    let version = match encoding { Some(version) => version, None => return None };
    if !identifiers::equal_text(version, expected) { return None; }
    Some((bound && matches!(batches, Some(true)), matches!(environment, Some(true))))
}

/// Only a reader checked against the fixed candidate may escape. For an
/// unsupported encoding check the opened reader without installing sources.
pub fn checked_reader<T,E,S,V>(opened: Result<T,E>, plan: Option<(bool,bool)>,
    install: S, verify: V) -> (out: Result<T,E>)
    where S: FnOnce(T,bool,bool) -> T, V: FnOnce(&T) -> Result<(),E>,
    requires
        opened is Ok && plan is Some ==>
            install.requires((opened->Ok_0,plan->Some_0.0,plan->Some_0.1)),
        opened is Ok && plan is None ==> verify.requires((&(opened->Ok_0),)),
        forall|r:T| opened is Ok && plan is Some &&
            #[trigger] install.ensures((opened->Ok_0,plan->Some_0.0,plan->Some_0.1),r)
            ==> verify.requires((&r,)),
    ensures match opened {
        Err(e) => out == Err::<T,E>(e),
        Ok(initial) => match out {
            Ok(t) => verify.ensures((&t,),Ok::<(),E>(())) && match plan {
                None => t == initial,
                Some((b,e)) => install.ensures((initial,b,e),t),
            },
            Err(err) => exists|r:T| #[trigger] verify.ensures((&r,),Err::<(),E>(err)) &&
                match plan {
                    None => r == initial,
                    Some((b,e)) => install.ensures((initial,b,e),r),
                },
        },
    },
{
    let initial = opened?;
    let reader = match plan {
        Some((b,e)) => install(initial,b,e),
        None => initial,
    };
    checked_value(Ok(reader), verify)
}

/// Finish only the selected binding, preserving the first failure before
/// consulting the guard. The decoder supplies the actual argument count.
pub fn finish_binding<G, A: FnOnce() -> Result<usize, String>, F: FnOnce() -> Result<G, String>>(
    admitted: Result<(), &'static str>, args: A, guard: F,
) -> (out: Result<G, String>)
    requires admitted.is_ok() ==> args.requires(()),
        forall|n: usize| admitted.is_ok() && n > 0
            && #[trigger] args.ensures((), Ok::<usize, String>(n)) ==> guard.requires(()),
    ensures match admitted {
        Err(e) => out.is_err() && (out->Err_0)@ == e@,
        Ok(()) => (out.is_err() && args.ensures((), Err::<usize, String>((out->Err_0))))
            || (args.ensures((), Ok::<usize, String>(0usize)) && out.is_err()
                && (out->Err_0)@ == "facts_git requires version_argv"@)
            || ((exists|n: usize| n > 0 && #[trigger] args.ensures((), Ok::<usize, String>(n)))
                && guard.ensures((), out)),
    },
{
    if let Err(e) = admitted { return Err(e.to_owned()); }
    let n = args()?;
    if let Err(e) = admit_binding_version_argv(n) { return Err(e.to_owned()); }
    guard()
}

/// 无预期时保留真实观察；给出预期时必须完整相等。
pub fn matches_expected(actual: &str, expected: Option<&str>) -> (valid: bool)
    ensures valid <==> match expected {
        None => true,
        Some(value) => actual@ == value@,
    },
{
    match expected {
        None => true,
        Some(value) => identifiers::equal_text(actual, value),
    }
}

pub enum GitTargetField { Digest, Path }

/// 只观察原数组长度与指定槽位的完整字符串，不在接口内选择目标。
pub trait GitTargetRows {
    spec fn count(&self) -> nat;
    spec fn text_at(&self, index: int, field: GitTargetField) -> Option<&str>;

    fn len(&self) -> (out: usize)
        ensures out == self.count();

    fn text(&self, index: usize, field: &GitTargetField) -> (out: Option<&str>)
        requires index < self.count(),
        ensures out == self.text_at(index as int, *field);
}

pub open spec fn target_matches<R: GitTargetRows>(
    rows: &R, index: int, field: GitTargetField, expected: Option<&str>,
) -> bool {
    match (rows.text_at(index, field), expected) {
        (Some(actual), Some(expected)) => actual@ == expected@,
        _ => false,
    }
}

pub open spec fn first_target<R: GitTargetRows>(
    rows: &R, field: GitTargetField, expected: Option<&str>, out: Option<usize>,
) -> bool {
    match out {
        Some(i) => i < rows.count() && target_matches(rows, i as int, field, expected)
            && forall|j: int| 0 <= j < i ==> !target_matches(rows, j, field, expected),
        None => forall|j: int| 0 <= j < rows.count() ==> !target_matches(rows, j, field, expected),
    }
}

fn find_target<R: GitTargetRows>(rows: &R, field: GitTargetField, expected: Option<&str>)
    -> (out: Option<usize>)
    ensures first_target(rows, field, expected, out),
{
    let Some(text) = expected else { return None; };
    let len = rows.len();
    let mut i = 0;
    while i < len
        invariant
            i <= len, len == rows.count(), expected == Some(text),
            forall|j: int| 0 <= j < i ==> !target_matches(rows, j, field, expected),
        decreases len - i,
    {
        if let Some(actual) = rows.text(i, &field) {
            if identifiers::equal_text(actual, text) { return Some(i); }
        }
        assert(!target_matches(rows, i as int, field, expected));
        i += 1;
    }
    None
}

pub open spec fn preferred_target<R: GitTargetRows>(
    rows: &R, digest: Option<&str>, path: Option<&str>, out: Option<usize>,
) -> bool {
    (out.is_some() && first_target(rows, GitTargetField::Digest, digest, out))
    || (first_target(rows, GitTargetField::Digest, digest, None)
        && first_target(rows, GitTargetField::Path, path, out))
}

/// 优先选摘要首个匹配；只有摘要无匹配才按已给出的登记路径选首项。
pub fn select_git_target<R: GitTargetRows>(rows: &R, digest: Option<&str>, path: Option<&str>)
    -> (out: Option<usize>)
    ensures preferred_target(rows, digest, path, out),
{
    match find_target(rows, GitTargetField::Digest, digest) {
        Some(index) => Some(index),
        None => find_target(rows, GitTargetField::Path, path),
    }
}

pub open spec fn git_guard_observation_matches(
    presence: Option<&str>, expected_digest: Option<&str>, observation: Option<(&str, u64)>,
) -> bool {
    match observation {
        None => required_text_matches(presence, "absent"),
        Some((_, _)) => required_text_matches(presence, "present") && expected_digest.is_none(),
    }
}

/// 只准入原观察，不另加摘要格式要求；成功保留原摘要借用和完整长度。
pub fn admit_git_guard_observation<'a, 'id>(
    id: &'id str, presence: Option<&str>, expected_digest: Option<&str>,
    observation: Option<(&'a str, u64)>,
) -> (out: Result<Option<(&'a str, u64)>, (&'static str, &'id str, &'static str)>)
    ensures out.is_ok() == git_guard_observation_matches(presence, expected_digest, observation),
        match out {
            Ok(actual) => actual == observation,
            Err((prefix, actual_id, suffix)) => prefix@ == "Git input "@ && actual_id == id
                && suffix@ == " digest/presence mismatch"@,
        },
{
    let valid = match observation {
        None => matches_required(presence, "absent"),
        Some((_, _)) => matches_required(presence, "present") && expected_digest.is_none(),
    };
    if valid { Ok(observation) }
    else { Err(("Git input ", id, " digest/presence mismatch")) }
}

}
