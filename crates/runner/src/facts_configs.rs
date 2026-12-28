//! Explicit native-platform selection for a separate Git facts policy.
#[cfg(verus_keep_ghost)]
use super::GitConfigSchema;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
impl GitConfigSchema {
    pub fn admit_selector(&self) -> (out: Result<bool, &'static str>)
        ensures out == match self {
            Self::Direct => Ok::<bool, &str>(false),
            Self::Unsupported => Err::<bool, &str>("unsupported Git config selector schema"),
            _ => Ok::<bool, &str>(true),
        },
    {
        match self {
            Self::Unsupported => Err("unsupported Git config selector schema"),
            _ => Ok(self.is_selector()),
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::verified_git_binding::{
    GitConfigSchema, admit_selector_binding, classify_git_config_schema,
};
#[cfg(not(verus_keep_ghost))]
use crate::{json, no_symlink_parents, sha256};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json as value};
#[cfg(not(verus_keep_ghost))]
use std::{fs, path::Path};

#[cfg(not(verus_keep_ghost))]
// verus-boundary bc5998f802c07026d9a293ddb528c834e4b91f2c565f9ad982596a13b2cb1514 Project the optional schema text from serde_json into classify_git_config_schema.
pub(crate) fn config_schema(config: &Value) -> GitConfigSchema {
    classify_git_config_schema(config["schema"].as_str())
}

/// 标准 JSON 接口只转交对象借用和字段操作；投影分支及参数由 Verus 决定。
#[cfg(not(verus_keep_ghost))]
// verus-boundary 0e12125eced6afc1e07ab094ed1afc78709cf50ee7be39fbca0d5cc0a72b2dda Project JSON object removal and insertion for normalize_registry_selection_object.
pub(crate) fn registry_selection_observation(mut observation: Value) -> Value {
    let _ = crate::verified_status::normalize_registry_selection_object(
        observation.as_object_mut(),
        |object: &mut serde_json::Map<String, Value>, key: &str| {
            object.remove(key);
            object
        },
        |object: &mut serde_json::Map<String, Value>, key: &str, schema: &str| {
            object.insert(key.into(), Value::String(schema.into()));
            object
        },
    );
    observation
}

#[cfg(not(verus_keep_ghost))]
pub(crate) type Selection = crate::verified_git_binding::unit::Selection<Value>;

#[cfg(not(verus_keep_ghost))]
pub(crate) use crate::verified_git_binding::unit::RegistryTarget;

/// The identity of the configuration used by a fixed endpoint.  `entry_path`
/// is always the path supplied by the caller; `effective_path` is the direct
/// v3 target selected from that entry (or the entry itself for a direct
/// configuration).  The two paths are deliberately kept separate so a
/// selector document is never represented as the selected policy document.
#[derive(Clone, Debug, PartialEq, serde::Serialize)]
#[cfg(not(verus_keep_ghost))]
pub struct Identity {
    pub entry_path: String,
    pub effective_path: String,
    pub selection: Option<Value>,
}

// Keep the object order supplied by serde. Only borrow the keys and rows
// visited before the first error. Render indexed paths on failure alone.
#[cfg(verus_keep_ghost)]
use super::{paths, tool_version};
#[cfg(not(verus_keep_ghost))]
use crate::{tool_version, verified_paths as paths};
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
pub(crate) trait KeyStream<'a> {
    spec fn rest(&self) -> Seq<&'a str>;

    fn take_key(&mut self) -> (key: Option<&'a str>)
        ensures if old(self).rest().len() == 0 { key is None }
            else { key == Some(old(self).rest()[0])
                && final(self).rest() == old(self).rest().drop_first() };
}

/// Missing members are distinct from JSON null. The version declaration
/// check belongs to tool_version and applies even to unselected tools.
pub(crate) trait Document<'a>: Sized + 'a {
    type Keys: KeyStream<'a>;
    spec fn member(&self, key: &str) -> Option<&'a Self>;
    spec fn names(&self) -> Option<Seq<&'a str>>;
    spec fn rows(&self) -> Option<&'a [Self]>;
    spec fn number(&self) -> Option<u64>;
    spec fn text(&self) -> Option<&'a str>;
    spec fn requirements(&self) -> Result<(), String>;
    spec fn message(fault: Fault<'a>) -> String;

    fn field(&'a self, key: &str) -> (out: Option<&'a Self>)
        ensures out == self.member(key);
    fn keys(&'a self) -> (out: Option<Self::Keys>)
        ensures self.names() == match out { Some(it) => Some(it.rest()), None => None };
    fn array(&'a self) -> (out: Option<&'a [Self]>)
        ensures out == self.rows();
    fn integer(&self) -> (out: Option<u64>)
        ensures out == self.number();
    fn string(&'a self) -> (out: Option<&'a str>)
        ensures out == self.text();
    fn validate_version(&self) -> (out: Result<(),String>)
        ensures out == self.requirements();
    fn render(fault: Fault<'a>) -> (out: String)
        ensures out == Self::message(fault);
}

#[derive(Clone, Copy)]
pub(crate) enum Site {
    Root, Runner, Tool(usize), Environment, Input(usize), Sysroot(usize),
    Alias(usize, &'static str), Link(usize, &'static str, usize),
}

pub(crate) enum Fault<'a> {
    Version, Object(Site), Unknown(Site, &'a str), Path, InvalidPath(&'a str),
    Tools, Requirements(usize,String), Inputs, Links,
}
pub(crate) type Verdict<'a> = Result<(),Fault<'a>>;

pub(crate) const ROOT_FIELDS: [&str; 14] = [
    "schema_version", "status", "enforcement", "runner",
    "registries", "tools", "artifacts", "facts_git",
    "protocol", "canonical_check", "environment", "input_closure",
    "semantic_fields", "execution_units",
];
pub(crate) const RUNNER_FIELDS: [&str; 1] = ["path"];
pub(crate) const TOOL_FIELDS: [&str; 5] = [
    "id", "program", "resolution", "version_argv",
    "version_requirements",
];
pub(crate) const ENVIRONMENT_FIELDS: [&str; 4] = ["inherit", "values", "credential_environment", "inputs"];
pub(crate) const INPUT_FIELDS: [&str; 8] = [
    "id", "location", "presence", "relative_to_tool",
    "relative_to_sysroot", "sdk_alias", "system_alias", "xcrun_tool",
];
pub(crate) const SYSROOT_FIELDS: [&str; 2] = ["tool", "target"];
pub(crate) const ALIAS_FIELDS: [&str; 4] = ["platform", "sdk_root", "resolved", "links"];
pub(crate) const LINK_FIELDS: [&str; 2] = ["path", "target"];

pub(crate) open spec fn allowed(site: Site, key: &str) -> bool {
    match site {
        Site::Root => tool_version::applies_to(ROOT_FIELDS@, key),
        Site::Runner => tool_version::applies_to(RUNNER_FIELDS@, key),
        Site::Tool(_) => tool_version::applies_to(TOOL_FIELDS@, key),
        Site::Environment => tool_version::applies_to(ENVIRONMENT_FIELDS@, key),
        Site::Input(_) => tool_version::applies_to(INPUT_FIELDS@, key),
        Site::Sysroot(_) => tool_version::applies_to(SYSROOT_FIELDS@, key),
        Site::Alias(_,_) => tool_version::applies_to(ALIAS_FIELDS@, key),
        Site::Link(_,_,_) => tool_version::applies_to(LINK_FIELDS@, key),
    }
}

pub(crate) fn permits(site: Site, key: &str) -> (ok: bool)
    ensures ok == allowed(site, key),
{
    match site {
        Site::Root => tool_version::selected(&ROOT_FIELDS, key),
        Site::Runner => tool_version::selected(&RUNNER_FIELDS, key),
        Site::Tool(_) => tool_version::selected(&TOOL_FIELDS, key),
        Site::Environment => tool_version::selected(&ENVIRONMENT_FIELDS, key),
        Site::Input(_) => tool_version::selected(&INPUT_FIELDS, key),
        Site::Sysroot(_) => tool_version::selected(&SYSROOT_FIELDS, key),
        Site::Alias(_,_) => tool_version::selected(&ALIAS_FIELDS, key),
        Site::Link(_,_,_) => tool_version::selected(&LINK_FIELDS, key),
    }
}

spec fn key_result<'a>(site: Site, keys: Seq<&'a str>) -> Verdict<'a>
    decreases keys.len(),
{
    if keys.len() == 0 { Ok(()) }
    else if !allowed(site, keys[0]) { Err(Fault::Unknown(site, keys[0])) }
    else { key_result(site, keys.drop_first()) }
}

spec fn shape<'a,T: Document<'a>>(row: &T, site: Site) -> Verdict<'a> {
    match row.names() {
        None => Err(Fault::Object(site)),
        Some(keys) => key_result(site, keys),
    }
}

fn fields<'a,T: Document<'a>>(row: &'a T, site: Site) -> (out: Verdict<'a>)
    ensures out == shape(row,site),
{
    let Some(mut keys) = row.keys() else { return Err(Fault::Object(site)); };
    loop
        invariant key_result(site,keys.rest()) == shape(row,site),
        decreases keys.rest().len(),
    {
        let Some(key) = keys.take_key() else { return Ok(()); };
        if !permits(site,key) { return Err(Fault::Unknown(site,key)); }
    }
}

pub(crate) open spec fn first<'a,T:'a>(rows: &'a [T], index: int, check: spec_fn(usize,&'a T) -> Verdict<'a>)
    -> Verdict<'a>
    decreases rows.len() - index,
{
    if index < 0 || index >= rows.len() { Ok(()) }
    else {
        match check(index as usize, &rows[index]) {
            Err(e) => Err(e),
            Ok(()) => first(rows,index+1,check),
        }
    }
}

pub(crate) fn visit<'a,T:'a,F: Fn(usize,&'a T) -> Verdict<'a>>(
    rows: &'a [T], check: F,
    #[cfg(verus_keep_ghost)] Ghost(model): Ghost<spec_fn(usize,&'a T) -> Verdict<'a>>,
) -> (out: Verdict<'a>)
    requires
        forall|i:usize, r:&'a T| check.requires((i,r)),
        forall|i:usize, r:&'a T, v:Verdict<'a>| check.ensures((i,r),v) ==> v == model(i,r),
    ensures out == first(rows,0,model),
{
    let mut i = 0;
    while i < rows.len()
        invariant
            i <= rows.len(), first(rows,0,model) == first(rows,i as int,model),
            forall|j:usize, r:&'a T| check.requires((j,r)),
            forall|j:usize, r:&'a T, v:Verdict<'a>| check.ensures((j,r),v) ==> v == model(j,r),
        decreases rows.len() - i,
    {
        check(i,&rows[i])?;
        i += 1;
    }
    Ok(())
}

spec fn before<'a>(earlier: Verdict<'a>, later: Verdict<'a>) -> Verdict<'a> {
    match earlier { Err(e) => Err(e), Ok(()) => later }
}

spec fn link_list<'a,T: Document<'a>>(alias: &T, i: usize, name: &'static str) -> Verdict<'a> {
    match alias.member("links") {
        Some(v) if v.rows() is Some => first(v.rows().unwrap(), 0,
            |j:usize, link:&'a T| shape(link,Site::Link(i,name,j))),
        _ => Err(Fault::Links),
    }
}

spec fn alias_result<'a,T: Document<'a>>(input: &T, i: usize, name: &'static str) -> Verdict<'a> {
    match input.member(name) {
        None => Ok(()),
        Some(v) => before(shape(v,Site::Alias(i,name)),link_list(v,i,name)),
    }
}

fn alias<'a,T: Document<'a>>(input: &'a T, i: usize, name: &'static str) -> (out: Verdict<'a>)
    ensures out == alias_result(input,i,name),
{
    let Some(v) = input.field(name) else { return Ok(()); };
    fields(v,Site::Alias(i,name))?;
    let Some(links) = v.field("links") else { return Err(Fault::Links); };
    let Some(rows) = links.array() else { return Err(Fault::Links); };
    let check = |j:usize, link:&'a T| -> (r: Verdict<'a>)
            ensures r == shape(link,Site::Link(i,name,j)),
        { fields(link,Site::Link(i,name,j)) };
    #[cfg(verus_keep_ghost)]
    let result = visit(rows,check,Ghost(|j:usize, link:&'a T| shape(link,Site::Link(i,name,j))));
    #[cfg(not(verus_keep_ghost))]
    let result = visit(rows,check);
    result
}

spec fn input_result<'a,T: Document<'a>>(i: usize, row: &T) -> Verdict<'a> {
    let sysroot = match row.member("relative_to_sysroot") {
        Some(v) => shape(v,Site::Sysroot(i)),
        None => Ok(()),
    };
    before(shape(row,Site::Input(i)),before(sysroot,
        before(alias_result(row,i,"sdk_alias"),alias_result(row,i,"system_alias"))))
}

fn input<'a,T: Document<'a>>(i: usize, row: &'a T) -> (out: Verdict<'a>)
    ensures out == input_result(i,row),
{
    fields(row,Site::Input(i))?;
    if let Some(v) = row.field("relative_to_sysroot") {
        fields(v,Site::Sysroot(i))?;
    }
    alias(row,i,"sdk_alias")?;
    alias(row,i,"system_alias")
}

spec fn environment_result<'a,T: Document<'a>>(cfg: &T) -> Verdict<'a> {
    match cfg.member("environment") {
        None => Err(Fault::Object(Site::Environment)),
        Some(env) => before(shape(env,Site::Environment),match env.member("inputs") {
            None => Ok(()),
            Some(v) => match v.rows() {
                None => Err(Fault::Inputs),
                Some(rows) => first(rows,0,|i:usize, row:&'a T| input_result(i,row)),
            },
        }),
    }
}

fn environment<'a,T: Document<'a>>(cfg: &'a T) -> (out: Verdict<'a>)
    ensures out == environment_result(cfg),
{
    let Some(env) = cfg.field("environment") else { return Err(Fault::Object(Site::Environment)); };
    fields(env,Site::Environment)?;
    let Some(v) = env.field("inputs") else { return Ok(()); };
    let Some(rows) = v.array() else { return Err(Fault::Inputs); };
    let check = input::<T>;
    #[cfg(verus_keep_ghost)]
    let result = visit(rows,check,Ghost(|i:usize, row:&'a T| input_result(i,row)));
    #[cfg(not(verus_keep_ghost))]
    let result = visit(rows,check);
    result
}

spec fn tool_result<'a,T: Document<'a>>(i: usize, row: &T) -> Verdict<'a> {
    before(shape(row,Site::Tool(i)),match row.requirements() {
        Err(e) => Err(Fault::Requirements(i,e)),
        Ok(()) => Ok(()),
    })
}

fn tool<'a,T: Document<'a>>(i: usize, row: &'a T) -> (out: Verdict<'a>)
    ensures out == tool_result(i,row),
{
    fields(row,Site::Tool(i))?;
    match row.validate_version() {
        Err(e) => Err(Fault::Requirements(i,e)),
        Ok(()) => Ok(()),
    }
}

spec fn tools_result<'a,T: Document<'a>>(cfg: &T) -> Verdict<'a> {
    match cfg.member("tools") {
        Some(v) if v.rows() is Some =>
            first(v.rows().unwrap(),0,|i:usize, row:&'a T| tool_result(i,row)),
        _ => Err(Fault::Tools),
    }
}

fn tools<'a,T: Document<'a>>(cfg: &'a T) -> (out: Verdict<'a>)
    ensures out == tools_result(cfg),
{
    let Some(v) = cfg.field("tools") else { return Err(Fault::Tools); };
    let Some(rows) = v.array() else { return Err(Fault::Tools); };
    let check = tool::<T>;
    #[cfg(verus_keep_ghost)]
    let result = visit(rows,check,Ghost(|i:usize, row:&'a T| tool_result(i,row)));
    #[cfg(not(verus_keep_ghost))]
    let result = visit(rows,check);
    result
}

spec fn runner_result<'a,T: Document<'a>>(cfg: &T) -> Verdict<'a> {
    match cfg.member("runner") {
        None => Ok(()),
        Some(row) => before(shape(row,Site::Runner),match row.member("path") {
            Some(v) if v.text() is Some => {
                let path = v.text().unwrap();
                if paths::relative_path(path.spec_bytes()) { Ok(()) }
                else { Err(Fault::InvalidPath(path)) }
            },
            _ => Err(Fault::Path),
        }),
    }
}

fn runner<'a,T: Document<'a>>(cfg: &'a T) -> (out: Verdict<'a>)
    ensures out == runner_result(cfg),
{
    let Some(row) = cfg.field("runner") else { return Ok(()); };
    fields(row,Site::Runner)?;
    let Some(v) = row.field("path") else { return Err(Fault::Path); };
    let Some(path) = v.string() else { return Err(Fault::Path); };
    if !paths::valid_relative_path(path.as_bytes()) { return Err(Fault::InvalidPath(path)); }
    Ok(())
}

/// Admission precedes every configured tool. Registration owns the full
/// cross-document graph and the semantics of each locator.
pub(crate) closed spec fn admission<'a,T: Document<'a>>(cfg: &T) -> Verdict<'a> {
    match cfg.member("schema_version") {
        Some(v) if v.number() == Some(5u64) =>
            before(shape(cfg,Site::Root),before(runner_result(cfg),
                before(tools_result(cfg),environment_result(cfg)))),
        _ => Err(Fault::Version),
    }
}

fn admit<'a,T: Document<'a>>(cfg: &'a T) -> (out: Verdict<'a>)
    ensures out == admission(cfg),
{
    let Some(v) = cfg.field("schema_version") else { return Err(Fault::Version); };
    if !matches!(v.integer(),Some(5)) { return Err(Fault::Version); }
    fields(cfg,Site::Root)?;
    runner(cfg)?;
    tools(cfg)?;
    environment(cfg)
}

pub(crate) fn current<'a,T: Document<'a>>(config: &'a T) -> (out: Result<(), String>)
    ensures out == match admission(config) {
        Ok(()) => Ok::<(), String>(()),
        Err(e) => Err::<(), String>(T::message(e)),
    },
{
    match admit(config) {
        Ok(()) => Ok(()),
        Err(e) => Err(T::render(e)),
    }
}
}

#[cfg(not(verus_keep_ghost))]
impl<'a> KeyStream<'a> for serde_json::map::Keys<'a> {
    // verus-boundary c146b4237310fef3ca5ef405f2c44e169c8118bb95e470def2d79933960b9ea9 Bind the next borrowed name to the map's original iteration order.
    fn take_key(&mut self) -> Option<&'a str> {
        self.next().map(String::as_str)
    }
}

#[cfg(not(verus_keep_ghost))]
impl<'a> Document<'a> for Value {
    type Keys = serde_json::map::Keys<'a>;

    // verus-boundary da9b64901bcba297ca668226defef1c7ad1001c471d5789f1ee25b1c4af0e93e Borrow exactly the requested JSON member without treating null as absent.
    fn field(&'a self, key: &str) -> Option<&'a Self> {
        self.get(key)
    }

    // verus-boundary f95e2f284a8a44492371080cf340abb1be8303750f9cdcf37e6eb2147454afc8 Borrow a JSON object iterator without copying or sorting keys.
    fn keys(&'a self) -> Option<Self::Keys> {
        self.as_object().map(serde_json::Map::keys)
    }

    // verus-boundary 503d8ec91a744c736daa7461b4d03999b570ed1868a0e9661e4fccbf8175bc11 Borrow the JSON array in its original order.
    fn array(&'a self) -> Option<&'a [Self]> {
        self.as_array().map(Vec::as_slice)
    }

    // verus-boundary 68297e8471bdd959d48d062367becdca36b8e64fbb588bb5cef964b278c15b7a Project the unsigned JSON integer without parsing floats or strings.
    fn integer(&self) -> Option<u64> {
        self.as_u64()
    }

    // verus-boundary 8ea2be3193c86d0007d7a11c60216a2d1be548ac148017ea05fcc132a34508d9 Borrow a JSON string without conversion.
    fn string(&'a self) -> Option<&'a str> {
        self.as_str()
    }

    // verus-boundary 43ebf00c0a02c5d05550da3775a1fac18fc94e18ff9a30179d233ef7dc2600f7 Pass the original tool row to the shared version declaration validator.
    fn validate_version(&self) -> Result<(), String> {
        tool_version::validate(self)
    }

    // verus-boundary b3fd8de1a23806d9173d7ca49b277b643be824c3661056b6c1858bb6c08017f8 Render the first typed failure with its original key, index or version diagnostic.
    fn render(fault: Fault<'a>) -> String {
        match fault {
            Fault::Version => "schema_version: migrate active config to v5".into(),
            Fault::Object(site) => format!("{site}: expected object"),
            Fault::Unknown(site, key) => format!("{site}.{key}: unexpected field in v5"),
            Fault::Path => "runner.path".into(),
            Fault::InvalidPath(path) => format!("invalid relative path: {path:?}"),
            Fault::Tools => "tools: expected array".into(),
            Fault::Requirements(i, error) => format!("tools[{i}]: {error}"),
            Fault::Inputs => "environment.inputs: expected array".into(),
            Fault::Links => "alias.links".into(),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl std::fmt::Display for Site {
    // verus-boundary 4e7d9f119564bd8577e8706d63319991a7b881fcc642cb9e72c6da25d9019bf8 Format only the location selected by the verified admission check.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Root => f.write_str("$"),
            Self::Runner => f.write_str("runner"),
            Self::Tool(i) => write!(f, "tools[{i}]"),
            Self::Environment => f.write_str("environment"),
            Self::Input(i) => write!(f, "environment.inputs[{i}]"),
            Self::Sysroot(i) => write!(f, "environment.inputs[{i}].relative_to_sysroot"),
            Self::Alias(i, name) => write!(f, "environment.inputs[{i}].{name}"),
            Self::Link(i, name, j) => write!(f, "environment.inputs[{i}].{name}.links[{j}]"),
        }
    }
}

/// A direct policy keeps its original semantics. A selector has one level only;
/// all paths are host declarations, and unsupported platforms have no fallback.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 2f84cc8fd9c797d1a19b84e8e5ac89cd75b00094adcc69ac6b203cbc468c1840 Pass the native read result to checked_value and borrow the selected path and JSON for validate_local.
pub(crate) fn load(
    root: &Path,
    path: &str,
) -> Result<(String, Vec<u8>, Value, Option<Selection>), String> {
    crate::verified_git_binding::checked_value(read_local(root, path), |resolved| {
        validate_local(path, &resolved.0, &resolved.2)
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 32feea1b2e146b2c08c2fd5d510a10bba7fa36014f222273a69f9ad39b174aec Supply filesystem reads with symlink checks, OS diagnostics and the native selector resolver to resolve_local.
pub(crate) fn read_local(
    root: &Path,
    path: &str,
) -> Result<(String, Vec<u8>, Value, Option<Selection>), String> {
    let read =
        |target: &str| fs::read(no_symlink_parents(root, target)?).map_err(|e| e.to_string());
    crate::verified_git_binding::resolve_local(path, read(path), |entry, bytes| {
        resolve(entry, bytes, read)
    })
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary ca79fe51cc870f74527dc873d3eced5185449c7c45d68b602d2807744c2b894c Project the JSON schema and initial profile name and supply current as the native policy validator to admit_local_profile.
pub(crate) fn validate_local(path: &str, selected: &str, cfg: &Value) -> Result<(), String> {
    crate::verified_git_binding::admit_local_profile(
        path,
        selected,
        cfg["schema"].as_str(),
        crate::initial::PROFILE,
        || current(cfg),
    )
}

/// Resolve a selector from bytes belonging to a fixed endpoint.  The reader
/// supplied by the caller is the only way to acquire the selected target, so
/// historical endpoints cannot accidentally use the candidate working tree.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 8d20ca69282145a4e6ee05d897450afbe8ab36a04bce5441134e8dac90158fe4 Supply the original document and caller-owned reader to resolve_target without a request binding.
pub(crate) fn resolve(
    path: &str,
    bytes: Vec<u8>,
    read: impl FnMut(&str) -> Result<Vec<u8>, String>,
) -> Result<(String, Vec<u8>, Value, Option<Selection>), String> {
    resolve_target(path, bytes, None, read)
}

/// A request-bound reader fixes the policy path, while an immutable endpoint
/// supplies that path's original executable declaration as data. Only opening
/// the candidate's execution binding reads the current executable bytes.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 6ab54eac571a4fe60e07dd9aee3ef15d23881df2a60da01a92425dce71206488 Supply serde_json projections, map iterator and length, OS platform, reader, digest and JSON insertion to the verified document, platform, policy and delivery steps.
pub(crate) fn resolve_target(
    path: &str,
    bytes: Vec<u8>,
    target: Option<RegistryTarget<'_>>,
    read: impl FnMut(&str) -> Result<Vec<u8>, String>,
) -> Result<(String, Vec<u8>, Value, Option<Selection>), String> {
    use crate::verified_git_binding::{
        admit_selector_object, admit_selector_platforms, select_git_target,
        unit::{
            bound_policy, check_paths, check_platforms, delivery, platform_paths, read_policy,
            resolve_document, select_host, validate_policy,
        },
    };

    let config = json(&bytes)?;
    let schema = config_schema(&config);
    resolve_document(
        path,
        bytes,
        config,
        schema,
        |path, bytes, config, identities, v3| {
            let object = config.as_object();
            admit_selector_object(
                object.map(|map| map.len()),
                object.is_some_and(|map| map.contains_key("platforms")),
            )?;
            host_path(path, None)?;
            let platforms = admit_selector_platforms(
                config["platforms"].as_object().map(|map| (map, map.len())),
            )?;
            check_platforms(platforms.iter(), platforms.len(), |mut iter| {
                let result = iter
                    .next()
                    .ok_or_else(|| "Git config selector platform missing".to_string())
                    .and_then(|(name, host)| {
                        let paths = platform_paths(
                            name,
                            name.trim(),
                            host.as_str(),
                            identities,
                            v3,
                            |version3| identity_targets(host, version3),
                        )?;
                        check_paths(path, &paths).map_err(render_selector_path_error)
                    });
                (iter, result)
            })?;

            let local = format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH);
            let (platform, host) = select_host(&local, target.and_then(|t| t.platform), |name| {
                platforms.get(name)
            })?;
            let policy = bound_policy(
                platform,
                identities,
                v3,
                host.as_str(),
                host["program"].as_str(),
                target.map(|t| t.path),
                |bound| {
                    // identity_targets has already checked the rows for this platform.
                    let rows = host["configurations"].as_array()?;
                    let index = select_git_target(&JsonTargetRows(rows), None, Some(bound))?;
                    let row = &rows[index];
                    Some((row["sha256"].as_str()?, row["registry_path"].as_str()))
                },
            )?;
            let (selected_bytes, selected_config) =
                read_policy(policy.path, read, |data| json(data))?;
            validate_policy(
                selected_config["schema_version"].as_u64(),
                selected_config.get("schema").is_some(),
                policy.binding,
                |program, hash| {
                    use crate::facts_inputs::JsonBindingReferences;
                    let tools = &selected_config["tools"];
                    let inputs = &selected_config["environment"]["inputs"];
                    let (tool, input) = crate::verified_git_binding::historical_rows(
                        selected_config["facts_git"]["tool"].as_str(),
                        tools.as_array().map(|v| JsonBindingReferences(v)).as_ref(),
                        selected_config["facts_git"]["input"].as_str(),
                        inputs.as_array().map(|v| JsonBindingReferences(v)).as_ref(),
                    )?;
                    let tool = &tools[tool];
                    let input = &inputs[input];
                    admit_selector_binding(
                        program,
                        hash,
                        tool["program"].as_str(),
                        Some((input["location"].as_str(), input["sha256"].as_str())),
                    )?;
                    Ok(())
                },
            )?;
            let observation = value!({"schema":"chrono-git-config-selection/v1",
            "path":path,"sha256":sha256(&bytes),"platform":platform,"config_path":policy.path});
            Ok(delivery(
                path,
                bytes,
                policy.path,
                policy.registry,
                selected_bytes,
                selected_config,
                observation,
                |mut value, key, registry_path| {
                    value[key] = value!(registry_path);
                    value
                },
            ))
        },
    )
}

/// Resolve a selector using an already captured registry value map.  This is
/// used by registration consumers after the fixed snapshot has been built and
/// verifies that the real selected target value is present under its own path.
#[cfg(not(verus_keep_ghost))]
// verus-boundary ef229d71ef19eb543472a6fe3e52cb035c3ac24c1ce161aa133d3840d72dbc1e Forward captured JSON with no supplied source selection to identity_for_selection.
pub fn identity(
    values: &std::collections::BTreeMap<String, Value>,
    path: &str,
) -> Result<Identity, String> {
    identity_for_selection(values, path, None)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 04241b2be15bacadc0077feabd43603eeb169c0ccbc2f2bfc9e211d60a63e8d6 Supply map lookups, JSON equality, native platform and resolve_target to captured_route and reconstruct_identity. Only present selectors can invoke either callback.
pub(crate) fn identity_for_selection(
    values: &std::collections::BTreeMap<String, Value>,
    path: &str,
    source: Option<&Value>,
) -> Result<Identity, String> {
    use crate::verified_git_binding::unit::{captured_route, reconstruct_identity};

    let entry = values.get(path);
    let local = format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH);
    let route = captured_route(
        path,
        entry.map(config_schema),
        source.map(|item| item["platform"].as_str()),
        &local,
        |platform, version3| {
            let host = &entry.unwrap()["platforms"][platform];
            let targets = identity_targets(host, version3)?;
            Ok(crate::verified_git_binding::select_captured_target(
                &targets,
                &CapturedRegistry(values),
            )?)
        },
    );
    let id = reconstruct_identity(
        path,
        route,
        source,
        |target| {
            let bytes = serde_json::to_vec(entry.unwrap()).map_err(|e| e.to_string())?;
            let (effective, _, _, selection) = resolve_target(path, bytes, target, |selected| {
                let value = values
                    .get(selected)
                    .ok_or_else(|| format!("missing selected configuration target {selected}"))?;
                serde_json::to_vec(value).map_err(|e| e.to_string())
            })?;
            // Re-encoding cannot recover the digest of the original JSON bytes.
            Ok((
                effective,
                selection.map(|s| registry_selection_observation(s.observation)),
            ))
        },
        |observed, original| observed == original,
    )?;
    Ok(Identity {
        entry_path: id.entry_path,
        effective_path: id.effective_path,
        selection: id.selection,
    })
}

/// Bind the source job's selection to the original candidate before using its
/// declared registry path to select historical data.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 74706f20f7cbd8ae63f6743d6fa6dc883345642b243266f976a4dafde49f0283 Supply parsed JSON, the selector byte digest and validated unique rows to unit_binding, resolve_unit_target and select_git_target.
pub(crate) fn unit_target<'a>(
    entry: &str,
    selector_bytes: &[u8],
    selection: &'a Value,
    binding: &'a Value,
) -> Result<RegistryTarget<'a>, String> {
    use crate::verified_git_binding::{
        select_git_target,
        unit::{UnitSelector, resolve_unit_target, unit_binding},
    };

    let config = json(selector_bytes)?;
    let unit = unit_binding(
        selection["platform"].as_str(),
        binding["sha256"].as_str(),
        selection["config_path"].as_str(),
        binding["program"].as_str(),
    )?;
    let host = &config["platforms"][unit.platform];
    let selector = UnitSelector {
        schema: config_schema(&config),
        entry,
        digest: &sha256(selector_bytes),
        observed_schema: selection["schema"].as_str(),
        observed_entry: selection["path"].as_str(),
        observed_digest: selection["sha256"].as_str(),
        platform_path: host.as_str(),
        platform_program: host["program"].as_str(),
    };
    resolve_unit_target(
        unit,
        selector,
        selection.get("registry_path").map(Value::as_str),
        |digest, version3| {
            // identity_targets already rejects duplicate digests and malformed rows.
            identity_targets(host, version3)?;
            let rows = host["configurations"].as_array().unwrap();
            Ok(
                select_git_target(&JsonTargetRows(rows), Some(digest), None).map(|index| {
                    let row = &rows[index];
                    (row["path"].as_str().unwrap(), row["registry_path"].as_str())
                }),
            )
        },
    )
}

#[cfg(not(verus_keep_ghost))]
struct CapturedRegistry<'a>(&'a std::collections::BTreeMap<String, Value>);

#[cfg(not(verus_keep_ghost))]
impl crate::verified_git_binding::RegistryMembership for CapturedRegistry<'_> {
    // verus-boundary 45bc8390bd071ba27e5edd20667270e5cc856b592e94de6ab52264e48f7f310b Use BTreeMap key membership in the captured JSON documents for select_captured_target.
    fn contains_path(&self, path: &str) -> bool {
        self.0.contains_key(path)
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 20a1106e9d579ba5a9c01b7bb11d48be7cf61265fe2637e9137eb8cec6b860b9 Project one JSON object and its array, platform path classification and two fresh sets into checked_targets. Render native relative path errors.
fn identity_targets(host: &Value, version3: bool) -> Result<Vec<&str>, String> {
    let program = host["program"].as_str();
    let rows = host["configurations"]
        .as_array()
        .map(|rows| JsonSelectorRows(rows));
    crate::verified_git_binding::checked_targets(
        host.as_object().map(|object| object.len()),
        host.get("program").is_some(),
        host.get("configurations").is_some(),
        program,
        program.is_some_and(|path| Path::new(path).is_absolute()),
        rows.as_ref(),
        version3,
        &mut SeenSelectorText::default(),
        &mut SeenSelectorText::default(),
    )
    .map_err(render_selector_path_error)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 9fbab6f1578ceee32d6e4d6403036a40c48ae1d69be1e270612d7343650fbc2b Forward the path and optional entry to admit_complete_selector_host_path and use the native error renderer.
fn host_path(path: &str, entry: Option<&str>) -> Result<(), String> {
    crate::verified_git_binding::admit_complete_selector_host_path(path, entry)
        .map_err(render_selector_path_error)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 44add91678fe5002f93a3e051f1afe90f9c948589f289612f988f8a6dd4e7704 Use Rust debug escaping for an invalid relative path only when SelectorPathError::render requests it.
fn render_selector_path_error(error: crate::verified_git_binding::SelectorPathError<'_>) -> String {
    error.render(|invalid| format!("invalid relative path: {invalid:?}"))
}

#[cfg(not(verus_keep_ghost))]
struct JsonSelectorRows<'a>(&'a [Value]);

#[cfg(not(verus_keep_ghost))]
impl<'a> crate::verified_git_binding::SelectorRows<'a> for JsonSelectorRows<'a> {
    // verus-boundary 88025b3ff8352f2dd17e9fdd83d25dd2e27240a3533e98e72fb882771e6654c6 Supply the JSON array length for the nonempty check and ordered identity walk.
    fn len(&self) -> usize {
        self.0.len()
    }

    // verus-boundary 3d1777cc99699505f44b1bc625c5dfde1b5973a04d14d5e6e6e1a6c2047f7297 Read the exact JSON row, preserving field count, key presence and optional strings for admit_identity_row.
    fn row(&self, index: usize) -> crate::verified_git_binding::SelectorRow<'a> {
        let row = &self.0[index];
        crate::verified_git_binding::SelectorRow {
            fields: row.as_object().map(|map| map.len()),
            digest: row["sha256"].as_str(),
            path_present: row.get("path").is_some(),
            path: row["path"].as_str(),
            registry_path_present: row.get("registry_path").is_some(),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl<'a> crate::verified_git_binding::SelectorRegistryRows<'a> for JsonSelectorRows<'a> {
    // verus-boundary 88025b3ff8352f2dd17e9fdd83d25dd2e27240a3533e98e72fb882771e6654c6 Use the same JSON array length for the v3 registry pass.
    fn len(&self) -> usize {
        self.0.len()
    }

    // verus-boundary 15ba433b21e9adb907da1b6a0db16bdb5087f2a75a6d8f7e76ed01923fc2ead0 Read only the registry_path string at the index requested by validate_identity_registry_paths.
    fn registry_path(&self, index: usize) -> Option<&'a str> {
        self.0[index]["registry_path"].as_str()
    }
}

#[cfg(not(verus_keep_ghost))]
struct JsonTargetRows<'a>(&'a [Value]);

#[cfg(not(verus_keep_ghost))]
impl crate::verified_git_binding::GitTargetRows for JsonTargetRows<'_> {
    // verus-boundary 88025b3ff8352f2dd17e9fdd83d25dd2e27240a3533e98e72fb882771e6654c6 Borrow the length of the validated JSON configuration array for select_git_target.
    fn len(&self) -> usize {
        self.0.len()
    }

    // verus-boundary 297cc4611a7dda8071fbb5c6eb6535885209eff128f23b4134cce3a2b3cb4045 Read the requested digest or path string at the original index supplied by find_target.
    fn text(
        &self,
        index: usize,
        field: &crate::verified_git_binding::GitTargetField,
    ) -> Option<&str> {
        use crate::verified_git_binding::GitTargetField;

        let key = match field {
            GitTargetField::Digest => "sha256",
            GitTargetField::Path => "path",
        };
        self.0[index][key].as_str()
    }
}

#[derive(Default)]
#[cfg(not(verus_keep_ghost))]
pub(crate) struct SeenSelectorText<'a>(std::collections::BTreeSet<&'a str>);

#[cfg(not(verus_keep_ghost))]
impl<'a> crate::verified_git_binding::SelectorSeen<'a> for SeenSelectorText<'a> {
    // verus-boundary 1d96cde7ec3712db0034ae98ac83062e62d98541a40ab5b41308dc6c6f902f80 Use standard BTreeSet insertion and its original freshness result for complete borrowed strings.
    fn record(&mut self, text: &'a str) -> bool {
        self.0.insert(text)
    }
}
