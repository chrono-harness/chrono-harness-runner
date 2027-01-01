//! Fixed check acquisition using registered producer actions and the existing transport.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(verus_keep_ghost)]
use super::identifiers;
#[cfg(verus_keep_ghost)]
use super::prepared_artifacts::{Original, originals_in_upload, upload_contains};
#[cfg(verus_keep_ghost)]
use super::units;
#[cfg(not(verus_keep_ghost))]
use crate::verified_identifiers as identifiers;

verus! {
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, Serialize, Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct Action {
    pub operation: String,
    pub tool: String,
    pub argv: Vec<String>,
}

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, Serialize, Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct Inputs {
    #[cfg_attr(not(verus_keep_ghost), serde(default, skip_serializing_if = "Vec::is_empty"))]
    pub inherit_environment: Vec<String>,
    pub local: Action,
    #[cfg_attr(not(verus_keep_ghost), serde(default, skip_serializing_if = "Option::is_none"))]
    pub ci: Option<Action>,
}

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, Serialize, Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
pub struct Canonical {
    pub operation: String,
    pub argv: Vec<String>,
    pub profile: String,
    #[cfg_attr(not(verus_keep_ghost), serde(default, skip_serializing_if = "Option::is_none"))]
    pub initial_profile: Option<String>,
    pub inputs: Inputs,
    #[cfg_attr(not(verus_keep_ghost), serde(default, skip_serializing_if = "Option::is_none"))]
    pub participation: Option<Action>,
}

pub open spec fn command_matches(c: &Canonical, runner: Option<&str>) -> bool {
    c.operation@ == "validate.delta"@ && runner is Some && c.argv@.len() == 2
        && c.argv@[0]@ == runner.unwrap()@ && c.argv@[1]@ == "check"@
}

fn declaration_command(c: &Canonical, runner: Option<&str>) -> (out: Result<(), String>)
    ensures if c.operation@ == "validate.delta"@ && runner is None {
        out is Err && out->Err_0@ == "runner path missing"@
    } else if command_matches(c, runner) { out == Ok::<(), String>(()) }
    else { out is Err && out->Err_0@ == "short canonical_check must declare runner check"@ },
{
    if identifiers::equal_text(c.operation.as_str(), "validate.delta") {
        let Some(runner) = runner else { return Err("runner path missing".to_string()); };
        if c.argv.len() == 2 && identifiers::equal_text(c.argv[0].as_str(), runner)
            && identifiers::equal_text(c.argv[1].as_str(), "check") {
            return Ok(());
        }
    }
    Err("short canonical_check must declare runner check".to_string())
}

pub open spec fn host_profile(path: &String) -> bool {
    let bytes = vstd::utf8::encode_utf8(path@);
    units::byte_prefix(bytes, ".chrono-harness/".spec_bytes())
        && !units::byte_prefix(bytes, ".chrono-harness/state/".spec_bytes())
}

fn host_profile_path(path: &String) -> (valid: bool)
    ensures valid == host_profile(path),
{
    let path = path.as_str();
    units::literal_prefix(path.as_bytes(), ".chrono-harness/".as_bytes())
        && !units::literal_prefix(path.as_bytes(), ".chrono-harness/state/".as_bytes())
}

fn preparation_artifact(path: Option<&str>, untracked: bool) -> (owns: bool)
    ensures owns == (untracked && match path {
        None => false,
        Some(path) => units::byte_prefix(".chrono-harness/state/preparation/".spec_bytes(), path.spec_bytes())
            || units::state_prefix(path),
    }),
{
    if !untracked { return false; }
    let Some(path) = path else { return false; };
    units::literal_prefix(".chrono-harness/state/preparation/".as_bytes(), path.as_bytes())
        || units::literal_prefix(path.as_bytes(), ".chrono-harness/state/".as_bytes())
}

pub open spec fn next_action(action: &Action, local: Option<&Action>, ci: Option<&Action>) -> bool {
    (local is Some ==> local.unwrap().operation@ != action.operation@)
        && (ci is Some ==> ci.unwrap().operation@ != action.operation@)
        && action.operation@.len() > 0 && action.tool@.len() > 0 && action.argv@.len() > 0
        && forall|i: int| 0 <= i < action.argv@.len()
            ==> no_nul(vstd::utf8::encode_utf8((#[trigger] action.argv@[i])@))
}

pub open spec fn no_nul(bytes: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < bytes.len() ==> #[trigger] bytes[i] != 0u8
}

fn action_contains_no_nul(bytes: &[u8]) -> (ok: bool)
    ensures ok == no_nul(bytes@),
{
    let mut i = 0;
    while i < bytes.len()
        invariant i <= bytes.len(), forall|j: int| 0 <= j < i ==> #[trigger] bytes@[j] != 0u8,
        decreases bytes.len() - i,
    {
        if bytes[i] == 0 { return false; }
        i += 1;
    }
    true
}

fn check_action(action: &Action, local: Option<&Action>, ci: Option<&Action>) -> (ok: bool)
    ensures ok == next_action(action, local, ci),
{
    if let Some(local) = local {
        if identifiers::equal_text(action.operation.as_str(), local.operation.as_str()) {
            return false;
        }
    }
    if let Some(ci) = ci {
        if identifiers::equal_text(action.operation.as_str(), ci.operation.as_str()) {
            return false;
        }
    }
    if action.operation.is_empty() || action.tool.is_empty() || action.argv.is_empty() {
        return false;
    }
    let mut i = 0;
    while i < action.argv.len()
        invariant i <= action.argv.len(),
            forall|k: int| 0 <= k < i
                ==> no_nul(vstd::utf8::encode_utf8((#[trigger] action.argv@[k])@)),
        decreases action.argv.len() - i,
    {
        let arg = action.argv[i].as_str();
        if !action_contains_no_nul(arg.as_bytes()) { return false; }
        i += 1;
    }
    true
}

#[verifier::prophetic]
pub open spec fn action_result<'a, Tool: Fn(&'a String) -> Result<(), String>>(
    action: &'a Action, local: Option<&Action>, ci: Option<&Action>, tool: Tool,
    out: Result<(), String>,
) -> bool {
    if next_action(action, local, ci) { tool.ensures((&action.tool,), out) }
    else { out is Err && out->Err_0@ == "invalid check input action"@ }
}

fn admit_action<'a, Tool: Fn(&'a String) -> Result<(), String>>(
    action: &'a Action, local: Option<&Action>, ci: Option<&Action>, tool: &Tool,
) -> (out: Result<(), String>)
    requires next_action(action, local, ci) ==> tool.requires((&action.tool,)),
    ensures action_result(action, local, ci, *tool, out),
{
    if !check_action(action, local, ci) { return Err("invalid check input action".to_string()); }
    tool(&action.tool)
}

#[verifier::prophetic]
pub open spec fn declaration_actions<'a, Tool: Fn(&'a String) -> Result<(), String>>(
    c: &'a Canonical, tool: Tool, out: Result<(), String>,
) -> bool {
    let local = &c.inputs.local;
    let ci = match &c.inputs.ci { Some(action) => Some(action), None => None };
    let participation = match &c.participation { Some(action) => Some(action), None => None };
    (out is Err && action_result(local, None, None, tool, out))
        || (action_result(local, None, None, tool, Ok(()))
            && ((ci is Some && out is Err && action_result(ci.unwrap(), Some(local), None, tool, out))
                || ((ci is None || action_result(ci.unwrap(), Some(local), None, tool, Ok(())))
                    && match participation {
                        None => out == Ok::<(), String>(()),
                        Some(action) => action_result(action, Some(local), ci, tool, out),
                    })))
}

#[verifier::prophetic]
pub open spec fn declaration_policy<'a, Relative, Source, Artifacts>(
    c: &'a Canonical, relative: Relative, source: Source, artifacts: Artifacts, out: Result<(), String>,
) -> bool
    where Relative: Fn(&'a String) -> Result<(), String>,
        Source: FnOnce(&'a Inputs) -> Result<(bool, bool), String>,
        Artifacts: FnOnce() -> Result<bool, String>,
{
    let p = &c.profile;
    let first = |r: Result<(), String>| relative.ensures((p,), r);
    (out is Err && first(out))
        || (first(Ok(())) && (if !host_profile(p) {
            out is Err && out->Err_0@ == "short profile must be a host policy"@
        } else {
            let initial = match &c.initial_profile { Some(p) => Some(p), None => None };
            let initial_ok = |i: &String| relative.ensures((i,), Ok(()))
                && host_profile(i) && i@ != c.profile@;
            (initial is Some && out is Err && (relative.ensures((initial.unwrap(),), out)
                || (relative.ensures((initial.unwrap(),), Ok(()))
                    && (!host_profile(initial.unwrap()) || initial.unwrap()@ == c.profile@)
                    && out->Err_0@ == "initial profile must be a separate host policy"@)))
            || ((initial is None || initial_ok(initial.unwrap()))
                && exists|seen: Result<(bool, bool), String>|
                    #[trigger] source.ensures((&c.inputs,), seen) && match seen {
                        Err(e) => out == Err::<(), String>(e),
                        Ok((inherited, fixed)) => if !inherited || fixed {
                            out is Err && out->Err_0@ == "short check must inherit CHRONO_CHECK_SOURCE without a fixed override"@
                        } else {
                            exists|owned: Result<bool, String>| #[trigger] artifacts.ensures((), owned)
                                && match owned {
                                    Err(e) => out == Err::<(), String>(e),
                                    Ok(true) => out == Ok::<(), String>(()),
                                    Ok(false) => out is Err && out->Err_0@ == "short preparation lacks declared artifact ownership"@,
                                }
                        },
                    })
        }))
}

fn admit_declaration_policy<'a, Relative, Source, Artifacts>(
    c: &'a Canonical, relative: Relative, source: Source, artifacts: Artifacts,
) -> (out: Result<(), String>)
    where Relative: Fn(&'a String) -> Result<(), String>,
        Source: FnOnce(&'a Inputs) -> Result<(bool, bool), String>,
        Artifacts: FnOnce() -> Result<bool, String>,
    requires forall|p: &'a String| relative.requires((p,)),
        source.requires((&c.inputs,)), artifacts.requires(()),
    ensures declaration_policy(c, relative, source, artifacts, out),
{
    let profile = &c.profile;
    relative(profile)?;
    if !host_profile_path(profile) { return Err("short profile must be a host policy".to_string()); }
    if let Some(initial) = &c.initial_profile {
        relative(initial)?;
        if !host_profile_path(initial) || identifiers::equal_text(initial.as_str(), profile.as_str()) {
            return Err("initial profile must be a separate host policy".to_string());
        }
    }
    let observed = source(&c.inputs);
    assert(source.ensures((&c.inputs,), observed));
    let (inherited, fixed) = observed?;
    if !inherited || fixed {
        return Err("short check must inherit CHRONO_CHECK_SOURCE without a fixed override".to_string());
    }
    let owned = artifacts();
    assert(artifacts.ensures((), owned));
    if !owned? { return Err("short preparation lacks declared artifact ownership".to_string()); }
    Ok(())
}

/// Check one declaration before any consumer can use its producer actions.
pub fn admit_declaration<'a, Relative, Source, Artifacts, Tool>(
    c: &'a Canonical, runner: Option<&str>, relative: Relative, source: Source, artifacts: Artifacts, tool: Tool,
) -> (out: Result<(), String>)
    where Relative: Fn(&'a String) -> Result<(), String>,
        Source: FnOnce(&'a Inputs) -> Result<(bool, bool), String>,
        Artifacts: FnOnce() -> Result<bool, String>,
        Tool: Fn(&'a String) -> Result<(), String>,
    requires command_matches(c, runner) ==> (
        (forall|p: &'a String| relative.requires((p,)))
        && source.requires((&c.inputs,)) && artifacts.requires(())
        && (forall|p: &'a String| tool.requires((p,)))),
    ensures if !command_matches(c, runner) {
        out is Err && out->Err_0@ == if c.operation@ == "validate.delta"@ && runner is None {
            "runner path missing"@
        } else { "short canonical_check must declare runner check"@ }
    } else {
        (out is Err && declaration_policy(c, relative, source, artifacts, out))
            || (declaration_policy(c, relative, source, artifacts, Ok(())) && declaration_actions(c, tool, out))
    },
{
    declaration_command(c, runner)?;
    admit_declaration_policy(c, relative, source, artifacts)?;
    let local = &c.inputs.local;
    admit_action(local, None, None, &tool)?;
    let ci = c.inputs.ci.as_ref();
    if let Some(action) = ci { admit_action(action, Some(local), None, &tool)?; }
    if let Some(action) = &c.participation { return admit_action(action, Some(local), ci, &tool); }
    Ok(())
}

fn inventory_profile(schema: Option<&str>) -> (scoped: bool)
    ensures scoped == (schema is Some && schema.unwrap()@ == units::PROFILE@),
{
    match schema { Some(schema) => identifiers::equal_text(schema, units::PROFILE), None => false }
}

fn scoped_inventory_policy(
    units: usize, facts: Option<&str>, registration: Option<&str>, host: &str,
) -> (out: Result<(), String>)
    ensures if units > 0 && facts is Some && facts.unwrap()@ == host@
        && registration is Some && registration.unwrap()@ == host@ {
        out == Ok::<(), String>(())
    } else { out is Err && out->Err_0@ == "scoped inventory requires nonempty units and matching host bindings"@ },
{
    if units != 0
        && match facts { Some(facts) => identifiers::equal_text(facts, host), None => false }
        && match registration { Some(registration) => identifiers::equal_text(registration, host), None => false }
    {
        Ok(())
    } else {
        Err("scoped inventory requires nonempty units and matching host bindings".to_string())
    }
}

fn standalone_inventory_policy(declared_host: &str, host: &str) -> (out: Result<(), String>)
    ensures if declared_host@ == host@ { out == Ok::<(), String>(()) }
        else { out is Err && out->Err_0@ == "initial profile host binding mismatch"@ },
{
    if identifiers::equal_text(declared_host, host) { Ok(()) }
    else { Err("initial profile host binding mismatch".to_string()) }
}

fn validate_inventory<'a, V, Scoped, Standalone>(
    scoped: bool, document: V, host: &'a str, check_scoped: Scoped, check_standalone: Standalone,
) -> (out: Result<(), String>)
    where Scoped: FnOnce(V, &'a str) -> Result<(), String>,
        Standalone: FnOnce(V, &'a str) -> Result<(), String>,
    requires scoped ==> check_scoped.requires((document, host)),
        !scoped ==> check_standalone.requires((document, host)),
    ensures if scoped { check_scoped.ensures((document, host), out) }
        else { check_standalone.ensures((document, host), out) },
{
    if scoped { check_scoped(document, host) } else { check_standalone(document, host) }
}

/// Choose the explicit binding or the existing unit profile from the request.
pub fn admit_initial_inventory<'a, R: ?Sized, Select, Bound, Existing>(
    root: &'a R, host: &'a str, regular: &'a str, explicit: bool,
    select: Select, bound: Bound, load_existing: Existing,
) -> (out: Result<(), String>)
    where Select: FnOnce() -> Result<&'a str, String>,
        Bound: FnOnce(&'a R, &'a str, &'a str) -> Result<(), String>,
        Existing: FnOnce(&'a R, &'a str) -> Result<(String, usize), String>,
    requires explicit ==> select.requires(()),
        forall|p: &'a str| explicit && #[trigger] select.ensures((), Ok::<&str, String>(p))
            ==> bound.requires((root, p, host)),
        !explicit ==> load_existing.requires((root, regular)),
    ensures if explicit {
        (out is Err && select.ensures((), Err::<&str, String>(out->Err_0)))
            || exists|p: &'a str| #[trigger] select.ensures((), Ok::<&str, String>(p))
                && bound.ensures((root, p, host), out)
    } else {
        exists|seen: Result<(String, usize), String>| #[trigger] load_existing.ensures((root, regular), seen)
            && match seen {
                Err(e) => out == Err::<(), String>(e),
                Ok((schema, count)) => if schema@ == units::PROFILE@ && count > 0 {
                    out == Ok::<(), String>(())
                } else { out is Err && out->Err_0@ == "initial profile binding missing"@ },
            }
    },
{
    if explicit {
        let profile = select();
        assert(select.ensures((), profile));
        return bound(root, profile?, host);
    }
    let seen = load_existing(root, regular);
    assert(load_existing.ensures((root, regular), seen));
    let (schema, count) = seen?;
    if !inventory_profile(Some(schema.as_str())) || count == 0 {
        return Err("initial profile binding missing".to_string());
    }
    Ok(())
}

pub fn admit_input_profile<'a, Read, Inventory>(
    profile: Option<(&'a str, &'a str)>, read: Read, inventory: Inventory,
) -> (out: Result<(), String>)
    where Read: FnOnce(&'a str) -> Result<String, String>,
        Inventory: FnOnce(&'a str) -> Result<(), String>,
    requires profile is Some ==> read.requires((profile.unwrap().0,)),
        forall|digest: String| profile is Some
            && #[trigger] read.ensures((profile.unwrap().0,), Ok::<String, String>(digest))
            && digest@ == profile.unwrap().1@ ==> inventory.requires((profile.unwrap().0,)),
    ensures match profile {
        None => out == Ok::<(), String>(()),
        Some((path, expected)) => exists|seen: Result<String, String>|
            #[trigger] read.ensures((path,), seen) && match seen {
                Err(e) => out == Err::<(), String>(e),
                Ok(digest) => if digest@ == expected@ { inventory.ensures((path,), out) }
                    else { out is Err && out->Err_0@ == "initial profile identity drift"@ },
            },
    },
{
    let Some((path, expected)) = profile else { return Ok(()); };
    let seen = read(path);
    assert(read.ensures((path,), seen));
    let digest = seen?;
    if !identifiers::equal_text(digest.as_str(), expected) {
        return Err("initial profile identity drift".to_string());
    }
    inventory(path)
}

fn request_artifact(directory: &str, path: Option<&str>, untracked: bool) -> (owns: bool)
    ensures owns == (untracked && match path {
        None => false,
        Some(path) => units::byte_prefix(directory.spec_bytes(), path.spec_bytes()),
    }),
{
    if !untracked { return false; }
    let Some(path) = path else { return false; };
    units::literal_prefix(directory.as_bytes(), path.as_bytes())
}

/// The optional initial inventory must pass before the selected retention
/// directory, the producer/upload contract and the requested unit.
pub fn finish_input_policy<'a, A, Owner, Compare, Unit>(
    initial: Result<(), String>, owned: Owner, actual: &'a A, requested: &'a A,
    same_artifacts: Compare, unit: Option<&'a str>, validate_unit: Unit,
) -> (out: Result<(), String>)
    where Owner: FnOnce() -> Result<bool, String>, Compare: FnOnce(&'a A, &'a A) -> bool,
        Unit: FnOnce(&'a str) -> Result<(), String>,
    requires initial is Ok ==> owned.requires(()),
        initial is Ok && owned.ensures((), Ok::<bool, String>(true))
            ==> same_artifacts.requires((actual, requested)),
        initial is Ok && owned.ensures((), Ok::<bool, String>(true))
            && same_artifacts.ensures((actual, requested), true) && unit is Some
            ==> validate_unit.requires((unit.unwrap(),)),
    ensures match initial {
        Err(e) => out == Err::<(), String>(e),
        Ok(()) => exists|owner: Result<bool, String>| #[trigger] owned.ensures((), owner) && match owner {
            Err(e) => out == Err::<(), String>(e),
            Ok(false) => out is Err && out->Err_0@ == "short retention directory lacks declared artifact ownership"@,
            Ok(true) => exists|same: bool| #[trigger] same_artifacts.ensures((actual, requested), same)
                && if !same { out is Err && out->Err_0@ == "check input producer/upload contract mismatch"@ }
                    else { match unit {
                        None => out == Ok::<(), String>(()),
                        Some(unit) => validate_unit.ensures((unit,), out),
                    } },
        },
    },
{
    initial?;
    let owner = owned();
    assert(owned.ensures((), owner));
    if !owner? { return Err("short retention directory lacks declared artifact ownership".to_string()); }
    let same = same_artifacts(actual, requested);
    assert(same_artifacts.ensures((actual, requested), same));
    if !same { return Err("check input producer/upload contract mismatch".to_string()); }
    if let Some(unit) = unit { validate_unit(unit) } else { Ok(()) }
}

/// A nested check can continue only under its own host's existing participation.
pub fn dispatch_participation<A, O, Marker, Launch>(
    action: Option<A>, marker: Marker, launch: Launch,
) -> (out: Result<Option<O>, String>)
    where Marker: FnOnce() -> Option<bool>, Launch: FnOnce(A) -> Result<O, String>,
    requires action is Some ==> marker.requires(()),
        action is Some && marker.ensures((), None) ==> launch.requires((action.unwrap(),)),
    ensures match action {
        None => out == Ok::<Option<O>, String>(None),
        Some(action) => exists|observed: Option<bool>| #[trigger] marker.ensures((), observed)
            && match observed {
                Some(true) => out == Ok::<Option<O>, String>(None),
                Some(false) => out is Err && out->Err_0@ == "check participation root mismatch"@,
                None => match out {
                    Ok(Some(value)) => launch.ensures((action,), Ok::<O, String>(value)),
                    Ok(None) => false,
                    Err(e) => launch.ensures((action,), Err::<O, String>(e)),
                },
            },
    },
{
    let Some(action) = action else { return Ok(None); };
    let observed = marker();
    assert(marker.ensures((), observed));
    match observed {
        Some(true) => Ok(None),
        Some(false) => Err("check participation root mismatch".to_string()),
        None => match launch(action) { Ok(value) => Ok(Some(value)), Err(e) => Err(e) },
    }
}

pub fn launch_participation<V, Process, Retain, Start>(
    observed: Result<V, String>, retain: Retain, start: Start,
) -> (out: Result<Process, String>)
    where Retain: FnOnce(&V) -> Result<(), String>, Start: FnOnce(V) -> Result<Process, String>,
    requires observed is Ok ==> retain.requires((&observed->Ok_0,)),
        observed is Ok && retain.ensures((&observed->Ok_0,), Ok::<(), String>(()))
            ==> start.requires((observed->Ok_0,)),
    ensures match observed {
        Err(e) => out == Err::<Process, String>(e),
        Ok(version) => (out is Err && retain.ensures((&version,), Err::<(), String>(out->Err_0)))
            || (retain.ensures((&version,), Ok::<(), String>(())) && start.ensures((version,), out)),
    },
{
    let version = observed?;
    retain(&version)?;
    start(version)
}

fn participation_argv(mut argv: Vec<String>, args: &[&str]) -> (out: Vec<String>)
    ensures out@.len() == argv@.len() + args@.len(),
        forall|i: int| 0 <= i < argv@.len() ==> #[trigger] out@[i] == argv@[i],
        forall|i: int| 0 <= i < args@.len() ==> (#[trigger] out@[argv@.len()+i])@ == args@[i]@,
{
    let ghost prefix = argv@;
    let mut i = 0;
    while i < args.len()
        invariant i <= args.len(), argv@.len() == prefix.len() + i,
            forall|j: int| 0 <= j < prefix.len() ==> #[trigger] argv@[j] == prefix[j],
            forall|j: int| 0 <= j < i ==> (#[trigger] argv@[prefix.len()+j])@ == args@[j]@,
        decreases args.len() - i,
    {
        argv.push(args[i].to_string());
        i += 1;
    }
    argv
}

fn participation_document<R, Read>(failure: Option<String>, read: Read) -> (out: Result<R, String>)
    where Read: FnOnce() -> Result<R, String>,
    requires failure is None ==> read.requires(()),
    ensures match failure {
        Some(e) => out == Err::<R, String>(e),
        None => read.ensures((), out),
    },
{
    match failure { Some(e) => Err(e), None => read() }
}

fn managed_participation<T, R, Expand, Refused>(
    row: Option<T>, expand: Expand, refused: Refused,
) -> (out: Result<R, String>)
    where Expand: FnOnce(T) -> Result<R, String>, Refused: FnOnce() -> String,
    requires row is Some ==> expand.requires((row.unwrap(),)),
        row is None ==> refused.requires(()),
    ensures match row {
        Some(row) => expand.ensures((row,), out),
        None => out is Err && refused.ensures((), out->Err_0),
    },
{
    match row { Some(row) => expand(row), None => Err(refused()) }
}

pub enum ParticipationError<'a> {
    Managed(&'a str),
    MissingExit,
    Lifecycle,
    MissingStdout,
    MissingStderr,
    OwnerStderr(String),
    ExitRange,
}

#[verifier::prophetic]
pub open spec fn participation_streams<'a, Owner: FnOnce() -> Result<&'a str, String>>(
    exit: i64, stdout: &'a str, stderr: &'a str, owner: Owner,
    out: Result<(u8, &'a str, &'a str, &'a str), ParticipationError<'a>>,
) -> bool {
    exists|seen: Result<&'a str, String>| #[trigger] owner.ensures((), seen) && match seen {
        Err(e) => out is Err && out->Err_0 == ParticipationError::OwnerStderr(e),
        Ok(owner_stderr) => if 0 <= exit <= 255 {
            out is Ok && out->Ok_0 == (exit as u8, stdout, stderr, owner_stderr)
        } else { out is Err && out->Err_0 is ExitRange },
    }
}

/// Preserve the lifecycle's first error and the managed exit and both streams.
pub fn participation_output<'a, Owner>(
    failure: Option<&'a str>, exit: Option<i64>, used: bool, command_failed: bool,
    stdout: Option<&'a str>, stderr: Option<&'a str>, owner: Owner,
) -> (out: Result<(u8, &'a str, &'a str, &'a str), ParticipationError<'a>>)
    where Owner: FnOnce() -> Result<&'a str, String>,
    requires failure is None && exit is Some && (used || command_failed) && stdout is Some && stderr is Some
        ==> owner.requires(()),
    ensures if failure is Some { out is Err && out->Err_0 == ParticipationError::Managed(failure.unwrap()) }
        else if exit is None { out is Err && out->Err_0 is MissingExit }
        else if !used && !command_failed { out is Err && out->Err_0 is Lifecycle }
        else if stdout is None { out is Err && out->Err_0 is MissingStdout }
        else if stderr is None { out is Err && out->Err_0 is MissingStderr }
        else { participation_streams(exit.unwrap(), stdout.unwrap(), stderr.unwrap(), owner, out) },
{
    if let Some(failure) = failure { return Err(ParticipationError::Managed(failure)); }
    let Some(exit) = exit else { return Err(ParticipationError::MissingExit); };
    if !used && !command_failed { return Err(ParticipationError::Lifecycle); }
    let Some(stdout) = stdout else { return Err(ParticipationError::MissingStdout); };
    let Some(stderr) = stderr else { return Err(ParticipationError::MissingStderr); };
    let seen = owner();
    assert(owner.ensures((), seen));
    let owner_stderr = match seen { Ok(text) => text, Err(e) => return Err(ParticipationError::OwnerStderr(e)) };
    if exit < 0 || exit > 255 { return Err(ParticipationError::ExitRange); }
    Ok((exit as u8, stdout, stderr, owner_stderr))
}

pub open spec fn prepared_shape(initial: bool, has_base: bool, standalone_profile: bool,
    context: bool, scope: bool) -> bool
{
    initial != has_base && !(initial && standalone_profile && (context || scope))
}

/// A prepared result identifies exactly one initial or DELTA shape.
pub fn prepared_scope(initial: bool, has_base: bool, standalone_profile: bool,
    context: bool, scope: bool) -> (valid: bool)
    ensures valid == prepared_shape(initial, has_base, standalone_profile, context, scope),
{
    initial != has_base && !(initial && standalone_profile && (context || scope))
}

pub(crate) struct PreparedIdentity<'a> {
    pub schema: &'a str,
    pub request_digest: &'a str,
    pub source: &'a str,
    pub requested_source: &'a str,
    pub profile: &'a str,
    pub candidate: &'a str,
    pub base: Option<&'a str>,
    pub initial: bool,
    pub standalone_profile: bool,
    pub context: bool,
    pub scope: bool,
}

pub open spec fn prepared_mismatch(out: Result<(), String>) -> bool {
    out matches Err(error) && error@ == "prepared check identity/scope mismatch"@
}

#[verifier::prophetic]
pub(crate) open spec fn prepared_oids<'a, Oid: Fn(&'a str) -> Result<(), String>>(
    identity: &PreparedIdentity<'a>, check: Oid, out: Result<(), String>,
) -> bool {
    (out is Err && check.ensures((identity.candidate,), out))
        || (check.ensures((identity.candidate,), Ok(())) && match identity.base {
            None => out == Ok::<(), String>(()),
            Some(base) => check.ensures((base,), out),
        })
}

#[verifier::prophetic]
pub(crate) open spec fn prepared_profile_and_scope<'a, Profile, Selection, Evidence, Oid>(
    identity: &PreparedIdentity<'a>, profile: Profile, selection: Selection, evidence: Evidence,
    oid: Oid, out: Result<(), String>,
) -> bool
    where Profile: FnOnce(bool) -> Result<&'a str, String>,
        Selection: FnOnce() -> bool, Evidence: FnOnce() -> bool, Oid: Fn(&'a str) -> Result<(), String>,
{
    exists|expected: Result<&'a str, String>| #[trigger] profile.ensures((identity.initial,), expected)
        && match expected {
            Err(error) => out == Err::<(), String>(error),
            Ok(path) => if path@ != identity.profile@
                || !prepared_shape(identity.initial, identity.base is Some, identity.standalone_profile, identity.context, identity.scope) {
                prepared_mismatch(out)
            } else {
                exists|selected: bool| #[trigger] selection.ensures((), selected)
                    && if !selected { prepared_mismatch(out) } else {
                        exists|has_evidence: bool| #[trigger] evidence.ensures((), has_evidence)
                            && if !has_evidence { prepared_mismatch(out) }
                                else { prepared_oids(identity, oid, out) }
                    }
            },
        }
}

/// Validate the producer's result against its original request before reading
/// any of its originals. The first failed identity test owns the diagnosis.
pub(crate) fn admit_prepared_identity<'a, Digest, Profile, Selection, Evidence, Oid>(
    identity: &PreparedIdentity<'a>, expected_schema: &str, digest: Digest, profile: Profile,
    selection: Selection, evidence: Evidence, oid: Oid,
) -> (out: Result<(), String>)
    where Digest: FnOnce() -> Result<String, String>, Profile: FnOnce(bool) -> Result<&'a str, String>,
        Selection: FnOnce() -> bool, Evidence: FnOnce() -> bool, Oid: Fn(&'a str) -> Result<(), String>,
    requires identity.schema@ == expected_schema@ ==> digest.requires(()),
        forall|computed: String| identity.schema@ == expected_schema@
            && #[trigger] digest.ensures((), Ok::<String, String>(computed))
            && computed@ == identity.request_digest@ && identity.source@ == identity.requested_source@
            ==> profile.requires((identity.initial,)),
        forall|computed: String, observed: &'a str| identity.schema@ == expected_schema@
            && #[trigger] digest.ensures((), Ok::<String, String>(computed))
            && computed@ == identity.request_digest@ && identity.source@ == identity.requested_source@
            && #[trigger] profile.ensures((identity.initial,), Ok::<&str, String>(observed))
            && observed@ == identity.profile@
            && prepared_shape(identity.initial, identity.base is Some, identity.standalone_profile, identity.context, identity.scope)
            ==> selection.requires(()),
        selection.ensures((), true) ==> evidence.requires(()),
        evidence.ensures((), true) ==> (forall|oid_text: &'a str| oid.requires((oid_text,))),
    ensures if identity.schema@ != expected_schema@ { prepared_mismatch(out) }
        else { exists|computed: Result<String, String>| #[trigger] digest.ensures((), computed)
            && match computed {
                Err(error) => out == Err::<(), String>(error),
                Ok(computed) => if computed@ != identity.request_digest@ || identity.source@ != identity.requested_source@ {
                    prepared_mismatch(out)
                } else { prepared_profile_and_scope(identity, profile, selection, evidence, oid, out) },
            } },
{
    let mismatch = || -> (out: Result<(), String>) ensures prepared_mismatch(out),
        { Err("prepared check identity/scope mismatch".to_owned()) };
    if !identifiers::equal_text(identity.schema, expected_schema) { return mismatch(); }
    let computed = digest();
    assert(digest.ensures((), computed));
    if !identifiers::equal_text(computed?.as_str(), identity.request_digest)
        || !identifiers::equal_text(identity.source, identity.requested_source) { return mismatch(); }
    let expected = profile(identity.initial);
    assert(profile.ensures((identity.initial,), expected));
    if !identifiers::equal_text(expected?, identity.profile)
        || !prepared_scope(identity.initial, identity.base.is_some(), identity.standalone_profile, identity.context, identity.scope) {
        return mismatch();
    }
    let selected = selection();
    assert(selection.ensures((), selected));
    if !selected { return mismatch(); }
    let has_evidence = evidence();
    assert(evidence.ensures((), has_evidence));
    if !has_evidence { return mismatch(); }
    oid(identity.candidate)?;
    if let Some(base) = identity.base { oid(base) } else { Ok(()) }
}

/// Validate the original evidence before checking upload ownership or reading
/// initial Git facts. DELTA results never enter the initial branch.
pub(crate) fn admit_result_originals<'a, Read, Initial>(
    identity: Result<(), String>, rows: &[Original], upload: Option<&str>, initial: bool,
    candidate: &'a str, read: Read, inspect_initial: Initial,
) -> (out: Result<(), String>)
    where Read: FnOnce() -> Result<(), String>, Initial: FnOnce(&'a str) -> Result<(), String>,
    requires identity is Ok ==> read.requires(()),
        identity is Ok && read.ensures((), Ok::<(), String>(())) && upload_contains(rows@, upload) && initial
            ==> inspect_initial.requires((candidate,)),
    ensures match identity {
        Err(error) => out == Err::<(), String>(error),
        Ok(()) => (out is Err && read.ensures((), out))
            || (read.ensures((), Ok::<(), String>(())) && if !upload_contains(rows@, upload) {
                out is Err && out->Err_0@ == "original evidence outside selected native upload root"@
            } else if initial { inspect_initial.ensures((candidate,), out) }
            else { out == Ok::<(), String>(()) }),
    },
{
    identity?;
    read()?;
    originals_in_upload(rows, upload)?;
    if initial { inspect_initial(candidate) } else { Ok(()) }
}

pub(crate) fn observe_prepared_parents<'a, R, Verify, Parents>(
    reader: R, candidate: &'a str, verify: Verify, parents: Parents,
) -> (out: Result<(R, usize), String>)
    where Verify: FnOnce(&R, &'a str) -> Result<(), String>,
        Parents: FnOnce(&R, &'a str) -> Result<usize, String>,
    requires verify.requires((&reader, candidate)),
        verify.ensures((&reader, candidate), Ok::<(), String>(())) ==> parents.requires((&reader, candidate)),
    ensures (out is Err && verify.ensures((&reader, candidate), Err::<(), String>(out->Err_0)))
        || (verify.ensures((&reader, candidate), Ok::<(), String>(()))
            && match out {
                Err(error) => parents.ensures((&reader, candidate), Err::<usize, String>(error)),
                Ok((actual, count)) => actual == reader && parents.ensures((&reader, candidate), Ok::<usize, String>(count)),
            }),
{
    verify(&reader, candidate)?;
    let count = parents(&reader, candidate)?;
    Ok((reader, count))
}

pub open spec fn profile_read_matches(read: Result<String,String>, expected: &str, out: Result<(),String>) -> bool {
    match read {
        Err(error) => out == Err::<(),String>(error),
        Ok(actual) => if actual@ == expected@ { out == Ok::<(),String>(()) }
            else { out is Err && out.unwrap_err()@ == "initial profile differs from candidate"@ },
    }
}

/// The parent list comes from the physical commit. Only a parentless candidate can
/// use the host contract; an optional profile must then match its committed blob.
pub fn verify_initial_binding<'a, C, R>(
    parents: usize, profile: Option<(&'a str, &'a str)>, contract: C, committed: R,
) -> (out: Result<(), String>)
    where C: FnOnce() -> Result<(), String>, R: FnOnce(&'a str) -> Result<String, String>,
    requires parents == 0 ==> contract.requires(()),
        parents == 0 && (exists|admitted:Result<(),String>| admitted is Ok && #[trigger] contract.ensures((),admitted)) ==> match profile {
            None => true,
            Some((path, _)) => committed.requires((path,)),
        },
    ensures if parents != 0 {
        out is Err && out.unwrap_err()@ == "prepared initial candidate has parents"@
    } else {
        (out is Err && contract.ensures((), out)) ||
        ((exists|admitted:Result<(),String>| admitted is Ok && #[trigger] contract.ensures((),admitted)) && match profile {
            None => out == Ok::<(), String>(()),
            Some((path, expected)) => exists|read:Result<String, String>|
                #[trigger] committed.ensures((path,), read) && profile_read_matches(read, expected, out),
        })
    },
{
    if parents != 0 { return Err("prepared initial candidate has parents".to_string()); }
    let admitted = contract();
    if let Err(error) = admitted { return Err(error); }
    assert(contract.ensures((), admitted));
    assert(admitted is Ok);
    if let Some((path, expected)) = profile {
        assert(profile == Some((path, expected)));
        assert(committed.requires((path,)));
        let read = committed(path);
        let out = match read {
            Err(error) => Err(error),
            Ok(actual) => if identifiers::equal_text(actual.as_str(), expected) { Ok(()) }
                else { Err("initial profile differs from candidate".to_string()) },
        };
        assert(exists|observed: Result<String,String>| #[trigger] committed.ensures((path,), observed)
            && profile_read_matches(observed, expected, out)) by {
            assert(committed.ensures((path,), read));
            assert(profile_read_matches(read, expected, out));
        }
        return out;
    }
    Ok(())
}

pub fn receipt_count(local: bool, collecting: bool) -> (required: usize)
    ensures required == if local && collecting { 2usize } else { 1usize },
{
    if local && collecting { 2 } else { 1 }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::{
    CommandSpec, ProcessResult, decode, facts, file_identity, no_symlink_parents, observation,
    relative_path, run_process_observed, sha256, short_console, units, wire,
};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
#[path = "prepared_binding.rs"]
mod binding;
#[cfg(not(verus_keep_ghost))]
pub use binding::{
    prepared_endpoints, receipt_producer, source_selector_matches, validate_binding,
};
#[cfg(not(verus_keep_ghost))]
#[path = "prepared_artifacts.rs"]
mod artifacts;
#[cfg(not(verus_keep_ghost))]
pub use artifacts::*;

#[cfg(not(verus_keep_ghost))]
pub const SOURCE: &str = "CHRONO_CHECK_SOURCE";
#[cfg(not(verus_keep_ghost))]
pub const REQUEST: &str = "chrono-check-input-request/v1";
#[cfg(not(verus_keep_ghost))]
pub const RESPONSE: &str = "chrono-check-inputs/v1";
#[cfg(not(verus_keep_ghost))]
pub use crate::verified_status::scopes::Selection;
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct InputRequest {
    pub schema: String,
    pub host_root: PathBuf,
    pub source: String,
    pub host_config: String,
    pub host_config_sha256: String,
    pub effective_config: String,
    pub effective_config_sha256: String,
    pub profile: String,
    pub profile_sha256: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub initial_profile: Option<ProfileBinding>,
    pub selection: Selection,
    pub native_artifacts: Option<NativeArtifacts>,
    // Local collection uses the CI collection owner after local endpoints were observed.
    pub prepared: Option<PreparedCheck>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProfileBinding {
    pub path: String,
    pub sha256: String,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Context {
    pub path: String,
    pub raw: Vec<u8>,
    pub sha256: String,
    pub semantic_digest: String,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PreparedCheck {
    pub schema: String,
    pub request_sha256: String,
    pub source: String,
    pub profile: String,
    pub base: Option<String>,
    pub candidate: String,
    pub initial: bool,
    pub context: Option<Context>,
    pub scope: Option<units::Scope>,
    pub evidence: Value,
    pub originals: Vec<Original>,
}
#[cfg(not(verus_keep_ghost))]
impl InputRequest {
    // verus-boundary c0bc81b1b4306610e2b5374b163403552cccadf8a19b980b55f8057141f6acb7 Project the request paths and unscoped match into select_request_profile and own its error.
    pub fn profile_for(&self, initial: bool) -> Result<&str, String> {
        crate::verified_git_binding::select_request_profile(
            &self.profile,
            self.initial_profile.as_ref().map(|p| p.path.as_str()),
            initial,
            self.selection.matches(&None),
        )
        .map_err(String::from)
    }
    // verus-boundary fc3f7c9627f3c42f6c3329a3884674ed7e64213bc11f1643ef73f4698ec2eee1 Supply filesystem and selected-config observations to request_header, request_files, selected_request_identity and request_profiles. Bind the original optional profile, upload contract and unit to admit_input_profile and finish_input_policy.
    pub fn validate(&self) -> Result<(), String> {
        use crate::verified_git_binding as policy;
        if !policy::request_header(
            &self.schema,
            &self.source,
            self.host_root.is_absolute(),
            REQUEST,
        ) {
            return Err("invalid check input request/source/root".into());
        }
        let files = [
            (self.host_config.as_str(), self.host_config_sha256.as_str()),
            (
                self.effective_config.as_str(),
                self.effective_config_sha256.as_str(),
            ),
            (self.profile.as_str(), self.profile_sha256.as_str()),
        ];
        policy::request_files(&files, |path| {
            file_identity(&no_symlink_parents(&self.host_root, path)?).map(|(digest, _)| digest)
        })
        .map_err(|error| match error {
            policy::RequestPolicyError::Relative(path) => {
                format!("invalid relative path: {path:?}")
            }
            policy::RequestPolicyError::Location => {
                "check input policy must be beneath .chrono-harness".into()
            }
            policy::RequestPolicyError::Drift(path) => format!("check input policy drift: {path}"),
            policy::RequestPolicyError::Read(error) => error,
        })?;
        let (effective, bytes, _, _) =
            crate::facts_configs::load(&self.host_root, &self.host_config)?;
        if !policy::selected_request_identity(
            &effective,
            &self.effective_config,
            &sha256(&bytes),
            &self.effective_config_sha256,
        ) {
            return Err("check input effective selector identity mismatch".into());
        }
        let cfg = crate::json(
            &fs::read(no_symlink_parents(&self.host_root, &self.effective_config)?)
                .map_err(|e| e.to_string())?,
        )?;
        let c = declaration(&cfg)?;
        let (profile, artifacts) =
            native_policy(&self.host_root, &cfg, &c, &self.source, &self.selection)?;
        policy::request_profiles(
            &profile,
            &self.profile,
            c.initial_profile.as_deref(),
            self.initial_profile.as_ref().map(|p| p.path.as_str()),
        )?;
        finish_input_policy(
            admit_input_profile(
                self.initial_profile
                    .as_ref()
                    .map(|p| (p.path.as_str(), p.sha256.as_str())),
                |path| {
                    file_identity(&no_symlink_parents(&self.host_root, path)?)
                        .map(|(digest, _)| digest)
                },
                |path| validate_bound_inventory(&self.host_root, path, &self.host_config),
            ),
            || {
                let dir = retention_directory(self);
                Ok(cfg["artifacts"]
                    .as_array()
                    .ok_or("artifacts missing")?
                    .iter()
                    .any(|row| {
                        request_artifact(&dir, row["path"].as_str(), row["tracked"] == false)
                    }))
            },
            &artifacts,
            &self.native_artifacts,
            |actual, requested| actual == requested,
            match &self.selection {
                Selection::Unit { unit } => Some(unit.as_str()),
                _ => None,
            },
            units::id,
        )
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 6d2154bbeb7a4be6058a8d906762a11b35fbf7c663d0a2b98bebbddc4be46f1f Decode the registered declaration and supply the original runner, path and JSON observations to admit_declaration, preparation_artifact and unique_binding_reference.
pub fn declaration(config: &Value) -> Result<Canonical, String> {
    crate::facts_configs::current(config)?;
    let c: Canonical =
        serde_json::from_value(config["canonical_check"].clone()).map_err(|e| e.to_string())?;
    admit_declaration(
        &c,
        config["runner"]["path"].as_str(),
        |path| relative_path(path),
        |inputs| {
            credential_environment(config)?;
            let inherited = preparation_keys(config, inputs)?;
            Ok((
                inherited.contains(SOURCE),
                config["environment"]["values"].get(SOURCE).is_some(),
            ))
        },
        || {
            Ok(config["artifacts"]
                .as_array()
                .ok_or("artifacts missing")?
                .iter()
                .any(|row| preparation_artifact(row["path"].as_str(), row["tracked"] == false)))
        },
        |id| {
            use crate::{
                facts_inputs::JsonBindingReferences, verified_git_binding::unique_binding_reference,
            };
            let tools = config["tools"].as_array().ok_or("missing tools")?;
            let rows = JsonBindingReferences(tools);
            let index = unique_binding_reference(Some(&rows), id)?
                .ok_or_else(|| format!("missing/ambiguous input producer tool {id}"))?;
            crate::tool_version::validate(&tools[index])
        },
    )?;
    Ok(c)
}
/// The declared lifecycle owner acquires protection before any check acquisition.
/// A participating child keeps the same public spelling and original console result.
#[cfg(not(verus_keep_ghost))]
// verus-boundary d490e006715d735fdbc644c5a11028571c1804b8a675bab8b0af950d953a129e Load the native declaration and pass its original action and OS marker/root comparison to dispatch_participation.
pub(crate) fn participate(root: &Path, args: &[&str]) -> Result<Option<crate::CliOutput>, String> {
    const MARKER: &str = "CHRONO_WORKTREE_CHECK";
    let cfg = crate::load_selected_config(root, ".chrono-harness/config.json")?;
    let canonical = declaration(&cfg)?;
    dispatch_participation(
        canonical.participation.as_ref(),
        || std::env::var_os(MARKER).map(|marker| Path::new(&marker) == root),
        |action| {
            let process = run_participant(root, args, &cfg, &canonical.inputs, action)?;
            decode_participation(root, &process)
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 431f641e5f65517dd8b7c54837c09b34537720a4c8a65500bcc46196d8d2e687 Supply the declared tool, environment, path and bounds to the native monitor and retainer. launch_participation gates spawn on retention and participation_argv binds the original arguments.
fn run_participant(
    root: &Path,
    args: &[&str],
    cfg: &Value,
    inputs: &Inputs,
    action: &Action,
) -> Result<ProcessResult, String> {
    let (env, _) = environment(cfg, inputs)?;
    let tool = cfg["tools"]
        .as_array()
        .ok_or("missing participation tools")?
        .iter()
        .find(|t| t["id"] == action.tool)
        .ok_or("missing participation tool")?;
    let timeout = cfg["protocol"]["timeout_seconds"]
        .as_u64()
        .ok_or("participation timeout")?;
    let limit = cfg["protocol"]["stdout_limit_bytes"]
        .as_u64()
        .ok_or("participation output bound")? as usize;
    let observed = observe_producer(
        root,
        tool,
        action,
        &env,
        timeout,
        limit,
        ".chrono-harness/state/preparation/",
    );
    launch_participation(
        observed,
        |version| {
            retain_original(
                root,
                ".chrono-harness/state/preparation/",
                "worktree-version",
                &serde_json::to_vec(version).map_err(|e| e.to_string())?,
            )
            .map(drop)
        },
        |version| {
            let argv = participation_argv(action.argv.clone(), args);
            let spec = CommandSpec {
                program: version
                    .path
                    .to_str()
                    .ok_or("participation path UTF-8")?
                    .into(),
                args: argv,
                env,
                timeout_seconds: timeout,
                output_limit_bytes: limit,
            };
            run_process_observed(root, &spec, &[], &version.sha256).map(process_identities)
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 036ed2b8613d08de2c2b52dc9a99378d1b07808bba5db301e7faea0cc9c84e12 Project the original process and report into participation_document, managed_participation and participation_output, then render and retain the selected native failure or present the original exit and streams.
fn decode_participation(root: &Path, process: &ProcessResult) -> Result<crate::CliOutput, String> {
    let original_failure = |message: String| -> String {
        let retained = (|| {
            let mut receipt = serde_json::to_value(process).map_err(|e| e.to_string())?;
            receipt["environment_representation"] = json!("sha256");
            retain_original(
                root,
                ".chrono-harness/state/preparation/",
                "participation",
                &serde_json::to_vec(&crate::full::compact_process(&receipt)?)
                    .map_err(|e| e.to_string())?,
            )
        })();
        match retained {
            Ok(original) => format!(
                "{message}; original process {} (sha256 {})",
                original.path, original.sha256
            ),
            Err(error) => format!(
                "{message}; cannot retain original participation: {error}; stdout sha256 {}, stderr sha256 {}",
                process.stdout_sha256, process.stderr_sha256
            ),
        }
    };
    let report = participation_document(
        process
            .failure
            .as_ref()
            .map(|_| format!("check participation failed: {:?}", process.failure)),
        || {
            crate::json(&process.stdout_bytes)
                .map_err(|e| format!("check participation result: {e}"))
        },
    )
    .map_err(original_failure)?;
    let inner = managed_participation(
        report.get("managed_process"),
        |inner| {
            crate::full::expand_process(inner)
                .map_err(|e| format!("check process original streams: {e}"))
        },
        || format!("check participation refused: {}", report["error"]),
    )
    .map_err(original_failure)?;
    let (exit_code, stdout, stderr, owner_stderr) = participation_output(
        inner["failure"].as_str(),
        inner["exit_code"].as_i64(),
        report["status"] == "used",
        report["managed_command_failed"] == true,
        inner["stdout"].as_str(),
        inner["stderr"].as_str(),
        || std::str::from_utf8(&process.stderr_bytes).map_err(|e| e.to_string()),
    )
    .map_err(|failure| {
        original_failure(match failure {
            ParticipationError::Managed(_) => format!(
                "check process failed: {}; original lifecycle report {}",
                inner["failure"], report["report_path"]
            ),
            ParticipationError::MissingExit => "check process exit".into(),
            ParticipationError::Lifecycle => format!(
                "check lifecycle failed: {}; original report {}",
                report["error"], report["report_path"]
            ),
            ParticipationError::MissingStdout => "check process stdout".into(),
            ParticipationError::MissingStderr => "check process stderr".into(),
            ParticipationError::OwnerStderr(error) => {
                format!("check lifecycle stderr UTF-8: {error}")
            }
            ParticipationError::ExitRange => "check process exit out of range".into(),
        })
    })?;
    Ok(crate::CliOutput {
        exit_code,
        stdout: stdout.into(),
        stderr: format!("{stderr}{owner_stderr}"),
    })
}
/// Acquisition credentials are declared in the existing environment policy and never forwarded to judges.
#[cfg(not(verus_keep_ghost))]
pub fn credential_environment(cfg: &Value) -> Result<BTreeSet<String>, String> {
    let names: Vec<String> = match cfg["environment"].get("credential_environment") {
        Some(v) => serde_json::from_value(v.clone()).map_err(|e| e.to_string())?,
        None => vec![],
    };
    let mut out = BTreeSet::new();
    for name in names {
        if name == SOURCE
            || name.is_empty()
            || name.contains(['=', '\0'])
            || !out.insert(name.clone())
            || !cfg["environment"]["inherit"]
                .as_array()
                .is_some_and(|a| a.iter().any(|k| k == &name))
            || cfg["environment"]["values"].get(&name).is_some()
        {
            return Err("invalid acquisition credential environment binding".into());
        }
    }
    Ok(out)
}
#[cfg(not(verus_keep_ghost))]
fn environment_hashes(env: &BTreeMap<String, String>) -> BTreeMap<String, String> {
    env.iter()
        .map(|(k, v)| (k.clone(), sha256(v.as_bytes())))
        .collect()
}
/// Project a freshly observed process for an owner's receipt, without changing
/// its original effective-environment digest or any process/stream evidence.
/// The receipt owner must label this environment representation as `sha256`.
#[cfg(not(verus_keep_ghost))]
pub fn process_identities(mut process: ProcessResult) -> ProcessResult {
    process.environment = environment_hashes(&process.environment);
    process
}
/// Input producers also receive host-declared transport variables. Business
/// processes and input snapshots use the product environment separately.
#[cfg(not(verus_keep_ghost))]
fn preparation_keys<'a>(cfg: &'a Value, inputs: &'a Inputs) -> Result<BTreeSet<&'a str>, String> {
    let mut keys = BTreeSet::new();
    for value in cfg["environment"]["inherit"]
        .as_array()
        .ok_or("environment inherit missing")?
    {
        let key = value.as_str().ok_or("environment key")?;
        if key.is_empty() || key.contains(['=', '\0']) || !keys.insert(key) {
            return Err("invalid/duplicate environment inheritance".into());
        }
    }
    for key in &inputs.inherit_environment {
        if key.is_empty()
            || key.contains(['=', '\0'])
            || cfg["environment"]["values"].get(key).is_some()
            || !keys.insert(key.as_str())
        {
            return Err("invalid/overlapping preparation environment inheritance".into());
        }
    }
    Ok(keys)
}
#[cfg(not(verus_keep_ghost))]
fn environment(cfg: &Value, inputs: &Inputs) -> Result<(BTreeMap<String, String>, Value), String> {
    let mut env = BTreeMap::new();
    let mut observed = serde_json::Map::new();
    for k in preparation_keys(cfg, inputs)? {
        match std::env::var(k) {
            Ok(v) => {
                observed.insert(k.into(), json!(sha256(v.as_bytes())));
                env.insert(k.into(), v);
            }
            Err(std::env::VarError::NotPresent) => {
                observed.insert(k.into(), Value::Null);
            }
            Err(_) => return Err(format!("non UTF-8 environment {k}")),
        }
    }
    for (k, v) in cfg["environment"]["values"]
        .as_object()
        .ok_or("environment values missing")?
    {
        env.insert(k.clone(), v.as_str().ok_or("environment value")?.into());
    }
    Ok((env, Value::Object(observed)))
}
#[cfg(not(verus_keep_ghost))]
fn prelaunch_error(
    root: &Path,
    directory: &str,
    prefix: &str,
    phase: &str,
    tool: &str,
    error: &str,
) -> String {
    let cause = short_console::brief(error);
    match retain_original(root, directory, prefix, error.as_bytes()) {
        Ok(original) => format!(
            "input producer {phase} failed: {} | {cause}\nOriginal {phase}: {} (sha256 {})",
            short_console::brief(tool),
            original.path,
            original.sha256
        ),
        Err(retention_error) => format!(
            "input producer {phase} failed: {} | {error}; original {phase} retention failed: {retention_error}",
            short_console::brief(tool)
        ),
    }
}
#[cfg(not(verus_keep_ghost))]
fn observe_producer(
    root: &Path,
    t: &Value,
    a: &Action,
    env: &BTreeMap<String, String>,
    timeout: u64,
    limit: usize,
    directory: &str,
) -> Result<observation::Tool, String> {
    let version: Vec<String> =
        serde_json::from_value(t["version_argv"].clone()).map_err(|e| e.to_string())?;
    if version.is_empty() {
        return Err("producer requires version_argv".into());
    }
    let mut tool = observation::tool(
        root,
        t["program"].as_str().ok_or("producer program missing")?,
        &version,
        env,
        timeout,
        limit,
    )
    .map_err(|error| {
        prelaunch_error(
            root,
            directory,
            "producer-version",
            "version probe",
            &a.tool,
            &error,
        )
    })?;
    tool.version = process_identities(tool.version);
    let outcome = if tool.version.failure.is_some() || tool.version.exit_code != 0 {
        Err("version probe failed".to_string())
    } else {
        crate::tool_version::check(t, &a.operation, &tool.version.stdout)
    };
    if let Err(reason) = outcome {
        let bytes = serde_json::to_vec(&tool).map_err(|e| e.to_string())?;
        let original = retain_original(root, directory, "producer-version", &bytes)
            .map_err(|e| format!(
                "input producer {reason}; original version probe retention failed: {e}; original probe: {}",
                String::from_utf8_lossy(&bytes)
            ))?;
        return Err(format!(
            "input producer {reason}: {} | observed {} | exit {} | {} | {}\nOriginal version probe: {}",
            short_console::brief(&a.tool),
            short_console::brief(&tool.version.stdout),
            tool.version.exit_code,
            short_console::brief(
                tool.version
                    .failure
                    .as_deref()
                    .unwrap_or("no transport failure")
            ),
            short_console::brief(&tool.version.stderr),
            original.path
        ));
    }
    Ok(tool)
}
#[cfg(not(verus_keep_ghost))]
fn invoke(
    root: &Path,
    cfg: &Value,
    a: &Action,
    env: &BTreeMap<String, String>,
    req: &InputRequest,
) -> Result<(PreparedCheck, Original), String> {
    let t = cfg["tools"]
        .as_array()
        .ok_or("missing tools")?
        .iter()
        .find(|t| t["id"] == a.tool)
        .ok_or("missing producer tool")?;
    let timeout = cfg["protocol"]["timeout_seconds"]
        .as_u64()
        .ok_or("producer timeout missing")?;
    let limit = cfg["protocol"]["stdout_limit_bytes"]
        .as_u64()
        .ok_or("producer bound missing")? as usize;
    let tool = observe_producer(root, t, a, env, timeout, limit, &retention_directory(req))?;
    let input = serde_json::to_vec(req).map_err(|e| e.to_string())?;
    let spec = CommandSpec {
        program: tool.path.to_str().ok_or("producer path UTF-8")?.into(),
        args: a.argv.clone(),
        env: env.clone(),
        timeout_seconds: timeout,
        output_limit_bytes: limit,
    };
    let process = match run_process_observed(root, &spec, &input, &tool.sha256) {
        Ok(process) => process_identities(process),
        Err(error) => {
            return Err(prelaunch_error(
                root,
                &retention_directory(req),
                "acquisition",
                "acquisition",
                &a.tool,
                &error,
            ));
        }
    };
    let receipt = json!({"action":a,"tool":tool,"request":req,"process":process,"environment_representation":"sha256"});
    // Preserve failed original transport before interpreting output.
    let bytes = serde_json::to_vec(&receipt).map_err(|e| e.to_string())?;
    let original = retain_original(root, &retention_directory(req), "acquisition", &bytes)
        .map_err(|e| {
            format!(
                "original acquisition retention failed: {e}; original acquisition: {}",
                String::from_utf8_lossy(&bytes)
            )
        })?;
    if process.failure.is_some() || process.exit_code != 0 {
        return Err(format!(
            "input producer failed: {} (exit {}, {}) | {}\nOriginal acquisition: {}",
            short_console::brief(&a.tool),
            process.exit_code,
            short_console::brief(process.failure.as_deref().unwrap_or("no transport failure")),
            short_console::producer_cause(&process.stderr, &process.stdout),
            original.path
        ));
    }
    let p: PreparedCheck = decode(&process.stdout_bytes).map_err(|e| {
        format!(
            "input producer decode failed: {} | {}\nOriginal acquisition: {}",
            short_console::brief(&a.tool),
            short_console::brief(&e),
            original.path
        )
    })?;
    validate_result(req, &p).map_err(|e| {
        format!(
            "input producer validation failed: {} | {}\nOriginal acquisition: {}",
            short_console::brief(&a.tool),
            short_console::brief(&e),
            original.path
        )
    })?;
    if let Some(inventory) = crate::retained_artifacts::retention::Inventory::adopted(root)? {
        inventory.dependencies_paths(
            &original.path,
            &p.originals
                .iter()
                .map(|o| o.path.clone())
                .collect::<Vec<_>>(),
        )?;
        if let Some(consumer) = p.evidence.get("report_consumer") {
            let consumer: crate::retained_artifacts::retention::Consumer =
                serde_json::from_value(consumer.clone()).map_err(|e| e.to_string())?;
            crate::retained_artifacts::retention::report_input(
                &consumer.originals,
                |claim| claim.path.as_str(),
                |path| p.originals.iter().any(|original| original.path == path),
                p.evidence["report_path"].as_str(),
            )?;
            inventory.transfer_consumer(&consumer, &original.path)?;
        }
    }
    Ok((p, original))
}
#[cfg(not(verus_keep_ghost))]
pub fn retain(root: &Path, prefix: &str, v: &Value) -> Result<String, String> {
    retain_bytes(
        root,
        prefix,
        &serde_json::to_vec(v).map_err(|e| e.to_string())?,
    )
}
#[cfg(not(verus_keep_ghost))]
pub fn retain_directory(root: &Path, directory: &str, prefix: &str) -> Result<PathBuf, String> {
    let dir = no_symlink_parents(root, directory)?;
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    Ok(tempfile::Builder::new()
        .prefix(prefix)
        .tempdir_in(dir)
        .map_err(|e| e.to_string())?
        .keep())
}
#[cfg(not(verus_keep_ghost))]
pub fn retain_bytes(root: &Path, prefix: &str, bytes: &[u8]) -> Result<String, String> {
    use std::io::Write;
    let dir = no_symlink_parents(root, ".chrono-harness/state/preparation")?;
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let path = crate::retained_artifacts::retention::unique_path(&dir, prefix, ".json")?;
    let publication = crate::retained_artifacts::retention::create_adopted_for_consumer(
        root,
        "check-original",
        &path,
        false,
        json!({"publication":"started","outcome":"not-established"}),
        None,
        "publication-recheck",
    )?;
    if let Some(publication) = &publication {
        publication.check_length(bytes.len() as u64)?;
    }
    let mut f = fs::OpenOptions::new()
        .write(true)
        .open(&path)
        .map_err(|e| e.to_string())?;
    f.write_all(bytes).map_err(|e| e.to_string())?;
    f.sync_all().map_err(|e| e.to_string())?;
    if let Some(publication) = publication {
        publication.complete(
            json!({"kind":"preparation-original","sha256":sha256(bytes),"length":bytes.len()}),
        )?;
    }
    Ok(path
        .strip_prefix(fs::canonicalize(root).map_err(|e| e.to_string())?)
        .map_err(|e| e.to_string())?
        .to_str()
        .ok_or("evidence path UTF-8")?
        .into())
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 2e75bde5e6b6173857df2549cbc8d9b158f42609faf55a76d7ce8b047ed60f02 Borrow the original request and result fields, and supply Serde, digest, profile, scope and OID observations to admit_prepared_identity.
pub fn validate_result_identity(req: &InputRequest, p: &PreparedCheck) -> Result<(), String> {
    admit_prepared_identity(
        &PreparedIdentity {
            schema: &p.schema,
            request_digest: &p.request_sha256,
            source: &p.source,
            requested_source: &req.source,
            profile: &p.profile,
            candidate: &p.candidate,
            base: p.base.as_deref(),
            initial: p.initial,
            standalone_profile: req.initial_profile.is_some(),
            context: p.context.is_some(),
            scope: p.scope.is_some(),
        },
        RESPONSE,
        || {
            serde_json::to_vec(req)
                .map(|bytes| sha256(&bytes))
                .map_err(|e| e.to_string())
        },
        |initial| req.profile_for(initial),
        || req.selection.matches(&p.scope),
        || {
            p.evidence
                .as_object()
                .is_some_and(|evidence| !evidence.is_empty())
        },
        facts::full_oid,
    )
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 7b858a662f906b252e0d016694423c20538401f86a0d43ec116124ba15d4fa22 Bind the original reader, upload directory and candidate to admit_result_originals, observe_prepared_parents and verify_initial_binding.
pub fn validate_result(req: &InputRequest, p: &PreparedCheck) -> Result<(), String> {
    admit_result_originals(
        validate_result_identity(req, p),
        &p.originals,
        req.native_artifacts.as_ref().map(|a| a.directory.as_str()),
        p.initial,
        &p.candidate,
        || validate_originals(&req.host_root, p, None),
        |candidate| {
            let (reader, parents) = observe_prepared_parents(
                facts::Reader::for_config(&req.host_root, &req.host_config)?,
                candidate,
                |reader, commit| reader.verify_config(&req.host_root, commit),
                |reader, commit| {
                    reader
                        .parents(&req.host_root, commit)
                        .map(|parents| parents.len())
                },
            )?;
            let profile = req
                .initial_profile
                .as_ref()
                .map(|p| (p.path.as_str(), p.sha256.as_str()));
            verify_initial_binding(
                parents,
                profile,
                || validate_initial_contract(&req.host_root, req),
                |path| {
                    reader
                        .blob(&req.host_root, candidate, path)
                        .map(|bytes| sha256(&bytes))
                },
            )
        },
    )
}
/// An explicit inventory profile binds either its initial judge or its scoped
/// file and project inventory to this host's registered fact source.
#[cfg(not(verus_keep_ghost))]
// verus-boundary b1db7e11fabe2c986d5e1134ba4e1c94de5ef1634e1e3ec965d7eb12643e4df4 Read the exact host-bound file and provide the native scoped and standalone decoders to validate_inventory and the binding checks.
fn validate_bound_inventory(root: &Path, path: &str, host_config: &str) -> Result<(), String> {
    let path = no_symlink_parents(root, path)?;
    let value = crate::json(&fs::read(&path).map_err(|e| e.to_string())?)?;
    validate_inventory(
        inventory_profile(value["schema"].as_str()),
        value,
        host_config,
        |value, host| {
            let profile = crate::scoped_config(value)?;
            scoped_inventory_policy(
                profile.policy["units"]
                    .as_object()
                    .map_or(0, |units| units.len()),
                profile.policy["facts_config"].as_str(),
                profile.policy["registration_config"].as_str(),
                host,
            )
        },
        |value, host| {
            let profile: crate::initial::Profile =
                serde_json::from_value(value).map_err(|e| e.to_string())?;
            profile.validate()?;
            standalone_inventory_policy(&profile.host_config, host)
        },
    )
}
/// Existing scoped unit inventory remains explicit in its nonempty unit policy.
/// Standalone inventory requires the separate initial judge/profile binding.
#[cfg(not(verus_keep_ghost))]
// verus-boundary a1947739c4c3eb55fbe36d0edbf6bdd58ecfef428a3e4ec80b2903978c61942e Connect the requested profiles, host and native loader to admit_initial_inventory and the host-binding check.
pub fn validate_initial_contract(root: &Path, req: &InputRequest) -> Result<(), String> {
    admit_initial_inventory(
        root,
        &req.host_config,
        &req.profile,
        req.initial_profile.is_some(),
        || req.profile_for(true),
        validate_bound_inventory,
        |root, path| {
            let profile = crate::load_config(&no_symlink_parents(root, path)?)?;
            Ok((
                profile.schema,
                profile.policy["units"]
                    .as_object()
                    .map_or(0, |units| units.len()),
            ))
        },
    )
}
#[cfg(not(verus_keep_ghost))]
pub fn prepare(
    root: &Path,
    selection: Selection,
) -> Result<(InputRequest, PreparedCheck, Value), String> {
    let (effective, bytes, cfg, sel) =
        crate::facts_configs::load(root, ".chrono-harness/config.json")?;
    let c = declaration(&cfg)?;
    facts::git_declaration(&cfg)?;
    let (env, inherited) = environment(&cfg, &c.inputs)?;
    let source = env.get(SOURCE).map(String::as_str).unwrap_or("local");
    if !matches!(source, "local" | "ci") {
        return Err("CHRONO_CHECK_SOURCE must be local or ci".into());
    }
    let (profile, native_artifacts) = native_policy(root, &cfg, &c, source, &selection)?;
    let mut req = InputRequest {
        schema: REQUEST.into(),
        host_root: root.into(),
        source: source.into(),
        host_config: ".chrono-harness/config.json".into(),
        host_config_sha256: file_identity(&no_symlink_parents(
            root,
            ".chrono-harness/config.json",
        )?)?
        .0,
        effective_config: effective,
        effective_config_sha256: sha256(&bytes),
        profile_sha256: file_identity(&no_symlink_parents(root, &profile)?)?.0,
        profile,
        initial_profile: c
            .initial_profile
            .as_ref()
            .map(|path| -> Result<ProfileBinding, String> {
                Ok(ProfileBinding {
                    path: path.clone(),
                    sha256: file_identity(&no_symlink_parents(root, path)?)?.0,
                })
            })
            .transpose()?,
        native_artifacts,
        selection,
        prepared: None,
    };
    let profile = crate::load_selected_config(root, &req.profile)?;
    if crate::verified_git_binding::is_ci_profile(profile["schema"].as_str())
        && (profile["policy"]["registration_config"] != req.host_config
            || profile["policy"]["facts_config"] != req.host_config)
    {
        return Err(
            "short scoped profile requires matching registration_config and bound facts_config"
                .into(),
        );
    }
    if req.selection != Selection::All && profile["schema"] != units::PROFILE {
        units::full_execution_units(&profile)?
            .ok_or("full independent scopes require registered execution units")?;
    }
    req.validate()?;
    let local = source == "local";
    let action = receipt_producer(local, 0, &c.inputs.local, c.inputs.ci.as_ref())
        .ok_or("CI input binding missing")?;
    let (mut p, first) = invoke(root, &cfg, action, &env, &req)?;
    let mut receipts = vec![first];
    if receipt_count(local, req.selection == Selection::Collect) == 2 {
        req.prepared = Some(p);
        let (next, receipt) = invoke(
            root,
            &cfg,
            c.inputs
                .ci
                .as_ref()
                .ok_or("collection requires the registered CI producer binding")?,
            &env,
            &req,
        )?;
        p = next;
        receipts.push(receipt);
    }
    req.validate()?;
    let binding = json!({"schema":"chrono-prepared-check/v1","request":req,"result":p,"selection":sel.as_ref().map(|s|&s.observation),"environment":{"representation":"sha256","source":source,"inherited":inherited,"effective":environment_hashes(&env),"effective_digest":wire::digest(&env)?},"receipts":receipts});
    Ok((req, p, binding))
}
