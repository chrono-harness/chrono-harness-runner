//! 实际 CI 选择类型、完整字段身份与规范参数。
use super::identifiers::equal_text;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

#[cfg_attr(not(verus_keep_ghost), derive(Debug, serde::Serialize, serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields))]
pub enum Scope {
    Unit { unit: String },
    Collect { manifest: String },
}

/// A request selects a scope before a producer supplies the collection manifest.
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields))]
pub enum Selection {
    All,
    Unit { unit: String },
    Collect,
}

fn scoped_short_args(unit: Option<&String>) -> (args: Vec<String>)
    ensures match unit {
        Some(id) => args.len() == 2 && args@[0]@ == "--unit"@ && args@[1]@ == id@,
        None => args.len() == 1 && args@[0]@ == "--collect"@,
    },
{
    let mut args = Vec::new();
    if let Some(id) = unit {
        args.push("--unit".to_string());
        args.push(id.clone());
    } else {
        args.push("--collect".to_string());
    }
    args
}

impl Selection {
    pub(crate) fn from_short_args(args: &[&str]) -> (out: Option<Self>)
        ensures if args.len() == 0 { out == Some(Self::All) }
            else if args.len() == 1 && args@[0]@ == "--collect"@ { out == Some(Self::Collect) }
            else if args.len() == 2 && args@[0]@ == "--unit"@ {
                match out {
                    Some(Self::Unit { unit }) => unit@ == args@[1]@,
                    _ => false,
                }
            } else { out is None },
    {
        if args.len() == 0 { Some(Self::All) }
        else if args.len() == 1 && equal_text(args[0], "--collect") { Some(Self::Collect) }
        else if args.len() == 2 && equal_text(args[0], "--unit") {
            Some(Self::Unit { unit: args[1].to_owned() })
        } else { None }
    }

    pub fn argv(&self) -> (args: Vec<String>)
        ensures match self {
            Self::All => args.len() == 0,
            Self::Unit { unit } => args.len() == 2 && args@[0]@ == "--unit"@ && args@[1]@ == unit@,
            Self::Collect => args.len() == 1 && args@[0]@ == "--collect"@,
        },
    {
        match self {
            Self::All => Vec::new(),
            Self::Unit { unit } => scoped_short_args(Some(unit)),
            Self::Collect => scoped_short_args(None),
        }
    }

    pub fn matches(&self, scope: &Option<Scope>) -> (accepted: bool)
        ensures accepted == match self {
            Self::All => scope is None,
            Self::Unit { unit } => match scope {
                Some(Scope::Unit { unit: actual }) => unit@ == actual@,
                _ => false,
            },
            Self::Collect => scope matches Some(Scope::Collect { .. }),
        },
    {
        match (self, scope) {
            (Self::All, None) | (Self::Collect, Some(Scope::Collect { .. })) => true,
            (Self::Unit { unit: a }, Some(Scope::Unit { unit: b })) => equal_text(a.as_str(), b.as_str()),
            _ => false,
        }
    }
}

pub open spec fn same_scope(first: &Scope, second: &Scope) -> bool {
    match (first, second) {
        (Scope::Unit { unit: a }, Scope::Unit { unit: b }) => a@ == b@,
        (Scope::Collect { manifest: a }, Scope::Collect { manifest: b }) => a@ == b@,
        _ => false,
    }
}

impl Clone for Scope {
    fn clone(&self) -> (out: Self)
        ensures same_scope(&out, self),
    {
        match self {
            Self::Unit { unit } => Self::Unit { unit: unit.clone() },
            Self::Collect { manifest } => Self::Collect { manifest: manifest.clone() },
        }
    }
}

#[cfg(verus_keep_ghost)]
impl vstd::std_specs::cmp::PartialEqSpecImpl for Scope {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &Self) -> bool { same_scope(self, other) }
}

impl PartialEq for Scope {
    fn eq(&self, other: &Self) -> (equal: bool)
        ensures equal == same_scope(self, other),
    {
        match (self, other) {
            (Self::Unit { unit: first }, Self::Unit { unit: second }) =>
                equal_text(first.as_str(), second.as_str()),
            (Self::Collect { manifest: first }, Self::Collect { manifest: second }) =>
                equal_text(first.as_str(), second.as_str()),
            _ => false,
        }
    }
}

impl Eq for Scope {}

impl Scope {
    /// A report takes the branch for this scope and passes its original field.
    pub(crate) fn dispatch_report_path<U, C>(&self, unit_report: U, collection_report: C)
        -> (out: Result<String, String>)
        where U: FnOnce(&String) -> Result<String, String>,
            C: FnOnce(&String) -> Result<String, String>,
        requires match self {
            Self::Unit { unit } => unit_report.requires((unit,)),
            Self::Collect { manifest } => collection_report.requires((manifest,)),
        },
        ensures match self {
            Self::Unit { unit } => unit_report.ensures((unit,), out),
            Self::Collect { manifest } => collection_report.ensures((manifest,), out),
        },
    {
        match self {
            Self::Unit { unit } => unit_report(unit),
            Self::Collect { manifest } => collection_report(manifest),
        }
    }

    pub fn short_argv(&self) -> (args: Vec<String>)
        ensures match self {
            Self::Unit { unit } => args.len() == 2
                && args@[0]@ == "--unit"@ && args@[1]@ == unit@,
            Self::Collect { .. } => args.len() == 1 && args@[0]@ == "--collect"@,
        },
    {
        match self {
            Self::Unit { unit } => scoped_short_args(Some(unit)),
            Self::Collect { .. } => scoped_short_args(None),
        }
    }

    pub(crate) fn profile_argv(&self, version: Option<i64>) -> (args: Vec<String>)
        ensures match self {
            Self::Unit { unit } => args.len() == 2 && args@[0]@ == "--unit"@ && args@[1]@ == unit@,
            Self::Collect { manifest } => args.len() >= 1 && args@[0]@ == "--collect"@
                && (if version == Some(5i64) { args.len() == 1 }
                    else { args.len() == 2 && args@[1]@ == manifest@ }),
        },
    {
        let mut args = self.short_argv();
        if version != Some(5i64) {
            if let Self::Collect { manifest } = self { args.push(manifest.clone()); }
        }
        args
    }

    pub fn argv(&self) -> (args: [String; 2])
        ensures match self {
            Self::Unit { unit } => args@[0]@ == "--unit"@ && args@[1]@ == unit@,
            Self::Collect { manifest } => args@[0]@ == "--collect"@ && args@[1]@ == manifest@,
        },
    {
        match self {
            Self::Unit { unit } => ["--unit".to_string(), unit.clone()],
            Self::Collect { manifest } => ["--collect".to_string(), manifest.clone()],
        }
    }
}

}
