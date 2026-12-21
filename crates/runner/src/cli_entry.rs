//! Command routing for the binary and the public library entry.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Mode {
    Inherited, Exec, Native, Service(Service), JudgePipeline,
    Command(Command), Prepare, Judge, Ordinary,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Service {
    ObservedTool, ToolVersion, CompilerOutput, GitFacts, JudgeEvidence,
    SourceCoverage, SelectedHost, InstalledQuery, CheckInvocation,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Command { Run, Observe, Record }

pub(crate) fn classify(name: Option<&str>) -> (mode: Mode)
    ensures match name {
        None => mode == Mode::Ordinary,
        Some(s) =>
            (mode == Mode::Inherited <==> s@ == "inherited-descriptors-v1"@) &&
            (mode == Mode::Exec <==> s@ == "exec-with-descriptors-v1"@) &&
            (mode == Mode::Native <==> s@ == "native-source-v1"@) &&
            (mode == Mode::Service(Service::ObservedTool) <==> s@ == "observed-tool-v1"@) &&
            (mode == Mode::Service(Service::ToolVersion) <==> s@ == "tool-version-v1"@) &&
            (mode == Mode::Service(Service::CompilerOutput) <==> s@ == "compiler-output-v1"@) &&
            (mode == Mode::Service(Service::GitFacts) <==> s@ == "git-facts-v1"@) &&
            (mode == Mode::Service(Service::JudgeEvidence) <==> s@ == "judge-evidence-v1"@) &&
            (mode == Mode::Service(Service::SourceCoverage) <==> s@ == "source-coverage-v1"@) &&
            (mode == Mode::Service(Service::SelectedHost) <==> s@ == "selected-host-config-v1"@) &&
            (mode == Mode::Service(Service::InstalledQuery) <==> s@ == "installed-query-v1"@) &&
            (mode == Mode::Service(Service::CheckInvocation) <==> s@ == "check-invocation-v1"@) &&
            (mode == Mode::JudgePipeline <==> s@ == "judge-pipeline"@) &&
            (mode == Mode::Command(Command::Run) <==> s@ == "run-command-v1"@) &&
            (mode == Mode::Command(Command::Observe) <==> s@ == "observed-command-v1"@) &&
            (mode == Mode::Command(Command::Record) <==> s@ == "record-command-v1"@) &&
            (mode == Mode::Prepare <==> s@ == "prepare-command-v1"@) &&
            (mode == Mode::Judge <==> s@ == "judge-command-v1"@),
    },
{
    let s = match name { Some(text) => text, None => return Mode::Ordinary };
    if s == "inherited-descriptors-v1" { return Mode::Inherited; }
    if s == "exec-with-descriptors-v1" { return Mode::Exec; }
    if s == "native-source-v1" { return Mode::Native; }
    if s == "observed-tool-v1" { return Mode::Service(Service::ObservedTool); }
    if s == "tool-version-v1" { return Mode::Service(Service::ToolVersion); }
    if s == "compiler-output-v1" { return Mode::Service(Service::CompilerOutput); }
    if s == "git-facts-v1" { return Mode::Service(Service::GitFacts); }
    if s == "judge-evidence-v1" { return Mode::Service(Service::JudgeEvidence); }
    if s == "source-coverage-v1" { return Mode::Service(Service::SourceCoverage); }
    if s == "selected-host-config-v1" { return Mode::Service(Service::SelectedHost); }
    if s == "installed-query-v1" { return Mode::Service(Service::InstalledQuery); }
    if s == "check-invocation-v1" { return Mode::Service(Service::CheckInvocation); }
    if s == "judge-pipeline" { return Mode::JudgePipeline; }
    if s == "run-command-v1" { return Mode::Command(Command::Run); }
    if s == "observed-command-v1" { return Mode::Command(Command::Observe); }
    if s == "record-command-v1" { return Mode::Command(Command::Record); }
    if s == "prepare-command-v1" { return Mode::Prepare; }
    if s == "judge-command-v1" { return Mode::Judge; }
    Mode::Ordinary
}

pub(crate) enum Compiler { Pack, Select, Service }

pub(crate) fn compiler(mode: Mode, arg: Option<&str>) -> (out: Compiler)
    ensures (out is Pack) == (mode == Mode::Service(Service::CompilerOutput) && (arg matches Some(s) && s@ == "pack-cargo-roots"@)),
        (out is Select) == (mode == Mode::Service(Service::CompilerOutput) && (arg matches Some(s) && s@ == "select-cargo-bin"@)),
{
    if let Mode::Service(Service::CompilerOutput) = mode {
        if let Some(s) = arg {
            if s == "pack-cargo-roots" { return Compiler::Pack; }
            if s == "select-cargo-bin" { return Compiler::Select; }
        }
    }
    Compiler::Service
}

pub(crate) fn pack_roots(roots: Option<Vec<String>>) -> (out: Result<Vec<String>,u8>)
    ensures match roots {
        None => out == Err::<Vec<String>,u8>(1),
        Some(paths) => if paths.len() == 0 { out == Err::<Vec<String>,u8>(2) }
            else { out == Ok::<Vec<String>,u8>(paths) },
    },
{
    match roots {
        None => Err(1),
        Some(paths) => if paths.len() == 0 { Err(2) } else { Ok(paths) },
    }
}

pub(crate) fn cargo_bin<'a>(fields: &[Option<&'a str>]) -> (out: Option<(&'a str,Option<&'a str>)>)
    ensures if fields.len() == 1 && fields@[0] is Some {
        out == Some((fields@[0]->Some_0,None::<&str>))
    } else if fields.len() == 2 && fields@[0] is Some && fields@[1] is Some {
        out == Some((fields@[0]->Some_0,fields@[1]))
    } else { out is None },
{
    if fields.len() != 1 && fields.len() != 2 { return None; }
    let manifest = fields[0]?;
    if fields.len() == 1 { Some((manifest,None)) }
    else { Some((manifest,Some(fields[1]?))) }
}

pub(crate) fn prepare<'a>(fields: &[Option<&'a str>]) -> (out: Result<[&'a str;2],&'static str>)
    ensures if fields.len() != 2 {
        out == Err::<[&str;2],&str>("E_USAGE: prepare-command-v1 PROGRAM OPERATION")
    } else if fields@[0] is None || fields@[1] is None {
        out == Err::<[&str;2],&str>("E_USAGE: non UTF-8 command")
    } else {
        out is Ok && out->Ok_0[0] == fields@[0]->Some_0 && out->Ok_0[1] == fields@[1]->Some_0
    },
{
    if fields.len() != 2 { return Err("E_USAGE: prepare-command-v1 PROGRAM OPERATION"); }
    match (fields[0],fields[1]) {
        (Some(p),Some(op)) => Ok([p,op]),
        _ => Err("E_USAGE: non UTF-8 command"),
    }
}

pub(crate) fn judge_flag(first: Option<&str>) -> (out: (&'static str,usize))
    ensures if first matches Some(flag) && flag@ == "--inherited"@ {
        out == ("inherited",1usize)
    } else if first matches Some(flag) && flag@ == "--admission-result"@ {
        out == ("admission-result",1usize)
    } else { out == ("registered",0usize) },
{
    if let Some(flag) = first {
        if flag == "--inherited" { return ("inherited",1); }
        if flag == "--admission-result" { return ("admission-result",1); }
    }
    ("registered",0)
}

pub(crate) struct Judge<'a> {
    pub name: &'a str,
    pub version: &'a str,
    pub program: [&'a str;2],
    pub error: &'a str,
    pub native: &'static str,
    pub rest: &'a [String],
}

pub(crate) fn judge(args: &[String]) -> (out: Option<Judge<'_>>)
    ensures out.is_some() == (args.len() >= 6),
        out.is_some() ==> {
            let value = out.unwrap();
            &&& value.name@ == args@[1]@ && value.version@ == args@[2]@
            &&& value.program[0]@ == args@[3]@ && value.program[1]@ == args@[4]@
            &&& value.error@ == args@[5]@
            &&& if args.len() > 6 && args@[6]@ == "--inherited"@ {
                value.native == "inherited" && value.rest@ == args@.skip(7)
            } else if args.len() > 6 && args@[6]@ == "--admission-result"@ {
                value.native == "admission-result" && value.rest@ == args@.skip(7)
            } else { value.native == "registered" && value.rest@ == args@.skip(6) }
        },
{
    if args.len() < 6 { return None; }
    let flag = if args.len() > 6 { Some(args[6].as_str()) } else { None };
    let (native, skip) = judge_flag(flag);
    Some(Judge {
        name: args[1].as_str(), version: args[2].as_str(),
        program: [args[3].as_str(), args[4].as_str()],
        error: args[5].as_str(), native, rest: args.split_at(6+skip).1,
    })
}

pub(crate) struct Pipeline<'a> {
    pub name: &'a str,
    pub version: &'a str,
    pub producer: [&'a str;2],
    pub evaluator: [&'a str;2],
    pub rest: &'a [String],
}

pub(crate) fn pipeline(args: &[String]) -> (out: Option<Pipeline<'_>>)
    ensures out.is_some() == (args.len() >= 7),
        out.is_some() ==> {
            let value = out.unwrap();
            &&& value.name@ == args@[1]@ && value.version@ == args@[2]@
            &&& value.producer[0]@ == args@[3]@ && value.producer[1]@ == args@[4]@
            &&& value.evaluator[0]@ == args@[5]@ && value.evaluator[1]@ == args@[6]@
            &&& value.rest@ == args@.skip(7)
        },
{
    if args.len() < 7 { return None; }
    Some(Pipeline {
        name: args[1].as_str(), version: args[2].as_str(),
        producer: [args[3].as_str(), args[4].as_str()],
        evaluator: [args[5].as_str(), args[6].as_str()],
        rest: args.split_at(7).1,
    })
}

pub(crate) fn command_exit<E,F>(result: Result<(),E>, report: F) -> (status: u8)
    where F: FnOnce(E),
    requires result is Err ==> report.requires((result->Err_0,)),
    ensures match result { Ok(()) => status == 0, Err(e) => status == 2 && report.ensures((e,),()) },
{
    match result { Ok(()) => 0, Err(e) => { report(e); 2 } }
}

pub(crate) fn publish<E,L,W>(diagnostic: bool, log: L, write: W) -> (status: u8)
    where L: FnOnce(), W: FnOnce() -> Result<u8,E>,
    requires diagnostic ==> log.requires(()), write.requires(()),
    ensures diagnostic ==> log.ensures((),()),
        exists|result:Result<u8,E>| #[trigger] write.ensures((),result)
            && status == match result { Ok(code) => code, Err(_) => 2u8 },
{
    if diagnostic { log(); }
    let result = write();
    assert(write.ensures((),result));
    match result { Ok(code) => code, Err(_) => 2 }
}

pub(crate) fn decoded<T,E,Valid,Invalid>(args: Result<T,E>, valid: Valid, invalid: Invalid)
    -> (code: u8)
    where Valid: FnOnce(T) -> u8, Invalid: FnOnce(E) -> u8,
    requires args is Ok ==> valid.requires((args->Ok_0,)),
        args is Err ==> invalid.requires((args->Err_0,)),
    ensures match args {
        Ok(values) => valid.ensures((values,),code),
        Err(position) => invalid.ensures((position,),code),
    },
{
    match args { Ok(values) => valid(values), Err(position) => invalid(position) }
}

// The inherited check sees argv, logged commands omit argv[0], services see only the tail.
pub(crate) fn valid_arity(mode: Mode, count: usize) -> (ok: bool)
    ensures ok == match mode {
        Mode::Inherited => count == 2,
        Mode::Command(_) => count == 1,
        Mode::Service(_) => count == 0,
        _ => false,
    },
{
    match mode {
        Mode::Inherited => count == 2,
        Mode::Command(_) => count == 1,
        Mode::Service(_) => count == 0,
        _ => false,
    }
}

pub(crate) fn native_usage(kind: Option<&str>) -> (usage: &'static str)
    ensures usage@ == if kind matches Some(k) && k@ == "lean-import"@ {
        "lean-import SOURCE CONSUMER SOURCE_MODULE CONSUMER_MODULE"@
    } else if kind matches Some(k) && k@ == "lake-config"@ {
        "lake-config SOURCE CONSUMER CONSUMER_MODULE"@
    } else if kind matches Some(k) && k@ == "python-case"@ {
        "python-case SOURCE CONSUMER CLASS.METHOD"@
    } else { "KIND SOURCE CONSUMER"@ },
{
    if let Some(k) = kind {
        if k == "lean-import" { return "lean-import SOURCE CONSUMER SOURCE_MODULE CONSUMER_MODULE"; }
        if k == "lake-config" { return "lake-config SOURCE CONSUMER CONSUMER_MODULE"; }
        if k == "python-case" { return "python-case SOURCE CONSUMER CLASS.METHOD"; }
    }
    "KIND SOURCE CONSUMER"
}
}

#[cfg(not(verus_keep_ghost))]
use crate::{
    diagnostic_session, dispatch, log_cli_error, logged_main, publish_native_output, verified_cli,
};

/// 字符串入口共用无损 OS 参数边界；原生路径入口沿用 logged_main。
#[cfg(not(verus_keep_ghost))]
// verus-boundary 890ae5a16c2beecf53dc0077c922501897a8754b7532ed6fe5d878d239b6eac3 OS argv capture and conversion for the logger and raw byte diagnostic. decoded selects the callback.
pub fn logged_text_main(producer: &str, work: impl FnOnce(&[String]) -> u8) -> u8 {
    let native: Vec<_> = std::env::args_os().collect();
    let decoded: Vec<_> = native.iter().map(|argument| argument.to_str()).collect();
    self::decoded(
        verified_cli::decoded_arguments(&decoded),
        |arguments| {
            let arguments: Vec<_> = arguments.into_iter().skip(1).map(str::to_owned).collect();
            logged_main(producer, || work(&arguments))
        },
        |position| {
            diagnostic_session::invalid_argument(
                producer,
                position.argv_index,
                native[position.argv_index].as_encoded_bytes(),
            )
        },
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 60ce7a660a9b263d85e02847f99dd2391a1b0a7b5d13bc42d458a3ab5827bf0a Borrows native arguments and wires dispatch to the logger and OS output writer. publish owns diagnostic selection and write status.
pub(super) fn dispatch_cli(arguments: &[String]) -> u8 {
    let arguments: Vec<_> = arguments.iter().map(String::as_str).collect();
    let output = dispatch(&arguments);
    publish(
        !output.stderr.is_empty(),
        || log_cli_error(&output.stderr),
        || publish_native_output(&output),
    )
}
