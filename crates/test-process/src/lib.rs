#![allow(unexpected_cfgs)]
#[cfg(all(verus_keep_ghost, not(feature = "linked-identifiers")))]
use crate::verified_status::identifiers;
#[cfg(not(verus_keep_ghost))]
use chrono_harness::{verified_identifiers as identifiers, verus};
#[cfg(all(verus_keep_ghost, feature = "linked-identifiers"))]
extern crate chrono_identifiers as identifiers;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
verus! {
pub fn same_test(expected:&str, current:Option<&str>) -> (matches:bool)
    ensures matches == match current {Some(actual)=>expected@==actual@,None=>false},
{match current {Some(actual)=>identifiers::equal_text(expected,actual),None=>false}}

pub fn release_custody(verified_child: bool, retired: bool) -> (release: bool)
    ensures release == (verified_child && retired),
{ verified_child && retired }

pub const OBSERVATION_PREFIX: &'static str = "CHRONO_TEST_OBSERVATION ";

/// A child already running this exact case must not start another copy.
pub fn launch_isolated<'a,T,F:FnOnce(&'a str)->T>(
    name:&'a str, current:Option<&str>, run:F,
) -> (out:Option<T>)
    requires !(current matches Some(actual) && actual@ == name@) ==> run.requires((name,)),
    ensures if (current matches Some(actual) && actual@ == name@) { out.is_none() }
        else { out matches Some(value) && run.ensures((name,),value) },
{
    if same_test(name,current) { None } else { Some(run(name)) }
}

pub open spec fn record_start(data:Seq<u8>, at:int) -> bool {
    let prefix = OBSERVATION_PREFIX.spec_bytes();
    0 <= at < data.len() && at + prefix.len() <= data.len()
        && (at == 0 || data[at-1] == '\n' as u8)
        && data.subrange(at, at + prefix.len()) == prefix
}

pub open spec fn record_end(data:Seq<u8>, at:int, end:int) -> bool {
    0 <= at < end <= data.len()
        && (end == data.len() || data[end-1] == '\n' as u8)
        && forall|i:int| at <= i < end-1 ==> data[i] != '\n' as u8
}

fn line_end(data:&[u8], at:usize) -> (end:usize)
    requires at < data.len(),
    ensures record_end(data@,at as int,end as int),
{
    let mut i = at;
    while i < data.len()
        invariant
            at < data.len(), at <= i <= data.len(),
            forall|k:int| at <= k < i ==> data@[k] != '\n' as u8,
        decreases data.len() - i,
    {
        if data[i] == b'\n' { return i + 1; }
        i += 1;
    }
    i
}

fn begins_record(data:&[u8], at:usize) -> (found:bool)
    requires at < data.len(),
    ensures found == record_start(data@,at as int),
{
    if at > 0 && data[at-1] != b'\n' { return false; }
    let prefix = OBSERVATION_PREFIX.as_bytes();
    if data.len() - at < prefix.len() { return false; }
    let (_,tail) = data.split_at(at);
    let (bytes,_) = tail.split_at(prefix.len());
    assert(bytes@ =~= data@.subrange(at as int,at + prefix.len()));
    identifiers::equal_bytes(bytes,prefix)
}

pub open spec fn unique_record(data:Seq<u8>, result:Result<&[u8],&'static str>) -> bool {
    match result {
        Ok(raw) => exists|at:int,end:int| #[trigger] record_end(data,at,end)
            && record_start(data,at) && raw@ == data.subrange(at,end)
            && forall|i:int| #[trigger] record_start(data,i) ==> i == at,
        Err(reason) => if reason@ == "successful child omitted its observation"@ {
            forall|i:int| !#[trigger] record_start(data,i)
        } else {
            reason@ == "ambiguous child observation"@ &&
            exists|i:int,j:int| #[trigger] record_start(data,i) && #[trigger] record_start(data,j) && i < j
        },
    }
}

/// Preserve the original bytes, including CRLF or a final unterminated line.
pub fn isolated_record(data:&[u8]) -> (result:Result<&[u8],&'static str>)
    ensures unique_record(data@,result),
{
    let mut at = 0usize;
    let mut first = None::<(usize,usize)>;
    while at < data.len()
        invariant
            at <= data.len(),
            first.is_some() ==> first.unwrap().1 <= at
                && record_start(data@,first.unwrap().0 as int)
                && record_end(data@,first.unwrap().0 as int,first.unwrap().1 as int),
            forall|i:int| 0 <= i < at && #[trigger] record_start(data@,i)
                ==> (first matches Some((p,_)) && i == p),
        decreases data.len() - at,
    {
        let end = line_end(data,at);
        assert forall|k:int| at < k < end implies !#[trigger] record_start(data@,k) by {
            assert(data@[k-1] != '\n' as u8);
        }
        if begins_record(data,at) {
            if let Some((p,_)) = first {
                proof {
                    reveal_strlit("successful child omitted its observation");
                    reveal_strlit("ambiguous child observation");
                    assert("successful child omitted its observation"@.len()
                        != "ambiguous child observation"@.len());
                    assert(record_start(data@,p as int) && record_start(data@,at as int));
                }
                return Err("ambiguous child observation");
            }
            first = Some((at,end));
        }
        at = end;
    }
    let Some((start,end)) = first else {
        assert forall|i:int| !#[trigger] record_start(data@,i) by {}
        return Err("successful child omitted its observation");
    };
    let (before,_) = data.split_at(end);
    let (_,raw) = before.split_at(start);
    assert(raw@ =~= data@.subrange(start as int,end as int));
    assert forall|i:int| #[trigger] record_start(data@,i) implies i == start by {}
    Ok(raw)
}

pub const LIBTEST_PASS_PREFIX: &'static str = "test result: ok. 1 passed; 0 failed;";

pub open spec fn libtest_pass_at(stdout: Seq<u8>, start: int) -> bool {
    let prefix = LIBTEST_PASS_PREFIX.spec_bytes();
    let end = start + prefix.len();
    0 <= start && end <= stdout.len()
        && (start == 0 || stdout[start - 1] == '\n' as u8)
        && stdout.subrange(start, end) == prefix
}

/// The ASCII prefix and LF survive lossy UTF-8 decoding. Stripping a CR
/// before LF also has no effect on whether a line begins with this prefix.
pub fn isolated_test_passed(success: bool, stdout: &[u8]) -> (passed: bool)
    ensures passed == (success && exists|start: int| libtest_pass_at(stdout@, start)),
{
    let prefix = LIBTEST_PASS_PREFIX.as_bytes();
    proof {
        reveal_strlit("test result: ok. 1 passed; 0 failed;");
        vstd::utf8::encode_utf8_decode_utf8(LIBTEST_PASS_PREFIX@);
        assert(prefix@.len() > 0);
    }
    if !success || stdout.len() < prefix.len() {
        return false;
    }
    let last_start = stdout.len() - prefix.len();
    let mut start = 0;
    while start <= last_start
        invariant
            success,
            prefix@ == LIBTEST_PASS_PREFIX.spec_bytes(),
            prefix.len() > 0,
            last_start + prefix.len() == stdout.len(),
            forall|earlier: int| 0 <= earlier < start ==> !#[trigger] libtest_pass_at(stdout@, earlier),
        decreases last_start + 1 - start,
    {
        if start == 0 || stdout[start - 1] == '\n' as u8 {
            let (_, rest) = stdout.split_at(start);
            let (candidate, _) = rest.split_at(prefix.len());
            assert(candidate@ =~= stdout@.subrange(start as int, start + prefix.len()));
            if identifiers::equal_bytes(candidate, prefix) {
                assert(libtest_pass_at(stdout@, start as int));
                return true;
            }
        }
        assert(!libtest_pass_at(stdout@, start as int));
        start += 1;
    }
    false
}

/// Failure takes precedence over forwarding. Only successful runs with
/// forwarding enabled need to inspect the observation stream.
pub enum ChildResult<'a> {
    Failed,
    Quiet,
    Observation(Result<&'a [u8],&'static str>),
}

pub fn child_result<'a>(
    success:bool, stdout:&[u8], stderr:&'a [u8], forward:bool,
) -> (out:ChildResult<'a>)
    ensures if !success || !(exists|i:int| libtest_pass_at(stdout@,i)) {
        out is Failed
    } else if !forward {
        out is Quiet
    } else {
        out matches ChildResult::Observation(record) && unique_record(stderr@,record)
    },
{
    if !isolated_test_passed(success,stdout) { return ChildResult::Failed; }
    if !forward { return ChildResult::Quiet; }
    ChildResult::Observation(isolated_record(stderr))
}
}
// fork duplicates every thread's open descriptions until exec, even CLOEXEC
// capabilities that the child never intentionally consumes. Tests asserting an
// immediate last-close boundary need a process without unrelated fixture forks.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 3ce9f5c032bad094db7e915b1a5514a0e453b186a33d6e916095360da0b87456 Supply the retention test marker and empty OS environment overlay to isolated_test.
pub fn isolated_capability_test(name: &str) -> bool {
    isolated_test(name, "CHRONO_RETENTION_CAPABILITY_TEST", &[])
}

/// The Git fixture needs the same native completion and single-test result
/// check, with a private child environment instead of global PATH mutation.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 66ad2e79828ebcd1f3581deeb937b3dcfabdecd0bd23f4fe53928ecb293178db Forward the native marker and environment unchanged to run_isolated_test without an observation request.
pub fn isolated_test(name: &str, marker: &str, environment: &[(&str, std::ffi::OsString)]) -> bool {
    run_isolated_test(name, marker, environment, false)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a9a48cb0d59335586eddec65c82c0bf32a99c355e32af3edb6816bba9d1cac50 Supply the process marker and exact libtest command to launch_isolated. Pass the exit and original streams to child_result, retain both streams on failure or write its unique record to stderr.
pub fn run_isolated_test(
    name: &str,
    marker: &str,
    environment: &[(&str, std::ffi::OsString)],
    forward_observation: bool,
) -> bool {
    let Some(output) = launch_isolated(name, std::env::var(marker).ok().as_deref(), |case| {
        std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", case, "--nocapture"])
            .env(marker, case)
            .envs(environment.iter().map(|(key, value)| (key, value)))
            .output()
            .unwrap()
    }) else {
        return true;
    };
    match child_result(
        output.status.success(),
        &output.stdout,
        &output.stderr,
        forward_observation,
    ) {
        ChildResult::Failed => panic!(
            "isolated capability test failed: {}; stdout: {}; stderr: {}",
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        ),
        ChildResult::Quiet => {}
        ChildResult::Observation(Err(reason)) => panic!("{reason}"),
        ChildResult::Observation(Ok(record)) => {
            use std::io::Write;
            std::io::stderr().lock().write_all(record).unwrap();
        }
    }
    false
}

/// Run the case with private command fixtures supplied by the calling test.
#[cfg(not(verus_keep_ghost))]
pub fn isolated_git_with_observation(
    model: &std::path::Path,
    cargo: Option<&std::path::Path>,
    retirement: impl FnOnce(&std::path::Path) -> Result<bool, String>,
    forward_observation: bool,
) -> bool {
    let thread = std::thread::current();
    let name = thread.name().expect("libtest case identity");
    const MARKER: &str = "CHRONO_SELECTED_GIT_BOUNDARY";
    if same_test(name, std::env::var(MARKER).ok().as_deref()) {
        return true;
    }
    let directory = tempfile::tempdir().unwrap();
    let program = directory.path().join("git");
    std::fs::copy(model, &program).unwrap();
    if let Some(cargo) = cargo {
        std::fs::copy(cargo, directory.path().join("cargo")).unwrap();
    }
    let mut path = vec![directory.path().to_path_buf()];
    path.extend(std::env::split_paths(
        &std::env::var_os("PATH").unwrap_or_default(),
    ));
    // Own this exact private directory through the final removal decision.
    // An incidental forked copy cannot release this owner's live lock.
    let ownership =
        chrono_harness::ownership::DirectoryLease::acquire_local(directory.path(), true, None)
            .unwrap()
            .expect("new private fixture directory is available");
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let value = run_isolated_test(
            name,
            MARKER,
            &[
                ("PATH", std::env::join_paths(path).unwrap()),
                (
                    "CHRONO_TEST_CUSTODY_ROOT",
                    directory.path().join("custody").into_os_string(),
                ),
            ],
            forward_observation,
        );
        let custody = directory.path().join("custody");
        let retired = if custody.try_exists().unwrap() {
            retirement(&custody)
                .unwrap_or_else(|error| panic!("fixture retirement unknown: {error}"))
        } else {
            true
        };
        ownership
            .stable()
            .expect("original private fixture directory identity");
        (value, release_custody(true, retired))
    }));
    match result {
        Ok((value, released)) => {
            if !released {
                eprintln!(
                    "Git-boundary custody handoff (use its registered finish/maintain policy): {}",
                    directory.path().display()
                );
                let _ = directory.keep();
            } else {
                directory
                    .close()
                    .expect("released private Git fixture removal");
            }
            value
        }
        Err(error) => {
            eprintln!(
                "failed Git-boundary fixture originals: {}",
                directory.path().display()
            );
            let _ = directory.keep();
            std::panic::resume_unwind(error)
        }
    }
}
