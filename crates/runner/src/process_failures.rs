//! Process failures keep their first cause and all later evidence, in order.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

/// A custom IO payload can be absent, a recorded failure, or an opaque error.
/// Only the last case needs the explicit unrecorded-source marker.
pub(crate) fn io_payload<S,T,R,D,W,U>(state:S, source:Option<T>, downcast:D, wrap:W, unknown:U)
    -> (out:S)
    where D:FnOnce(T) -> Option<R>, W:FnOnce(S,R) -> S, U:FnOnce(S) -> S,
    requires source is Some ==> downcast.requires((source->Some_0,)),
        forall|r:R| wrap.requires((state,r)), unknown.requires((state,)),
    ensures match source {
        None => out == state,
        Some(s) => exists|recorded:Option<R>| #[trigger] downcast.ensures((s,),recorded)
            && match recorded {
                Some(cause) => wrap.ensures((state,cause),out),
                None => unknown.ensures((state,),out),
            },
    },
{
    let Some(s) = source else { return state; };
    let recorded = downcast(s);
    assert(downcast.ensures((s,),recorded));
    match recorded { Some(cause) => wrap(state,cause), None => unknown(state) }
}

pub(crate) fn native_code(raw:Option<i32>) -> (out:Option<i64>)
    ensures match raw {
        Some(n) => out == Some(n as i64),
        None => out is None,
    },
{
    match raw { Some(n) => Some(n as i64), None => None }
}

pub(crate) fn push_related<T>(items:&mut Vec<(String,T)>, role:String, cause:T)
    ensures final(items)@ == old(items)@.push((role,cause)),
{
    items.push((role,cause));
}

pub(crate) fn project_related<'a,T,R,F>(items:&'a [(String,T)], project:F) -> (out:Vec<R>)
    where F:Fn(&'a String,&'a T) -> R,
    requires forall|role:&'a String,cause:&'a T| project.requires((role,cause)),
    ensures out.len() == items.len(),
        forall|i:int| 0 <= i < items.len() ==>
            project.ensures((&items@[i].0,&items@[i].1),#[trigger] out@[i]),
{
    let mut out = Vec::with_capacity(items.len());
    let mut i = 0;
    while i < items.len()
        invariant i <= items.len(), out.len() == i,
            forall|role:&'a String,cause:&'a T| project.requires((role,cause)),
            forall|j:int| 0 <= j < i ==>
                project.ensures((&items@[j].0,&items@[j].1),#[trigger] out@[j]),
        decreases items.len() - i,
    {
        let item = &items[i];
        let value = project(&item.0,&item.1);
        assert(project.ensures((&items@[i as int].0,&items@[i as int].1),value));
        out.push(value);
        i += 1;
    }
    out
}

pub open spec fn optional<T>(item:Option<T>) -> Seq<T> {
    match item { Some(value) => seq![value], None => Seq::empty() }
}

/// Preserve the reporting order across the four independently joined sources.
pub(crate) fn evidence_order<T>(publication:Option<T>, input:Option<T>, mut stdout:Vec<T>, mut stderr:Vec<T>)
    -> (out:Vec<T>)
    ensures out@ == optional(publication) + optional(input) + stdout@ + stderr@,
{
    let mut all = Vec::new();
    if let Some(p) = publication { all.push(p); }
    if let Some(i) = input { all.push(i); }
    assert(all@ =~= optional(publication) + optional(input));
    all.append(&mut stdout);
    all.append(&mut stderr);
    all
}

pub(crate) fn record_source<T,S,F>(source:Option<T>, record:F) -> (out:Option<S>)
    where F:FnOnce(T) -> S,
    requires source is Some ==> record.requires((source->Some_0,)),
    ensures match source {
        None => out is None,
        Some(s) => out is Some && record.ensures((s,),out->Some_0),
    },
{
    match source { None => None, Some(s) => Some(record(s)) }
}

pub(crate) fn terminal_signal<S,F>(previous:Option<String>, signal:S, describe:F)
    -> (out:Option<String>)
    where S:FnOnce() -> Option<i32>, F:FnOnce(i32) -> String,
    requires previous is None ==> signal.requires(()),
        previous is None ==> forall|n:i32| describe.requires((n,)),
    ensures if previous is Some { out == previous }
        else { exists|seen:Option<i32>| #[trigger] signal.ensures((),seen)
            && match seen {
                Some(s) => out is Some && describe.ensures((s,),out->Some_0),
                None => out is None,
            }
        },
{
    if previous.is_some() { return previous; }
    let seen = signal();
    assert(signal.ensures((),seen));
    primary(previous,seen,describe)
}

pub(crate) fn output_limit<F>(previous:Option<String>, exceeded:bool, append:F) -> (out:Option<String>)
    where F:FnOnce(String) -> String,
    requires forall|s:String| append.requires((s,)),
    ensures if !exceeded {
        out == previous
    } else { match previous {
        None => out is Some && out->Some_0@ == "process output limit exceeded"@,
        Some(s) => if s@ == "process output limit exceeded"@ { out == previous }
            else { out is Some && append.ensures((s,),out->Some_0) },
    } },
{
    if !exceeded { return previous; }
    match previous {
        Some(s) if s.as_str() == "process output limit exceeded" => Some(s),
        Some(s) => Some(append(s)),
        None => Some("process output limit exceeded".to_string()),
    }
}

pub(crate) fn input_failure<E,F,P,W>(result:Result<(),E>, broken_pipe:P, failure:W) -> (out:Option<F>)
    where P:FnOnce(&E) -> bool, W:FnOnce(E) -> F,
    requires result is Err ==> broken_pipe.requires((&result->Err_0,)),
        forall|e:E| failure.requires((e,)),
    ensures match result {
        Ok(()) => out is None,
        Err(e) => (out is None && broken_pipe.ensures((&e,),true))
            || (out is Some && broken_pipe.ensures((&e,),false) && failure.ensures((e,),out->Some_0)),
    },
{
    let Err(e) = result else { return None; };
    let closed = broken_pipe(&e);
    assert(broken_pipe.ensures((&e,),closed));
    if closed { None } else { Some(failure(e)) }
}

/// A typed failure always wins, even when a fallback string is also available.
pub(crate) fn primary<T,M,F>(detail:Option<T>, message:Option<M>, fallback:F) -> (out:Option<T>)
    where F:FnOnce(M) -> T,
    requires detail is None && message is Some ==> fallback.requires((message->Some_0,)),
    ensures match detail {
        Some(d) => out == Some(d),
        None => match message {
            None => out is None,
            Some(m) => out is Some && fallback.ensures((m,),out->Some_0),
        },
    },
{
    if detail.is_some() { return detail; }
    match message { Some(m) => Some(fallback(m)), None => None }
}

pub(crate) fn subsequent<T,F>(detail:Option<T>, next:T, append:F) -> (out:T)
    where F:FnOnce(T,T) -> T,
    requires detail is Some ==> append.requires((detail->Some_0,next)),
    ensures match detail {
        None => out == next,
        Some(d) => append.ensures((d,next),out),
    },
{
    match detail { Some(d) => append(d,next), None => next }
}

pub(crate) fn join_message(message:String) -> (out:Option<String>)
    ensures if message@.len() == 0 { out is None } else { out == Some(message) },
{
    if message.is_empty() { None } else { Some(message) }
}

}
