//! Candidate-owned Git binding. Does not infer Git's delegated input closure.
#[cfg(verus_keep_ghost)]
use super::identifiers;
#[cfg(not(verus_keep_ghost))]
use crate::verified_identifiers as identifiers;
use std::collections::{BTreeMap, BTreeSet};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::{btree::btree_map_inv, iter::IteratorSpec};
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
struct ReaderSeed<B,P,R,T> {
    bound: Option<B>,
    processes: Vec<P>,
    verify_registry_batches: bool,
    blobs: BTreeMap<(String,String),R>,
    trees: BTreeMap<String,T>,
    verified_oids: BTreeSet<String>,
}

fn reader_seed<B,P,R,T>(bound: Option<B>) -> (out:ReaderSeed<B,P,R,T>)
    ensures out.bound == bound, out.processes@.len() == 0, !out.verify_registry_batches,
        out.blobs@.dom() == Set::<(String,String)>::empty(),
        out.trees@.dom() == Set::<String>::empty(), out.verified_oids@ == Set::<String>::empty(),
{
    ReaderSeed {
        bound,
        processes: Vec::new(),
        verify_registry_batches: false,
        blobs: BTreeMap::new(),
        trees: BTreeMap::new(),
        verified_oids: BTreeSet::new(),
    }
}
pub(crate) fn observe_bound<'a, B, V, F>(bound: Option<&'a B>, absent: V, observe: F) -> (out: V)
    where F: FnOnce(&'a B)->V,
    requires bound is Some ==> observe.requires((bound->Some_0,)),
    ensures match bound { None => out == absent, Some(value) => observe.ensures((value,),out) },
{
    match bound { None => absent, Some(value) => observe(value) }
}

pub(crate) fn record_bound<V, S, Observe, Put>(bound: bool, response: S, observe: Observe, put: Put)
    -> (out: S)
    where Observe: FnOnce()->V, Put: FnOnce(S,&'static str,V)->S,
    requires bound ==> observe.requires(()),
        forall|value:V| bound && #[trigger] observe.ensures((),value) ==> put.requires((response,"git_facts",value)),
    ensures if !bound { out == response } else {
        exists|value:V| #[trigger] observe.ensures((),value) && put.ensures((response,"git_facts",value),out)
    },
{
    if !bound { return response; }
    let value = observe();
    put(response,"git_facts",value)
}

pub(crate) fn map_observations<'a, R:'a, V, F>(rows: &'a [R], observe: F) -> (out: Vec<V>)
    where F: Fn(&'a R)->V,
    requires forall|i:int| 0 <= i < rows.len() ==> observe.requires((&rows@[i],)),
    ensures out@.len() == rows@.len(), forall|i:int| 0 <= i < rows.len()
        ==> #[trigger] observe.ensures((&rows@[i],),out@[i]),
{
    let mut result = Vec::with_capacity(rows.len());
    while result.len() < rows.len()
        invariant result.len() <= rows.len(),
            forall|i:int| 0 <= i < rows.len() ==> observe.requires((&rows@[i],)),
            forall|i:int| 0 <= i < result.len() ==> #[trigger] observe.ensures((&rows@[i],),result@[i]),
        decreases rows.len()-result.len(),
    {
        let index = result.len();
        let value = observe(&rows[index]);
        result.push(value);
    }
    result
}

pub(crate) fn optional_observation<S,V,F>(state: S, key: &'static str, value: Option<V>, write: F)
    -> (out: S)
    where F: FnOnce(S,&'static str,V)->S,
    requires value is Some ==> write.requires((state,key,value->Some_0)),
    ensures match value { None => out == state, Some(v) => write.ensures((state,key,v),out) },
{
    match value { None => state, Some(v) => write(state,key,v) }
}

pub(crate) fn observed_error<'a,V,F,G>(message: &'a str, observe:F, render:G) -> (out:String)
    where F:FnOnce()->V, G:FnOnce(&'a str,V)->String,
    requires observe.requires(()),
        forall|value:V| #[trigger] observe.ensures((),value) ==> render.requires((message,value)),
    ensures exists|value:V| #[trigger] observe.ensures((),value) && render.ensures((message,value),out),
{
    let value = observe();
    render(message,value)
}

pub(crate) fn open_config<'a,R,S,F>(root: R, config: &'a str, protection: bool, open:F)
    -> (out:Result<S,String>)
    where F:FnOnce(R,&'a str,bool)->Result<S,String>,
    requires open.requires((root,config,protection)),
    ensures open.ensures((root,config,protection),out),
{
    open(root,config,protection)
}

pub(crate) fn opening_result<S,V,F>(initial:V, open:F) -> (out:Result<S,(String,V)>)
    where F:FnOnce(V)->(V,Result<S,String>),
    requires open.requires((initial,)),
    ensures exists|observed:V,result:Result<S,String>| #[trigger] open.ensures((initial,),(observed,result))
        && match result { Ok(reader) => out == Ok::<S,(String,V)>(reader),
            Err(e) => out == Err::<S,(String,V)>((e,observed)) },
{
    let (observed,result) = open(initial);
    match result { Ok(reader) => Ok(reader), Err(e) => Err((e,observed)) }
}

/// An opening may record the process result even when its command failed.
/// The version decoder is reachable only after that observation.
pub(crate) fn complete_opening<S, B, Invoke, Observe, Check>(
    reader: S, argv: Vec<String>, invoke: Invoke, observe: Observe, check: Check
) -> (out: Result<S,String>)
    where Invoke: FnOnce(S,Vec<String>)->(S,Result<B,String>),
        Observe: FnOnce(S)->S, Check: FnOnce(S,B)->Result<S,String>,
    requires invoke.requires((reader,argv)),
        forall|invoked:S, result:Result<B,String>| #[trigger] invoke.ensures((reader,argv),(invoked,result))
            ==> observe.requires((invoked,)),
        forall|invoked:S, after:S, bytes:B| #[trigger] observe.ensures((invoked,),after)
            && #[trigger] invoke.ensures((reader,argv),(invoked,Ok::<B,String>(bytes)))
            ==> check.requires((after,bytes)),
        forall|s:S,b:B,checked:S| #[trigger] check.ensures((s,b),Ok::<S,String>(checked))
            ==> checked == s,
    ensures exists|invoked:S, after:S, original:Result<B,String>|
        #[trigger] observe.ensures((invoked,),after) && #[trigger] invoke.ensures((reader,argv),(invoked,original))
        && opening_outcome(after,original,check,out),
{
    let (invoked,result) = invoke(reader,argv);
    let after = observe(invoked);
    assert(observe.ensures((invoked,),after));
    assert(invoke.ensures((reader,argv),(invoked,result)));
    let ghost original = result;
    let ghost observed = after;
    let out = match result {
        Err(error) => {
            let out = Err(error);
            assert(original == Err::<B,String>(error));
            assert(opening_outcome(observed,original,check,out));
            out
        },
        Ok(bytes) => {
            assert(original == Ok::<B,String>(bytes));
            let out = check(after,bytes);
            assert(check.ensures((after,bytes),out));
            assert(out is Ok ==> out->Ok_0==after);
            assert(opening_outcome(observed,original,check,out));
            out
        },
    };
    assert(opening_outcome(observed,original,check,out));
    assert(exists|i:S,a:S,original:Result<B,String>|
        #[trigger] observe.ensures((i,),a) && #[trigger] invoke.ensures((reader,argv),(i,original))
        && opening_outcome(a,original,check,out)) by {
        assert(observe.ensures((invoked,),after));
        assert(invoke.ensures((reader,argv),(invoked,result)));
    }
    out
}

#[verifier::prophetic]
pub(crate) open spec fn opening_outcome<S,B,F:FnOnce(S,B)->Result<S,String>>(
    after: S, original:Result<B,String>, check:F, out:Result<S,String>,
) -> bool {
    match original {
        Err(error) => out == Err::<S,String>(error),
        Ok(bytes) => check.ensures((after,bytes),out) && (out is Ok ==> out->Ok_0==after),
    }
}

pub(crate) fn choose_open<T, E, Read, Historic, Current>(
    read: Read, historic: Historic, current: Current
) -> (out: Result<T,String>)
    where Read: FnOnce()->Result<(E,bool),String>, Historic:FnOnce()->T,
        Current: FnOnce(E)->Result<T,String>,
    requires read.requires(()),
        forall|config:E,legacy:bool|
            #[trigger] read.ensures((),Ok::<(E,bool),String>((config,legacy))) ==>
                if legacy { historic.requires(()) }
                else { current.requires((config,)) },
    ensures (out is Err && read.ensures((),Err::<(E,bool),String>(out->Err_0)))
        || exists|config:E,legacy:bool|
            #[trigger] read.ensures((),Ok::<(E,bool),String>((config,legacy)))
            && if legacy {
                out is Ok && historic.ensures((),out->Ok_0)
            } else { current.ensures((config,),out) },
{
    let original = read();
    let (config, legacy) = original?;
    assert(read.ensures((),Ok::<(E,bool),String>((config,legacy))));
    if legacy {
        Ok(historic())
    } else {
        current(config)
    }
}

pub(crate) fn inherited_value<F,G>(credential:bool, observed:bool, original:F, ambient:G)
    -> (out:Result<Option<String>,String>)
    where F:FnOnce()->Result<Option<String>,String>, G:FnOnce()->Result<Option<String>,String>,
    requires !credential && observed ==> original.requires(()),
        !credential && !observed ==> ambient.requires(()),
    ensures if credential {out==Ok::<Option<String>,String>(None)}
        else if observed {original.ensures((),out)} else {ambient.ensures((),out)},
{
    if credential {Ok(None)} else if observed {original()} else {ambient()}
}

pub(crate) fn selected_value<T,F,D>(selected:bool, read:F, absent:D) -> (out:Result<T,String>)
    where F:FnOnce()->Result<T,String>, D:FnOnce()->T,
    requires if selected {read.requires(())} else {absent.requires(())},
    ensures if selected {read.ensures((),out)} else {out is Ok && absent.ensures((),out->Ok_0)},
{
    if selected {read()} else {Ok(absent())}
}

pub(crate) fn prefix_open_error<F>(error:String,prefixed:bool,render:F) -> (out:String)
    where F:FnOnce(String)->String,
    requires !prefixed ==> render.requires((error,)),
    ensures if prefixed {out==error} else {render.ensures((error,),out)},
{
    if prefixed {error} else {render(error)}
}

pub(crate) fn inherited_row<S,F,G>(state:S,key:&str,value:Option<String>,insert:F,effective:G)
    -> (out:Result<S,String>)
    where F:FnOnce(S,&str,&Option<String>)->(S,bool), G:FnOnce(S,&str,String)->S,
    requires insert.requires((state,key,&value)),
        forall|next:S| value is Some && #[trigger] insert.ensures((state,key,&value),(next,false))
            ==> effective.requires((next,key,value->Some_0)),
    ensures exists|s:S,duplicate:bool| #[trigger] insert.ensures((state,key,&value),(s,duplicate))
        && if duplicate {out is Err && out->Err_0@=="duplicate inherited variable"@}
            else {
                match value {None=>out==Ok::<S,String>(s),
                    Some(v)=>out is Ok && effective.ensures((s,key,v),out->Ok_0)}
            },
{
    let (state,duplicate)=insert(state,key,&value);
    if duplicate {return Err("duplicate inherited variable".to_string());}
    match value {None=>Ok(state),Some(value)=>Ok(effective(state,key,value))}
}

pub(crate) fn admitted_environment<F>(mismatched:bool, redirected:F)
    -> (out:Result<(),Option<&'static str>>)
    where F:Fn(&'static str)->bool,
    requires !mismatched ==> redirected.requires(("GIT_DIR",))
        && (redirected.ensures(("GIT_DIR",),false) ==> redirected.requires(("GIT_WORK_TREE",)))
        && (redirected.ensures(("GIT_DIR",),false) && redirected.ensures(("GIT_WORK_TREE",),false)
            ==> redirected.requires(("GIT_INDEX_FILE",))),
    ensures if mismatched {out==Err::<(),Option<&str>>(None)} else {
        (redirected.ensures(("GIT_DIR",),true) && out==Err::<(),Option<&str>>(Some("GIT_DIR")))
        || (redirected.ensures(("GIT_DIR",),false) && (
            (redirected.ensures(("GIT_WORK_TREE",),true) && out==Err::<(),Option<&str>>(Some("GIT_WORK_TREE")))
            || (redirected.ensures(("GIT_WORK_TREE",),false) && (
                (redirected.ensures(("GIT_INDEX_FILE",),true) && out==Err::<(),Option<&str>>(Some("GIT_INDEX_FILE")))
                || (redirected.ensures(("GIT_INDEX_FILE",),false) && out==Ok::<(),Option<&str>>(()))
            ))
        ))
    },
{
    if mismatched {return Err(None);}
    if redirected("GIT_DIR") {return Err(Some("GIT_DIR"));}
    if redirected("GIT_WORK_TREE") {return Err(Some("GIT_WORK_TREE"));}
    if redirected("GIT_INDEX_FILE") {return Err(Some("GIT_INDEX_FILE"));}
    Ok(())
}

pub(crate) fn fact_program(path_program:bool,path_present:bool)->(out:Result<(),&'static str>)
    ensures out==if !path_program && !path_present {Err("facts_git requires declared PATH for tool resolution")} else {Ok(())},
{
    if !path_program && !path_present {Err("facts_git requires declared PATH for tool resolution")} else {Ok(())}
}

pub(crate) fn fact_limits(timeout:Option<u64>,limit:Option<u64>)->(out:Result<(u64,usize),&'static str>)
    ensures match timeout {
        Some(t) if t>0 => match limit {
            Some(n) if 0<n<=67108864 => out==Ok::<(u64,usize),&str>((t,n as usize)),
            _=>out==Err::<(u64,usize),&str>("invalid facts output bound"),
        },
        _=>out==Err::<(u64,usize),&str>("invalid facts timeout"),
    },
{
    let timeout=match timeout {Some(t) if t>0=>t,_=>return Err("invalid facts timeout")};
    match limit {Some(n) if n>0 && n<=64*1024*1024=>Ok((timeout,n as usize)),_=>Err("invalid facts output bound")}
}

#[verifier::prophetic]
pub(crate) open spec fn location_selected<'a,P,F:FnOnce(&'a str)->Result<P,String>,D:FnOnce(&'a P)->P>(
    input:Option<&'a str>,selected:&'a P,locate:F,fallback:D,p:P,
) -> bool {
    if input is Some {locate.ensures((input->Some_0,),Ok::<P,String>(p))}
        else {fallback.ensures((selected,),p) && p==*selected}
}

pub(crate) fn git_location<'a,P,R,F,G,H,D>(selected: &'a P, input: Option<&'a str>,
    locate:F, fallback:D, canonical:G, same:H) -> (out:Result<P,String>)
    where F:FnOnce(&'a str)->Result<P,String>, D:FnOnce(&'a P)->P,
        G:Fn(&P)->Result<R,String>, H:FnOnce(R,R)->bool,
    requires input is Some ==> locate.requires((input->Some_0,)),
        input is None ==> fallback.requires((selected,)),
        forall|p:P| input is None && #[trigger] fallback.ensures((selected,),p) ==> p==*selected && canonical.requires((&p,)),
        canonical.requires((selected,)),
        forall|p:P| input is Some && #[trigger] locate.ensures((input->Some_0,),Ok::<P,String>(p))
            ==> canonical.requires((&p,)),
        forall|a:R,b:R| same.requires((a,b)),
    ensures (input is Some && out is Err && locate.ensures((input->Some_0,),Err::<P,String>(out->Err_0)))
        || exists|p:P| #[trigger] location_selected(input,selected,locate,fallback,p)
            && ((out is Err && canonical.ensures((&p,),Err::<R,String>(out->Err_0)))
                || exists|a:R| #[trigger] canonical.ensures((&p,),Ok::<R,String>(a))
                    && ((out is Err && canonical.ensures((selected,),Err::<R,String>(out->Err_0)))
                        || exists|b:R| #[trigger] canonical.ensures((selected,),Ok::<R,String>(b))
                            && ((same.ensures((a,b),true) && out==Ok::<P,String>(p))
                                || (same.ensures((a,b),false) && out is Err
                                    && out->Err_0@=="facts_git input location does not identify selected executable"@)))),
{
    let p = match input { Some(input)=>locate(input)?, None=>fallback(selected) };
    assert(location_selected(input,selected,locate,fallback,p));
    let a=canonical(&p)?;
    let b=canonical(selected)?;
    if !same(a,b) {return Err("facts_git input location does not identify selected executable".to_string());}
    Ok(p)
}

pub(crate) fn bound_git_argv(root: &str, args: &[&str]) -> (out: Vec<String>)
    ensures out@.len() == args@.len()+4, out@[0]@ == "--no-optional-locks"@,
        out@[1]@ == "--no-replace-objects"@, out@[2]@ == "-C"@, out@[3]@ == root@,
        forall|i:int| 0 <= i < args.len() ==> #[trigger] out@[i+4]@ == args@[i]@,
{
    let mut out = vec!["--no-optional-locks".to_string(),"--no-replace-objects".to_string(),
        "-C".to_string(),root.to_string()];
    let mut index = 0;
    while index < args.len()
        invariant index <= args.len(), out@.len() == index+4,
            out@[0]@ == "--no-optional-locks"@, out@[1]@ == "--no-replace-objects"@,
            out@[2]@ == "-C"@, out@[3]@ == root@,
            forall|i:int| 0 <= i < index ==> #[trigger] out@[i+4]@ == args@[i]@,
        decreases args.len()-index,
    {
        out.push(args[index].to_string());
        index += 1;
    }
    out
}

pub(crate) fn invoke_bound_git<'a,R,T,F>(command_root:Result<&str,&'static str>,
    caller_root:R,args:&[&str],stdin:&'a [u8],literal:bool,invoke:F) -> (out:Result<T,String>)
    where F:FnOnce(R,Vec<String>,&'a [u8],bool)->Result<T,String>,
    requires forall|v:Vec<String>| command_root is Ok ==> invoke.requires((caller_root,v,stdin,literal)),
    ensures match command_root {
        Err(error)=>out is Err && out->Err_0@==error@,
        Ok(root)=>exists|v:Vec<String>| v.len()==args.len()+4 && v@[0]@=="--no-optional-locks"@
            && v@[1]@=="--no-replace-objects"@ && v@[2]@=="-C"@ && v@[3]@==root@
            && (forall|i:int| 0<=i<args.len() ==> #[trigger] v@[i+4]@==args@[i]@)
            && #[trigger] invoke.ensures((caller_root,v,stdin,literal),out),
    },
{
    let root=match command_root {Ok(root)=>root,Err(error)=>return Err(error.to_string())};
    let argv=bound_git_argv(root,args);
    invoke(caller_root,argv,stdin,literal)
}

pub(crate) fn snapshot_route<S, L, F, G>(pending: usize, limit: L, fallback: F, batch: G)
    -> (out:Result<S,String>)
    where L:FnOnce()->Result<usize,String>, F:FnOnce()->Result<S,String>,
        G:FnOnce(usize)->Result<S,String>,
    requires pending == 0 ==> fallback.requires(()),
        pending > 0 ==> limit.requires(()),
        forall|n:usize| pending > 0 && #[trigger] limit.ensures((),Ok::<usize,String>(n))
            ==> if n < 91 { fallback.requires(()) } else { batch.requires((n,)) },
    ensures if pending == 0 { fallback.ensures((),out) } else {
        (out is Err && limit.ensures((),Err::<usize,String>(out->Err_0)))
            || exists|n:usize| #[trigger] limit.ensures((),Ok::<usize,String>(n))
                && if n < 91 { fallback.ensures((),out) } else { batch.ensures((n,),out) }
    },
{
    if pending == 0 { return fallback(); }
    let maximum = limit()?;
    if maximum < 91 { fallback() } else { batch(maximum) }
}

#[verifier::prophetic]
pub(crate) open spec fn missing_prefix<'a,F:Fn(&'a String)->bool>(
    paths: &'a [String], end:int, missing:Seq<&'a String>, cached:F,
) -> bool
    decreases end,
{
    if end <= 0 { missing == Seq::<&String>::empty() }
    else {
        (cached.ensures((&paths@[end-1],),true) && missing_prefix(paths,end-1,missing,cached))
        || (cached.ensures((&paths@[end-1],),false) && missing.len()>0 && missing.last()==&paths@[end-1]
            && missing_prefix(paths,end-1,missing.drop_last(),cached))
    }
}

pub(crate) fn snapshot_pending<'a,F>(paths: &'a [String], cached:F) -> (out:Vec<&'a String>)
    where F:Fn(&'a String)->bool,
    requires forall|i:int| 0 <= i < paths.len() ==> cached.requires((&paths@[i],)),
    ensures missing_prefix(paths,paths.len() as int,out@,cached),
{
    let mut out = Vec::new();
    let mut index = 0;
    while index < paths.len()
        invariant index <= paths.len(), missing_prefix(paths,index as int,out@,cached),
            forall|i:int| 0 <= i < paths.len() ==> cached.requires((&paths@[i],)),
        decreases paths.len()-index,
    {
        let ghost before = out@;
        let present = cached(&paths[index]);
        if !present { out.push(&paths[index]); }
        proof {
            reveal_with_fuel(missing_prefix,2);
            if !present { assert(out@.drop_last() =~= before); }
            assert(missing_prefix(paths,index+1,out@,cached));
        }
        index += 1;
    }
    out
}

/// Parse the borrowed Git rows in order and append directly to the caller's
/// object vector. A malformed row takes precedence over a count mismatch.
#[verifier::prophetic]
pub(crate) open spec fn snapshot_prefix<'a,T,F:Fn(&'a str)->Result<T,String>>(
    original:Seq<Seq<u8>>, rows:Seq<&'a str>, parsed:Seq<T>, parse:F,
) -> bool {
    rows.len() == parsed.len()
    && original.take(rows.len() as int) == identifiers::inventory_record_views(rows)
    && rows.len() <= original.len()
    && forall|i:int| 0 <= i < rows.len()
        ==> #[trigger] parse.ensures((rows[i],),Ok::<T,String>(parsed[i]))
}

#[verifier::prophetic]
pub(crate) open spec fn snapshot_parse_witness<'a,T,F:Fn(&'a str)->Result<T,String>>(
    original:Seq<Seq<u8>>, count:usize, parsed:Seq<T>, parse:F, out:Result<(),String>,
    witness:(Seq<&'a str>,Option<&'a str>),
) -> bool {
    let (rows,failed) = witness;
    snapshot_prefix(original,rows,parsed,parse) && match out {
        Ok(()) => failed is None && rows.len() == original.len() && rows.len()==count,
        Err(error) => match failed {
            None => rows.len()==original.len() && rows.len()!=count
                && error@=="invalid snapshot object metadata count"@,
            Some(row) => rows.len()<original.len()
                && row.spec_bytes()==original[rows.len() as int]
                && parse.ensures((row,),Err::<T,String>(error)),
        },
    }
}

#[verifier::prophetic]
pub(crate) open spec fn snapshot_parsed<'a,T,F:Fn(&'a str)->Result<T,String>>(
    original:Seq<Seq<u8>>, count:usize, before:Seq<T>, after:Seq<T>, parse:F, out:Result<(),String>,
) -> bool {
    let parsed = after.skip(before.len() as int);
    after == before + parsed && exists|witness:(Seq<&'a str>,Option<&'a str>)|
        #[trigger] snapshot_parse_witness(original,count,parsed,parse,out,witness)
}

pub(crate) fn snapshot_parse<'a,T,F>(text:&'a str, count:usize, objects:&mut Vec<T>, parse:F)
    -> (out:Result<(),String>)
    where F:Fn(&'a str)->Result<T,String>,
    requires forall|row:&'a str| parse.requires((row,)),
    ensures snapshot_parsed(identifiers::ascii_split_records(text.spec_bytes(),10,true),
        count,old(objects)@,final(objects)@,parse,out),
{
    let start = objects.len();
    let ghost earlier = objects@;
    let ghost original = identifiers::ascii_split_records(text.spec_bytes(),10,true);
    let mut remaining = text;
    let ghost mut rows = Seq::<&'a str>::empty();
    let ghost mut parsed = Seq::<T>::empty();
    proof {
        assert(identifiers::inventory_record_views(rows) =~= Seq::<Seq<u8>>::empty());
        assert(original.take(0) =~= Seq::<Seq<u8>>::empty());
        assert(snapshot_prefix(original,rows,parsed,parse));
    }
    loop
        invariant
            forall|row:&'a str| parse.requires((row,)),
            original == identifiers::ascii_split_records(text.spec_bytes(),10,true),
            earlier == old(objects)@,
            snapshot_prefix(original,rows,parsed,parse),
            identifiers::inventory_record_views(rows)
                + identifiers::ascii_split_records(remaining.spec_bytes(),10,true) == original,
            objects@ == earlier + parsed, start == earlier.len(),
        decreases remaining.spec_bytes().len(),
    {
        let (row, tail) = identifiers::ascii_split_head(remaining,10);
        proof {
            reveal_with_fuel(identifiers::ascii_split_records,1);
            assert(identifiers::ascii_split_records(remaining.spec_bytes(),10,true)
                == seq![row.spec_bytes()] + match tail {
                    Some(next) => identifiers::ascii_split_records(next.spec_bytes(),10,true),
                    None => seq![],
                });
            assert(rows.len() < original.len());
            assert(row.spec_bytes() == original[rows.len() as int]);
        }
        let item = match parse(row) {
            Ok(item) => item,
            Err(error) => {
                assert(parse.ensures((row,),Err::<T,String>(error)));
                let out = Err(error);
                assert(snapshot_parsed(original,count,earlier,objects@,parse,out)) by {
                    reveal(snapshot_parsed);
                    assert(objects@.skip(earlier.len() as int) =~= parsed);
                    assert(snapshot_prefix(original,rows,parsed,parse));
                    assert(snapshot_parse_witness(original,count,parsed,parse,out,(rows,Some(row))));
                }
                return out;
            },
        };
        objects.push(item);
        proof {
            let prev_rows = rows;
            let prev_parsed = parsed;
            rows = rows.push(row);
            parsed = parsed.push(item);
            assert(identifiers::inventory_record_views(rows) =~=
                identifiers::inventory_record_views(prev_rows) + seq![row.spec_bytes()]);
            assert(original.take(rows.len() as int) =~= identifiers::inventory_record_views(rows));
            assert forall|i:int| 0 <= i < rows.len() implies
                #[trigger] parse.ensures((rows[i],),Ok::<T,String>(parsed[i])) by {
                if i < prev_rows.len() {
                    assert(parse.ensures((prev_rows[i],),Ok::<T,String>(prev_parsed[i])));
                } else {
                    assert(parse.ensures((row,),Ok::<T,String>(item)));
                }
            }
            assert(objects@ =~= earlier + parsed);
            assert(snapshot_prefix(original,rows,parsed,parse));
        }
        match tail {
            Some(next) => {
                assert(identifiers::inventory_record_views(rows)
                    + identifiers::ascii_split_records(next.spec_bytes(),10,true) =~= original);
                remaining = next;
            },
            None => {
                assert(rows.len() == original.len());
                assert(objects.len() - start == rows.len());
                let out = if objects.len()-start != count {
                    Err("invalid snapshot object metadata count".to_string())
                } else { Ok(()) };
                assert(snapshot_parsed(original,count,earlier,objects@,parse,out)) by {
                    reveal(snapshot_parsed);
                    assert(objects@.skip(earlier.len() as int) =~= parsed);
                    assert(snapshot_prefix(original,rows,parsed,parse));
                    assert(snapshot_parse_witness(original,count,parsed,parse,out,(rows,None)));
                }
                return out;
            },
        }
    }
}

pub(crate) fn snapshot_external<S,F,G>(source:S, inline:F, count:usize, external:G)
    -> (out:Result<S,String>)
    where F:FnOnce(S)->Result<S,String>, G:FnOnce(S)->Result<S,String>,
    requires inline.requires((source,)),
        forall|state:S| count>0 && #[trigger] inline.ensures((source,),Ok::<S,String>(state))
            ==> external.requires((state,)),
    ensures (out is Err && inline.ensures((source,),Err::<S,String>(out->Err_0)))
        || exists|state:S| #[trigger] inline.ensures((source,),Ok::<S,String>(state))
            && if count==0 { out==Ok::<S,String>(state) } else { external.ensures((state,),out) },
{
    let state = inline(source)?;
    if count==0 { Ok(state) } else { external(state) }
}

#[verifier::prophetic]
pub(crate) open spec fn snapshot_groups_result<S,F:Fn(S,usize,usize)->Result<S,String>>(
    count:usize, width:usize, first:usize, state:S, group:F, out:Result<S,String>,
) -> bool
    decreases count-first,
{
    if first>=count { out==Ok::<S,String>(state) } else {
        let end = snapshot_group_end(count,width,first);
        exists|reply:Result<S,String>| first<end<=count && #[trigger] group.ensures((state,first,end),reply)
            && match reply {
                Err(error) => out==Err::<S,String>(error),
                Ok(next) => snapshot_groups_result(count,width,end,next,group,out),
            }
    }
}

pub(crate) open spec fn snapshot_group_end(count:usize,width:usize,first:usize) -> usize {
    if count-first <= width { count } else { (first+width) as usize }
}

proof fn snapshot_group_step<S,F:Fn(S,usize,usize)->Result<S,String>>(
    count:usize,width:usize,first:usize,end:usize,state:S,group:F,reply:Result<S,String>,out:Result<S,String>,
)
    requires first<end<=count, snapshot_group_end(count,width,first)==end,
        group.ensures((state,first,end),reply),
        match reply { Err(e)=>out==Err::<S,String>(e),
            Ok(next)=>snapshot_groups_result(count,width,end,next,group,out) },
    ensures snapshot_groups_result(count,width,first,state,group,out),
{
    reveal(snapshot_groups_result);
}

pub(crate) fn snapshot_groups<S,F>(count:usize, limit:usize, initial:S, group:F) -> (out:Result<S,String>)
    where F:Fn(S,usize,usize)->Result<S,String>,
    requires limit>=91, forall|s:S,a:usize,b:usize| a<b<=count ==> group.requires((s,a,b)),
    ensures snapshot_groups_result(count,limit/91,0,initial,group,out),
{
    let width = limit/91;
    let mut first = 0;
    let mut state = initial;
    while first<count
        invariant first<=count, width>0, width==limit/91,
            forall|s:S,a:usize,b:usize| a<b<=count ==> group.requires((s,a,b)),
            forall|res:Result<S,String>| #[trigger] snapshot_groups_result(count,width,first,state,group,res)
                ==> snapshot_groups_result(count,width,0,initial,group,res),
        decreases count-first,
    {
        let end = if count-first<=width {count} else {first+width};
        assert(end == snapshot_group_end(count,width,first));
        assert(first<end<=count);
        let response = group(state,first,end);
        assert(group.ensures((state,first,end),response));
        let next = match response {
            Err(error) => {
                let out = Err(error);
                proof { snapshot_group_step(count,width,first,end,state,group,response,out); }
                return out;
            },
            Ok(next) => next,
        };
        assert forall|res:Result<S,String>|
            #[trigger] snapshot_groups_result(count,width,end,next,group,res)
            implies snapshot_groups_result(count,width,0,initial,group,res) by {
                snapshot_group_step(count,width,first,end,state,group,response,res);
            }
        first=end;
        state=next;
    }
    let out=Ok(state);
    assert(snapshot_groups_result(count,width,first,state,group,out));
    out
}

#[verifier::prophetic]
pub(crate) open spec fn snapshot_partition_step<'a,O,T,F:Fn(&'a String,&O,u64,usize)->Result<(T,u64,Option<usize>),String>>(
    path:&'a String, object:&O, before:(u64,usize,Seq<String>,Seq<T>),
    after:(u64,usize,Seq<String>,Seq<T>), allocate:F,
) -> bool {
    exists|item:T,next:u64,room:Option<usize>|
        #[trigger] allocate.ensures((path,object,before.0,before.1),Ok::<(T,u64,Option<usize>),String>((item,next,room)))
        && match room {
            Some(left) => after==(next,left,before.2.push(*path),before.3),
            None => after==(next,before.1,before.2,before.3.push(item)),
        }
}

#[verifier::prophetic]
pub(crate) open spec fn snapshot_partition_prefix<'a,O,T,F:Fn(&'a String,&O,u64,usize)->Result<(T,u64,Option<usize>),String>>(
    paths:Seq<&'a String>, objects:Seq<O>, remaining:u64, states:Seq<(u64,usize,Seq<String>,Seq<T>)>, allocate:F,
) -> bool {
    0<states.len()<=paths.len()+1 && paths.len()==objects.len()
        && states[0]==(remaining,65536,Seq::<String>::empty(),Seq::<T>::empty())
        && forall|i:int| 0<=i<states.len()-1 ==> #[trigger]
            snapshot_partition_step(paths[i],&objects[i],states[i],states[i+1],allocate)
}

pub(crate) fn partition_snapshot<'a,O,T,F>(paths:&[&'a String], objects:&[O], remaining:u64,
    allocate:F) -> (out:Result<(Vec<String>,Vec<T>),String>)
    where F:Fn(&'a String,&O,u64,usize)->Result<(T,u64,Option<usize>),String>,
    requires paths.len()==objects.len(),
        forall|i:int,n:u64,b:usize| 0<=i<paths.len() ==> allocate.requires((paths@[i],&objects@[i],n,b)),
    ensures exists|states:Seq<(u64,usize,Seq<String>,Seq<T>)>|
        #[trigger] snapshot_partition_prefix(paths@,objects@,remaining,states,allocate)
        && match out {
            Ok((inline,external)) => states.len()==paths.len()+1
                && states.last().2==inline@ && states.last().3==external@,
            Err(error) => states.len()<=paths.len()
                && allocate.ensures((paths@[states.len()-1],&objects@[states.len()-1],
                    states.last().0,states.last().1),Err::<(T,u64,Option<usize>),String>(error)),
        },
{
    let mut remaining_now = remaining;
    let mut inline_bytes = 65536usize;
    let mut inline = Vec::new();
    let mut external = Vec::new();
    let mut index = 0;
    let ghost mut states = seq![(remaining,65536usize,inline@,external@)];
    while index<paths.len()
        invariant index<=paths.len(), paths.len()==objects.len(), states.len()==index+1,
            states.last()==(remaining_now,inline_bytes,inline@,external@),
            snapshot_partition_prefix(paths@,objects@,remaining,states,allocate),
            forall|i:int,n:u64,b:usize| 0<=i<paths.len() ==> allocate.requires((paths@[i],&objects@[i],n,b)),
        decreases paths.len()-index,
    {
        let response = allocate(paths[index],&objects[index],remaining_now,inline_bytes);
        let (entry,next,room) = match response {
            Err(error) => {
                assert(snapshot_partition_prefix(paths@,objects@,remaining,states,allocate));
                return Err(error);
            },
            Ok(row) => row,
        };
        remaining_now=next;
        if let Some(left) = room {
            inline_bytes=left;
            inline.push(paths[index].clone());
        } else {
            external.push(entry);
        }
        proof {
            let next_state = (remaining_now,inline_bytes,inline@,external@);
            assert(snapshot_partition_step(paths@[index as int],&objects@[index as int],states.last(),next_state,allocate));
            let extended = states.push(next_state);
            assert forall|i:int| 0<=i<extended.len()-1 implies #[trigger]
                snapshot_partition_step(paths@[i],&objects@[i],extended[i],extended[i+1],allocate) by {
                    if i<index {
                        assert(snapshot_partition_step(paths@[i],&objects@[i],states[i],states[i+1],allocate));
                    }
                }
            states=extended;
            assert(snapshot_partition_prefix(paths@,objects@,remaining,states,allocate));
        }
        index+=1;
    }
    Ok((inline,external))
}

pub(crate) fn unpack_suffix(suffix:Option<&[u8]>) -> (out:bool)
    ensures out == (suffix is Some && suffix->Some_0.len()>0
        && forall|i:int| 0<=i<suffix->Some_0.len() ==> {
            let b = #[trigger] suffix->Some_0@[i];
            ((b'0'<=b<=b'9') || (b'a'<=b<=b'z') || (b'A'<=b<=b'Z'))
        }),
{
    let bytes = match suffix { Some(bytes) if bytes.len()>0 => bytes, _ => return false };
    let mut index = 0;
    while index<bytes.len()
        invariant index<=bytes.len(), suffix==Some(bytes), bytes.len()>0,
            forall|i:int| 0<=i<index ==> {
                let b = #[trigger] bytes@[i];
                ((b'0'<=b<=b'9') || (b'a'<=b<=b'z') || (b'A'<=b<=b'Z'))
            },
        decreases bytes.len()-index,
    {
        let b=bytes[index];
        if !((b'0'<=b && b<=b'9') || (b'a'<=b && b<=b'z') || (b'A'<=b && b<=b'Z')) { return false; }
        index+=1;
    }
    true
}

pub(crate) fn unpack_original<'a,S,V,Read,Remove,Store>(state:S,name:&'a str,read:Read,
    remove:Remove,store:Store) -> (out:Result<S,String>)
    where Read:FnOnce(&'a str)->Result<V,String>, Remove:FnOnce(&'a str)->Result<(),String>,
        Store:FnOnce(S,V)->S,
    requires read.requires((name,)),
        forall|value:V| #[trigger] read.ensures((name,),Ok::<V,String>(value)) ==> remove.requires((name,)),
        forall|value:V| #[trigger] read.ensures((name,),Ok::<V,String>(value))
            && remove.ensures((name,),Ok::<(),String>(())) ==> store.requires((state,value)),
    ensures (out is Err && read.ensures((name,),Err::<V,String>(out->Err_0)))
        || exists|value:V| #[trigger] read.ensures((name,),Ok::<V,String>(value))
            && ((out is Err && remove.ensures((name,),Err::<(),String>(out->Err_0)))
                || (out is Ok && remove.ensures((name,),Ok::<(),String>(()))
                    && store.ensures((state,value),out->Ok_0))),
{
    let value=read(name)?;
    remove(name)?;
    Ok(store(state,value))
}

#[verifier::prophetic]
pub(crate) open spec fn observation_steps<'a,S,T,F:Fn(S,&'a T)->Result<S,String>>(
    entries:&'a [T], first:usize, state:S, work:F, out:Result<S,String>,
) -> bool
    decreases entries.len()-first,
{
    if first>=entries.len() { out==Ok::<S,String>(state) } else {
        exists|next:Result<S,String>| #[trigger] work.ensures((state,&entries@[first as int]),next)
            && match next { Err(e)=>out==Err::<S,String>(e),
                Ok(next)=>observation_steps(entries,(first+1) as usize,next,work,out) }
    }
}

pub(crate) fn apply_observations<'a,S,T:'a,F>(entries:&'a [T],initial:S,work:F)
    -> (out:Result<S,String>)
    where F:Fn(S,&'a T)->Result<S,String>,
    requires forall|s:S,i:int| 0<=i<entries.len() ==> work.requires((s,&entries@[i])),
    ensures observation_steps(entries,0,initial,work,out),
{
    let mut index=0;
    let mut state=initial;
    while index<entries.len()
        invariant index<=entries.len(),
            forall|s:S,i:int| 0<=i<entries.len() ==> work.requires((s,&entries@[i])),
            forall|res:Result<S,String>| #[trigger] observation_steps(entries,index,state,work,res)
                ==> observation_steps(entries,0,initial,work,res),
        decreases entries.len()-index,
    {
        let result=work(state,&entries[index]);
        let next=match result {
            Err(e)=>{
                let out=Err(e);
                assert(observation_steps(entries,index,state,work,out));
                return out;
            },
            Ok(next)=>next,
        };
        assert forall|res:Result<S,String>| #[trigger] observation_steps(entries,(index+1) as usize,next,work,res)
            implies observation_steps(entries,0,initial,work,res) by {
                assert(observation_steps(entries,index,state,work,res));
            }
        state=next;
        index+=1;
    }
    let out=Ok(state);
    assert(observation_steps(entries,index,state,work,out));
    out
}

pub open spec fn acquired_rows_prefix(
    paths: Seq<String>, bytes: Map<Seq<char>, Seq<u8>>, rows: Seq<(String, Vec<u8>)>, count: int,
) -> bool {
    0 <= count <= paths.len() && rows.len() == count
        && (forall|j: int| 0 <= j < count ==>
            bytes.contains_key(#[trigger] paths[j]@)
            && rows[j].0@ == paths[j]@
            && rows[j].1@ == bytes[paths[j]@])
}

proof fn acquired_rows_append(
    paths: Seq<String>, bytes: Map<Seq<char>, Seq<u8>>, rows: Seq<(String, Vec<u8>)>,
    count: int, row: (String, Vec<u8>),
)
    requires acquired_rows_prefix(paths, bytes, rows, count), count < paths.len(),
        bytes.contains_key(paths[count]@), row.0@ == paths[count]@,
        row.1@ == bytes[paths[count]@],
    ensures acquired_rows_prefix(paths, bytes, rows.push(row), count + 1),
{
    let next = rows.push(row);
    assert(0 <= count + 1 <= paths.len());
    assert(next.len() == count + 1);
    assert forall|j: int| 0 <= j < count + 1 implies
        bytes.contains_key(#[trigger] paths[j]@)
        && next[j].0@ == paths[j]@
        && next[j].1@ == bytes[paths[j]@] by {
        if j < count { assert(next[j] == rows[j]); }
        else { assert(j == count); }
    }
    assert(acquired_rows_prefix(paths, bytes, next, count + 1));
}

/// 按原请求顺序重建实际取得的字节，保留重复路径；缺少任一条时拒绝。
pub fn ordered_acquired_blobs(paths: &[String], bytes: &BTreeMap<String, Vec<u8>>)
    -> (out: Option<Vec<(String, Vec<u8>)>>)
    requires vstd::laws_cmp::obeys_cmp::<String>(),
        vstd::std_specs::btree::btree_map_inv(bytes),
    ensures match out {
        Some(rows) => acquired_rows_prefix(paths@, bytes.deep_view(), rows@, paths.len() as int),
        None => exists|i: int| 0 <= i < paths.len() && !bytes.deep_view().contains_key(paths@[i]@),
    },
{
    broadcast use vstd::std_specs::btree::lemma_btree_map_get_ensures_if_obeys_cmp_deep_eq;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    let mut rows: Vec<(String, Vec<u8>)> = Vec::new();
    let mut i = 0;
    while i < paths.len()
        invariant vstd::laws_cmp::obeys_cmp::<String>(),
            vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
            vstd::std_specs::btree::btree_map_inv(bytes),
            0 <= i <= paths.len(), acquired_rows_prefix(paths@, bytes.deep_view(), rows@, i as int),
        decreases paths.len() - i,
    {
        let path = &paths[i];
        let content = match bytes.get::<String>(path) {
            Some(content) => content,
            None => { return None; },
        };
        let name = paths[i].clone();
        assert(content.deep_view() =~= content@);
        let copied = content.clone();
        let ghost before = rows@;
        proof { acquired_rows_append(paths@, bytes.deep_view(), before, i as int, (name, copied)); }
        rows.push((name, copied));
        i += 1;
    }
    Some(rows)
}

#[derive(Clone)]
struct BlobReceipt {
    process: usize,
    range: std::ops::Range<usize>,
}

/// One successful registered blob and its original acquisition coordinates.
/// Callers retain the processes. No synthetic process receipt is produced here.
pub struct RegistryBlob {
    pub path: String,
    pub bytes: Vec<u8>,
    receipt: BlobReceipt,
}

impl RegistryBlob {
    pub(crate) closed spec fn name(&self) -> Seq<char> { self.path@ }
    pub(crate) closed spec fn payload(&self) -> Seq<u8> { self.bytes@ }

    pub(crate) closed spec fn coordinates(&self) -> (usize,usize,usize) {
        (self.receipt.process,self.receipt.range.start,self.receipt.range.end)
    }
}

/// A whole show process can be reused without stripping framing bytes.
pub(crate) fn shown_blob(path: &String, process: usize, original: Vec<u8>) -> (row: RegistryBlob)
    ensures row.name() == path@, row.payload() == original@,
        row.coordinates() == (process,0usize,original.len()),
{
    RegistryBlob {
        path: path.clone(),
        receipt: BlobReceipt { process, range: 0..original.len() },
        bytes: original,
    }
}

#[verifier::prophetic]
pub(crate) open spec fn group_prefix<F:Fn(usize,usize)->Result<(usize,usize),&'static str>>(
    paths: Seq<String>, process: usize, stream: Seq<u8>, previous: Seq<RegistryBlob>,
    rows: Seq<RegistryBlob>, offsets: Seq<usize>, decode: F,
) -> bool {
    &&& previous.len() <= rows.len() <= paths.len()
    &&& rows.take(previous.len() as int) == previous
    &&& offsets.len() == rows.len() - previous.len() + 1
    &&& offsets[0] == 0
    &&& forall|j:int| previous.len() <= j < rows.len() ==> {
        let row = #[trigger] rows[j];
        let (owner,start,stop) = row.coordinates();
        let k = j - previous.len();
        &&& offsets[k] <= start <= stop < stream.len()
        &&& decode.ensures((j as usize,offsets[k]),Ok((start,stop)))
        &&& row.name() == paths[j]@
        &&& owner == process
        &&& row.payload() == stream.subrange(start as int,stop as int)
        &&& offsets[k+1] == stop + 1
    }
}

fn batch_complete(offset: usize, length: usize) -> (out: Result<(), &'static str>)
    ensures if offset == length { out == Ok::<(),&str>(()) }
        else { out == Err::<(),&str>("trailing batch blob output") },
{
    if offset == length { Ok(()) } else { Err("trailing batch blob output") }
}

/// Decode one ordered group from its own process. The next offset skips
/// exactly the frame terminator even when the payload is empty.
pub(crate) fn append_group<F>(paths: &[String], end: usize, process: usize, stream: &[u8],
    previous: Vec<RegistryBlob>, decode: F)
    -> (out: Result<Vec<RegistryBlob>,&'static str>)
    where F:Fn(usize,usize)->Result<(usize,usize),&'static str>,
    requires previous.len() <= end <= paths.len(),
        forall|i:usize,o:usize| previous.len() <= i < end && o <= stream.len()
            ==> #[trigger] decode.requires((i,o)),
        forall|i:usize,o:usize,a:usize,b:usize| previous.len() <= i < end && o <= stream.len()
            && #[trigger] decode.ensures((i,o),Ok((a,b))) ==> o <= a <= b < stream.len(),
    ensures match out {
        Ok(rows) => rows.len() == end && exists|offsets:Seq<usize>|
            #[trigger] group_prefix(paths@,process,stream@,previous@,rows@,offsets,decode)
            && offsets.last() == stream.len(),
        Err(e) => exists|rows:Seq<RegistryBlob>, offsets:Seq<usize>|
            #[trigger] group_prefix(paths@,process,stream@,previous@,rows,offsets,decode)
            && rows.len() <= end && (if rows.len() < end {
                decode.ensures((rows.len() as usize,offsets.last()),Err(e))
            } else { offsets.last() != stream.len() && e == "trailing batch blob output" }),
    },
{
    let mut rows = previous;
    let mut offset = 0usize;
    let ghost mut offsets = seq![0usize];
    assert(rows@.take(previous.len() as int) =~= previous@);
    while rows.len() < end
        invariant rows.len() <= end <= paths.len(), offset <= stream.len(), offsets.last() == offset,
            group_prefix(paths@,process,stream@,previous@,rows@,offsets,decode),
            forall|i:usize,o:usize| previous.len() <= i < end && o <= stream.len()
                ==> #[trigger] decode.requires((i,o)),
            forall|i:usize,o:usize,a:usize,b:usize| previous.len() <= i < end && o <= stream.len()
                && #[trigger] decode.ensures((i,o),Ok((a,b))) ==> o <= a <= b < stream.len(),
        decreases end - rows.len(),
    {
        let i = rows.len();
        let result = decode(i,offset);
        assert(decode.ensures((i,offset),result));
        let (start,stop) = result?;
        assert(offset <= start <= stop < stream.len());
        let (_, suffix) = stream.split_at(start);
        let (bytes, _) = suffix.split_at(stop - start);
        assert(bytes@ =~= stream@.subrange(start as int,stop as int));
        let mut copied = Vec::with_capacity(stop - start);
        copied.extend_from_slice(bytes);
        let row = RegistryBlob {
            path: paths[i].clone(),
            receipt: BlobReceipt { process, range: start..stop },
            bytes: copied,
        };
        let ghost before = rows@;
        rows.push(row);
        offset = stop + 1;
        proof {
            assert(rows@.take(previous.len() as int) =~= before.take(previous.len() as int));
            let next = offsets.push(offset);
            assert(rows@[i as int] == row);
            assert(next[(i - previous.len()) as int] == offsets.last());
            assert(row.bytes@ == stream@.subrange(start as int,stop as int));
            assert forall|j:int| previous.len() <= j < rows.len() implies {
                let r = #[trigger] rows@[j];
                let a = r.receipt.range.start;
                let b = r.receipt.range.end;
                let k = j - previous.len();
                &&& next[k] <= a <= b < stream.len()
                &&& decode.ensures((j as usize,next[k]),Ok((a,b)))
                &&& r.path@ == paths@[j]@
                &&& r.receipt.process == process
                &&& r.bytes@ == stream@.subrange(a as int,b as int)
                &&& next[k+1] == b + 1
            } by {
                if j < i {
                    assert(rows@[j] == before[j]);
                    assert(next[j-previous.len()+1] == offsets[j-previous.len()+1]);
                } else { assert(rows@[j] == row); }
            }
            assert(group_prefix(paths@,process,stream@,previous@,rows@,next,decode));
            offsets = next;
        }
    }
    batch_complete(offset,stream.len())?;
    assert(group_prefix(paths@,process,stream@,previous@,rows@,offsets,decode));
    assert(offsets.last() == stream.len());
    assert(exists|history:Seq<usize>|
        #[trigger] group_prefix(paths@,process,stream@,previous@,rows@,history,decode)
        && history.last() == stream.len());
    Ok(rows)
}

spec fn acquired_index(rows: Seq<RegistryBlob>) -> Map<Seq<char>, Seq<u8>>
    decreases rows.len(),
{
    if rows.len() == 0 { Map::empty() }
    else { acquired_index(rows.drop_last()).insert(rows.last().path@, rows.last().bytes@) }
}

fn index_acquired(rows: Vec<RegistryBlob>) -> (out: BTreeMap<String, Vec<u8>>)
    requires vstd::laws_cmp::obeys_cmp::<String>(),
    ensures btree_map_inv(&out), out.deep_view() == acquired_index(rows@),
{
    broadcast use vstd::std_specs::btree::lemma_btree_map_insert_ensures_if_obeys_cmp_deep_eq;
    let ghost all = rows@;
    let mut bytes = BTreeMap::<String, Vec<u8>>::new();
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
        vstd::std_specs::btree::lemma_btree_map_deepview_dom(bytes);
        assert(bytes.deep_view() =~= Map::empty());
    }
    let mut rows_left = rows.into_iter();
    let ghost i = 0int;
    loop
        invariant
            vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
            btree_map_inv(&bytes), all == rows@, 0 <= i <= all.len(),
            rows_left.remaining() == all.skip(i),
            bytes.deep_view() == acquired_index(all.take(i)),
        decreases all.len() - i,
    {
        let row = match rows_left.next() {
            None => {
                assert(all.take(i) =~= all);
                return bytes;
            },
            Some(row) => row,
        };
        let ghost next = all.take(i + 1);
        assert(next.drop_last() =~= all.take(i));
        assert(next.last() == row);
        assert(row.bytes.deep_view() =~= row.bytes@);
        bytes.insert(row.path, row.bytes);
        assert(bytes.deep_view() == acquired_index(next));
        proof { i = i + 1; }
    }
}

#[cfg(verus_keep_ghost)]
type BlobBytes = Map<Seq<char>, Seq<u8>>;

#[verifier::prophetic]
spec fn fill_step<'a, F: Fn(&'a String) -> Result<Vec<u8>, String>>(
    before: BlobBytes, after: BlobBytes, path: &'a String, read: F,
) -> bool {
    if before.contains_key(path@) {
        after == before
    } else {
        exists|v: Vec<u8>| #[trigger] read.ensures((path,), Ok::<Vec<u8>, String>(v))
            && after == before.insert(path@, v@)
    }
}

#[verifier::prophetic]
spec fn filled<'a, F: Fn(&'a String) -> Result<Vec<u8>, String>>(
    paths: &'a [String], initial: BlobBytes, states: Seq<BlobBytes>, read: F,
) -> bool {
    1 <= states.len() <= paths.len() + 1 && states[0] == initial
        && forall|j: int| 0 <= j < states.len() - 1 ==>
            #[trigger] fill_step(states[j], states[j + 1], &paths@[j], read)
}

#[verifier::prophetic]
spec fn completed<'a, F: Fn(&'a String) -> Result<Vec<u8>, String>>(
    paths: &'a [String], initial: BlobBytes, read: F,
    result: Result<Vec<(String, Vec<u8>)>, String>,
) -> bool {
    exists|states: Seq<BlobBytes>| #[trigger] filled(paths, initial, states, read) && {
        let i = states.len() - 1;
        match result {
            Ok(rows) => i == paths.len() && acquired_rows_prefix(paths@, states.last(), rows@, i),
            Err(e) => i < paths.len() && !states.last().contains_key(paths@[i]@)
                && read.ensures((&paths@[i],), Err::<Vec<u8>, String>(e)),
        }
    }
}

/// Newly acquired bytes take precedence. Only the first occurrence still
/// missing from the map needs the reader's original receipt.
fn complete_acquired<'a, F: Fn(&'a String) -> Result<Vec<u8>, String>>(
    paths: &'a [String], acquired: BTreeMap<String, Vec<u8>>, read: F,
) -> (out: Result<Vec<(String, Vec<u8>)>, String>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(&acquired),
        forall|i: int| 0 <= i < paths.len() ==> read.requires((&paths@[i],)),
    ensures completed(paths, acquired.deep_view(), read, out),
{
    broadcast use {
        vstd::std_specs::btree::lemma_btree_map_contains_key_ensures_if_obeys_cmp_deep_eq,
        vstd::std_specs::btree::lemma_btree_map_insert_ensures_if_obeys_cmp_deep_eq,
    };
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    let ghost initial = acquired.deep_view();
    let ghost states = seq![initial];
    let mut bytes = acquired;
    let mut i = 0;
    while i < paths.len()
        invariant
            vstd::laws_cmp::obeys_cmp::<String>(), vstd::laws_cmp::obeys_cmp_deep_eq::<String>(),
            i <= paths.len(), btree_map_inv(&bytes), initial == acquired.deep_view(),
            filled(paths, initial, states, read), states.len() == i + 1,
            states.last() == bytes.deep_view(),
            forall|j: int| 0 <= j < i ==> bytes.deep_view().contains_key(#[trigger] paths@[j]@),
            forall|j: int| 0 <= j < paths.len() ==> read.requires((&paths@[j],)),
        decreases paths.len() - i,
    {
        let path = &paths[i];
        let ghost before = bytes.deep_view();
        if !bytes.contains_key::<String>(path) {
            let value = match read(path) {
                Ok(value) => value,
                Err(e) => {
                    let out = Err(e);
                    assert(states.len() - 1 == i as int);
                    assert(read.ensures((&paths@[i as int],), Err::<Vec<u8>, String>(e)));
                    assert(completed(paths, initial, read, out)) by { reveal(completed); }
                    return out;
                },
            };
            assert(value.deep_view() =~= value@);
            bytes.insert(path.clone(), value);
            assert(bytes.deep_view() == before.insert(path@, value@));
            assert(read.ensures((path,), Ok::<Vec<u8>, String>(value)));
        }
        proof {
            let after = bytes.deep_view();
            assert(fill_step(before, after, path, read)) by { reveal(fill_step); }
            let prior = states;
            states = states.push(after);
            assert forall|j: int| 0 <= j < states.len() - 1 implies
                #[trigger] fill_step(states[j], states[j + 1], &paths@[j], read) by {
                if j < i {
                    assert(fill_step(prior[j], prior[j + 1], &paths@[j], read));
                } else { assert(j == i); }
            }
            assert(filled(paths, initial, states, read));
        }
        i += 1;
    }
    let ordered = ordered_acquired_blobs(paths, &bytes);
    assert(ordered is Some);
    let out = Ok(ordered.expect("acquired explicit registry"));
    assert(completed(paths, initial, read, out)) by { reveal(completed); }
    out
}


}

#[cfg(not(verus_keep_ghost))]
#[path = "receipt_reuse.rs"]
mod receipt_reuse;

#[cfg(not(verus_keep_ghost))]
type BlobBatch = receipt_reuse::Batch<RegistryBlob, Vec<(String, Vec<u8>)>>;

#[cfg(not(verus_keep_ghost))]
use crate::full::RequestGitSources;
#[cfg(not(verus_keep_ghost))]
use crate::{
    CommandSpec, ProcessResult, facts, no_symlink_parents, resolve_program, sha256,
    verified_git_binding, wire,
};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json as value};
#[cfg(not(verus_keep_ghost))]
use std::{
    cell::RefCell,
    fs,
    path::{Path, PathBuf},
};

#[cfg(not(verus_keep_ghost))]
pub const OBSERVATION_SCHEMA: &str = "chrono-git-facts/v2";

#[cfg(not(verus_keep_ghost))]
pub struct Reader {
    bound: Option<Bound>,
    processes: RefCell<Vec<ProcessResult>>,
    request_sources: RequestGitSources,
    pub(crate) verify_registry_batches: bool,
    // Exact immutable endpoint/path -> range of an original successful process. The root,
    // tool and environment belong to this Reader's binding, never a global cache.
    blobs: RefCell<BTreeMap<(String, String), BlobReceipt>>,
    trees: RefCell<BTreeMap<String, usize>>,
    verified_oids: RefCell<BTreeSet<String>>,
}
#[cfg(not(verus_keep_ghost))]
struct CachedBlobs<'a> {
    reader: &'a Reader,
    oid: &'a str,
}

#[cfg(not(verus_keep_ghost))]
impl verified_git_binding::RegistryMembership for CachedBlobs<'_> {
    // verus-boundary 815c84de37fbe374cd5183cacfc37bbd79e2205c5f5df67f87eb76fbd8fb1fd1 Observe the exact commit and path key in this reader’s original-receipt map.
    fn contains_path(&self, path: &str) -> bool {
        self.reader
            .blobs
            .borrow()
            .contains_key(&(self.oid.into(), path.into()))
    }
}

#[cfg(not(verus_keep_ghost))]
pub use crate::checkout::git_objects::acquire_immutable_input;
#[cfg(not(verus_keep_ghost))]
pub(crate) use crate::checkout::git_objects::matches_blob_oid;
#[cfg(not(verus_keep_ghost))]
use crate::checkout::git_objects::{self, BlobObject};
#[cfg(not(verus_keep_ghost))]
// verus-boundary 385ef6708e07f2993012b26b74275285b350b4c39a03c5688afeb682abe74a17 Provide UTF-8 decoding, BlobObject parsing and native object and input digests to read_recorded_batch.
pub(crate) fn retained_batch_blob<'a>(
    stream: &'a [u8],
    wanted: &str,
    stdin_sha256: &str,
) -> Result<Option<&'a [u8]>, String> {
    git_objects::read_recorded_batch(
        stream,
        wanted,
        stdin_sha256,
        |header, width| {
            let text = std::str::from_utf8(header).map_err(|e| e.to_string())?;
            BlobObject::parse(text, width)
        },
        BlobObject::matches,
        |input| sha256(input.as_bytes()),
    )
}
/// Acquire only explicit immutable registry paths through the caller's bounded
/// Git transport. Metadata partitions requests under the same output limit.
/// The callback returns its retained process index and exact stdout bytes.
#[cfg(not(verus_keep_ghost))]
// verus-boundary a91b35a07e2c458f269deccffe57f73cbf5cb664af37ec27f03ac754390280f5 Project Git requests, UTF-8 lines, retained streams and native hash checks into registry_inputs, registry_groups, checked_show and append_group.
pub fn acquire_registry_blobs(
    oid: &str,
    paths: &[String],
    limit: usize,
    mut git: impl FnMut(&[&str], &[u8]) -> Result<(usize, Vec<u8>), String>,
    error: impl Fn(&str) -> String,
) -> Result<Vec<RegistryBlob>, String> {
    use git_objects::RegistryRead;
    let objects = git_objects::registry_inputs(
        oid,
        paths.len(),
        limit,
        || {
            verified_git_binding::registry_paths(
                paths,
                &mut crate::facts_configs::SeenSelectorText::default(),
            )
            .map_err(|failure| match failure {
                verified_git_binding::SelectorPathError::InvalidRelative(path) => {
                    format!("invalid relative path: {path:?}")
                }
                verified_git_binding::SelectorPathError::Message(message) => error(message),
            })
        },
        || {
            let input = paths
                .iter()
                .map(|path| format!("{oid}:{path}\n"))
                .collect::<String>();
            let (_, metadata) = git(&["cat-file", "--batch-check"], input.as_bytes())?;
            let decoded = std::str::from_utf8(&metadata).ok().map(|text| {
                text.strip_suffix('\n')
                    .map(|rows| rows.split('\n').collect())
            });
            git_objects::registry_metadata(decoded, paths.len(), oid.len(), BlobObject::parse)
                .map_err(|e| error(&e))
        },
    )?;
    let (_, acquired) = git_objects::registry_groups(
        objects.as_deref(),
        limit,
        paths.len(),
        (&mut git, Vec::new()),
        |(git, mut acquired), request| {
            match request {
                RegistryRead::Show(first, expected) => {
                    let path = &paths[first];
                    let (process, original) = git_objects::checked_show(
                        expected,
                        git(&["show", &format!("{oid}:{path}")], &[]),
                        BlobObject::matches,
                        &error,
                    )?;
                    acquired.push(shown_blob(path, process, original));
                }
                RegistryRead::Batch(first, end, objects) => {
                    let input = objects[first..end]
                        .iter()
                        .map(|(object, _)| format!("{}\n", object.oid))
                        .collect::<String>();
                    let (process, original) = git(&["cat-file", "--batch"], input.as_bytes())?;
                    acquired =
                        append_group(paths, end, process, &original, acquired, |i, offset| {
                            let object = &objects[i].0;
                            let header = object.header();
                            git_objects::checked_frame(
                                &original,
                                offset,
                                header.as_bytes(),
                                object.length,
                                |bytes| object.matches(bytes),
                            )
                        })
                        .map_err(&error)?;
                }
            }
            Ok((git, acquired))
        },
    )?;
    Ok(acquired)
}

/// Original binding observations when construction fails, without decoding diagnostics.
#[derive(Debug)]
#[cfg(not(verus_keep_ghost))]
pub struct OpenFailure {
    pub message: String,
    pub observation: Value,
}
#[cfg(not(verus_keep_ghost))]
struct Bound {
    root: PathBuf,
    config_path: String,
    config_bytes: Vec<u8>,
    binding: Value,
    spec: CommandSpec,
    environment: Value,
    guard: Option<crate::facts_inputs::Guard>,
    selection: Option<crate::facts_configs::Selection>,
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary 5b49d2feda50e9d6d4b181b6c8429341995024006af98cad06517b2f2a8bf019 Project the named JSON string into required_binding_text and render its missing-field diagnostic.
fn text<'a>(v: &'a Value, key: &str) -> Result<&'a str, String> {
    verified_git_binding::required_binding_text(v[key].as_str(), key)
        .map_err(|missing| format!("{}{}", missing.prefix, missing.field))
}

/// Validate the new link without interpreting any historical config as v3.
#[cfg(not(verus_keep_ghost))]
pub struct BindingDeclaration<'a> {
    pub tool: &'a Value,
    pub input: Option<&'a Value>,
    guard: Option<Vec<Value>>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1116b7cd966981ef115ff78ba988a6871d2042bac96f226d1b15aac5f627332d Borrow JSON fields and selected original rows for binding_rows and admit_binding_tool. Supply the serde decoder and guard adapter to finish_binding.
pub fn declaration(config: &Value) -> Result<BindingDeclaration<'_>, String> {
    let current = crate::facts_configs::current(config);
    let schema = config["schema_version"].as_u64().unwrap_or_default();
    let link = config["facts_git"]
        .as_object()
        .map(|object| verified_git_binding::BindingLink {
            fields: object.len(),
            tool: object.get("tool").map(Value::as_str),
            input: object.get("input").map(Value::as_str),
            guard: object.contains_key("guard"),
        });
    let tools = config["tools"]
        .as_array()
        .map(|v| crate::facts_inputs::JsonBindingReferences(v));
    let inputs = config["environment"]["inputs"]
        .as_array()
        .map(|v| crate::facts_inputs::JsonBindingReferences(v));
    let (tool, input) =
        verified_git_binding::binding_rows(current, schema, link, tools.as_ref(), inputs.as_ref())?;
    let tool = &config["tools"][tool];
    let input = input.map(|index| &config["environment"]["inputs"][index]);
    let admitted = verified_git_binding::admit_binding_tool(
        schema,
        tool["program"].as_str(),
        (
            tool.get("expected_version").is_some(),
            tool["expected_version"].is_null(),
            tool["expected_version"].as_str(),
        ),
        tool["resolution"].as_str(),
        input.map(|input| {
            (
                input["location"].as_str(),
                input["presence"].as_str(),
                input["sha256"].as_str(),
            )
        }),
    );
    let guard = verified_git_binding::finish_binding(
        admitted,
        || {
            serde_json::from_value::<Vec<String>>(tool["version_argv"].clone())
                .map(|args| args.len())
                .map_err(|e| e.to_string())
        },
        || crate::facts_inputs::declaration(config),
    )?;
    Ok(BindingDeclaration { tool, input, guard })
}

#[cfg(not(verus_keep_ghost))]
impl Reader {
    // verus-boundary 6c9a4182f57c2b16118a85f775f529f5c80627e420588174f39dc94ee056dd88 Use reader_seed with no binding and move the resulting empty state into the native reader.
    pub fn legacy() -> Self {
        Self::from_seed(reader_seed(None))
    }
    // verus-boundary d3bfcd0ae4ea80ecd57a52716b17df47364941d39e19e39dc01cd748d66589b6 Move the seed's binding, processes, caches and batch flag into native RefCell storage and create the empty serde reference index.
    fn from_seed(seed: ReaderSeed<Bound, ProcessResult, BlobReceipt, usize>) -> Self {
        Self {
            bound: seed.bound,
            processes: RefCell::new(seed.processes),
            request_sources: RequestGitSources::default(),
            verify_registry_batches: seed.verify_registry_batches,
            blobs: RefCell::new(seed.blobs),
            trees: RefCell::new(seed.trees),
            verified_oids: RefCell::new(seed.verified_oids),
        }
    }
    // verus-boundary 0a1b6f5a14982aa62a975f806b2530973be9ebdbde363f3ef331db5d75b57397 Project native paths into open_config with source protection disabled and no prior observation.
    pub fn for_config(root: &Path, config: &str) -> Result<Self, String> {
        open_config(root, config, false, |root, config, protection| {
            Self::open(root, config, None, None, None, protection)
        })
    }
    /// Only source protection can observe a historical coordinator's local index.
    // verus-boundary ec8f505f4548ed7e5fdb894c189fe29ff0fdbb7d3476e0e948125ee79b68d3f4 Project native paths into open_config with source protection enabled and no prior observation.
    pub(crate) fn for_source_protection(root: &Path, config: &str) -> Result<Self, String> {
        open_config(root, config, true, |root, config, protection| {
            Self::open(root, config, None, None, None, protection)
        })
    }
    // verus-boundary 01194a2305122373f0dc2954e98f822dc83b542270c2ae55721ea9c3749f9c5b Provide the null serde projection to opening_result and return the actual observation from the same open on failure.
    pub fn for_config_observed(root: &Path, config: &str) -> Result<Self, OpenFailure> {
        opening_result(Value::Null, |mut observation| {
            let result = Self::open(root, config, None, None, Some(&mut observation), false);
            (observation, result)
        })
        .map_err(|(message, observation)| OpenFailure {
            message,
            observation,
        })
    }
    // verus-boundary 59e47961ddae362f868ded512a30753b1c1a399a403d952b09bedeb63e9eb0fe Supply wire validation and the same request's fields to validated_request.
    pub fn for_request(req: &wire::Request) -> Result<Self, String> {
        verified_git_binding::validated_request(req.validate(), || {
            Self::from_observations(
                &req.candidate.root,
                &req.config_path,
                &req.candidate.commit,
                &req.observations,
            )
        })
    }
    // verus-boundary e35619af34fc49f5f760bf7e557282a1beee015fce6828658051eceaacf19bd0 Project JSON, binding presence, native source indexes and candidate reads into request_sources and checked_reader.
    pub fn from_observations(
        root: &Path,
        config: &str,
        candidate: &str,
        observations: &Value,
    ) -> Result<Self, String> {
        let opened = Self::open(
            root,
            config,
            Some(&observations["environment"]),
            Some(&observations["git_facts"]),
            None,
            false,
        );
        let plan = verified_git_binding::request_sources(
            observations["git_process_encoding"].as_str(),
            crate::full::REQUEST_GIT_PROCESS,
            opened.as_ref().is_ok_and(Self::is_bound),
            observations["verified_registry_batches"].as_bool(),
            observations["git_environment_from_request"].as_bool(),
        );
        verified_git_binding::checked_reader(
            opened,
            plan,
            |mut reader, batches, environment| {
                reader.verify_registry_batches = batches;
                reader.request_sources =
                    RequestGitSources::new(&observations["git_facts"], environment);
                reader
            },
            |reader| reader.verify_config(root, candidate),
        )
    }
    // verus-boundary 8078d0aa7eceaeac594b725adabc0348c40f2be768364b9d40748b2929b88695 Project config, environment, filesystem and recorded process observations into choose_open, admitted_environment, git_location and complete_opening. Use the same reader for the original version invocation, its observation and the version check.
    fn open(
        root: &Path,
        config: &str,
        observed_env: Option<&Value>,
        prior: Option<&Value>,
        opening_observation: Option<&mut Value>,
        source_protection: bool,
    ) -> Result<Self, String> {
        let result = choose_open(
            || {
                let material = crate::facts_configs::read_local(root, config)?;
                let historical = verified_git_binding::historical_source_root(
                    source_protection,
                    material.2["schema_version"].as_u64(),
                    material.2.get("schema").is_some(),
                );
                Ok((material, historical))
            },
            Self::legacy,
            |(config_path, bytes, cfg, selection)| {
                crate::facts_configs::validate_local(config, &config_path, &cfg)?;
                let BindingDeclaration { tool, input, guard } = declaration(&cfg)?;
                let current = cfg["schema_version"] == 5;
                let credentials = selected_value(
                    current,
                    || crate::prepared::credential_environment(&cfg),
                    Default::default,
                )?;
                let (inherited, effective) = apply_observations(
                    cfg["environment"]["inherit"]
                        .as_array()
                        .ok_or("environment.inherit")?,
                    (
                        BTreeMap::<String, Option<String>>::new(),
                        BTreeMap::<String, String>::new(),
                    ),
                    |(inherited, effective), key| {
                        let key = key.as_str().ok_or("environment key")?;
                        let val = inherited_value(
                            credentials.contains(key),
                            observed_env.is_some(),
                            || {
                                let env = observed_env.expect("observed environment selected");
                                serde_json::from_value(
                                    env["inherited"]
                                        .get(key)
                                        .ok_or("missing inherited observation")?
                                        .clone(),
                                )
                                .map_err(|e| e.to_string())
                            },
                            || match std::env::var(key) {
                                Ok(v) => Ok(Some(v)),
                                Err(std::env::VarError::NotPresent) => Ok(None),
                                Err(_) => Err(format!("non UTF-8 inherited variable {key}")),
                            },
                        )?;
                        inherited_row(
                            (inherited, effective),
                            key,
                            val,
                            |(mut inherited, effective), key, value| {
                                let duplicate =
                                    inherited.insert(key.into(), value.clone()).is_some();
                                ((inherited, effective), duplicate)
                            },
                            |(inherited, mut effective), key, value| {
                                effective.insert(key.into(), value);
                                (inherited, effective)
                            },
                        )
                    },
                )?;
                let values: Vec<_> = cfg["environment"]["values"]
                    .as_object()
                    .ok_or("environment.values")?
                    .iter()
                    .collect();
                let effective = apply_observations(&values, effective, |mut effective, (k, v)| {
                    effective.insert((*k).clone(), v.as_str().ok_or("environment value")?.into());
                    Ok(effective)
                })?;
                let environment = optional_observation(
                    value!({"inherited":inherited,"effective":effective}),
                    "omitted_credentials",
                    current.then_some(credentials),
                    |mut environment, key, credentials| {
                        environment[key] = value!(credentials);
                        environment
                    },
                );
                admitted_environment(observed_env.is_some_and(|v| *v != environment), |key| {
                    effective.contains_key(key)
                })
                .map_err(|key| match key {
                    None => "Git facts environment observation mismatch".to_string(),
                    Some(key) => format!("Git facts environment redirects checkout: {key}"),
                })?;
                let program = text(tool, "program")?;
                fact_program(program.contains('/'), effective.contains_key("PATH"))?;
                let path = resolve_program(
                    root,
                    program,
                    Some(effective.get("PATH").map(String::as_str).unwrap_or("")),
                )?;
                let location = git_location(
                    &path,
                    input.map(|input| text(input, "location")).transpose()?,
                    |location| {
                        let location = Path::new(location);
                        facts::select_fixed_source_read(
                            location.is_absolute(),
                            location,
                            |location| {
                                no_symlink_parents(root, location.to_str().ok_or("input UTF-8")?)
                            },
                            |location| Ok(location.to_path_buf()),
                        )
                    },
                    |path| path.clone(),
                    |path| fs::canonicalize(path).map_err(|e| e.to_string()),
                    |location, selected| location == selected,
                )?;
                let hash = verified_git_binding::prior_digest(
                    prior.map(|original| original["binding"]["sha256"].as_str()),
                )?;
                let (timeout, limit) = fact_limits(
                    cfg["protocol"]["timeout_seconds"].as_u64(),
                    cfg["protocol"]["stdout_limit_bytes"].as_u64(),
                )?;
                let binding = value!({"tool":tool["id"],"input":input.map(|v| &v["id"]),"location":location,
                "program":program,"path":path,"sha256":hash,"version_argv":tool["version_argv"]});
                let spec = CommandSpec {
                    program: path.to_str().ok_or("tool UTF-8")?.into(),
                    args: vec![],
                    env: effective,
                    timeout_seconds: timeout,
                    output_limit_bytes: limit,
                };
                let canonical_root = fs::canonicalize(root).map_err(|e| e.to_string())?;
                let guard = crate::facts_inputs::Guard::from_declaration(&canonical_root, guard)?;
                let reader = Self::from_seed(reader_seed(Some(Bound {
                    root: canonical_root,
                    config_path,
                    config_bytes: bytes,
                    binding,
                    spec,
                    environment,
                    guard,
                    selection,
                })));
                observe_bound(prior, Ok(()), |prior| {
                    verified_git_binding::prior_schema(prior["schema"] == OBSERVATION_SCHEMA)
                        .map_err(|error| reader.error(error))?;
                    let current = reader.observation();
                    if let Some(key) = verified_git_binding::first_prior_identity_mismatch(|key| {
                        prior.get(key) == current.get(key)
                    }) {
                        return Err(
                            reader.error(&format!("missing/mismatched request Git facts {key}"))
                        );
                    }
                    Ok(())
                })?;
                let argv: Vec<String> = serde_json::from_value(tool["version_argv"].clone())
                    .map_err(|e| e.to_string())?;
                complete_opening(
                    reader,
                    argv,
                    |reader, argv| {
                        let result = reader.invoke(root, argv, &[], false);
                        (reader, result)
                    },
                    |mut reader| {
                        if let Some(first) = reader.processes.borrow().first() {
                            reader.bound.as_mut().expect("bound Git reader").binding["sha256"] =
                                value!(first.sha256);
                        }
                        if let Some(observation) = opening_observation {
                            *observation = reader.observation();
                        }
                        reader
                    },
                    |reader, bytes| {
                        let result = (|| {
                            let version = std::str::from_utf8(&bytes)
                                .map_err(|_| reader.error("non UTF-8 version"))?
                                .trim_end();
                            crate::tool_version::check(tool, "facts_git", version)
                                .map_err(|error| reader.error(&error))
                        })();
                        result.map(|()| reader)
                    },
                )
            },
        );
        result.map_err(|e: String| {
            let prefixed = e.starts_with("E_GIT_FACTS:");
            prefix_open_error(e, prefixed, |e| format!("E_GIT_FACTS: {e}"))
        })
    }
    /// V2 uses explicitly encoded lossless process streams. Request-bound readers
    /// require v2 before invoking Git; v1 inline observations are historical data.
    // verus-boundary b2a9808b1e0da3f47db68aec10c39d0de2cc338e71b729bcb5276d318c3c17be Project native binding, guard and selection into observe_bound and optional_observation. Compact and share each actual process at the index supplied by map_observations.
    pub fn observation(&self) -> Value {
        observe_bound(self.bound.as_ref(), Value::Null, |b| {
            let processes = map_observations(self.processes.borrow().as_slice(), |process| {
                let mut receipt = crate::full::compact_process(&value!(process))
                    .expect("process engine preserves original stream identities");
                self.request_sources.share(&mut receipt);
                receipt
            });
            let observed = value!({"schema":OBSERVATION_SCHEMA,"config_path":b.config_path,
                "config_sha256":sha256(&b.config_bytes),"binding":b.binding,"environment":b.environment,
                "processes":processes,"input_closure_complete":false});
            let observed = optional_observation(
                observed,
                "inputs",
                b.guard.as_ref(),
                |mut observed, key, guard| {
                    observed[key] = guard.observation.clone();
                    observed
                },
            );
            optional_observation(
                observed,
                "selection",
                b.selection.as_ref(),
                |mut observed, key, selection| {
                    observed[key] = selection.observation.clone();
                    observed
                },
            )
        })
    }
    // verus-boundary b3a2b3fc784901388961f71161a4d0830acbf6a447e3711cc08e789518804010 Expose only the presence of the native Git binding to request_sources and bound_read.
    pub fn is_bound(&self) -> bool {
        self.bound.is_some()
    }
    // verus-boundary 62100ca4537adfa616c3c90ff6b44e142af59349f775fba067977f5c22401f63 Supply native binding presence and the same reader's observation to record_bound for insertion into serde outputs.
    pub fn record(&self, response: &mut wire::Response) {
        record_bound(
            self.bound.is_some(),
            response,
            || self.observation(),
            |response, key, value| {
                response.outputs.insert(key.into(), value);
                response
            },
        );
    }
    // verus-boundary 013abe729aed8bdda9d643864cd93f8b48aca90839caaa8c86d078eb8f82c28e Render the original message and the same reader's observation selected by observed_error as serde diagnostics.
    fn error(&self, message: &str) -> String {
        observed_error(
            message,
            || self.observation(),
            |message, observation| {
                format!(
                    "E_GIT_FACTS: {}",
                    value!({"message":message,"observation":observation})
                )
            },
        )
    }
    // verus-boundary 69123996d4474f1d1a6cac3be8d87f6eb52cfd43c6f2d1ac8cfbb240f3cb7ac8 Bind the native files, executable_unchanged observations and input guard to verify_live_binding.
    fn unchanged(&self, check_executable_bytes: bool) -> Result<(), String> {
        let binding = self
            .bound
            .as_ref()
            .map(|b| verified_git_binding::LiveBinding {
                selector: b
                    .selection
                    .as_ref()
                    .map(|s| (s.path.as_str(), s.bytes.as_slice())),
                config: (b.config_path.as_str(), b.config_bytes.as_slice()),
                read: move |path: &str| {
                    fs::read(no_symlink_parents(&b.root, path)?).map_err(|e| e.to_string())
                },
                executable: move |check_bytes| {
                    let path = resolve_program(
                        &b.root,
                        text(&b.binding, "program")?,
                        Some(b.spec.env.get("PATH").map(String::as_str).unwrap_or("")),
                    )?;
                    receipt_reuse::executable_unchanged(
                        path == Path::new(&b.spec.program),
                        check_bytes,
                        || {
                            let actual = sha256(&fs::read(&path).map_err(|e| e.to_string())?);
                            let expected = b.binding["sha256"]
                                .as_str()
                                .map(str::to_owned)
                                .unwrap_or_else(|| self.processes.borrow()[0].sha256.clone());
                            Ok::<_, String>(actual == expected)
                        },
                        || {
                            Ok(fs::canonicalize(text(&b.binding, "location")?)
                                .map_err(|e| e.to_string())?
                                == fs::canonicalize(&path).map_err(|e| e.to_string())?)
                        },
                    )
                },
                guard: b.guard.as_ref().map(|g| move || g.unchanged(&b.root)),
            });
        verified_git_binding::verify_live_binding(binding, check_executable_bytes)
    }
    /// Resolved registry or snapshot paths in an already verified immutable
    /// commit retain framing, guards and original process receipts.
    // verus-boundary 8fe057f7c776acd5f722a50363811b07268b5129e8f28cd9042dd4639a6b3699 Supply acquired Git originals and same-commit receipt reads to index_acquired and complete_acquired.
    pub(crate) fn immutable_blobs(
        &self,
        root: &Path,
        oid: &str,
        paths: &[String],
    ) -> Result<Vec<(String, Vec<u8>)>, String> {
        match self.acquire_blob_batch(root, oid, paths, true)? {
            receipt_reuse::Batch::Cached(rows) => Ok(rows),
            receipt_reuse::Batch::Acquired(blobs) => {
                complete_acquired(paths, index_acquired(blobs), |path| {
                    self.blob_with_reuse(root, oid, path)
                })
            }
        }
    }
    // verus-boundary b81c2aaa3e779c4e17915364bd31aaad7baf7933a67fa4d412702ff5989e716e Prefetch retains the original process entries without copying cached stdout ranges.
    fn acquire_missing_blobs(
        &self,
        root: &Path,
        oid: &str,
        paths: &[String],
    ) -> Result<BlobBatch, String> {
        self.acquire_blob_batch(root, oid, paths, false)
    }
    /// For ordered, entirely cached requests, check the binding before and
    /// after the whole in-memory copy. Prefetch never needs output rows.
    // verus-boundary 40682fefe95914b450d0e5cb47f5df92f121f6b1723b2a1c00a84b32ddc1d9a6 Supply native root, binding, cache and Git callbacks to guarded, missing_blob_paths, acquire_selected and finish_batch. Bind each receipt to the same reader, commit and path.
    fn acquire_blob_batch(
        &self,
        root: &Path,
        oid: &str,
        paths: &[String],
        ordered: bool,
    ) -> Result<BlobBatch, String> {
        receipt_reuse::guarded(
            || {
                receipt_reuse::check_binding(self.check_root(root), || {
                    self.unchanged(true).map_err(|e| self.error(&e))
                })
            },
            || {
                let pending = verified_git_binding::missing_blob_paths(
                    paths,
                    &CachedBlobs { reader: self, oid },
                    &mut crate::facts_configs::SeenSelectorText::default(),
                )
                .map_err(|invalid| format!("invalid relative path: {invalid:?}"))?;
                let missing = pending.len();
                let acquired = verified_git_binding::acquire_selected(
                    Ok(pending),
                    self.bound.as_ref().map(|b| b.spec.output_limit_bytes),
                    |paths, limit| {
                        acquire_registry_blobs(
                            oid,
                            &paths,
                            limit,
                            |args, input| {
                                let bytes = self.git_input(root, args, input, false)?;
                                Ok((
                                    receipt_reuse::last_process(self.processes.borrow().len())
                                        .map_err(|e| self.error(e))?,
                                    bytes,
                                ))
                            },
                            |message| self.error(message),
                        )
                    },
                    |_, blob| {
                        self.blobs
                            .borrow_mut()
                            .insert((oid.into(), blob.path.clone()), blob.receipt.clone());
                    },
                )?;
                receipt_reuse::finish_batch(
                    ordered,
                    self.can_reuse_oid(oid),
                    paths.len(),
                    missing,
                    acquired,
                    || {
                        let receipts = self.blobs.borrow();
                        complete_acquired(paths, BTreeMap::new(), |path| {
                            let receipt = receipts
                                .get(&(oid.into(), path.clone()))
                                .ok_or_else(|| self.error("missing original Git blob receipt"))?;
                            self.copy_receipt(receipt)
                        })
                    },
                )
            },
            || self.check_root(root),
            || self.unchanged(true).map_err(|e| self.error(&e)),
        )
    }
    /// Keep source bytes out of the judge request when the checkout cannot
    /// supply a large fixed blob. Git writes its unfiltered object into a
    /// private directory, and the normal snapshot writer checks and owns it.
    // verus-boundary 39840c35b089b6633210b3ce1d740ceddb41b7a0970ff2d933164fe03a9d1f4f Supply the exact cache keys, tree entries, Git streams and file operations to snapshot_pending, snapshot_route, snapshot_groups, streaming snapshot_parse, partition_snapshot, snapshot_external and unpack_original.
    pub(crate) fn acquire_snapshot_blobs(
        &self,
        root: &Path,
        commit: &str,
        tree: &facts::Tree,
        missing: &[String],
        remaining: u64,
        bytes: &mut BTreeMap<String, Vec<u8>>,
    ) -> Result<(), String> {
        let pending = snapshot_pending(missing, |path| {
            self.blobs
                .borrow()
                .contains_key(&(commit.into(), path.clone()))
        });
        let object_for = |path: &String| {
            tree.get(&facts::TreePath::from_text(path))
                .ok_or_else(|| self.error("missing fixed snapshot tree entry"))
        };
        snapshot_route(
            pending.len(),
            || {
                self.bound
                    .as_ref()
                    .map(|bound| bound.spec.output_limit_bytes)
                    .ok_or("missing binding".to_string())
            },
            || {
                self.acquire_missing_blobs(root, commit, missing)
                    .map(|_| ())
            },
            |limit| {
                let objects = snapshot_groups(
                    pending.len(),
                    limit,
                    Vec::new(),
                    |mut objects, first, end| {
                        let group = &pending[first..end];
                        let input = apply_observations(group, String::new(), |mut input, path| {
                            input.push_str(&object_for(path)?.oid);
                            input.push('\n');
                            Ok(input)
                        })?;
                        let raw = self.git_input(
                            root,
                            &["cat-file", "--batch-check"],
                            input.as_bytes(),
                            false,
                        )?;
                        let metadata =
                            std::str::from_utf8(&raw).map_err(|e| self.error(&e.to_string()))?;
                        let metadata = metadata.strip_suffix('\n').ok_or_else(|| {
                            self.error("invalid snapshot object metadata terminator")
                        })?;
                        snapshot_parse(metadata, group.len(), &mut objects, |row| {
                            BlobObject::parse(row, commit.len())
                        })
                        .map_err(|e| self.error(&e))?;
                        Ok(objects)
                    },
                )?;
                // Small objects share one Git batch. Cap their aggregate source data
                // so a large deletion of many small files stays bounded as well.
                let (inline, external) = partition_snapshot(
                    &pending,
                    &objects,
                    remaining,
                    |path, object, remaining, inline_bytes| {
                        let entry = object_for(path)?;
                        let (next, budget) = git_objects::snapshot_allocation(
                            object.length,
                            limit,
                            &object.oid,
                            &entry.oid,
                            remaining,
                            inline_bytes,
                        )
                        .map_err(|e| self.error(e))?;
                        Ok(((path, entry, object.length), next, budget))
                    },
                )?;
                snapshot_external(
                    bytes,
                    |bytes| {
                        self.acquire_missing_blobs(root, commit, &inline)?;
                        Ok(bytes)
                    },
                    external.len(),
                    |bytes| {
                        let scratch =
                            tempfile::tempdir().map_err(|e| self.error(&e.to_string()))?;
                        let directory = scratch
                            .path()
                            .to_str()
                            .ok_or("snapshot scratch path UTF-8")?;
                        let git_dir = self.git(root, &["rev-parse", "--absolute-git-dir"])?;
                        let git_dir = std::str::from_utf8(&git_dir)
                            .map_err(|e| self.error(&e.to_string()))?
                            .strip_suffix('\n')
                            .ok_or("invalid absolute Git directory")?;
                        if !Path::new(git_dir).is_absolute() {
                            return Err(self.error("invalid absolute Git directory"));
                        }
                        apply_observations(&external, bytes, |bytes, (path, entry, length)| {
                            let name = self.git(
                                root,
                                &[
                                    "-C",
                                    directory,
                                    "--git-dir",
                                    git_dir,
                                    "unpack-file",
                                    &entry.oid,
                                ],
                            )?;
                            let name = std::str::from_utf8(&name)
                                .ok()
                                .and_then(|s| s.strip_suffix('\n'))
                                .filter(|s| {
                                    unpack_suffix(s.strip_prefix(".merge_file_").map(str::as_bytes))
                                })
                                .ok_or_else(|| self.error("invalid Git unpack-file output"))?;
                            unpack_original(
                                bytes,
                                name,
                                |name| {
                                    facts::file_blob(
                                        scratch.path(),
                                        name,
                                        &entry.oid,
                                        *length as u64,
                                    )
                                    .filter(|raw| raw.len() == *length)
                                    .ok_or_else(|| {
                                        self.error(
                                    "unpacked snapshot blob differs from fixed tree or length",
                                )
                                    })
                                },
                                |name| {
                                    fs::remove_file(scratch.path().join(name))
                                        .map_err(|e| self.error(&e.to_string()))
                                },
                                |bytes, raw| {
                                    bytes.insert((*path).clone(), raw);
                                    bytes
                                },
                            )
                        })
                    },
                )
                .map(|_| ())
            },
        )
    }
    // verus-boundary 23611cdf3ea1f779c53ec9ba0c8cd91d08859e8680ca50b33b96f3bf6d25ed5f Project bound paths and bytes into verify_fixed_config and supply native Git reads and diagnostic observations.
    pub fn verify_config(&self, root: &Path, candidate: &str) -> Result<(), String> {
        let binding = self.bound.as_ref().map(|bound| {
            let selector = bound
                .selection
                .as_ref()
                .map(|file| (file.path.as_str(), file.bytes.as_slice()));
            let config = (bound.config_path.as_str(), bound.config_bytes.as_slice());
            (selector, config)
        });
        verified_git_binding::verify_fixed_config(
            candidate,
            binding,
            |oid, path| self.blob(root, oid, path),
            |message| self.error(message),
        )
    }
    // verus-boundary f25fa880248c3a2a1ca8eaa8a33d289e6af33e87aa028af4aaf030f4f10b8184 Project the native selector and render the target selected by registry_path.
    pub(crate) fn registry_target(
        &self,
        entry: &str,
    ) -> Option<crate::facts_configs::RegistryTarget<'_>> {
        let selection = self
            .bound
            .as_ref()
            .and_then(|b| b.selection.as_ref())
            .map(|s| (s.path.as_str(), s.registry_path.as_str()));
        git_objects::registry_path(entry, selection).map(|path| {
            crate::facts_configs::RegistryTarget {
                path,
                platform: None,
            }
        })
    }
    // verus-boundary d64492305c2e5cd8680bb003a01baada6d7c11d6cc352e2e98152945a90b25d4 Supply legacy and observed Git transports to bound_read.
    pub fn git(&self, root: &Path, args: &[&str]) -> Result<Vec<u8>, String> {
        git_objects::bound_read(
            self.is_bound(),
            || facts::git(root, args),
            || self.git_input(root, args, &[], false),
        )
    }
    // verus-boundary 90d45dfb18e1ab2577f5677bd9407bd04594f7c6e4a5b2c1761a7c17e306deb4 Supply literal-path legacy and observed transports to bound_read.
    pub(crate) fn literal_inventory(&self, root: &Path, args: &[&str]) -> Result<Vec<u8>, String> {
        git_objects::bound_read(
            self.is_bound(),
            || facts::git_inventory(root, args, true),
            || self.git_input(root, args, &[], true),
        )
    }
    /// Only an exact successful batch response proves absence. Process errors,
    /// wrong types and malformed responses are never converted to missing history.
    // verus-boundary e1749fde25d5e59f71d69d77e146f399fc59f9fa977198f2b6eb65918931e08a Render the Git query and exact commit_response alternatives and attach native process diagnostics.
    pub fn commit_available(&self, root: &Path, oid: &str) -> Result<bool, String> {
        facts::full_oid(oid)?;
        let bytes = self.git_input(
            root,
            &["cat-file", "--batch-check=%(objectname) %(objecttype)"],
            format!("{oid}\n").as_bytes(),
            false,
        )?;
        git_objects::commit_response(
            &bytes,
            format!("{oid} commit\n").as_bytes(),
            format!("{oid} missing\n").as_bytes(),
        )
        .map_err(|e| self.error(e))
    }
    // verus-boundary d9ecea913747be35f6c8a19c8d40791be85d7ce0ed187164a028acea7f72f830 Supply the native bound root, actual invocation root, arguments, stdin and literal inventory flag to invoke_bound_git.
    fn git_input(
        &self,
        root: &Path,
        args: &[&str],
        input: &[u8],
        literal_inventory: bool,
    ) -> Result<Vec<u8>, String> {
        let command_root = self
            .bound
            .as_ref()
            .ok_or("missing binding")
            .and_then(|bound| bound.root.to_str().ok_or("root UTF-8"));
        invoke_bound_git(
            command_root,
            root,
            args,
            input,
            literal_inventory,
            |root, argv, input, literal| self.invoke(root, argv, input, literal),
        )
    }
}
