//! Reuse only observed receipts belonging to the current bound reader.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub(crate) enum Source<R> { Direct, Capture, Cached(R) }

/// Only ordered reads that found every receipt before acquisition can copy
/// inside the existing batch guard. Prefetch and mixed batches stay separate.
pub(crate) enum Batch<T, R> { Acquired(Vec<T>), Cached(R) }

pub(crate) fn finish_batch<T,R,E,F>(
    ordered: bool, verified: bool, requested: usize, pending: usize, acquired: Vec<T>, copy: F,
) -> (out: Result<Batch<T,R>,E>)
    where F: FnOnce() -> Result<R,E>,
    requires ordered && verified && requested > 0 && pending == 0 ==> copy.requires(()),
    ensures if ordered && verified && requested > 0 && pending == 0 {
        match out {
            Ok(Batch::Cached(rows)) => copy.ensures((),Ok::<R,E>(rows)),
            Err(e) => copy.ensures((),Err::<R,E>(e)),
            _ => false,
        }
    } else { out == Ok::<_,E>(Batch::<T,R>::Acquired(acquired)) },
{
    if ordered && verified && requested > 0 && pending == 0 {
        Ok(Batch::Cached(copy()?))
    } else {
        Ok(Batch::Acquired(acquired))
    }
}

pub(crate) fn source<R,E,G,L>(eligible: bool, root: G, lookup: L)
    -> (out: Result<Source<R>,E>)
    where G: FnOnce() -> Result<(),E>, L: FnOnce() -> Option<R>,
    requires eligible ==> root.requires(()),
        eligible && root.ensures((),Ok::<(),E>(())) ==> lookup.requires(()),
    ensures if !eligible { out is Ok && out->Ok_0 is Direct } else {
        match out {
            Err(e) => root.ensures((),Err::<(),E>(e)),
            Ok(s) => root.ensures((),Ok::<(),E>(())) && match s {
                Source::Direct => false,
                Source::Capture => lookup.ensures((),None::<R>),
                Source::Cached(r) => lookup.ensures((),Some(r)),
            },
        }
    },
{
    if !eligible { return Ok(Source::Direct); }
    root()?;
    Ok(match lookup() { Some(r) => Source::Cached(r), None => Source::Capture })
}

/// Do not return cached data after drift. Preserve the earliest failed guard.
pub(crate) fn guarded<T,E,B,R,G,A>(before: B, read: R, root: G, after: A)
    -> (out: Result<T,E>)
    where B: FnOnce() -> Result<(),E>, R: FnOnce() -> Result<T,E>,
        G: FnOnce() -> Result<(),E>, A: FnOnce() -> Result<(),E>,
    requires before.requires(()),
        before.ensures((),Ok::<(),E>(())) ==> read.requires(()),
        forall|v:T| before.ensures((),Ok::<(),E>(())) && #[trigger] read.ensures((),Ok::<T,E>(v))
            ==> root.requires(()),
        forall|v:T| before.ensures((),Ok::<(),E>(())) && #[trigger] read.ensures((),Ok::<T,E>(v))
            && root.ensures((),Ok::<(),E>(())) ==> after.requires(()),
    ensures match out {
        Ok(v) => before.ensures((),Ok::<(),E>(())) && read.ensures((),Ok::<T,E>(v))
            && root.ensures((),Ok::<(),E>(())) && after.ensures((),Ok::<(),E>(())),
        Err(e) => before.ensures((),Err::<(),E>(e)) ||
            (before.ensures((),Ok::<(),E>(())) && (read.ensures((),Err::<T,E>(e)) ||
                ((exists|v:T| #[trigger] read.ensures((),Ok::<T,E>(v))) &&
                    (root.ensures((),Err::<(),E>(e)) ||
                        (root.ensures((),Ok::<(),E>(())) && after.ensures((),Err::<(),E>(e))))))),
    },
{
    before()?;
    let value = read()?;
    root()?;
    after()?;
    Ok(value)
}

pub(crate) fn obtain<T,E,R,H,F,W>(selected: Source<R>, hit: H, fresh: F, record: W)
    -> (out: Result<T,E>)
    where H: FnOnce(R) -> Result<T,E>, F: FnOnce() -> Result<T,E>, W: FnOnce(&T) -> Result<(),E>,
    requires selected is Cached ==> hit.requires((selected->Cached_0,)),
        !(selected is Cached) ==> fresh.requires(()),
        forall|t:T| selected is Capture && #[trigger] fresh.ensures((),Ok::<T,E>(t)) ==> record.requires((&t,)),
    ensures match selected {
        Source::Cached(r) => hit.ensures((r,),out),
        Source::Direct => fresh.ensures((),out),
        Source::Capture => match out {
            Ok(v) => fresh.ensures((),Ok::<T,E>(v)) && record.ensures((&v,),Ok::<(),E>(())),
            Err(e) => fresh.ensures((),Err::<T,E>(e)) || (exists|v:T|
                #[trigger] fresh.ensures((),Ok::<T,E>(v)) && record.ensures((&v,),Err::<(),E>(e))),
        },
    },
{
    if let Source::Cached(r) = selected { return hit(r); }
    let value = fresh()?;
    if matches!(selected, Source::Capture) { record(&value)?; }
    Ok(value)
}

pub(crate) fn last_process(count: usize) -> (out: Result<usize,&'static str>)
    ensures match out {
        Ok(index) => index + 1 == count,
        Err(e) => count == 0 && e@ == "missing original Git process"@,
    },
{
    if count == 0 { Err("missing original Git process") } else { Ok(count - 1) }
}

pub(crate) fn receipt_bytes(bytes: &[u8], start: usize, end: usize)
    -> (out: Result<&[u8],&'static str>)
    ensures if start <= end <= bytes.len() {
        out is Ok && out->Ok_0@ == bytes@.subrange(start as int,end as int)
    } else { out == Err::<&[u8],&str>("invalid Git blob receipt range") },
{
    if start > end || end > bytes.len() { return Err("invalid Git blob receipt range"); }
    let (_,tail) = bytes.split_at(start);
    let (payload,_) = tail.split_at(end-start);
    assert(payload@ =~= bytes@.subrange(start as int,end as int));
    Ok(payload)
}

pub(crate) fn process_output<'a,F>(failure: Option<&'a str>, code: i32, stdout: &'a [u8], exit: F)
    -> (out: Result<&'a [u8],String>)
    where F: FnOnce(i32) -> String,
    requires failure is None && code != 0 ==> exit.requires((code,)),
    ensures match failure {
        Some(e) => out is Err && out->Err_0@ == e@,
        None => if code == 0 { out == Ok::<&[u8],String>(stdout) }
            else { out is Err && exit.ensures((code,),out->Err_0) },
    },
{
    if let Some(error) = failure { return Err(error.to_string()); }
    if code != 0 { return Err(exit(code)); }
    Ok(stdout)
}

pub(crate) fn check_binding<E,F>(root: Result<(),E>, unchanged: F) -> (out: Result<(),E>)
    where F: FnOnce() -> Result<(),E>,
    requires root is Ok ==> unchanged.requires(()),
    ensures match root { Err(e) => out == Err::<(),E>(e), Ok(()) => unchanged.ensures((),out) },
{
    root?;
    unchanged()
}

pub(crate) fn original<T>(processes: &[T], index: usize) -> (out: Result<&T,&'static str>)
    ensures if index < processes.len() { out == Ok::<&T,&str>(&processes@[index as int]) }
        else { out == Err::<&T,&str>("missing original Git process") },
{
    if index < processes.len() { Ok(&processes[index]) }
    else { Err("missing original Git process") }
}

pub(crate) fn root_matches(same: bool) -> (out: Result<(),&'static str>)
    ensures if same { out is Ok } else { out == Err::<(),&str>("Git facts root mismatch") },
{
    if same { Ok(()) } else { Err("Git facts root mismatch") }
}

/// Preserve the short circuit between path, optional byte check and canonical location.
pub(crate) fn executable_unchanged<E,H,L>(same_path: bool, check_bytes: bool, hash: H, location: L)
    -> (out: Result<bool,E>)
    where H: FnOnce() -> Result<bool,E>, L: FnOnce() -> Result<bool,E>,
    requires same_path && check_bytes ==> hash.requires(()),
        same_path && (!check_bytes || hash.ensures((),Ok::<bool,E>(true))) ==> location.requires(()),
    ensures if !same_path { out == Ok::<bool,E>(false) }
        else if !check_bytes { location.ensures((),out) }
        else {
            (hash.ensures((),Ok::<bool,E>(true)) && location.ensures((),out)) ||
            (out != Ok::<bool,E>(true) && hash.ensures((),out))
        },
{
    if !same_path { return Ok(false); }
    if check_bytes && !hash()? { return Ok(false); }
    location()
}
}

#[cfg(not(verus_keep_ghost))]
use super::{BlobReceipt, Reader, facts};
#[cfg(not(verus_keep_ghost))]
use std::path::Path;

#[cfg(not(verus_keep_ghost))]
impl Reader {
    // verus-boundary 0d735dd06696dfa3cd28b4ccb25b990369d55484e9d6baed5c184928baec8407 Project native path canonicalization and attach reader observations to root_matches.
    pub(super) fn check_root(&self, root: &Path) -> Result<(), String> {
        let bound = self.bound.as_ref().ok_or("missing binding")?;
        let actual = std::fs::canonicalize(root).map_err(|e| self.error(&e.to_string()))?;
        root_matches(actual == bound.root).map_err(|e| self.error(e))
    }

    // verus-boundary fcf58b29ac8e494a50136df7779f919842be2c1f773f88c98bbc63142bc38707 Read retained process stdout through original and receipt_bytes inside a guarded single or batch read.
    pub(super) fn copy_receipt(&self, receipt: &BlobReceipt) -> Result<Vec<u8>, String> {
        let processes = self.processes.borrow();
        let process = original(&processes, receipt.process).map_err(|e| self.error(e))?;
        receipt_bytes(
            &process.stdout_bytes,
            receipt.range.start,
            receipt.range.end,
        )
        .map(<[u8]>::to_vec)
        .map_err(|e| self.error(e))
    }

    // verus-boundary 628b8c60e90a5ff8abf98579248b87eed9fb0037d54655f8b212affedbeaf8ea Bind blob map and Git transport to source, obtain and guarded, using copy_receipt for the recorded range.
    pub(crate) fn blob_with_reuse(
        &self,
        root: &Path,
        oid: &str,
        path: &str,
    ) -> Result<Vec<u8>, String> {
        let key = || (oid.to_string(), path.to_string());
        let selected = source(
            self.can_reuse_oid(oid),
            || self.check_root(root),
            || self.blobs.borrow().get(&key()).cloned(),
        )?;
        obtain(
            selected,
            |receipt| {
                guarded(
                    || self.unchanged(true).map_err(|e| self.error(&e)),
                    || self.copy_receipt(&receipt),
                    || self.check_root(root),
                    || self.unchanged(true).map_err(|e| self.error(&e)),
                )
            },
            || self.git(root, &["show", &format!("{oid}:{path}")]),
            |bytes| {
                let process =
                    last_process(self.processes.borrow().len()).map_err(|e| self.error(e))?;
                self.blobs.borrow_mut().insert(
                    key(),
                    BlobReceipt {
                        process,
                        range: 0..bytes.len(),
                    },
                );
                Ok(())
            },
        )
    }

    // verus-boundary a547e5c1eb360cbec9ae7a35eb1f9c56e40c54577811295c2bc1567e263e6c56 Supply the tree cache, parser and Git transport to source, obtain and guarded.
    pub(crate) fn tree_with_reuse(&self, root: &Path, oid: &str) -> Result<facts::Tree, String> {
        let selected = source(
            self.can_reuse_oid(oid),
            || self.check_root(root),
            || self.trees.borrow().get(oid).copied(),
        )?;
        obtain(
            selected,
            |index| {
                guarded(
                    || self.unchanged(true).map_err(|e| self.error(&e)),
                    || {
                        let processes = self.processes.borrow();
                        let process = original(&processes, index).map_err(|e| self.error(e))?;
                        facts::parse_tree(&process.stdout_bytes)
                    },
                    || self.check_root(root),
                    || self.unchanged(true).map_err(|e| self.error(&e)),
                )
            },
            || {
                let raw = self.git(root, &["ls-tree", "-rz", "--full-tree", oid])?;
                facts::parse_tree(&raw)
            },
            |_| {
                let process =
                    last_process(self.processes.borrow().len()).map_err(|e| self.error(e))?;
                self.trees.borrow_mut().insert(oid.into(), process);
                Ok(())
            },
        )
    }
    // verus-boundary d189d9a751828468f4cb7e1dbbcf2a890cc1614f8dab58f93deccf10573d08be Supply the native verified OID set lookup to verified_status::can_reuse_oid.
    pub(crate) fn can_reuse_oid(&self, oid: &str) -> bool {
        crate::verified_status::can_reuse_oid(
            self.bound.is_some(),
            &self.verified_oids,
            oid,
            |cache, oid| {
                let hit = cache.borrow().contains(oid);
                (cache, hit)
            },
        )
        .1
    }
    // verus-boundary 94d0bf1e43f7a07a9e721e5741cef4716edc2f448b0cb14ebf8d30505ccfbbed Supply the native verified OID cache insertion to verified_status::record_verified_oid.
    pub(crate) fn record_verified_oid(&self, oid: &str) {
        // Only verify_oid's existing successful commit/tree observations may
        // enable reuse. Never acquire another identity just to populate this set.
        crate::verified_status::record_verified_oid(
            self.bound.is_some(),
            &self.verified_oids,
            oid,
            |cache, oid| {
                cache.borrow_mut().insert(oid.into());
                cache
            },
        );
    }
    // verus-boundary b875f10d2f377b795bb3b133477e2744cc017f21b7d2b0c48babae3658c19082 Bind command execution, pathspec_controls and process retention to check_binding, guarded, original and process_output.
    pub(super) fn invoke(
        &self,
        root: &Path,
        args: Vec<String>,
        input: &[u8],
        literal_inventory: bool,
    ) -> Result<Vec<u8>, String> {
        let b = self.bound.as_ref().ok_or("missing binding")?;
        let index = guarded(
            || {
                check_binding(self.check_root(root), || {
                    self.unchanged(false).map_err(|e| self.error(&e))
                })
            },
            || {
                let mut spec = crate::CommandSpec {
                    args,
                    ..b.spec.clone()
                };
                for key in crate::checkout::checkout_reads::pathspec_controls(
                    literal_inventory,
                    &facts::LITERAL_PATHSPEC_CONTROLS,
                ) {
                    spec.env.insert((*key).into(), "0".into());
                }
                let result = crate::run_process_observed_detailed(
                    root,
                    &spec,
                    input,
                    b.binding["sha256"].as_str(),
                )
                .map_err(|e| self.error(&e.message))?;
                let mut processes = self.processes.borrow_mut();
                let index = processes.len();
                processes.push(result);
                Ok(index)
            },
            || self.check_root(root),
            || self.unchanged(true).map_err(|e| self.error(&e)),
        )?;
        let processes = self.processes.borrow();
        let result = original(&processes, index).map_err(|e| self.error(e))?;
        process_output(
            result.failure.as_deref(),
            result.exit_code,
            &result.stdout_bytes,
            |code| format!("Git facts process exit {code}"),
        )
        .map(<[u8]>::to_vec)
        .map_err(|e| self.error(&e))
    }
}
