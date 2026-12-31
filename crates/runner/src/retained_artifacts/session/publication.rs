//! Producer-held directories with optional host adoption. Reads and publication capabilities
//! remain in the same session as reference updates and admission.
use std::collections::BTreeMap;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::btree_map_inv;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::cmp::OrdSpec;

#[cfg(verus_keep_ghost)]
use super::identifiers;
#[cfg(verus_keep_ghost)]
use super::{PublicationReadScope, next_observation, publication_read_scope, recovery_text};
#[cfg(not(verus_keep_ghost))]
use crate::verified_identifiers as identifiers;
verus! {
pub enum ReportSettlement { Commit, Reject, Unmanaged }

pub fn report_settlement(adopted: bool, held_original: Option<&str>, original: &str) -> (decision: ReportSettlement)
    ensures match decision {
        ReportSettlement::Commit => recovery_text(held_original) == Some(original@),
        ReportSettlement::Unmanaged => !adopted && held_original.is_none(),
        ReportSettlement::Reject => (adopted || held_original.is_some())
            && recovery_text(held_original) != Some(original@),
    },
{
    match held_original {
        Some(held) => if identifiers::equal_text(held, original) { ReportSettlement::Commit }
                      else { ReportSettlement::Reject },
        None => if adopted { ReportSettlement::Reject } else { ReportSettlement::Unmanaged },
    }
}

fn next_token(issued: &mut u64) -> (result: Result<u64, &'static str>)
    ensures
        if *old(issued) < u64::MAX {
            *final(issued) as int == *old(issued) as int + 1
                && result == Ok::<u64, &str>(*final(issued))
        } else {
            *final(issued) == *old(issued)
                && result == Err::<u64, &str>("read id exhausted")
        },
{
    let Some(next) = next_observation(*issued) else {
        return Err("read id exhausted");
    };
    *issued = next;
    Ok(next)
}

#[cfg(verus_keep_ghost)]
fn read_token_boundaries_preserve_the_last_issued_value() {
    let mut issued = 0u64;
    let first = next_token(&mut issued);
    assert(first == Ok::<u64, &str>(1) && issued == 1);

    let mut issued = u64::MAX - 1;
    let last = next_token(&mut issued);
    assert(last == Ok::<u64, &str>(u64::MAX) && issued == u64::MAX);
    let exhausted = next_token(&mut issued);
    assert(exhausted == Err::<u64, &str>("read id exhausted") && issued == u64::MAX);
}

/// Match the requested text against the session's registered keys, borrowing the live value.
fn active<'a, V>(open: &'a BTreeMap<String, V>, path: &String) -> (out: Result<&'a V, String>)
    requires
        vstd::laws_cmp::obeys_cmp::<String>(),
        vstd::std_specs::btree::btree_map_inv(open),
    ensures match out {
        Ok(value) => exists|key: String| #[trigger] open@.contains_key(key)
            && key@ == path@ && *value == open@[key],
        Err(error) => error@ == "no active publication at "@ + path@
            && forall|key: String| #[trigger] open@.contains_key(key) ==> key@ != path@,
    },
{
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    broadcast use vstd::laws_cmp::lemma_ref_obeys_cmp_spec;
    let found = open.get::<String>(path);
    assert(vstd::std_specs::btree::btree_map_get_ensures(open, path, found));
    match found {
        Some(value) => {
            proof {
                let key = choose|key: String| #[trigger] open@.contains_key(key)
                    && path.cmp_spec(&key) is Equal && open@[key] == *value;
                assert(key@ == path@);
            }
            Ok(value)
        },
        None => {
            assert forall|key: String| #[trigger] open@.contains_key(key) implies key@ != path@ by {
                assert(!(path.cmp_spec(&key) is Equal));
            }
            let mut error = "no active publication at ".to_string();
            error.push_str(path.as_str());
            Err(error)
        },
    }
}

#[cfg(verus_keep_ghost)]
fn active_publications_borrow_the_matching_entry_and_preserve_missing_text()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    proof {
        reveal_strlit("a");
        reveal_strlit("ab");
        reveal_strlit("a/.");
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    let mut entries = BTreeMap::new();
    let a = "a".to_string();
    let ab = "ab".to_string();
    let alias = "a/.".to_string();
    let stored_a = a.clone();
    let stored_ab = ab.clone();
    let ghost first_key = stored_a;
    let ghost second_key = stored_ab;
    proof {
        assert(a@.len() == 1 && ab@.len() == 2 && alias@.len() == 3);
        assert(first_key@ == a@ && second_key@ == ab@);
    }
    entries.insert(stored_a, 1u8);
    assert(entries@ == Map::<String, u8>::empty().insert(first_key, 1u8));
    entries.insert(stored_ab, 2u8);
    assert(entries@ == Map::<String, u8>::empty().insert(first_key, 1u8).insert(second_key, 2u8));
    let first = active(&entries, &a);
    let second = active(&entries, &ab);
    let missing = active(&entries, &alias);
    assert(first is Ok && *first->Ok_0 == 1) by {
        assert(entries@.contains_key(first_key));
        let key = choose|key: String| #[trigger] entries@.contains_key(key)
            && key@ == a@ && *first->Ok_0 == entries@[key];
        assert(key == first_key);
    }
    assert(second is Ok && *second->Ok_0 == 2) by {
        assert(entries@.contains_key(second_key));
        let key = choose|key: String| #[trigger] entries@.contains_key(key)
            && key@ == ab@ && *second->Ok_0 == entries@[key];
        assert(key == second_key);
    }
    assert(missing is Err && missing->Err_0@ == "no active publication at "@ + "a/."@);
}
struct ReportReference<L> {
    original: String,
    _guard: L,
    held_by_reader: bool,
}

enum ReadLease<L> {
    Original { _guard: L },
    ReportSlot(String),
}

spec fn read_handoff<L>(
    guard: Result<Option<L>, String>, before: Map<u64, ReadLease<L>>, after: Map<u64, ReadLease<L>>,
    previous: u64, issued: u64, out: Result<Option<u64>, String>,
) -> bool {
    match guard {
        Err(error) => out == Err::<Option<u64>, String>(error) && issued == previous && after == before,
        Ok(None) => out == Ok::<Option<u64>, String>(None) && issued == previous && after == before,
        Ok(Some(lease)) => if previous == u64::MAX {
            out is Err && out->Err_0@ == "read id exhausted"@ && issued == previous && after == before
        } else {
            issued as int == previous as int + 1
                && out == Ok::<Option<u64>, String>(Some(issued))
                && after == before.insert(issued, ReadLease::Original { _guard: lease })
        },
    }
}

/// A missing lease consumes no number. A successful read moves the actual lease
/// into the entry named by the returned number.
fn retain_read<L>(
    reads: &mut BTreeMap<u64, ReadLease<L>>, issued: &mut u64, guard: Result<Option<L>, String>,
) -> (out: Result<Option<u64>, String>)
    requires btree_map_inv(old(reads)),
    ensures
        btree_map_inv(final(reads)),
        read_handoff(guard, old(reads)@, final(reads)@, *old(issued), *final(issued), out),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let guard = match guard {
        Err(error) => return Err(error),
        Ok(None) => return Ok(None),
        Ok(Some(guard)) => guard,
    };
    let token = match next_token(issued) {
        Err(error) => return Err(error.to_string()),
        Ok(token) => token,
    };
    reads.insert(token, ReadLease::Original { _guard: guard });
    Ok(Some(token))
}

enum ReadSource {
    Direct(Option<String>),
    ReportSlot(String),
}

/// Resolve the requested owner before acquiring and retaining the guard.
fn read_publication<R, L, F, A, C>(
    reads: &mut BTreeMap<u64, ReadLease<L>>, issued: &mut u64, root: R, path: &String,
    source: ReadSource, role_for_slot: F, ordinary: A, owned: C,
) -> (out: Result<Option<u64>, String>)
    where F: FnOnce(&String) -> String, A: FnOnce(R, &String) -> Result<Option<L>, String>,
        C: FnOnce(R, &String, &String) -> Result<Option<L>, String>,
    requires
        btree_map_inv(old(reads)),
        match source {
            ReadSource::Direct(None) => ordinary.requires((root, path)),
            ReadSource::Direct(Some(consumer)) => owned.requires((root, path, &consumer)),
            ReadSource::ReportSlot(slot) => {
                &&& role_for_slot.requires((&slot,))
                &&& forall|role: String| #[trigger] role_for_slot.ensures((&slot,), role)
                    ==> owned.requires((root, path, &role))
            },
        },
    ensures
        btree_map_inv(final(reads)),
        match source {
            ReadSource::Direct(None) => exists|guard: Result<Option<L>, String>|
                #[trigger] ordinary.ensures((root, path), guard)
                && read_handoff(guard, old(reads)@, final(reads)@, *old(issued), *final(issued), out),
            ReadSource::Direct(Some(consumer)) => exists|guard: Result<Option<L>, String>|
                #[trigger] owned.ensures((root, path, &consumer), guard)
                && read_handoff(guard, old(reads)@, final(reads)@, *old(issued), *final(issued), out),
            ReadSource::ReportSlot(slot) => exists|role: String, guard: Result<Option<L>, String>|
                #[trigger] owned.ensures((root, path, &role), guard)
                && role_for_slot.ensures((&slot,), role)
                && read_handoff(guard, old(reads)@, final(reads)@, *old(issued), *final(issued), out),
        },
{
    let consumer = match source {
        ReadSource::Direct(consumer) => consumer,
        ReadSource::ReportSlot(slot) => {
            let role = role_for_slot(&slot);
            assert(role_for_slot.ensures((&slot,), role));
            Some(role)
        },
    };
    let guard = match consumer {
        None => {
            let guard = ordinary(root, path);
            assert(ordinary.ensures((root, path), guard));
            guard
        },
        Some(consumer) => {
            let guard = owned(root, path, &consumer);
            assert(owned.ensures((root, path, &consumer), guard));
            guard
        },
    };
    retain_read(reads, issued, guard)
}

spec fn slot_occupied<V>(entries: Map<String, V>, text: String) -> bool {
    exists|key: String| #[trigger] entries.contains_key(key) && key@ == text@
}

/// Acquisition can already have staged a persistent reference when numbering
/// fails. Only the in-session tables and counter are described here.
fn reference<L, F>(
    slots: &mut BTreeMap<String, ReportReference<L>>, reads: &mut BTreeMap<u64, ReadLease<L>>,
    issued: &mut u64, slot: String, original: String, inputs: &[String], held_by_reader: bool, acquire: F,
) -> (out: Result<Option<u64>, String>)
    where F: FnOnce(&String, &String, &[String]) -> Result<Option<L>, String>,
    requires
        vstd::laws_cmp::obeys_cmp::<String>(),
        btree_map_inv(old(slots)), btree_map_inv(old(reads)),
        !slot_occupied(old(slots)@, slot) ==> acquire.requires((&slot, &original, inputs)),
    ensures
        btree_map_inv(final(slots)), btree_map_inv(final(reads)),
        if slot_occupied(old(slots)@, slot) {
            out is Err && out->Err_0@ == "report slot already open"@
                && *final(issued) == *old(issued) && final(reads)@ == old(reads)@
                && final(slots)@ == old(slots)@
        } else {
            exists|acquired: Result<Option<L>, String>| #[trigger] acquire.ensures((&slot, &original, inputs), acquired)
                && match acquired {
                    Err(error) => out == Err::<Option<u64>, String>(error)
                        && *final(issued) == *old(issued) && final(reads)@ == old(reads)@
                        && final(slots)@ == old(slots)@,
                    Ok(None) => out == Ok::<Option<u64>, String>(None)
                        && *final(issued) == *old(issued) && final(reads)@ == old(reads)@
                        && final(slots)@ == old(slots)@,
                    Ok(Some(lease)) => if held_by_reader && *old(issued) == u64::MAX {
                        out is Err && out->Err_0@ == "read id exhausted"@
                            && *final(issued) == *old(issued) && final(reads)@ == old(reads)@
                            && final(slots)@ == old(slots)@
                    } else {
                        &&& final(slots)@ == old(slots)@.insert(slot, ReportReference {
                            original, _guard: lease, held_by_reader,
                        })
                        &&& if held_by_reader {
                            let token = *final(issued);
                            let entry = final(reads)@[token];
                            &&& token as int == *old(issued) as int + 1
                            &&& out == Ok::<Option<u64>, String>(Some(token))
                            &&& final(reads)@ == old(reads)@.insert(token, entry)
                            &&& entry is ReportSlot && entry->ReportSlot_0@ == slot@
                        } else {
                            out == Ok::<Option<u64>, String>(None)
                                && *final(issued) == *old(issued) && final(reads)@ == old(reads)@
                        }
                    },
                }
        },
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    broadcast use vstd::laws_cmp::lemma_ref_obeys_cmp_spec;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    let occupied = slots.contains_key::<String>(&slot);
    assert(vstd::std_specs::btree::btree_map_contains_key_ensures(slots, &slot, occupied));
    assert(occupied == slot_occupied(slots@, slot)) by {
        if occupied {
            let key = choose|key: String| #[trigger] slots@.contains_key(key)
                && slot.cmp_spec(&key) is Equal;
            assert(key@ == slot@);
        } else {
            assert forall|key: String| #[trigger] slots@.contains_key(key)
                implies key@ != slot@ by { assert(!(slot.cmp_spec(&key) is Equal)); }
        }
    }
    if occupied {
        return Err("report slot already open".to_string());
    }
    let acquired = acquire(&slot, &original, inputs);
    assert(acquire.ensures((&slot, &original, inputs), acquired));
    let guard = match acquired {
        Err(error) => return Err(error),
        Ok(None) => return Ok(None),
        Ok(Some(guard)) => guard,
    };
    let token = if held_by_reader {
        let token = match next_token(issued) {
            Err(error) => return Err(error.to_string()),
            Ok(token) => token,
        };
        let name = slot.clone();
        assert(name@ == slot@);
        reads.insert(token, ReadLease::ReportSlot(name));
        Some(token)
    } else {
        None
    };
    let ghost before = *slots;
    let entry = ReportReference { original, _guard: guard, held_by_reader };
    let previous = slots.insert(slot, entry);
    let ghost observed = previous;
    proof {
        assert(vstd::std_specs::btree::btree_map_insert_ensures(&before, slots, slot, entry, observed));
        if let Some(prior) = observed {
            let key = choose|key: String| #[trigger] before@.contains_key(key)
                && slot.cmp_spec(&key) is Equal && prior == before@[key]
                && slots@ == before@.insert(key, entry);
            assert(key@ == slot@);
            assert(slot_occupied(before@, slot));
        }
        assert(observed is None);
    }
    Ok(token)
}

/// The stored key may differ from a fresh String with the same text.
spec fn slot_key<V>(entries: Map<String, V>, text: String) -> String {
    choose|key: String| #[trigger] entries.contains_key(key) && key@ == text@
}

proof fn identify_slot<V>(entries: &BTreeMap<String, V>, text: &String, key: String)
    requires
        vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(entries),
        entries@.contains_key(key), key@ == text@,
    ensures slot_occupied(entries@, *text), slot_key(entries@, *text) == key,
{
    reveal(vstd::laws_cmp::obeys_cmp_ord);
    reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
    assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    let stored = slot_key(entries@, *text);
    assert(entries@.contains_key(stored));
    assert(stored.cmp_spec(&key) is Equal);
    assert(stored == key);
}

/// Admit the member before borrowing its owner and dispatching the write.
fn write_member<'a, P, R, A, D, N, T, F>(
    open: &'a BTreeMap<String, P>, root: R, path: &String, name: &String, argument: A,
    check_name: N, resolve: T, write: F,
) -> (out: Result<D, String>)
    where N: FnOnce(&String) -> Result<(), String>, T: FnOnce(R, &String, &String) -> Result<D, String>,
        F: FnOnce(&'a P, &D, A) -> Result<(), String>,
    requires
        vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(open),
        check_name.requires((name,)),
        check_name.ensures((name,), Ok::<(), String>(())) ==> resolve.requires((root, path, name)),
        forall|publication: &'a P, target: &D|
            check_name.ensures((name,), Ok::<(), String>(()))
                && resolve.ensures((root, path, name), Ok::<D, String>(*target))
                && slot_occupied(open@, *path) && *publication == open@[slot_key(open@, *path)]
            ==> write.requires((publication, target, argument)),
    ensures
        exists|checked: Result<(), String>| #[trigger] check_name.ensures((name,), checked)
            && match checked {
                Err(error) => out == Err::<D, String>(error),
                Ok(()) => exists|resolved: Result<D, String>| #[trigger] resolve.ensures((root, path, name), resolved)
                    && match resolved {
                        Err(error) => out == Err::<D, String>(error),
                        Ok(target) => if slot_occupied(open@, *path) {
                            exists|publication: &'a P, effect: Result<(), String>|
                                #[trigger] write.ensures((publication, &target, argument), effect)
                                && *publication == open@[slot_key(open@, *path)]
                                && match effect {
                                    Err(error) => out == Err::<D, String>(error),
                                    Ok(()) => out == Ok::<D, String>(target),
                                }
                        } else { out is Err && out->Err_0@ == "no active publication at "@ + path@ },
                    },
            },
{
    let checked = check_name(name);
    assert(check_name.ensures((name,), checked));
    checked?;
    let resolved = resolve(root, path, name);
    assert(resolve.ensures((root, path, name), resolved));
    let target = resolved?;
    let publication = active(open, path)?;
    proof {
        let stored = choose|key: String| #[trigger] open@.contains_key(key)
            && key@ == path@ && open@[key] == *publication;
        identify_slot(open, path, stored);
    }
    let effect = write(publication, &target, argument);
    assert(write.ensures((publication, &target, argument), effect));
    effect?;
    Ok(target)
}

spec fn without_slot<V>(entries: Map<String, V>, text: String) -> Map<String, V> {
    if slot_occupied(entries, text) { entries.remove(slot_key(entries, text)) } else { entries }
}

fn remove_slot<V>(entries: &mut BTreeMap<String, V>, text: &String) -> (out: Option<V>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(old(entries)),
    ensures
        btree_map_inv(final(entries)), final(entries)@ == without_slot(old(entries)@, *text),
        if slot_occupied(old(entries)@, *text) {
            out == Some(old(entries)@[slot_key(old(entries)@, *text)])
        } else { out is None },
{
    broadcast use vstd::laws_cmp::lemma_ref_obeys_cmp_spec;
    let ghost before = *entries;
    let removed = entries.remove::<String>(text);
    let ghost observed = removed;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
        assert(vstd::std_specs::btree::btree_map_remove_ensures(&before, entries, text, observed));
        if let Some(value) = observed {
            let key = choose|key: String| #[trigger] before@.contains_key(key)
                && text.cmp_spec(&key) is Equal && before@[key] == value
                && entries@ == before@.remove(key);
            assert(key@ == text@);
            identify_slot(&before, text, key);
        } else {
            assert forall|key: String| #[trigger] before@.contains_key(key)
                implies key@ != text@ by { assert(!(text.cmp_spec(&key) is Equal)); }
        }
    }
    removed
}

/// Only a report handle names a slot. An original read owns just its lease.
fn release_read<L>(
    reads: &mut BTreeMap<u64, ReadLease<L>>, slots: &mut BTreeMap<String, ReportReference<L>>, token: u64,
) -> (out: Result<(), String>)
    requires
        vstd::laws_cmp::obeys_cmp::<String>(),
        btree_map_inv(old(reads)), btree_map_inv(old(slots)),
    ensures
        btree_map_inv(final(reads)), btree_map_inv(final(slots)),
        final(reads)@ == old(reads)@.remove(token),
        if !old(reads)@.contains_key(token) {
            out is Err && out->Err_0@ == "read capability is not active"@
                && final(slots)@ == old(slots)@
        } else {
            out == Ok::<(), String>(()) && final(slots)@ == match old(reads)@[token] {
                ReadLease::Original { .. } => old(slots)@,
                ReadLease::ReportSlot(slot) => without_slot(old(slots)@, slot),
            }
        },
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let lease = match reads.remove(&token) {
        Some(lease) => lease,
        None => return Err("read capability is not active".to_string()),
    };
    if let ReadLease::ReportSlot(slot) = lease {
        let _ = remove_slot(slots, &slot);
    }
    Ok(())
}

spec fn matches_report<L>(slots: Map<String, ReportReference<L>>, slot: String, path: String) -> bool {
    slot_occupied(slots, slot) && slots[slot_key(slots, slot)].original@ == path@
}

/// Settlement may have written durable state even on error. Only a successful
/// ordinary settlement ends the session's claim. Readers release it by token.
fn settle<L, F>(
    slots: &mut BTreeMap<String, ReportReference<L>>, adopted: bool, slot: &String, path: &String, commit: F,
) -> (out: Result<(), String>)
    where F: FnOnce(&String, &String) -> Result<(), String>,
    requires
        vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(old(slots)),
        matches_report(old(slots)@, *slot, *path) ==> commit.requires((slot, path)),
    ensures
        btree_map_inv(final(slots)),
        if matches_report(old(slots)@, *slot, *path) {
            &&& commit.ensures((slot, path), out)
            &&& final(slots)@ == if out is Ok && !old(slots)@[slot_key(old(slots)@, *slot)].held_by_reader {
                without_slot(old(slots)@, *slot)
            } else { old(slots)@ }
        } else {
            &&& final(slots)@ == old(slots)@
            &&& if !adopted && !slot_occupied(old(slots)@, *slot) {
                out == Ok::<(), String>(())
            } else {
                out is Err && out->Err_0@ == "report settlement requires the active reference for this slot and original"@
            }
        },
{
    broadcast use vstd::laws_cmp::lemma_ref_obeys_cmp_spec;
    proof {
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    let ghost before = slots@;
    let claim = slots.get::<String>(slot);
    assert(vstd::std_specs::btree::btree_map_get_ensures(slots, slot, claim));
    proof {
        if let Some(value) = claim {
            let key = choose|key: String| #[trigger] slots@.contains_key(key)
                && slot.cmp_spec(&key) is Equal && slots@[key] == *value;
            assert(key@ == slot@);
            identify_slot(slots, slot, key);
        } else {
            assert forall|key: String| #[trigger] slots@.contains_key(key)
                implies key@ != slot@ by { assert(!(slot.cmp_spec(&key) is Equal)); }
        }
    }
    let held = match claim {
        Some(value) => Some(value.original.as_str()),
        None => None,
    };
    assert(recovery_text(held) == if slot_occupied(slots@, *slot) {
        Some(slots@[slot_key(slots@, *slot)].original@)
    } else { None });
    match report_settlement(adopted, held, path.as_str()) {
        ReportSettlement::Unmanaged => return Ok(()),
        ReportSettlement::Reject => return Err(
            "report settlement requires the active reference for this slot and original".to_string()
        ),
        ReportSettlement::Commit => {},
    }
    let result = commit(slot, path);
    assert(commit.ensures((slot, path), result));
    if result.is_err() { return result; }
    if let Some(value) = claim {
        assert(*value == before[slot_key(before, *slot)]);
        if !value.held_by_reader {
            let _ = remove_slot(slots, slot);
        }
    }
    result
}

/// A completion consumes the exact publication before calling either finisher.
/// Failure preserves the original finisher result and never puts the entry back.
fn complete_publication<P, O, C, S>(
    open: &mut BTreeMap<String, P>, path: &String, outcome: O, seal: bool, complete: C, sealed: S,
) -> (out: Result<(), String>)
    where C: FnOnce(P, O) -> Result<(), String>, S: FnOnce(P, O) -> Result<(), String>,
    requires
        vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(old(open)),
        slot_occupied(old(open)@, *path) ==> {
            let publication = old(open)@[slot_key(old(open)@, *path)];
            if seal { sealed.requires((publication, outcome)) }
            else { complete.requires((publication, outcome)) }
        },
    ensures
        btree_map_inv(final(open)), final(open)@ == without_slot(old(open)@, *path),
        if slot_occupied(old(open)@, *path) {
            let publication = old(open)@[slot_key(old(open)@, *path)];
            if seal { sealed.ensures((publication, outcome), out) }
            else { complete.ensures((publication, outcome), out) }
        } else { out is Err && out->Err_0@ == "no active publication"@ },
{
    let publication = match remove_slot(open, path) {
        Some(publication) => publication,
        None => return Err("no active publication".to_string()),
    };
    if seal { sealed(publication, outcome) } else { complete(publication, outcome) }
}

fn close_publication<P>(open: &mut BTreeMap<String, P>, path: &String)
    -> (out: Result<(), String>)
    requires vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(old(open)),
    ensures
        btree_map_inv(final(open)), final(open)@ == without_slot(old(open)@, *path),
        if slot_occupied(old(open)@, *path) { out == Ok::<(), String>(()) }
        else { out is Err && out->Err_0@ == "no active publication"@ },
{
    match remove_slot(open, path) {
        Some(_) => Ok(()),
        None => Err("no active publication".to_string()),
    }
}

spec fn scope_handoff<S>(
    acquired: Result<S, String>, before: Map<u64, S>, after: Map<u64, S>,
    previous: u64, issued: u64, out: Result<u64, String>,
) -> bool {
    match acquired {
        Err(error) => out == Err::<u64, String>(error) && after == before && issued == previous,
        Ok(scope) => if previous == u64::MAX {
            out is Err && out->Err_0@ == "read id exhausted"@ && after == before && issued == previous
        } else {
            issued as int == previous as int + 1 && out == Ok::<u64, String>(issued)
                && after == before.insert(issued, scope)
        },
    }
}

/// Acquire the selected scope before reserving its session token.
fn start_scope<'a, P, S, R, I, O, F>(
    open: &'a BTreeMap<String, P>, scopes: &mut BTreeMap<u64, S>, issued: &mut u64,
    root: R, path: Option<String>, inputs: bool, input_scope: I, output_scope: O, root_scope: F,
) -> (out: Result<u64, String>)
    where I: FnOnce(&'a P) -> Result<S, String>, O: FnOnce(&'a P) -> Result<S, String>,
        F: FnOnce(R) -> Result<S, String>,
    requires
        vstd::laws_cmp::obeys_cmp::<String>(), btree_map_inv(open), btree_map_inv(old(scopes)),
        match path {
            Some(key) => slot_occupied(open@, key) ==> forall|p: &'a P|
                *p == open@[slot_key(open@, key)] ==>
                    if inputs { input_scope.requires((p,)) } else { output_scope.requires((p,)) },
            None => inputs ==> root_scope.requires((root,)),
        },
    ensures
        btree_map_inv(final(scopes)),
        match path {
            Some(key) => if slot_occupied(open@, key) {
                if inputs {
                    exists|p: &'a P, acquired: Result<S, String>|
                        #[trigger] input_scope.ensures((p,), acquired)
                        && *p == open@[slot_key(open@, key)]
                        && scope_handoff(acquired, old(scopes)@, final(scopes)@, *old(issued), *final(issued), out)
                } else {
                    exists|p: &'a P, acquired: Result<S, String>|
                        #[trigger] output_scope.ensures((p,), acquired)
                        && *p == open@[slot_key(open@, key)]
                        && scope_handoff(acquired, old(scopes)@, final(scopes)@, *old(issued), *final(issued), out)
                }
            } else {
                out is Err && out->Err_0@ == "no active publication at "@ + key@
                    && final(scopes)@ == old(scopes)@ && *final(issued) == *old(issued)
            },
            None => if inputs {
                exists|acquired: Result<S, String>| #[trigger] root_scope.ensures((root,), acquired)
                    && scope_handoff(acquired, old(scopes)@, final(scopes)@, *old(issued), *final(issued), out)
            } else {
                out is Err && out->Err_0@ == "output scope requires a publication"@
                    && final(scopes)@ == old(scopes)@ && *final(issued) == *old(issued)
            },
        },
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let acquired = match publication_read_scope(path, inputs) {
        PublicationReadScope::Inputs(key) => {
            let publication = active(open, &key)?;
            proof {
                let stored = choose|stored: String| #[trigger] open@.contains_key(stored)
                    && stored@ == key@ && open@[stored] == *publication;
                identify_slot(open, &key, stored);
            }
            let scope = input_scope(publication);
            assert(input_scope.ensures((publication,), scope));
            scope
        },
        PublicationReadScope::Output(key) => {
            let publication = active(open, &key)?;
            proof {
                let stored = choose|stored: String| #[trigger] open@.contains_key(stored)
                    && stored@ == key@ && open@[stored] == *publication;
                identify_slot(open, &key, stored);
            }
            let scope = output_scope(publication);
            assert(output_scope.ensures((publication,), scope));
            scope
        },
        PublicationReadScope::RootInputs => {
            let scope = root_scope(root);
            assert(root_scope.ensures((root,), scope));
            scope
        },
        PublicationReadScope::MissingOutput => {
            return Err("output scope requires a publication".to_string());
        },
    };
    let scope = acquired?;
    let token = match next_token(issued) {
        Ok(token) => token,
        Err(error) => return Err(error.to_string()),
    };
    scopes.insert(token, scope);
    Ok(token)
}

fn end_scope<S>(scopes: &mut BTreeMap<u64, S>, token: u64) -> (out: Result<(), String>)
    requires btree_map_inv(old(scopes)),
    ensures
        btree_map_inv(final(scopes)), final(scopes)@ == old(scopes)@.remove(token),
        if old(scopes)@.contains_key(token) { out == Ok::<(), String>(()) }
        else { out is Err && out->Err_0@ == "read scope is not active"@ },
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    match scopes.remove(&token) {
        Some(_) => Ok(()),
        None => Err("read scope is not active".to_string()),
    }
}

#[cfg(verus_keep_ghost)]
fn member_writes_preserve_the_first_failure_and_the_checked_target()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof {
        reveal_strlit("a");
        reveal_strlit("ab");
        reveal_strlit("member");
        reveal_strlit("../member");
        reveal_strlit("bad name");
        reveal_strlit("bad destination");
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    let mut open = BTreeMap::new();
    let path = "a".to_string();
    let near = "ab".to_string();
    let name = "member".to_string();
    let invalid = "../member".to_string();
    let stored = path.clone();
    let ghost key = stored;
    let ghost other = near;
    assert(key@ == path@ && key@.len() == 1 && other@.len() == 2);
    open.insert(stored, 7u8);
    assert(open@ == Map::<String, u8>::empty().insert(key, 7u8));
    open.insert(near, 8u8);
    assert(open@ == Map::<String, u8>::empty().insert(key, 7u8).insert(other, 8u8));
    assert(key@ == path@);
    proof { identify_slot(&open, &path, key); }

    let bad_name = write_member(&open, 1u8, &path, &invalid, 17u8,
        |s: &String| -> (r: Result<(), String>) requires s@ == "../member"@,
            ensures r is Err && r->Err_0@ == "bad name"@, { Err("bad name".to_string()) },
        |_: u8, _: &String, _: &String| -> (r: Result<u8, String>) requires false, { Ok(0) },
        |_: &u8, _: &u8, _: u8| -> (r: Result<(), String>) requires false, { Ok(()) });
    assert(bad_name is Err && bad_name->Err_0@ == "bad name"@);

    let valid_name = |s: &String| -> (r: Result<(), String>) requires s@ == "member"@,
        ensures r == Ok::<(), String>(()), { Ok(()) };
    let bad_destination = write_member(&open, 1u8, &path, &name, 17u8, valid_name,
        |root: u8, path: &String, name: &String| -> (r: Result<u8, String>)
            requires root == 1 && path@ == "a"@ && name@ == "member"@,
            ensures r is Err && r->Err_0@ == "bad destination"@, { Err("bad destination".to_string()) },
        |_: &u8, _: &u8, _: u8| -> (r: Result<(), String>) requires false, { Ok(()) });
    assert(bad_destination is Err && bad_destination->Err_0@ == "bad destination"@);

    let written = write_member(&open, 2u8, &path, &name, 19u8, valid_name,
        |root: u8, path: &String, name: &String| -> (r: Result<u8, String>)
            requires root == 2 && path@ == "a"@ && name@ == "member"@,
            ensures r == Ok::<u8, String>(3), { Ok(3) },
        |publication: &u8, target: &u8, size: u8| -> (r: Result<(), String>)
            requires *publication == 7 && *target == 3 && size == 19,
            ensures r == Ok::<(), String>(()), { Ok(()) });
    assert(written == Ok::<u8, String>(3));
}

#[cfg(verus_keep_ghost)]
fn complete_close_and_end_scope_consume_only_the_selected_entry()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof {
        reveal_strlit("a");
        reveal_strlit("ab");
        reveal_strlit("a/.");
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    let a = "a".to_string();
    let ab = "ab".to_string();
    let alias = "a/.".to_string();
    let stored_a = a.clone();
    let stored_ab = ab.clone();
    let ghost first = stored_a;
    let ghost second = stored_ab;
    assert(a@.len() == 1 && ab@.len() == 2 && alias@.len() == 3);
    assert(first@ == a@ && second@ == ab@);
    let mut open = BTreeMap::new();
    open.insert(stored_a, 1u8);
    assert(open@ == Map::<String, u8>::empty().insert(first, 1u8));
    open.insert(stored_ab, 2u8);
    let ghost both = Map::<String, u8>::empty().insert(first, 1u8).insert(second, 2u8);
    assert(open@ == both);
    proof {
        identify_slot(&open, &a, first);
        identify_slot(&open, &ab, second);
    }
    let missing = complete_publication(&mut open, &alias, 7u8, true,
        |_: u8, _: u8| -> (r: Result<(), String>) requires false, { Ok(()) },
        |_: u8, _: u8| -> (r: Result<(), String>) requires false, { Ok(()) });
    assert(missing is Err && missing->Err_0@ == "no active publication"@ && open@ == both);

    let refused = complete_publication(&mut open, &a, 7u8, true,
        |_: u8, _: u8| -> (r: Result<(), String>) requires false, { Ok(()) },
        |publication: u8, outcome: u8| -> (r: Result<(), String>)
            requires publication == 1 && outcome == 7,
            ensures r is Err && r->Err_0@ == "seal failed"@,
        { Err("seal failed".to_string()) });
    assert(refused is Err && refused->Err_0@ == "seal failed"@);
    assert(open@ == both.remove(first));
    let replay = close_publication(&mut open, &a);
    assert(replay is Err && replay->Err_0@ == "no active publication"@);
    assert(open@ == both.remove(first));

    proof { identify_slot(&open, &ab, second); }
    let completed = complete_publication(&mut open, &ab, 8u8, false,
        |publication: u8, outcome: u8| -> (r: Result<(), String>)
            requires publication == 2 && outcome == 8,
            ensures r == Ok::<(), String>(()),
        { Ok(()) },
        |_: u8, _: u8| -> (r: Result<(), String>) requires false, { Ok(()) });
    assert(completed == Ok::<(), String>(()) && open@ == Map::empty());

    let reopened = ab.clone();
    let ghost reopened_key = reopened;
    open.insert(reopened, 3u8);
    assert(open@ == Map::<String, u8>::empty().insert(reopened_key, 3u8));
    proof { identify_slot(&open, &ab, reopened_key); }
    let mut scopes = BTreeMap::new();
    scopes.insert(1u64, 7u8);
    scopes.insert(2u64, 8u8);
    let ghost initial = scopes@;
    let closed = close_publication(&mut open, &ab);
    assert(closed == Ok::<(), String>(()) && open@ == Map::empty() && scopes@ == initial);
    let ended = end_scope(&mut scopes, 1);
    let ended_again = end_scope(&mut scopes, 1);
    assert(ended == Ok::<(), String>(()) && scopes@ == initial.remove(1));
    assert(ended_again is Err && ended_again->Err_0@ == "read scope is not active"@);
    assert(scopes@.contains_key(2) && scopes@[2] == 8);
}

#[cfg(verus_keep_ghost)]
fn scope_handoffs_use_the_selected_publication_and_issue_after_acquiring()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof {
        reveal_strlit("a");
        reveal_strlit("ab");
        reveal_strlit("a/.");
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        assert(vstd::laws_cmp::obeys_cmp_deep_eq::<String>());
    }
    let a = "a".to_string();
    let ab = "ab".to_string();
    let alias = "a/.".to_string();
    let stored_a = a.clone();
    let stored_ab = ab.clone();
    let ghost first = stored_a;
    let ghost second = stored_ab;
    assert(first@ == a@ && second@ == ab@);
    assert(a@.len() == 1 && ab@.len() == 2 && alias@.len() == 3);
    let mut open = BTreeMap::new();
    open.insert(stored_a, 1u8);
    assert(open@ == Map::<String, u8>::empty().insert(first, 1u8));
    open.insert(stored_ab, 2u8);
    assert(open@ == Map::<String, u8>::empty().insert(first, 1u8).insert(second, 2u8));
    proof {
        identify_slot(&open, &a, first);
        identify_slot(&open, &ab, second);
        assert(!slot_occupied(open@, alias));
    }

    let mut scopes = BTreeMap::new();
    let mut issued = u64::MAX - 2;
    let ghost penultimate = (u64::MAX - 1) as u64;
    let input = start_scope(&open, &mut scopes, &mut issued, 9u8, Some(a), true,
        |p: &u8| -> (r: Result<u8, String>) requires *p == 1, ensures r == Ok::<u8, String>(7), { Ok(7) },
        |_: &u8| -> (r: Result<u8, String>) requires false, { Ok(0) },
        |_: u8| -> (r: Result<u8, String>) requires false, { Ok(0) });
    assert(input == Ok::<u64, String>(penultimate) && issued == penultimate);
    assert(scopes@ == Map::<u64, u8>::empty().insert(penultimate, 7u8));

    let ab_again = ab.clone();
    proof { identify_slot(&open, &ab_again, second); }
    let output = start_scope(&open, &mut scopes, &mut issued, 9u8, Some(ab), false,
        |_: &u8| -> (r: Result<u8, String>) requires false, { Ok(0) },
        |p: &u8| -> (r: Result<u8, String>) requires *p == 2, ensures r == Ok::<u8, String>(8), { Ok(8) },
        |_: u8| -> (r: Result<u8, String>) requires false, { Ok(0) });
    assert(output == Ok::<u64, String>(u64::MAX) && issued == u64::MAX);
    let ghost both = Map::<u64, u8>::empty().insert(penultimate, 7u8).insert(u64::MAX, 8u8);
    assert(scopes@ == both);

    let failed = start_scope(&open, &mut scopes, &mut issued, 9u8, Some(ab_again), true,
        |p: &u8| -> (r: Result<u8, String>) requires *p == 2,
            ensures r is Err && r->Err_0@ == "scope acquisition failed"@, { Err("scope acquisition failed".to_string()) },
        |_: &u8| -> (r: Result<u8, String>) requires false, { Ok(0) },
        |_: u8| -> (r: Result<u8, String>) requires false, { Ok(0) });
    assert(failed is Err && failed->Err_0@ == "scope acquisition failed"@);
    assert(issued == u64::MAX && scopes@ == both);
    let exhausted = start_scope(&open, &mut scopes, &mut issued, 9u8, None, true,
        |_: &u8| -> (r: Result<u8, String>) requires false, { Ok(0) },
        |_: &u8| -> (r: Result<u8, String>) requires false, { Ok(0) },
        |root: u8| -> (r: Result<u8, String>) requires root == 9, ensures r == Ok::<u8, String>(9), { Ok(9) });
    assert(exhausted is Err && exhausted->Err_0@ == "read id exhausted"@);
    assert(issued == u64::MAX && scopes@ == both);
    let missing = start_scope(&open, &mut scopes, &mut issued, 9u8, Some(alias), false,
        |_: &u8| -> (r: Result<u8, String>) requires false, { Ok(0) },
        |_: &u8| -> (r: Result<u8, String>) requires false, { Ok(0) },
        |_: u8| -> (r: Result<u8, String>) requires false, { Ok(0) });
    assert(missing is Err && missing->Err_0@ == "no active publication at "@ + "a/."@);
    let no_output = start_scope(&open, &mut scopes, &mut issued, 9u8, None, false,
        |_: &u8| -> (r: Result<u8, String>) requires false, { Ok(0) },
        |_: &u8| -> (r: Result<u8, String>) requires false, { Ok(0) },
        |_: u8| -> (r: Result<u8, String>) requires false, { Ok(0) });
    assert(no_output is Err && no_output->Err_0@ == "output scope requires a publication"@);
    assert(issued == u64::MAX && scopes@ == both);
    let ended = end_scope(&mut scopes, u64::MAX);
    assert(ended == Ok::<(), String>(()));
    assert(scopes@ == both.remove(u64::MAX) && issued == u64::MAX);
}

#[cfg(verus_keep_ghost)]
fn read_handoffs_preserve_the_guard_and_the_next_number() {
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    let mut reads = BTreeMap::new();
    let mut issued = 0u64;
    let absent = retain_read::<u8>(&mut reads, &mut issued, Ok(None));
    assert(absent == Ok::<Option<u64>, String>(None) && issued == 0 && reads@ == Map::empty());
    let error = "admission failed".to_string();
    let ghost original_error = error;
    let failed = retain_read(&mut reads, &mut issued, Err(error));
    assert(failed == Err::<Option<u64>, String>(original_error) && issued == 0 && reads@ == Map::empty());
    let last = retain_read(&mut reads, &mut issued, Ok(Some(7u8)));
    assert(last == Ok::<Option<u64>, String>(Some(1)) && issued == 1);
    assert(reads@[1] == (ReadLease::Original { _guard: 7u8 }));
    let ghost before = reads@;
    let mut exhausted = u64::MAX;
    let rejected = retain_read(&mut reads, &mut exhausted, Ok(Some(8u8)));
    assert(rejected is Err && rejected->Err_0@ == "read id exhausted"@);
    assert(exhausted == u64::MAX && reads@ == before);
}

#[cfg(verus_keep_ghost)]
fn read_routes_keep_the_original_coordinates_and_selected_role() {
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof {
        reveal_strlit("original-a");
        reveal_strlit("original-b");
        reveal_strlit("consumer");
        reveal_strlit("check.json");
        reveal_strlit("selected-role");
        reveal_strlit("denied");
    }
    let a = "original-a".to_string();
    let b = "original-b".to_string();
    let mut reads = BTreeMap::new();
    let mut issued = 0u64;
    let absent = read_publication(&mut reads, &mut issued, 1u8, &a, ReadSource::Direct(None),
        |_: &String| -> (r: String) requires false, { String::new() },
        |root: u8, path: &String| -> (r: Result<Option<u8>, String>)
            requires root == 1 && path@ == "original-a"@,
            ensures r == Ok::<Option<u8>, String>(None), { Ok(None) },
        |_: u8, _: &String, _: &String| -> (r: Result<Option<u8>, String>) requires false, { Ok(None) });
    assert(absent == Ok::<Option<u64>, String>(None) && issued == 0 && reads@ == Map::empty());

    let consumer = "consumer".to_string();
    let failed = read_publication(&mut reads, &mut issued, 2u8, &b, ReadSource::Direct(Some(consumer)),
        |_: &String| -> (r: String) requires false, { String::new() },
        |_: u8, _: &String| -> (r: Result<Option<u8>, String>) requires false, { Ok(None) },
        |root: u8, path: &String, owner: &String| -> (r: Result<Option<u8>, String>)
            requires root == 2 && path@ == "original-b"@ && owner@ == "consumer"@,
            ensures r is Err && r->Err_0@ == "denied"@, { Err("denied".to_string()) });
    assert(failed is Err && failed->Err_0@ == "denied"@);
    assert(issued == 0 && reads@ == Map::empty());

    let slot = "check.json".to_string();
    let selected = read_publication(&mut reads, &mut issued, 1u8, &b, ReadSource::ReportSlot(slot),
        |slot: &String| -> (role: String)
            requires slot@ == "check.json"@,
            ensures role@ == "selected-role"@, { "selected-role".to_string() },
        |_: u8, _: &String| -> (r: Result<Option<u8>, String>) requires false, { Ok(None) },
        |root: u8, path: &String, owner: &String| -> (r: Result<Option<u8>, String>)
            requires root == 1 && path@ == "original-b"@ && owner@ == "selected-role"@,
            ensures r == Ok::<Option<u8>, String>(Some(7u8)), { Ok(Some(7u8)) });
    assert(selected == Ok::<Option<u64>, String>(Some(1)) && issued == 1);
    assert(reads@ == Map::<u64, ReadLease<u8>>::empty().insert(1, ReadLease::Original { _guard: 7u8 }));
}

#[cfg(verus_keep_ghost)]
fn report_handoffs_distinguish_absence_failure_and_both_owners()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof {
        reveal_strlit("slot");
        reveal_strlit("original");
    }
    let mut slots = BTreeMap::new();
    let mut reads = BTreeMap::new();
    let mut issued = u64::MAX;
    let slot = "slot".to_string();
    let path = "original".to_string();
    let inputs = Vec::<String>::new();
    let empty = reference(&mut slots, &mut reads, &mut issued, slot.clone(), path.clone(), &inputs, true,
        |_: &String, _: &String, _: &[String]| -> (r: Result<Option<u8>, String>)
            ensures r == Ok::<Option<u8>, String>(None), { Ok(None) });
    assert(empty == Ok::<Option<u64>, String>(None) && slots@ == Map::empty() && reads@ == Map::empty());
    let failed = reference(&mut slots, &mut reads, &mut issued, slot.clone(), path.clone(), &inputs, true,
        |_: &String, _: &String, _: &[String]| -> (r: Result<Option<u8>, String>)
            ensures r is Err && r->Err_0@ == "acquisition failed"@, { Err("acquisition failed".to_string()) });
    assert(failed is Err && failed->Err_0@ == "acquisition failed"@ && issued == u64::MAX);
    assert(slots@ == Map::empty() && reads@ == Map::empty());
    let exhausted = reference(&mut slots, &mut reads, &mut issued, slot.clone(), path.clone(), &inputs, true,
        |_: &String, _: &String, _: &[String]| -> (r: Result<Option<u8>, String>)
            ensures r == Ok::<Option<u8>, String>(Some(2u8)), { Ok(Some(2u8)) });
    assert(exhausted is Err && exhausted->Err_0@ == "read id exhausted"@ && issued == u64::MAX);
    assert(slots@ == Map::empty() && reads@ == Map::empty());
    let registered_slot = slot.clone();
    let ghost registered_key = registered_slot;
    let registered = reference(&mut slots, &mut reads, &mut issued, registered_slot, path.clone(), &inputs, false,
        |_: &String, _: &String, _: &[String]| -> (r: Result<Option<u8>, String>)
            ensures r == Ok::<Option<u8>, String>(Some(3u8)), { Ok(Some(3u8)) });
    assert(registered == Ok::<Option<u64>, String>(None) && issued == u64::MAX && reads@ == Map::empty());
    let ghost before = slots@;
    assert(before.contains_key(registered_key));
    assert(registered_key@ == slot@);
    assert(slot_occupied(before, slot));
    let duplicate = reference(&mut slots, &mut reads, &mut issued, slot, path, &inputs, true,
        |_: &String, _: &String, _: &[String]| -> (r: Result<Option<u8>, String>)
            requires false, { Ok(None) });
    assert(duplicate is Err && duplicate->Err_0@ == "report slot already open"@);
    assert(slots@ == before && reads@ == Map::empty() && issued == u64::MAX);
    let mut fresh_slots = BTreeMap::new();
    let mut next = u64::MAX - 1;
    let name = "slot".to_string();
    let original = "original".to_string();
    let ghost new_key = name;
    let ghost new_owner = original;
    let held = reference(&mut fresh_slots, &mut reads, &mut next, name, original, &inputs, true,
        |s: &String, p: &String, a: &[String]| -> (r: Result<Option<u8>, String>)
            requires s@ == "slot"@ && p@ == "original"@ && a.len() == 0,
            ensures r == Ok::<Option<u8>, String>(Some(4u8)), { Ok(Some(4u8)) });
    assert(held == Ok::<Option<u64>, String>(Some(u64::MAX)) && next == u64::MAX);
    assert(fresh_slots@[new_key] == (ReportReference { original: new_owner, _guard: 4u8, held_by_reader: true }));
    assert(reads@[u64::MAX] is ReportSlot && reads@[u64::MAX]->ReportSlot_0@ == new_key@);
}

#[cfg(verus_keep_ghost)]
fn report_slot_settlement_and_read_release_preserve_the_other_owner()
    requires vstd::laws_cmp::obeys_cmp::<String>(),
{
    broadcast use vstd::std_specs::btree::group_btree_axioms;
    proof {
        reveal_strlit("a");
        reveal_strlit("bb");
        reveal_strlit("original");
        reveal_strlit("other");
    }
    let mut slots = BTreeMap::new();
    let mut reads = BTreeMap::new();
    let mut issued = 0u64;
    let a = "a".to_string();
    let b = "bb".to_string();
    let path_a = "original".to_string();
    let path_b = "other".to_string();
    let slot_a = a.clone();
    let slot_b = b.clone();
    let owned_a = path_a.clone();
    let owned_b = path_b.clone();
    let ghost key_a = slot_a;
    let ghost key_b = slot_b;
    assert(a@.len() == 1 && b@.len() == 2);
    assert(path_a@.len() == 8 && path_b@.len() == 5);
    assert(owned_a@ == path_a@ && owned_b@ == path_b@);
    let reader = reference(&mut slots, &mut reads, &mut issued, slot_a, owned_a, &[], true,
        |_: &String, _: &String, _: &[String]| -> (r: Result<Option<u8>, String>)
            ensures r == Ok::<Option<u8>, String>(Some(7u8)), { Ok(Some(7u8)) });
    assert(reader == Ok::<Option<u64>, String>(Some(1u64)));
    let ordinary = reference(&mut slots, &mut reads, &mut issued, slot_b, owned_b, &[], false,
        |_: &String, _: &String, _: &[String]| -> (r: Result<Option<u8>, String>)
            ensures r == Ok::<Option<u8>, String>(Some(8u8)), { Ok(Some(8u8)) });
    assert(ordinary == Ok::<Option<u64>, String>(None));
    let original = retain_read(&mut reads, &mut issued, Ok(Some(9u8)));
    assert(original == Ok::<Option<u64>, String>(Some(2u64)));
    let ghost both = slots@;
    assert(both.contains_key(key_a) && both.contains_key(key_b));
    assert(key_a@ == a@ && key_b@ == b@);
    proof {
        identify_slot(&slots, &a, key_a);
        identify_slot(&slots, &b, key_b);
    }
    let wrong = settle(&mut slots, true, &a, &path_b,
        |_: &String, _: &String| -> (r: Result<(), String>) requires false, { Ok(()) });
    assert(wrong is Err && wrong->Err_0@ == "report settlement requires the active reference for this slot and original"@);
    assert(slots@ == both);
    let failed = settle(&mut slots, true, &b, &path_b,
        |_: &String, _: &String| -> (r: Result<(), String>)
            ensures r is Err && r->Err_0@ == "native settlement failed"@, { Err("native settlement failed".to_string()) });
    assert(failed is Err && failed->Err_0@ == "native settlement failed"@ && slots@ == both);
    assert(matches_report(slots@, a, path_a));
    let accept_reader = |slot: &String, path: &String| -> (r: Result<(), String>)
        requires slot@ == "a"@ && path@ == "original"@,
        ensures r == Ok::<(), String>(()), { Ok(()) };
    let completed = settle(&mut slots, true, &a, &path_a, accept_reader);
    assert(accept_reader.ensures((&a, &path_a), completed));
    assert(completed == Ok::<(), String>(()) && slots@ == both);
    let released = release_read(&mut reads, &mut slots, 2);
    assert(released == Ok::<(), String>(()) && slots@ == both);
    assert(reads@.contains_key(1));
    let held = release_read(&mut reads, &mut slots, 1);
    assert(held == Ok::<(), String>(()) && slots@ == both.remove(key_a));
    let repeated = release_read(&mut reads, &mut slots, 1);
    assert(repeated is Err && repeated->Err_0@ == "read capability is not active"@);
    assert(slots@ == both.remove(key_a));
    proof { identify_slot(&slots, &b, key_b); }
    assert(matches_report(slots@, b, path_b));
    let accept_ordinary = |_: &String, _: &String| -> (r: Result<(), String>)
        ensures r == Ok::<(), String>(()), { Ok(()) };
    let retried = settle(&mut slots, true, &b, &path_b, accept_ordinary);
    assert(accept_ordinary.ensures((&b, &path_b), retried));
    assert(retried == Ok::<(), String>(()) && slots@ == both.remove(key_a).remove(key_b));
    let unmanaged = settle(&mut slots, false, &a, &path_a,
        |_: &String, _: &String| -> (r: Result<(), String>) requires false, { Ok(()) });
    assert(unmanaged == Ok::<(), String>(()) && slots@ == Map::empty());
}
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::ownership::Lease;
#[cfg(not(verus_keep_ghost))]
use crate::verified_release::{PublicationReadScope, next_observation, publication_read_scope};
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
pub(super) enum Action {
    Create {
        parent: String,
        prefix: String,
        consumer_prefix: Option<String>,
        producer: String,
        outcome: Value,
    },
    CreateAt {
        path: String,
        producer: String,
        directory: bool,
        outcome: Value,
    },
    CreateReferenced {
        path: String,
        producer: String,
        reference: String,
        outcome: Value,
    },
    ResumeDirectory {
        path: String,
        producer: String,
    },
    CheckLength {
        path: String,
        length: u64,
    },
    HardLink {
        path: String,
        source: PathBuf,
        name: String,
    },
    Read {
        path: String,
        consumer: Option<String>,
    },
    Scope {
        path: Option<String>,
        inputs: bool,
    },
    EndScope {
        token: u64,
    },
    ReferenceHeld {
        slot: String,
        path: String,
        inputs: Vec<String>,
    },
    CreateMember {
        path: String,
        name: String,
    },
    Enroll {
        path: String,
        producer: String,
        outcome: Value,
    },
    RetainDiagnostic {
        path: String,
    },
    ReadSelected {
        path: String,
        slot: String,
    },
    ReserveContent {
        path: String,
        length: u64,
    },
    ReserveWrite {
        path: String,
        name: String,
        length: u64,
    },
    ReleaseRead {
        token: u64,
    },
    Copy {
        path: String,
        source: PathBuf,
        name: String,
    },
    AcceptConsumer {
        path: String,
        consumer: Consumer,
    },
    ProtectConsumer {
        path: String,
        consumer: String,
    },
    Reference {
        slot: String,
        path: String,
        inputs: Vec<String>,
    },
    Settle {
        slot: String,
        path: String,
    },
    Complete {
        path: String,
        outcome: Value,
        #[serde(default)]
        seal: bool,
    },
    Close {
        path: String,
    },
}
#[cfg(not(verus_keep_ghost))]
#[derive(Default)]
pub(super) struct Publications {
    open: BTreeMap<String, Publication>,
    slots: BTreeMap<String, ReportReference<Lease>>,
    reads: BTreeMap<u64, ReadLease<Lease>>,
    next_read: u64,
    scopes: BTreeMap<u64, retention::ReadScope>,
}
#[cfg(not(verus_keep_ghost))]
impl Publications {
    pub(super) fn apply(
        &mut self,
        root: &Path,
        inventory: Option<&Inventory>,
        action: Action,
    ) -> Result<Value, String> {
        let relative = |path: &Path| {
            path.strip_prefix(root)
                .ok()
                .and_then(Path::to_str)
                .map(str::to_owned)
                .ok_or("invalid publication path".to_owned())
        };
        let acquire = |slot: &String, original: &String, inputs: &[String]| {
            retention::reference_report(root, slot, original, inputs, None)
        };
        let check_member_name = |name: &String| crate::relative_path(name);
        let member_destination = |root: &Path, path: &String, name: &String| {
            no_symlink_parents(root, &format!("{path}/{name}"))
        };
        let read = |publications: &mut Self, path: &String, source| {
            read_publication(
                &mut publications.reads,
                &mut publications.next_read,
                root,
                path,
                source,
                |slot| retention::current_report_role(slot),
                |root, path| retention::read_guard(root, path),
                |root, path, consumer| retention::consumer_read_guard(root, path, consumer),
            )
            .map(|token| json!(token))
        };
        match action {
            Action::Create {
                parent,
                prefix,
                consumer_prefix,
                producer,
                outcome,
            } => {
                if prefix.contains('/') || prefix.contains('\0') {
                    return Err("invalid publication name prefix".into());
                }
                let directory = no_symlink_parents(root, &parent)?;
                let path = retention::unique_path(&directory, &prefix, "")?;
                let key = relative(&path)?;
                let p = match consumer_prefix {
                    Some(consumer) => retention::create_adopted_for_consumer(
                        root, &producer, &path, true, outcome, None, &consumer,
                    )?,
                    None => retention::create_adopted(root, &producer, &path, true, outcome)?,
                };
                let adopted = p.is_some();
                if let Some(p) = p {
                    self.open.insert(key.clone(), p);
                }
                Ok(json!({"path":key,"adopted":adopted}))
            }
            Action::CreateAt {
                path,
                producer,
                directory,
                outcome,
            } => {
                let target = no_symlink_parents(root, &path)?;
                if self.open.contains_key(&path) {
                    return Err("publication already open".into());
                }
                let publication =
                    retention::create_adopted(root, &producer, &target, directory, outcome)?;
                let adopted = publication.is_some();
                if let Some(publication) = publication {
                    self.open.insert(path, publication);
                }
                Ok(json!(adopted))
            }
            Action::CreateReferenced {
                path,
                producer,
                reference,
                outcome,
            } => {
                if self.open.contains_key(&path) {
                    return Err("publication already open".into());
                }
                let publication = Inventory::adopted(root)?
                    .ok_or("adopted original inventory unavailable")?
                    .plan(&producer, &path, false, outcome)?;
                publication.materialize_for_reference(&reference)?;
                self.open.insert(path, publication);
                Ok(Value::Null)
            }
            Action::ResumeDirectory { path, producer } => {
                if self.open.contains_key(&path) {
                    return Err("publication already open".into());
                }
                let publication = Inventory::adopted(root)?
                    .ok_or("adopted original inventory unavailable")?
                    .resume_unfinished_directory(&producer, &path)?;
                let adopted = publication.is_some();
                if let Some(publication) = publication {
                    self.open.insert(path, publication);
                }
                Ok(json!(adopted))
            }
            Action::CheckLength { path, length } => {
                active(&self.open, &path)?.check_length(length)?;
                Ok(Value::Null)
            }
            Action::HardLink { path, source, name } => write_member(
                &self.open,
                root,
                &path,
                &name,
                &source,
                check_member_name,
                member_destination,
                |publication, target, source| publication.hard_link_file(source, target),
            )
            .map(|_| Value::Null),
            Action::Read { path, consumer } => read(self, &path, ReadSource::Direct(consumer)),
            Action::Scope { path, inputs } => start_scope(
                &self.open,
                &mut self.scopes,
                &mut self.next_read,
                root,
                path,
                inputs,
                retention::publication_read_scope,
                retention::published_output_scope,
                retention::read_scope,
            )
            .map(|token| json!(token)),
            Action::EndScope { token } => end_scope(&mut self.scopes, token).map(|()| Value::Null),
            Action::ReferenceHeld { slot, path, inputs } => reference(
                &mut self.slots,
                &mut self.reads,
                &mut self.next_read,
                slot,
                path,
                &inputs,
                true,
                acquire,
            )
            .map(|token| json!(token)),
            Action::CreateMember { path, name } => write_member(
                &self.open,
                root,
                &path,
                &name,
                (),
                check_member_name,
                member_destination,
                |publication, target, ()| publication.create_directory(target),
            )
            .map(|_| Value::Null),
            Action::Enroll {
                path,
                producer,
                outcome,
            } => {
                if self.open.contains_key(&path) {
                    return Err("publication already open".into());
                }
                let absolute = no_symlink_parents(root, &path)?;
                let p = retention::begin_adopted(root, &producer, &absolute, outcome)?;
                let adopted = p.is_some();
                if let Some(p) = p {
                    self.open.insert(path, p);
                }
                Ok(json!(adopted))
            }
            Action::RetainDiagnostic { path } => {
                inventory
                    .ok_or("retention policy disappeared")?
                    .retain_diagnostic_path(&path)?;
                Ok(Value::Null)
            }
            Action::ReadSelected { path, slot } => read(self, &path, ReadSource::ReportSlot(slot)),
            Action::ReleaseRead { token } => {
                release_read(&mut self.reads, &mut self.slots, token).map(|()| Value::Null)
            }
            Action::ReserveContent { path, length } => {
                let target = no_symlink_parents(root, &path)?;
                active(&self.open, &path)?.reserve_external_file(&target, length)?;
                Ok(json!(target))
            }
            Action::ReserveWrite { path, name, length } => write_member(
                &self.open,
                root,
                &path,
                &name,
                length,
                check_member_name,
                member_destination,
                |publication, target, length| publication.reserve_external_file(target, length),
            )
            .map(|destination| json!(destination)),
            Action::Copy { path, source, name } => write_member(
                &self.open,
                root,
                &path,
                &name,
                &source,
                check_member_name,
                member_destination,
                |publication, target, source| {
                    retention::copy_adopted(Some(publication), source, target)
                },
            )
            .map(|_| Value::Null),
            Action::AcceptConsumer { path, consumer } => {
                active(&self.open, &path)?.accept_consumer(&consumer)?;
                Ok(Value::Null)
            }
            Action::ProtectConsumer { path, consumer } => Ok(json!(
                active(&self.open, &path)?.protect_consumer(&consumer)?
            )),
            Action::Reference { slot, path, inputs } => reference(
                &mut self.slots,
                &mut self.reads,
                &mut self.next_read,
                slot,
                path,
                &inputs,
                false,
                acquire,
            )
            .map(|token| json!(token)),
            Action::Settle { slot, path } => settle(
                &mut self.slots,
                inventory.is_some(),
                &slot,
                &path,
                |slot, path| retention::settle_report(root, slot, path),
            )
            .map(|()| Value::Null),
            Action::Complete {
                path,
                outcome,
                seal,
            } => complete_publication(
                &mut self.open,
                &path,
                outcome,
                seal,
                Publication::complete,
                Publication::complete_sealed,
            )
            .map(|()| Value::Null),
            Action::Close { path } => {
                close_publication(&mut self.open, &path).map(|()| Value::Null)
            }
        }
    }
}
