//! Producer-held directories with optional host adoption. Reads and publication capabilities
//! remain in the same session as reference updates and admission.
#[cfg(verus_keep_ghost)]
use std::collections::BTreeMap;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::cmp::OrdSpec;

#[cfg(verus_keep_ghost)]
use super::identifiers;
#[cfg(verus_keep_ghost)]
use super::next_observation;
#[cfg(verus_keep_ghost)]
use super::recovery_text;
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
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::ownership::Lease;
#[cfg(not(verus_keep_ghost))]
use crate::verified_release::{self, PublicationReadScope, next_observation};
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
struct ReportReference {
    original: String,
    _guard: Lease,
    held_by_reader: bool,
}

#[cfg(not(verus_keep_ghost))]
enum ReadLease {
    Original { _guard: Lease },
    ReportSlot(String),
}

#[cfg(not(verus_keep_ghost))]
#[derive(Default)]
pub(super) struct Publications {
    open: BTreeMap<String, Publication>,
    slots: BTreeMap<String, ReportReference>,
    reads: BTreeMap<u64, ReadLease>,
    next_read: u64,
    scopes: BTreeMap<u64, retention::ReadScope>,
}
#[cfg(not(verus_keep_ghost))]
impl Publications {
    fn retain_read(&mut self, guard: Option<Lease>) -> Result<Value, String> {
        if let Some(guard) = guard {
            let token = next_token(&mut self.next_read)?;
            self.reads
                .insert(token, ReadLease::Original { _guard: guard });
            Ok(json!(token))
        } else {
            Ok(Value::Null)
        }
    }
    fn reference(
        &mut self,
        root: &Path,
        slot: String,
        original: String,
        inputs: &[String],
        held_by_reader: bool,
    ) -> Result<Value, String> {
        if self.slots.contains_key(&slot) {
            return Err("report slot already open".into());
        }
        let Some(guard) = retention::reference_report(root, &slot, &original, inputs, None)? else {
            return Ok(Value::Null);
        };
        let token = if held_by_reader {
            let token = next_token(&mut self.next_read)?;
            self.reads
                .insert(token, ReadLease::ReportSlot(slot.clone()));
            Some(token)
        } else {
            None
        };
        self.slots.insert(
            slot,
            ReportReference {
                original,
                _guard: guard,
                held_by_reader,
            },
        );
        Ok(json!(token))
    }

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
            Action::HardLink { path, source, name } => {
                crate::relative_path(&name)?;
                let destination = no_symlink_parents(root, &format!("{path}/{name}"))?;
                active(&self.open, &path)?.hard_link_file(&source, &destination)?;
                Ok(Value::Null)
            }
            Action::Read { path, consumer } => {
                let guard = match consumer {
                    Some(consumer) => retention::consumer_read_guard(root, &path, &consumer)?,
                    None => retention::read_guard(root, &path)?,
                };
                self.retain_read(guard)
            }
            Action::Scope { path, inputs } => {
                let scope = match verified_release::publication_read_scope(path, inputs) {
                    PublicationReadScope::Inputs(path) => {
                        retention::publication_read_scope(active(&self.open, &path)?)?
                    }
                    PublicationReadScope::Output(path) => {
                        retention::published_output_scope(active(&self.open, &path)?)?
                    }
                    PublicationReadScope::RootInputs => retention::read_scope(root)?,
                    PublicationReadScope::MissingOutput => {
                        return Err("output scope requires a publication".into());
                    }
                };
                let token = next_token(&mut self.next_read)?;
                self.scopes.insert(token, scope);
                Ok(json!(token))
            }
            Action::EndScope { token } => {
                self.scopes
                    .remove(&token)
                    .ok_or("read scope is not active")?;
                Ok(Value::Null)
            }
            Action::ReferenceHeld { slot, path, inputs } => {
                self.reference(root, slot, path, &inputs, true)
            }
            Action::CreateMember { path, name } => {
                crate::relative_path(&name)?;
                let destination = no_symlink_parents(root, &format!("{path}/{name}"))?;
                active(&self.open, &path)?.create_directory(&destination)?;
                Ok(Value::Null)
            }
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
            Action::ReadSelected { path, slot } => {
                let guard = retention::consumer_read_guard(
                    root,
                    &path,
                    &retention::current_report_role(&slot),
                )?;
                self.retain_read(guard)
            }
            Action::ReleaseRead { token } => {
                if let ReadLease::ReportSlot(slot) = self
                    .reads
                    .remove(&token)
                    .ok_or("read capability is not active")?
                {
                    self.slots.remove(&slot);
                }
                Ok(Value::Null)
            }
            Action::ReserveContent { path, length } => {
                let target = no_symlink_parents(root, &path)?;
                active(&self.open, &path)?.reserve_external_file(&target, length)?;
                Ok(json!(target))
            }
            Action::ReserveWrite { path, name, length } => {
                crate::relative_path(&name)?;
                let destination = no_symlink_parents(root, &format!("{path}/{name}"))?;
                active(&self.open, &path)?.reserve_external_file(&destination, length)?;
                Ok(json!(destination))
            }
            Action::Copy { path, source, name } => {
                crate::relative_path(&name)?;
                let destination = no_symlink_parents(root, &format!("{path}/{name}"))?;
                retention::copy_adopted(Some(active(&self.open, &path)?), &source, &destination)?;
                Ok(Value::Null)
            }
            Action::AcceptConsumer { path, consumer } => {
                active(&self.open, &path)?.accept_consumer(&consumer)?;
                Ok(Value::Null)
            }
            Action::ProtectConsumer { path, consumer } => Ok(json!(
                active(&self.open, &path)?.protect_consumer(&consumer)?
            )),
            Action::Reference { slot, path, inputs } => {
                self.reference(root, slot, path, &inputs, false)
            }
            Action::Settle { slot, path } => {
                let claim = self.slots.get(&slot);
                match report_settlement(inventory.is_some(), claim.map(|c| c.original.as_str()), &path) {
                    ReportSettlement::Unmanaged => return Ok(Value::Null),
                    ReportSettlement::Reject => return Err("report settlement requires the active reference for this slot and original".into()),
                    ReportSettlement::Commit => retention::settle_report(root, &slot, &path)?,
                }
                if claim.is_some_and(|c| !c.held_by_reader) {
                    self.slots.remove(&slot);
                }
                Ok(Value::Null)
            }
            Action::Complete {
                path,
                outcome,
                seal,
            } => {
                let publication = self.open.remove(&path).ok_or("no active publication")?;
                if seal {
                    publication.complete_sealed(outcome)?;
                } else {
                    publication.complete(outcome)?;
                }
                Ok(Value::Null)
            }
            Action::Close { path } => {
                self.open.remove(&path).ok_or("no active publication")?;
                Ok(Value::Null)
            }
        }
    }
}
