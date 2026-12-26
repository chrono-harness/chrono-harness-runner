//! Explicit Git input guards. Never discover files or register dependencies.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// An observation records the declaration handed to the file reader and its original result.
pub trait GuardObserver<D,R,E> {
    spec fn observations(&self) -> Seq<(D,Result<R,E>)>;
    fn observe(&mut self, declaration: D) -> (out: Result<R,E>)
        ensures final(self).observations() == old(self).observations().push((declaration,out));
}

pub fn observe_declared_guard<D,R,E,O: GuardObserver<D,R,E>>(declaration: Option<D>, observer: &mut O)
    -> (out: Result<Option<R>,E>)
    ensures match declaration {
        None => final(observer).observations() == old(observer).observations() && out == Ok::<Option<R>,E>(None),
        Some(d) => match out {
            Ok(Some(r)) => final(observer).observations() == old(observer).observations().push((d,Ok::<R,E>(r))),
            Err(e) => final(observer).observations() == old(observer).observations().push((d,Err::<R,E>(e))),
            Ok(None) => false,
        },
    },
{
    match declaration {
        None => Ok(None),
        Some(d) => Ok(Some(observer.observe(d)?)),
    }
}

/// A successful prefix threads the accumulator through exactly the declared rows.
spec fn guard_prefix<'a,T,S,E>(
    entries: Seq<T>, initial: S, steps: Seq<((&'a T,S),Result<S,E>)>, files: S,
) -> bool {
    steps.len() <= entries.len()
    && (if steps.len() == 0 { files == initial } else { steps.last().1 == Ok::<S,E>(files) })
    && forall|i:int| 0 <= i < steps.len() ==> {
        let step = #[trigger] steps[i];
        *step.0.0 == entries[i] && step.1 is Ok
        && (if i == 0 { step.0.1 == initial } else { steps[i-1].1 == Ok::<S,E>(step.0.1) })
    }
}

spec fn guard_result<'a,T,S,E>(
    rows: &'a [T], initial:S, prior:Seq<((&'a T,S),Result<S,E>)>,
    current:Seq<((&'a T,S),Result<S,E>)>, out:Result<S,E>,
) -> bool {
    exists|steps:Seq<((&'a T,S),Result<S,E>)>, state:S|
        #[trigger] guard_prefix(rows@, initial, steps, state)
        && match out {
            Ok(value) => steps.len() == rows.len() && state == value && current == prior + steps,
            Err(e) => steps.len() < rows.len() && current == (prior + steps).push(
                ((&rows[steps.len() as int],state),Err::<S,E>(e))),
        }
}

/// Stop at the first error and retain its input, partial state and original cause.
fn observe_entries<'a,T,S,E,O:GuardObserver<(&'a T,S),S,E>>(
    entries: &'a [T], initial: S, observer: &mut O,
) -> (out:Result<S,E>)
    ensures guard_result(entries,initial,old(observer).observations(),final(observer).observations(),out),
{
    let mut i = 0;
    let mut files = initial;
    let ghost steps:Seq<((&'a T,S),Result<S,E>)> = Seq::empty();
    while i < entries.len()
        invariant i == steps.len(), guard_prefix(entries@, initial, steps, files),
            observer.observations() == old(observer).observations() + steps,
        decreases entries.len() - i,
    {
        let row = &entries[i];
        let ghost before = files;
        let result = observer.observe((row, files));
        files = match result {
            Ok(value) => value,
            Err(e) => {
                assert(observer.observations() == (old(observer).observations() + steps).push(
                    ((row,before),Err::<S,E>(e))));
                assert(guard_prefix(entries@, initial, steps, before));
                assert(guard_result(entries,initial,old(observer).observations(),observer.observations(),Err::<S,E>(e)));
                return Err(e);
            }
        };
        proof {
            let prev = steps;
            steps = prev.push(((row,before), result));
            assert(observer.observations() =~= old(observer).observations() + steps);
            assert forall|j:int| 0 <= j < steps.len() implies {
                let step = #[trigger] steps[j];
                *step.0.0 == entries@[j] && step.1 is Ok
                && (if j == 0 { step.0.1 == initial } else { steps[j-1].1 == Ok::<S,E>(step.0.1) })
            } by {
                if j < i { assert(steps[j] == prev[j]); }
            }
            assert(guard_prefix(entries@, initial, steps, files));
        }
        i += 1;
    }
    assert(guard_result(entries,initial,old(observer).observations(),observer.observations(),Ok::<S,E>(files)));
    Ok(files)
}

/// Compare the fresh JSON only after a complete successful read.
fn recheck_guard<T,F:FnOnce(&T,&T) -> bool>(
    fresh:Result<T,String>, saved:&T, same:F,
) -> (out:Result<(),String>)
    requires forall|v:T| fresh == Ok::<T,String>(v) ==> same.requires((&v,saved)),
    ensures match fresh {
        Err(e) => out == Err::<(),String>(e),
        Ok(value) => match out {
            Ok(()) => same.ensures((&value,saved),true),
            Err(e) => same.ensures((&value,saved),false) && e@ == "Git input observation changed"@,
        },
    },
{
    let current = fresh?;
    if same(&current,saved) { Ok(()) }
    else { Err("Git input observation changed".to_string()) }
}

}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{Guard, JsonBindingReferences, declaration};

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::{facts_configs::SeenSelectorText, input_file::observe_file, verified_git_binding};
    use serde_json::{Value, json};
    use std::{collections::BTreeMap, path::Path};

    // verus-boundary f5ec301bc6bc31389ad95568eba5cd93b8e06804ee68f692e0e88cc4e97f2b74 Borrow the optional JSON header and file table, supply an empty set and format relative paths with Rust Debug.
    pub(crate) fn declaration(config: &Value) -> Result<Option<Vec<Value>>, String> {
        let header =
            config["facts_git"]
                .get("guard")
                .map(|guard| verified_git_binding::GuardHeader {
                    fields: guard.as_object().map(|object| object.len()),
                    schema: guard["schema"].as_str(),
                    inputs: guard.get("inputs").is_some(),
                    ids: guard["inputs"].as_array(),
                });
        let files = config["environment"]["inputs"]
            .as_array()
            .map(|rows| JsonBindingReferences(rows));
        verified_git_binding::declare_guard(
            header,
            files.as_ref(),
            &mut SeenSelectorText::default(),
        )
        .map_err(|error| error.render(|invalid| format!("invalid relative path: {invalid:?}")))
    }

    pub(crate) struct JsonBindingReferences<'a>(pub(crate) &'a [Value]);

    impl verified_git_binding::BindingReferenceRows for JsonBindingReferences<'_> {
        // verus-boundary 88025b3ff8352f2dd17e9fdd83d25dd2e27240a3533e98e72fb882771e6654c6 Report the original JSON array length, including rows without a string id.
        fn len(&self) -> usize {
            self.0.len()
        }

        // verus-boundary 61e0758588605d803337914aac3a38220e881070a7d5b0d3f34ec675e4dc1663 Borrow the complete string id at the index checked by the reference selector.
        fn id(&self, index: usize) -> Option<&str> {
            self.0[index]["id"].as_str()
        }
    }

    impl verified_git_binding::GuardRequest for Value {
        // verus-boundary d4063ad81bb7307e8d5cbe4cf204d123421f9b1aa18e33107e678161aa5e0bb8 Borrow the complete requested JSON string, preserving non-string absence.
        fn requested(&self) -> Option<&str> {
            self.as_str()
        }
    }

    impl<'a> verified_git_binding::GuardFiles<'a, Value> for JsonBindingReferences<'a> {
        // verus-boundary cd9e44a3b9ff4e1744e798979168d51c45ceb7f16a2f7b477d59424d46423534 Project original JSON fields, digest key membership and the platform's Path::is_absolute observation.
        fn fields(&self, index: usize) -> verified_git_binding::GuardFields<'a> {
            let input = &self.0[index];
            let location = input["location"].as_str();
            verified_git_binding::GuardFields {
                location,
                absolute: location.is_some_and(|path| Path::new(path).is_absolute()),
                presence: input["presence"].as_str(),
                digest_present: input.get("sha256").is_some(),
                digest: input["sha256"].as_str(),
            }
        }

        // verus-boundary ae0c153d10bb92f648898844281ef91b59324b44a82e44009374d425fc6a5cfb Clone the complete JSON value at the selected file index without reconstructing it from fields.
        fn copy_row(&self, index: usize) -> Value {
            self.0[index].clone()
        }
    }

    pub(crate) struct Guard {
        entries: Vec<Value>,
        pub observation: Value,
    }
    impl Guard {
        // verus-boundary 930abb070292d975e50d9f879ad91e370a614075caafcf465ce837470280e2a0 Bind the canonical root to the optional JSON declaration passed to observe_declared_guard.
        pub fn from_declaration(
            root: &Path,
            declared: Option<Vec<Value>>,
        ) -> Result<Option<Self>, String> {
            super::observe_declared_guard(declared, &mut InputObserver(root))
        }
        // verus-boundary a01d3a83ea55aa6cc71e8de0867d2a6c0fc37c22bcf38eb79283199e49b3f5c6 Supply the original entries, fresh observation and native JSON equality to recheck_guard.
        pub fn unchanged(&self, root: &Path) -> Result<(), String> {
            super::recheck_guard(
                observe(root, &self.entries),
                &self.observation,
                |fresh, saved| fresh == saved,
            )
        }
    }
    struct InputObserver<'a>(&'a Path);

    impl super::GuardObserver<Vec<Value>, Guard, String> for InputObserver<'_> {
        // verus-boundary 303424eecd3be6e4612c22394172b44e2956a83d3a2f9878b869e5c349ec6e1d Pair the original JSON entries with their completed observation, forwarding any read error.
        fn observe(&mut self, entries: Vec<Value>) -> Result<Guard, String> {
            let observation = observe(self.0, &entries)?;
            Ok(Guard {
                entries,
                observation,
            })
        }
    }

    type Files<'a> = BTreeMap<&'a str, Value>;
    impl<'a> super::GuardObserver<(&'a Value, Files<'a>), Files<'a>, String> for InputObserver<'_> {
        // verus-boundary ad6fd3e2ee62a9a3ff159ea6f43d15f3e5fb64eb83e9735be83ac6be8bf21602 Resolve the JSON location with Path::join and serialize observe_file evidence accepted by admit_git_guard_observation under its input ID.
        fn observe(
            &mut self,
            (input, mut files): (&'a Value, Files<'a>),
        ) -> Result<Files<'a>, String> {
            let id = input["id"].as_str().ok_or("Git input ID")?;
            let location = input["location"].as_str().ok_or("Git input location")?;
            let path = self.0.join(location);
            let identity = observe_file(&path).map_err(|e| format!("Git input {id}: {e}"))?;
            let admitted = verified_git_binding::admit_git_guard_observation(
                id,
                input["presence"].as_str(),
                input["sha256"].as_str(),
                identity
                    .as_ref()
                    .map(|(digest, length)| (digest.as_str(), *length)),
            )
            .map_err(|(prefix, id, suffix)| format!("{prefix}{id}{suffix}"))?;
            let observation = match admitted {
                None => json!({"presence":"absent","location":path}),
                Some((digest, length)) => {
                    json!({"presence":"present","location":path,"sha256":digest,"length":length})
                }
            };
            files.insert(id, observation);
            Ok(files)
        }
    }

    // verus-boundary ae082c2c308e20531bb60ca9b5d9a2a6a8483750b8426917b963435ce882c491 Serialize the complete map from observe_entries without claiming that the declared inputs are exhaustive.
    fn observe(root: &Path, entries: &[Value]) -> Result<Value, String> {
        let files = super::observe_entries(entries, BTreeMap::new(), &mut InputObserver(root))?;
        Ok(
            json!({"schema":"chrono-git-inputs-result/v1","files":files,"completeness_proven":false}),
        )
    }
}
