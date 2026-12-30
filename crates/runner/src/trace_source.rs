//! A new diagnostics process needs the metadata of each call site it actually receives.
//! Repeated local runs can use cached metadata without another register_callsite callback.
use std::collections::HashSet;
#[cfg(not(verus_keep_ghost))]
use std::sync::Mutex;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// Each subscriber owns its set; its caller holds the lock during this operation.
pub fn publish_new_callsite<T, F>(seen: &mut HashSet<usize>, site: usize, state: T, publish: F)
    -> (out: T)
    where F: FnOnce(T) -> T,
    requires vstd::std_specs::hash::hash_set_inv(old(seen)),
        !old(seen)@.contains(site) ==> publish.requires((state,)),
    ensures vstd::std_specs::hash::hash_set_inv(final(seen)),
        final(seen)@ == old(seen)@.insert(site),
        if old(seen)@.contains(site) { out == state } else { publish.ensures((state,), out) },
{
    broadcast use {
        vstd::std_specs::hash::axiom_usize_obeys_hash_table_key_model,
        vstd::std_specs::hash::lemma_hash_set_insert_ensures_if_obeys_concrete_eq,
        vstd::std_specs::hash::axiom_random_state_builds_valid_hashers,
    };
    if seen.insert(site) {
        publish(state)
    } else {
        state
    }
}
}

#[cfg(not(verus_keep_ghost))]
use tracing::{
    Event, Metadata, Subscriber,
    span::{Attributes, Id, Record},
    subscriber::Interest,
};
#[cfg(not(verus_keep_ghost))]
use tracing_tunnel::{TracingEvent, TracingEventSender};

#[cfg(not(verus_keep_ghost))]
pub(super) struct Source<F> {
    sender: TracingEventSender<F>,
    metadata: Mutex<HashSet<usize>>,
}

#[cfg(not(verus_keep_ghost))]
impl<F: Fn(TracingEvent) + 'static> Source<F> {
    // verus-boundary e61a1b1c8604c484f54cf359c68bddf97770fc99bf849cc76d852b03b0957690 Start a tracing_tunnel sender and an empty mutex-protected set for this subscriber only.
    pub(super) fn new(send: F) -> Self {
        Self {
            sender: TracingEventSender::new(send),
            metadata: Mutex::new(HashSet::new()),
        }
    }

    // verus-boundary 764140ca65b92060a5ddfc3825b707a7d2c0e39ab6db28a38dd3e68f9ce625f0 Use the tracing_tunnel metadata address as the site key. Hold the mutex through publish_new_callsite and its registration callback.
    fn describe(&self, metadata: &'static Metadata<'static>) {
        // Keep metadata and its first use ordered even for concurrent producers.
        let mut seen = self.metadata.lock().unwrap();
        publish_new_callsite(&mut seen, metadata as *const _ as usize, (), |()| {
            self.sender.register_callsite(metadata);
        });
    }
}

#[cfg(not(verus_keep_ghost))]
impl<F: Fn(TracingEvent) + 'static> Subscriber for Source<F> {
    // verus-boundary 8165ae4fd3a92f0ecbf0ae9ff2de3dc782b8f8c0d405d8ab480d327d1f1bff40 Advertise tracing interest without sending cached or unused metadata to the current process.
    fn register_callsite(&self, _: &'static Metadata<'static>) -> Interest {
        Interest::always()
    }
    // verus-boundary 555671bbf4fb4c86d7edf868ebcbc6b5b3d15f684f82146ec18963589979af63 Accept all levels at the tracing boundary. Diagnostics owns filtering after transport.
    fn enabled(&self, _: &Metadata<'_>) -> bool {
        true
    }
    // verus-boundary 8936e31c20c2a44cf1a6eba5b8f0f777f8b5e05d56f0dd87894e5760217532cc Describe this span site before passing its attributes to tracing_tunnel and return the sender's ID.
    fn new_span(&self, attrs: &Attributes<'_>) -> Id {
        self.describe(attrs.metadata());
        self.sender.new_span(attrs)
    }
    // verus-boundary 0759747300b915a2175d1cc57a254a2eb739c59dd12e6c111865c56119d525f0 Forward the fields for the existing span ID through the tracing subscriber interface.
    fn record(&self, span: &Id, values: &Record<'_>) {
        self.sender.record(span, values);
    }
    // verus-boundary 80f723023d31de2d589e30ec305382a9aa952307b86760943b89a91d78154eae Give tracing_tunnel the follower ID first and its predecessor second.
    fn record_follows_from(&self, span: &Id, follows: &Id) {
        self.sender.record_follows_from(span, follows);
    }
    // verus-boundary 19fd708e91651e46ca087d3accb25d6623405ffd83a5c9a578849dfef62b5286 Describe this event site before forwarding the original tracing event to the sender.
    fn event(&self, event: &Event<'_>) {
        self.describe(event.metadata());
        self.sender.event(event);
    }
    // verus-boundary 2a925d63597d0fb98683809b03e0122984836b2c9535e6bdc3736e385aa4ec71 Enter the supplied span on the tracing_tunnel sender.
    fn enter(&self, span: &Id) {
        self.sender.enter(span);
    }
    // verus-boundary 728123f35715e24699518cd5e555ab70728311cc28891d332b1d7875edb7b9d0 Exit the supplied span on the tracing_tunnel sender.
    fn exit(&self, span: &Id) {
        self.sender.exit(span);
    }
    // verus-boundary 8ee2bd7eee337096b66da2349be113427382b3eea49dca1c407c61676272a8a8 Report the clone and return the sender's handle for the same span.
    fn clone_span(&self, span: &Id) -> Id {
        self.sender.clone_span(span)
    }
    // verus-boundary 7ae194855c57e1a450efe605a154e1af60d667306bf088ffd49479c224caa7c7 Transfer the owned ID to tracing_tunnel and return its close result.
    fn try_close(&self, span: Id) -> bool {
        self.sender.try_close(span)
    }
}
