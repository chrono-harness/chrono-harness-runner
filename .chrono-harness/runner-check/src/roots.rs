//! Ordered native checks and proof collection declared by the checkout.
use serde::Deserialize;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Sources {
    pub native: Vec<Native>,
    pub proofs: Vec<Proof>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Native {
    pub package: String,
    pub sources: Vec<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Proof {
    pub package: String,
    pub manifest: String,
    pub sources: Vec<String>,
}
