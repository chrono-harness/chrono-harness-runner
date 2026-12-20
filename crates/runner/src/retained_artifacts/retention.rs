//! Explicit producer output lifetimes. No directory discovery or inferred consumers.
//! Uses the lifecycle kernel capability owner for publication, use and disposal exclusion.
#![allow(unexpected_cfgs)]
#[cfg(verus_keep_ghost)]
use super::identifiers;
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// Only the unsupported volume flag on the exact Data mount warrants a probe.
pub fn probe_boot_data(errno: Option<i32>, einval: i32, data_mount: bool) -> (probe: bool)
    ensures probe == (errno == Some(einval) && data_mount),
{
    match errno {
        Some(code) => code == einval && data_mount,
        None => false,
    }
}

pub fn same_boot_data_device(pinned: Option<u64>, data: Option<u64>) -> (same: bool)
    ensures same == (pinned.is_some() && pinned == data),
{
    match (pinned, data) {
        (Some(dir), Some(root)) => dir == root,
        _ => false,
    }
}

/// Sealed recovery accounting alone never establishes domain completion.
pub fn accounting_releases(completing: bool, sealed: bool) -> (released: bool)
    ensures released == (completing && sealed),
{
    completing && sealed
}

/// A creation window is closed at its deadline. Clock rollback does not admit
/// a reader before the recorded birth either.
pub fn within_creation_window(created_at: u64, deadline: u64, observed: u64) -> (admitted: bool)
    ensures admitted == (created_at <= observed && observed < deadline),
{
    created_at <= observed && observed < deadline
}

/// Completion and diagnostic requests never extend eligibility beyond birth's deadline.
pub fn bounded_expiry(requested: u64, deadline: u64) -> (expires: u64)
    ensures expires <= deadline, expires <= requested,
        expires == if requested < deadline { requested } else { deadline },
{
    if requested < deadline { requested } else { deadline }
}
}

#[cfg(not(verus_keep_ghost))]
use crate::{decode, no_symlink_parents, ownership::Lease, sha256};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::{
    cell::{Cell, RefCell},
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{Read, Write},
    path::{Path, PathBuf},
    rc::{Rc, Weak},
    sync::Arc,
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[path = "manifest.rs"]
mod manifest;
#[cfg(not(verus_keep_ghost))]
use manifest::Manifest;
pub use manifest::sealed_member_matches;
#[path = "partition.rs"]
pub(crate) mod partition;
#[cfg(not(verus_keep_ghost))]
use partition::Gate;
#[cfg(not(verus_keep_ghost))]
pub use partition::ObservationToken;

#[cfg(not(verus_keep_ghost))]
pub const POLICY_PATH: &str = ".chrono-harness/retention.json";
#[cfg(not(verus_keep_ghost))]
const STATE: &str = ".chrono-harness/state/output-retention-v1";
#[cfg(not(verus_keep_ghost))]
const MAX_STATE: u64 = 8 * 1024 * 1024;
#[cfg(not(verus_keep_ghost))]
const RETAINED_MEASUREMENT_FIELDS: [&str; 8] = [
    "remaining_outputs",
    "remaining_capability_retirements",
    "known_retained_file_logical_bytes",
    "known_retained_allocated_bytes",
    "unmeasured_allocated_outputs",
    "unmeasured_tree_outputs",
    "reserved_logical_bytes",
    "overflow_outputs",
];
#[cfg(not(verus_keep_ghost))]
fn retained_measurements(
    output: Option<&Output>,
    retired: usize,
    max_output_bytes: u64,
) -> [u64; 8] {
    [
        u64::from(output.is_some()),
        retired as u64,
        output
            .filter(|o| o.phase != "disposing" || !o.manifest.entries.is_empty())
            .and_then(|o| o.length)
            .unwrap_or(0),
        output.map_or(0, |o| {
            o.manifest
                .entries
                .iter()
                .filter_map(|e| e.allocated_bytes)
                .sum()
        }),
        u64::from(output.is_some_and(|o| {
            !o.manifest.sealed
                || o.manifest
                    .entries
                    .iter()
                    .any(|e| e.allocated_bytes.is_none())
        })),
        u64::from(output.is_some_and(|o| !o.manifest.sealed)),
        output.map_or(0, |o| o.reserved_bytes),
        u64::from(output.is_some_and(|o| {
            o.manifest.bytes.saturating_sub(o.removed_logical_bytes)
                > o.byte_limit.unwrap_or(max_output_bytes)
        })),
    ]
}

#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Policy {
    pub schema: String,
    /// Adopt only after compatible readers and explicit migration are ready.
    #[serde(default)]
    pub max_lifetime_seconds: Option<u64>,
    #[serde(default)]
    pub terminal_limits: BTreeMap<String, TerminalLimits>,
    pub producers: BTreeMap<String, Vec<String>>,
    pub keep_seconds: u64,
    #[serde(default = "default_diagnostic_seconds")]
    pub diagnostic_keep_seconds: u64,
    pub max_related_outputs: usize,
    pub max_summaries: usize,
    pub max_nodes_per_round: usize,
    pub max_bytes_per_round: u64,
    pub max_millis_per_round: u64,
    #[serde(default = "default_output_bytes")]
    pub max_output_bytes: u64,
    #[serde(default = "default_metadata_seconds")]
    pub metadata_keep_seconds: u64,
    #[serde(default = "default_manifest_nodes")]
    pub max_manifest_nodes: usize,
    #[serde(default = "default_metadata_bytes")]
    pub max_metadata_bytes_per_round: u64,
}
/// Maintenance targets for resolved terminal originals of an explicitly named
/// producer. Roots, live capabilities and unknown outcomes still take priority.
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct TerminalLimits {
    pub keep_seconds: u64,
    pub metadata_keep_seconds: u64,
    pub max_count: u64,
    pub max_bytes: u64,
}

verus! {
fn default_metadata_bytes() -> (value: u64)
    ensures value == 67108864,
{
    64 * 1024 * 1024
}
fn default_output_bytes() -> (value: u64)
    ensures value == 1073741824,
{
    1024 * 1024 * 1024
}
fn default_metadata_seconds() -> (value: u64)
    ensures value == 86400,
{
    86400
}
fn default_diagnostic_seconds() -> (value: u64)
    ensures value == 86400,
{
    86400
}
fn default_manifest_nodes() -> (value: usize)
    ensures value == 16384,
{
    16384
}
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct Node {
    path: String,
    identity: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    entry: Option<manifest::Entry>,
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct Creation {
    parent_identity: String,
    staged: String,
}
#[derive(Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct Lifetime {
    /// Missing only for a terminal record migrated after its physical original
    /// disappeared. Its existing deadline remains authoritative; no birth is
    /// reconstructed and no reader can be admitted through this record.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    created_at: Option<u64>,
    deadline: u64,
}
#[cfg(not(verus_keep_ghost))]
impl Lifetime {
    fn new(created_at: u64, seconds: u64) -> Result<Self, String> {
        let deadline = created_at
            .checked_add(seconds)
            .ok_or("output deadline overflow")?;
        Ok(Self {
            created_at: Some(created_at),
            deadline,
        })
    }
}
#[derive(Clone, Copy, PartialEq)]
#[cfg(not(verus_keep_ghost))]
enum NewOutput {
    Original { tree: bool },
    BatchDirectory,
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct Output {
    id: String,
    producer: String,
    path: String,
    identity: String,
    tree: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    batch_directory: bool,
    sha256: Option<String>,
    length: Option<u64>,
    lease: String,
    lease_id: String,
    #[serde(deserialize_with = "crate::strict_json_value")]
    outcome: Value,
    phase: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    expiring_slot: Option<ArchivedSlot>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    observed_return: Option<Value>,
    expires: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    lifetime: Option<Lifetime>,
    references: Vec<String>,
    stack: Vec<Node>,
    removed_logical_bytes: u64,
    #[serde(default)]
    manifest: Manifest,
    #[serde(default)]
    reserved_bytes: u64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    byte_limit: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    creation: Option<Creation>,
    #[serde(default)]
    overflow_disposal: bool,
}
#[cfg(not(verus_keep_ghost))]
impl Output {
    fn bound_expiry(&self, requested: u64) -> u64 {
        self.lifetime.as_ref().map_or(requested, |window| {
            bounded_expiry(requested, window.deadline)
        })
    }
    fn admit(&self, observed: u64) -> Result<(), String> {
        if self.lifetime.as_ref().is_some_and(|window| {
            window.created_at.is_none_or(|created_at| {
                !within_creation_window(created_at, window.deadline, observed)
            })
        }) {
            return Err(format!(
                "output creation deadline closed: {}; transfer valuable bytes and consumers before expiry",
                self.id
            ));
        }
        Ok(())
    }
}

// A round owns typed records for only the explicitly addressed graph.
#[derive(Clone)]
#[cfg(not(verus_keep_ghost))]
struct OutputRecord {
    value: Arc<Output>,
}
#[cfg(not(verus_keep_ghost))]
impl From<Output> for OutputRecord {
    fn from(value: Output) -> Self {
        Self {
            value: Arc::new(value),
        }
    }
}
#[cfg(not(verus_keep_ghost))]
impl Serialize for OutputRecord {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.value.serialize(serializer)
    }
}
#[cfg(not(verus_keep_ghost))]
impl<'de> Deserialize<'de> for OutputRecord {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        Output::deserialize(deserializer).map(Self::from)
    }
}
#[cfg(not(verus_keep_ghost))]
impl std::ops::Deref for OutputRecord {
    type Target = Output;
    fn deref(&self) -> &Output {
        &self.value
    }
}
#[cfg(not(verus_keep_ghost))]
impl std::ops::DerefMut for OutputRecord {
    fn deref_mut(&mut self) -> &mut Output {
        Arc::make_mut(&mut self.value)
    }
}
#[derive(Default)]
#[cfg(not(verus_keep_ghost))]
struct Ledger {
    policy_sha256: String,
    outputs: Vec<OutputRecord>,
    roots: BTreeMap<String, Vec<String>>,
    summaries: Vec<Value>,
    cursor: usize,
    retired_leases: Vec<Node>,
}
#[cfg(not(verus_keep_ghost))]
::std::thread_local! {
    static READ_SCOPES: RefCell<Vec<Weak<ReadInputs>>> = const { RefCell::new(Vec::new()) };
}
#[cfg(not(verus_keep_ghost))]
trait Exclusion {
    fn verify(&self) -> Result<(), String>;
}
#[cfg(not(verus_keep_ghost))]
impl Exclusion for Lease {
    fn verify(&self) -> Result<(), String> {
        self.stable()
    }
}
#[cfg(not(verus_keep_ghost))]
impl Exclusion for Gate {
    fn verify(&self) -> Result<(), String> {
        self.stable()
    }
}
#[cfg(not(verus_keep_ghost))]
impl Exclusion for crate::ownership::DirectoryLease {
    fn verify(&self) -> Result<(), String> {
        self.stable()
    }
}
#[cfg(not(verus_keep_ghost))]
struct ReadInputs {
    root: PathBuf,
    retain_inputs: bool,
    publication: Option<String>,
    #[cfg(unix)]
    capabilities: RefCell<BTreeMap<String, crate::process_fds::Scope>>,
}
/// A caller keeps the originals it explicitly reads or produces until its
/// output handoff. Enclosing callers receive the exact child output capability;
/// the existing process engine forwards these capabilities to subprocesses.
#[cfg(not(verus_keep_ghost))]
pub struct ReadScope(Rc<ReadInputs>);
#[cfg(not(verus_keep_ghost))]
impl Drop for ReadScope {
    fn drop(&mut self) {
        let this = Rc::downgrade(&self.0);
        READ_SCOPES.with(|scopes| {
            scopes
                .borrow_mut()
                .retain(|scope| !scope.ptr_eq(&this) && scope.strong_count() != 0)
        });
    }
}
#[cfg(not(verus_keep_ghost))]
pub fn read_scope(root: &Path) -> Result<ReadScope, String> {
    caller_scope(root, true, None)
}
/// An orchestrator whose domain owners durably protect existing inputs keeps
/// only child-produced originals through its report handoff. Child callers
/// retain their own actual inputs under ordinary read scopes.
#[cfg(not(verus_keep_ghost))]
pub fn published_output_scope(output: &Publication) -> Result<ReadScope, String> {
    publication_scope(output, false)
}
/// A report owns its consumed originals through durable dependencies. Forward
/// its single capability instead of one descriptor for every recovery input.
#[cfg(not(verus_keep_ghost))]
pub fn publication_read_scope(output: &Publication) -> Result<ReadScope, String> {
    publication_scope(output, true)
}
#[cfg(not(verus_keep_ghost))]
fn publication_scope(output: &Publication, retain_inputs: bool) -> Result<ReadScope, String> {
    let scope = caller_scope(
        &output.inventory.root,
        retain_inputs,
        Some(output.id.clone()),
    )?;
    // One live parent capability protects all accepted child dependencies,
    // including after the caller drops its original Publication value.
    output
        .inventory
        .remember_input_for(&scope.0, &output.lease)?;
    Ok(scope)
}
#[cfg(not(verus_keep_ghost))]
fn caller_scope(
    root: &Path,
    retain_inputs: bool,
    publication: Option<String>,
) -> Result<ReadScope, String> {
    let inputs = Rc::new(ReadInputs {
        root: fs::canonicalize(root).map_err(|e| e.to_string())?,
        retain_inputs,
        publication,
        #[cfg(unix)]
        capabilities: RefCell::new(BTreeMap::new()),
    });
    READ_SCOPES.with(|scopes| scopes.borrow_mut().push(Rc::downgrade(&inputs)));
    Ok(ReadScope(inputs))
}
#[cfg(not(verus_keep_ghost))]
fn strict_summaries<'de, D: serde::Deserializer<'de>>(d: D) -> Result<Vec<Value>, D::Error> {
    serde_json::from_value(crate::strict_json_value(d)?).map_err(serde::de::Error::custom)
}
#[derive(Clone, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
struct Transaction {
    schema: String,
    key: String,
    directory_identity: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    volume_attachment: Option<String>,
    lease_id: String,
    phase: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    paths: Vec<String>,
}
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Copy)]
enum RoundClock {
    Running(Instant),
    #[cfg(feature = "retention-test")]
    Fixed(Duration),
}
#[cfg(not(verus_keep_ghost))]
impl RoundClock {
    fn start() -> Self {
        Self::Running(Instant::now())
    }

    fn elapsed(self) -> Duration {
        match self {
            Self::Running(began) => began.elapsed(),
            #[cfg(feature = "retention-test")]
            Self::Fixed(elapsed) => elapsed,
        }
    }
}
#[cfg(all(not(verus_keep_ghost), not(target_os = "macos")))]
use self::no_volume_attachment as volume_attachment;
#[cfg(all(not(verus_keep_ghost), not(target_os = "macos")))]
fn no_volume_attachment(_: &Path) -> Result<Option<String>, String> {
    Ok(None)
}

// A detached APFS image can return as a byte-for-byte copy with the same
// st_dev, UUID and file IDs. An I/O Registry ID is unique only within a boot.
// Use it solely to veto reuse, never to replace the physical lease checks.
#[cfg(all(not(verus_keep_ghost), target_os = "macos"))]
fn volume_attachment(directory: &Path) -> Result<Option<String>, String> {
    use std::ffi::{CStr, c_char, c_void};
    use std::os::fd::AsRawFd;
    use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
    let file = fs::OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_DIRECTORY | libc::O_NOFOLLOW)
        .open(directory)
        .map_err(|e| e.to_string())?;
    let fd = file.as_raw_fd();
    let mut fs_info = std::mem::MaybeUninit::<libc::statfs>::uninit();
    // SAFETY: the open directory pins the mount and fstatfs initializes its result on success.
    if unsafe { libc::fstatfs(fd, fs_info.as_mut_ptr()) } != 0 {
        return Err(std::io::Error::last_os_error().to_string());
    }
    let fs_info = unsafe { fs_info.assume_init() };
    if fs_info.f_flags & libc::MNT_ROOTFS as u32 != 0
        || !fs_info
            .f_fstypename
            .iter()
            .map(|c| *c as u8)
            .take(5)
            .eq(b"apfs\0".iter().copied())
    {
        return Ok(None);
    }
    // Darwin sys/attr.h and sys/mount.h. The boot Data volume uses the
    // existing identity contract; its registry entry changes on every reboot.
    const ATTR_VOL_MOUNTEXTFLAGS: u32 = 0x0008_0000;
    const MNT_EXT_ROOT_DATA_VOL: u32 = 1;
    let mut attrs = libc::attrlist {
        bitmapcount: 5,
        reserved: 0,
        commonattr: 0,
        volattr: 0x8000_0000 | ATTR_VOL_MOUNTEXTFLAGS,
        dirattr: 0,
        fileattr: 0,
        forkattr: 0,
    };
    let mut flags = [0u32; 2];
    // SAFETY: one fixed-size volume attribute after the 32-bit length header.
    if unsafe {
        libc::fgetattrlist(
            fd,
            (&mut attrs as *mut libc::attrlist).cast(),
            flags.as_mut_ptr().cast(),
            8,
            0,
        )
    } != 0
    {
        let error = std::io::Error::last_os_error();
        // Darwin 24.1 rejects ATTR_VOL_MOUNTEXTFLAGS. Only recognize the
        // boot Data mount when the pinned directory also shares its device.
        const DATA: &str = "/System/Volumes/Data";
        let data_mount = fs_info
            .f_mntonname
            .iter()
            .map(|c| *c as u8)
            .take(DATA.len() + 1)
            .eq(DATA.bytes().chain([0]));
        if probe_boot_data(error.raw_os_error(), libc::EINVAL, data_mount)
            && same_boot_data_device(
                file.metadata().ok().map(|dir| dir.dev()),
                fs::symlink_metadata(DATA)
                    .ok()
                    .filter(|data| data.is_dir())
                    .map(|data| data.dev()),
            )
        {
            return Ok(None);
        }
        return Err(format!("retention volume flags: {error}"));
    }
    if flags[0] != 8 {
        return Err("retention volume flags unavailable".into());
    }
    if flags[1] & MNT_EXT_ROOT_DATA_VOL != 0 {
        return Ok(None);
    }
    // Linking IOKit at startup loads CoreFoundation, which adds
    // __CF_USER_TEXT_ENCODING even to unrelated commands with an empty env.
    struct MediaApi {
        matching: unsafe extern "C" fn(u32, u32, *const c_char) -> *mut c_void,
        service: unsafe extern "C" fn(u32, *mut c_void) -> u32,
        entry_id: unsafe extern "C" fn(u32, *mut u64) -> i32,
        release: unsafe extern "C" fn(u32) -> i32,
    }
    static API: std::sync::OnceLock<Result<MediaApi, &'static str>> = std::sync::OnceLock::new();
    // SAFETY: load only the system framework, use the signatures in IOKitLib.h,
    // and retain one handle for the lifetime of these four function pointers.
    let api = API
        .get_or_init(|| unsafe {
            let framework = libc::dlopen(
                c"/System/Library/Frameworks/IOKit.framework/IOKit".as_ptr(),
                libc::RTLD_LOCAL | libc::RTLD_NOW,
            );
            if framework.is_null() {
                return Err("retention IOKit unavailable");
            }
            let symbol = |name: &CStr| {
                let addr = libc::dlsym(framework, name.as_ptr());
                if addr.is_null() {
                    Err("retention IOKit symbol unavailable")
                } else {
                    Ok(addr)
                }
            };
            Ok(MediaApi {
                matching: std::mem::transmute(symbol(c"IOBSDNameMatching")?),
                service: std::mem::transmute(symbol(c"IOServiceGetMatchingService")?),
                entry_id: std::mem::transmute(symbol(c"IORegistryEntryGetRegistryEntryID")?),
                release: std::mem::transmute(symbol(c"IOObjectRelease")?),
            })
        })
        .as_ref()
        .map_err(|err| err.to_string())?;
    let source: Vec<u8> = fs_info.f_mntfromname.iter().map(|v| *v as u8).collect();
    let device = source
        .strip_prefix(b"/dev/")
        .and_then(|s| CStr::from_bytes_until_nul(s).ok())
        .ok_or("retention APFS device unavailable")?;
    let mut boot = [0u8; 64];
    let mut n = boot.len();
    // SAFETY: read-only sysctl into a bounded buffer with an in/out length.
    if unsafe {
        libc::sysctlbyname(
            c"kern.bootsessionuuid".as_ptr(),
            boot.as_mut_ptr().cast(),
            &mut n,
            std::ptr::null_mut(),
            0,
        )
    } != 0
        || !(36..=37).contains(&n)
    {
        return Err("retention boot session unavailable".into());
    }
    // SAFETY: the C string is alive during matching. The matching call consumes
    // the dictionary. Release the acquired service even if the ID query fails.
    let mut id = 0;
    unsafe {
        let matching = (api.matching)(0, 0, device.as_ptr());
        if matching.is_null() {
            return Err("retention volume match unavailable".into());
        }
        let service = (api.service)(0, matching);
        if service == 0 {
            return Err("retention volume service unavailable".into());
        }
        let result = (api.entry_id)(service, &mut id);
        (api.release)(service);
        if result != 0 || id == 0 {
            return Err("retention volume attachment unavailable".into());
        }
    }
    boot[36..44].copy_from_slice(&id.to_le_bytes());
    Ok(Some(sha256(&boot[..44])))
}

#[cfg(not(verus_keep_ghost))]
pub struct Inventory {
    root: PathBuf,
    volume_attachment: Option<String>,
    policy: Policy,
    policy_bytes: Vec<u8>,
    policy_from_disk: bool,
    directory: PathBuf,
    round_metadata: Cell<Option<u64>>,
    round_began: Cell<Option<RoundClock>>,
    round_node_limit: Cell<Option<usize>>,
    round_verified_left: Cell<Option<u64>>,
}
/// Exact existing owner identity supplied by a declared original consumer.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct OriginalIdentity {
    pub id: String,
    pub path: String,
    pub identity: String,
}
/// Physical identity of a fixed publication before its consumer is released.
#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Deserialize, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct ArchivedSlot {
    path: String,
    identity: String,
}
/// Exact originals held for one actual caller until its durable output accepts them.
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[cfg(not(verus_keep_ghost))]
pub struct Consumer {
    pub schema: String,
    pub consumer: String,
    pub purpose: String,
    pub originals: Vec<OriginalIdentity>,
}
/// Holding this capability protects producer descendants too. Closing it never fabricates completion.
#[cfg(not(verus_keep_ghost))]
pub struct Publication {
    inventory: Inventory,
    id: String,
    lease: Lease,
    initial: Arc<Output>,
    byte_limit: u64,
    path: String,
    identity: RefCell<String>,
    tree: bool,
    written: Cell<u64>,
    written_nodes: Cell<usize>,
}
#[cfg(not(verus_keep_ghost))]
fn now() -> Result<u64, String> {
    Ok(SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_err(|e| e.to_string())?
        .as_secs())
}
#[cfg(not(verus_keep_ghost))]
use crate::artifact_disposal::identity;

#[cfg(not(verus_keep_ghost))]
fn write(path: &Path, raw: &[u8]) -> Result<(), String> {
    if raw.len() as u64 > MAX_STATE {
        return Err("retention metadata bound; preserve outputs".into());
    }
    // One declared replacement slot under admission exclusion. Hard termination
    // cannot accumulate a new random temporary file on every retry.
    replace_file(path, &path.with_extension("pending"), raw).map_err(|e| e.to_string())
}

#[cfg(not(verus_keep_ghost))]
fn replace_file(path: &Path, temporary: &Path, raw: &[u8]) -> std::io::Result<()> {
    match fs::symlink_metadata(temporary) {
        Ok(m) if !m.is_file() || m.file_type().is_symlink() => {
            return Err(std::io::Error::other(
                "retention replacement slot identity/type changed",
            ));
        }
        Err(e) if e.kind() != std::io::ErrorKind::NotFound => return Err(e),
        _ => (),
    }
    let mut options = fs::OpenOptions::new();
    options.write(true).create(true).truncate(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.custom_flags(libc::O_NOFOLLOW | libc::O_CLOEXEC);
    }
    let mut f = options.open(temporary)?;
    f.write_all(raw)?;
    f.sync_all()?;
    fs::rename(temporary, path)?;
    Ok(())
}

/// The fixed report slot has one recoverable replacement file, protected by
/// its own slot lease. A failed write never truncates the previous report.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn replace_report(path: &Path, raw: &[u8]) -> std::io::Result<()> {
    let name = path
        .file_name()
        .ok_or_else(|| std::io::Error::other("report filename"))?;
    let mut pending = name.to_os_string();
    pending.push(".publication-pending");
    replace_file(path, &path.with_file_name(pending), raw)?;
    // replace_file synced the file before rename; only the directory entry
    // still needs synchronization after publishing that same inode.
    fs::File::open(
        path.parent()
            .ok_or_else(|| std::io::Error::other("report parent"))?,
    )?
    .sync_all()
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn sync_report(path: &Path) -> std::io::Result<()> {
    fs::File::open(path)?.sync_all()?;
    fs::File::open(
        path.parent()
            .ok_or_else(|| std::io::Error::other("report parent"))?,
    )?
    .sync_all()
}
#[cfg(not(verus_keep_ghost))]
impl Inventory {
    pub fn read_scope(&self) -> Result<ReadScope, String> {
        read_scope(&self.root)
    }
    fn remember_input(&self, lease: &Lease, id: &str) -> Result<(), String> {
        self.remember_capability(lease, id, false)
    }
    fn remember_output(&self, lease: &Lease, id: &str) -> Result<(), String> {
        self.remember_capability(lease, id, true)
    }
    fn remember_capability(&self, lease: &Lease, id: &str, produced: bool) -> Result<(), String> {
        READ_SCOPES.with(|scopes| {
            for inputs in scopes
                .borrow()
                .iter()
                .filter_map(Weak::upgrade)
                .filter(|inputs| inputs.root == self.root)
                .filter(|inputs| inputs.retain_inputs || produced)
            {
                if let Some(parent) = &inputs.publication {
                    if parent != id {
                        self.extend_dependency(parent, id)?;
                    }
                } else {
                    self.remember_input_for(&inputs, lease)?;
                }
            }
            Ok(())
        })
    }
    fn remember_input_for(&self, inputs: &ReadInputs, lease: &Lease) -> Result<(), String> {
        #[cfg(unix)]
        {
            use std::os::fd::AsFd;
            let mut capabilities = inputs.capabilities.borrow_mut();
            if !capabilities.contains_key(lease.id()) {
                if capabilities.len() >= self.policy.max_related_outputs {
                    return Err("caller input capability capacity; preserve originals".into());
                }
                capabilities.insert(
                    lease.id().into(),
                    crate::process_fds::Scope::new(&[lease.capability()?.as_fd()])?,
                );
            }
        }
        Ok(())
    }
    /// Absence preserves old semantics. Existing unknown output directories are never enrolled by opening.
    pub fn adopted(root: &Path) -> Result<Option<Self>, String> {
        Self::open(root, None)
    }
    /// Standalone producers supply their declared policy when the host has not
    /// adopted one. An on-disk policy always takes precedence.
    pub fn with_standalone_policy(root: &Path, fallback: &[u8]) -> Result<Self, String> {
        Self::open(root, Some(fallback))?.ok_or("standalone retention policy unavailable".into())
    }
    fn open(root: &Path, fallback: Option<&[u8]>) -> Result<Option<Self>, String> {
        let physical_root = fs::canonicalize(root).map_err(|e| e.to_string())?;
        let root = physical_root.as_path();
        let path = no_symlink_parents(root, POLICY_PATH)?;
        let (bytes, policy_from_disk) = match fs::File::open(path) {
            Ok(f) => {
                let mut bytes = Vec::new();
                f.take(1024 * 1024 + 1)
                    .read_to_end(&mut bytes)
                    .map_err(|e| e.to_string())?;
                if bytes.len() > 1024 * 1024 {
                    return Err("retention policy byte bound".into());
                }
                (bytes, true)
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => match fallback {
                Some(bytes) => (bytes.to_vec(), false),
                None => return Ok(None),
            },
            Err(e) => return Err(e.to_string()),
        };
        let policy: Policy = decode(&bytes)?;
        if policy.schema != "chrono-output-retention/v2"
            || policy.max_lifetime_seconds == Some(0)
            || policy.max_related_outputs == 0
            || policy.max_related_outputs > 4096
            || policy.max_summaries == 0
            || policy.max_summaries > 4096
            || policy.max_nodes_per_round == 0
            || policy.max_nodes_per_round > 4096
            || policy.max_bytes_per_round == 0
            || policy.max_millis_per_round == 0
            || policy.max_millis_per_round > 60000
            || policy.max_output_bytes == 0
            || policy.max_manifest_nodes == 0
            || policy.max_manifest_nodes > 65536
            || policy.max_metadata_bytes_per_round < 3 * MAX_STATE
        {
            return Err("invalid finite output retention policy".into());
        }
        for (producer, limits) in &policy.terminal_limits {
            if !policy.producers.contains_key(producer)
                || limits.keep_seconds == 0
                || limits.max_count == 0
                || limits.max_bytes == 0
                || limits.max_count > policy.max_manifest_nodes as u64
            {
                return Err("invalid producer terminal retention limits".into());
            }
        }
        for scopes in policy.producers.values() {
            if scopes.is_empty() {
                return Err("producer has no output scopes".into());
            }
            for scope in scopes {
                crate::relative_path(scope.trim_end_matches('/'))?;
                let managed_bin =
                    scope.starts_with(".chrono-harness/bin/") && scope != ".chrono-harness/bin/";
                if (!scope.starts_with(".chrono-harness/state/") && !managed_bin)
                    || !scope.ends_with('/')
                    || scope.starts_with(STATE)
                {
                    return Err(
                        "retention scope must be explicit state output or bin subdirectory, outside retention metadata"
                            .into(),
                    );
                }
            }
        }
        let directory = no_symlink_parents(root, STATE)?;
        fs::create_dir_all(&directory).map_err(|e| e.to_string())?;
        let volume_attachment = volume_attachment(&directory)?;
        if directory.join("inventory.json").exists() {
            return Err(
                "aggregate output retention requires explicit owner cutover; originals preserved"
                    .into(),
            );
        }
        for namespace in ["objects", "roles", "paths", "transaction-gates"] {
            fs::create_dir_all(no_symlink_parents(&directory, namespace)?)
                .map_err(|e| e.to_string())?;
        }
        Ok(Some(Self {
            root: root.into(),
            volume_attachment,
            policy,
            policy_bytes: bytes,
            policy_from_disk,
            directory,
            round_metadata: Cell::new(None),
            round_began: Cell::new(None),
            round_node_limit: Cell::new(None),
            round_verified_left: Cell::new(None),
        }))
    }
    fn charge_metadata(&self, bytes: u64) -> Result<(), String> {
        if let Some(remaining) = self.round_metadata.get() {
            self.round_metadata.set(Some(
                remaining
                    .checked_sub(bytes)
                    .ok_or("round metadata byte capacity; resume next ordinary entry")?,
            ));
        }
        Ok(())
    }
    fn metadata_room(&self) -> bool {
        self.round_metadata.get().is_none_or(|n| n >= 2 * MAX_STATE)
    }
    fn stable(&self, gate: &impl Exclusion) -> Result<(), String> {
        self.charge_metadata(self.policy_bytes.len() as u64)?;
        gate.verify()?;
        if self.volume_attachment.is_some()
            && volume_attachment(&self.directory)? != self.volume_attachment
        {
            return Err("retention volume attachment changed; preserve outputs".into());
        }
        let policy = no_symlink_parents(&self.root, POLICY_PATH)?;
        let current = if self.policy_from_disk {
            fs::read(policy).map_err(|e| e.to_string())? == self.policy_bytes
        } else {
            matches!(fs::symlink_metadata(policy), Err(e) if e.kind() == std::io::ErrorKind::NotFound)
        };
        if !current {
            return Err("output retention policy changed; preserve outputs".into());
        }
        Ok(())
    }
    fn load(&self, gate: &Gate) -> Result<Ledger, String> {
        self.load_bound(gate, &sha256(&self.policy_bytes))
    }
    fn load_bound(&self, gate: &Gate, policy_digest: &str) -> Result<Ledger, String> {
        let l = self.partition_load(gate, policy_digest)?;
        let mut ids = BTreeSet::new();
        for o in &l.outputs {
            crate::relative_path(&o.path)?;
            crate::relative_path(&o.lease)?;
            if !ids.insert(o.id.clone())
                || o.lifetime.as_ref().is_some_and(|window| {
                    window.deadline == 0
                        || window.created_at.is_some_and(|created_at| {
                            window.deadline < created_at
                                || (window.deadline == created_at
                                    && !matches!(o.phase.as_str(), "released" | "disposing"))
                        })
                        || (window.created_at.is_none()
                            && !matches!(o.phase.as_str(), "disposing" | "sealing"))
                        || o.expires > window.deadline
                })
                || (self.policy.max_lifetime_seconds.is_some()
                    && o.lifetime.is_none()
                    && policy_digest == sha256(&self.policy_bytes))
                || (o.batch_directory && (!o.tree || o.lifetime.is_none()))
                || o.path.len() > 4096
                || o.byte_limit
                    .is_some_and(|n| n == 0 || n > self.policy.max_output_bytes)
                || o.stack.len() > 129
                || o.references.len() > self.policy.max_related_outputs
                || o.manifest.entries.len() > self.policy.max_manifest_nodes
                || !self
                    .policy
                    .producers
                    .get(&o.producer)
                    .is_some_and(|scopes| scopes.iter().any(|p| o.path.starts_with(p)))
                || !matches!(
                    o.phase.as_str(),
                    "reserving" | "creating" | "publishing" | "sealing" | "released" | "disposing"
                )
            {
                return Err("invalid retained output inventory; preserve originals".into());
            }
            if let Some(creation) = &o.creation {
                if creation.staged != format!("creation-{}", o.id)
                    || !matches!(o.phase.as_str(), "reserving" | "creating")
                {
                    return Err("invalid output creation intent; preserve originals".into());
                }
            }
            let descendant_prefix = format!("{}/", o.path);
            let mut manifest_paths = BTreeSet::new();
            for entry in &o.manifest.entries {
                crate::relative_path(&entry.path)?;
                if entry.path.len() > 4096
                    || !manifest_paths.insert(&entry.path)
                    || (entry.path != o.path
                        && (!o.tree || !entry.path.starts_with(&descendant_prefix)))
                {
                    return Err("invalid sealed descendant manifest; preserve originals".into());
                }
            }
            for node in &o.stack {
                if node.path != o.path && (!o.tree || !node.path.starts_with(&descendant_prefix)) {
                    return Err("disposal cursor outside exact output identity".into());
                }
                if node
                    .entry
                    .as_ref()
                    .is_some_and(|entry| entry.path != node.path || entry.identity != node.identity)
                {
                    return Err("overflow cursor original identity differs".into());
                }
            }
        }
        for o in &l.outputs {
            // Retained frontier originals and observation members keep their
            // outward edges unchanged. A rootless retiring report also keeps
            // its unvisited edges until its bytes are absent and each edge is
            // durably detached. Other mutable outputs need full dependencies.
            if !gate.retained_dependencies().contains(&o.id)
                && !gate.retiring_report(&o.id)
                && o.references.iter().any(|id| !ids.contains(id))
            {
                return Err("missing retained output dependency".into());
            }
        }
        for refs in l.roots.values() {
            if refs.len() > self.policy.max_related_outputs
                || refs.iter().any(|id| !ids.contains(id))
            {
                return Err("missing current consumer output reference".into());
            }
        }
        Ok(l)
    }
    // Only newly admitted members are checked. Release, preservation and
    // retirement must remain possible after a deadline, without inventing a
    // successful domain result or ignoring a live capability.
    fn admit(&self, ledger: &Ledger, ids: &[String]) -> Result<(), String> {
        let observed = now()?;
        for id in ids {
            ledger
                .outputs
                .iter()
                .find(|output| output.id == *id)
                .ok_or("required original unavailable")?
                .admit(observed)?;
        }
        Ok(())
    }
    fn lifetime_for_existing(
        &self,
        output: &Output,
        window: Option<u64>,
    ) -> Result<Option<Lifetime>, String> {
        let Some(seconds) = window else {
            return Ok(output.lifetime.clone());
        };
        // A previously migrated lifetime is authoritative. Re-running policy
        // migration must not erase its birth evidence or change its deadline,
        // including when the physical original has since disappeared.
        if output.lifetime.is_some() {
            return Ok(output.lifetime.clone());
        }
        let path = no_symlink_parents(&self.root, &output.path)?;
        // This is a deadline for terminal accounting, not evidence of birth or
        // domain completion. Keep the old boundary and forbid new consumers.
        if matches!(output.phase.as_str(), "disposing" | "sealing")
            && matches!(
                fs::symlink_metadata(&path),
                Err(error) if error.kind() == std::io::ErrorKind::NotFound
            )
        {
            if output.expires == 0 {
                return Err(
                    "terminal original has no finite expiry; preserve before migration".into(),
                );
            }
            return Ok(Some(Lifetime {
                created_at: None,
                deadline: output.bound_expiry(output.expires),
            }));
        }
        if identity(&path)? != output.identity {
            return Err("original identity changed before creation-window migration".into());
        }
        let created_at = fs::symlink_metadata(&path)
            .map_err(|e| e.to_string())?
            .created()
            .map_err(|e| {
                format!("original birth time unavailable; preserve before migration: {e}")
            })?
            .duration_since(UNIX_EPOCH)
            .map_err(|e| e.to_string())?
            .as_secs();
        if identity(&path)? != output.identity {
            return Err("original identity changed while reading birth evidence".into());
        }
        if created_at > now()? {
            return Err("original birth time is in the future; preserve before migration".into());
        }
        Ok(Some(Lifetime::new(created_at, seconds)?))
    }
    fn save(&self, l: &Ledger, gate: &Gate) -> Result<(), String> {
        self.stable(gate)?;
        self.partition_save(l, gate)
    }
    fn transaction_path(&self, key: &str) -> PathBuf {
        self.directory.join(format!("transaction-{key}.json"))
    }
    fn transaction(&self, key: &str) -> Result<Option<Transaction>, String> {
        let digest = key
            .strip_prefix("writer-")
            .or_else(|| key.strip_prefix("slot-"))
            .or_else(|| key.strip_prefix("removal-"));
        if !digest.is_some_and(crate::wire::is_digest) {
            return Err("retention transaction binding changed; preserve capability".into());
        }
        let path = self.transaction_path(key);
        let file = match fs::File::open(no_symlink_parents(
            &self.directory,
            path.file_name()
                .unwrap()
                .to_str()
                .ok_or("transaction path UTF8")?,
        )?) {
            Ok(file) => file,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e.to_string()),
        };
        if !file.metadata().map_err(|e| e.to_string())?.is_file() {
            return Err("retention transaction declaration must be a regular file".into());
        }
        let mut bytes = Vec::new();
        file.take(16385)
            .read_to_end(&mut bytes)
            .map_err(|e| e.to_string())?;
        self.charge_metadata(bytes.len() as u64)?;
        if bytes.len() > 16384 {
            return Err("retention transaction declaration byte capacity".into());
        }
        let record: Transaction = decode(&bytes)?;
        let removal = key.starts_with("removal-");
        for path in &record.paths {
            crate::relative_path(path)?;
            if path.len() > 4096 {
                return Err("removal path identity capacity".into());
            }
        }
        if record.volume_attachment != self.volume_attachment {
            return Err(
                "retention transaction volume_attachment changed; preserve capability".into(),
            );
        }
        if record.schema != "chrono-output-transaction/v1"
            || record.key != key
            || record.directory_identity != identity(&self.directory)?
            || record.lease_id.len() > 256
            || !matches!(record.phase.as_str(), "reserving" | "active" | "retiring")
            || (record.phase == "reserving") != record.lease_id.is_empty()
            || removal == record.paths.is_empty()
            || record.paths.len() > self.policy.max_related_outputs
            || (removal
                && key
                    != format!(
                        "removal-{}",
                        sha256(&serde_json::to_vec(&record.paths).map_err(|e| e.to_string())?)
                    ))
        {
            return Err("retention transaction binding changed; preserve capability".into());
        }
        Ok(Some(record))
    }
    // Every transaction publishes its address gate before its declaration and
    // removes that gate after retiring the declaration. Enumerate that existing
    // namespace, so unrelated output capabilities do not consume the round.
    fn transaction_keys(&self) -> Result<Vec<String>, String> {
        let mut keys = Vec::new();
        for entry in
            fs::read_dir(self.directory.join("transaction-gates")).map_err(|e| e.to_string())?
        {
            let entry = entry.map_err(|e| e.to_string())?;
            keys.push(
                entry
                    .file_name()
                    .into_string()
                    .map_err(|_| "transaction address UTF8")?,
            );
        }
        keys.sort();
        Ok(keys)
    }
    // Birth, capability attachment and retirement exclude only this address.
    fn address_gate(&self, kind: &str, address: &str) -> Result<Lease, String> {
        self.address_gate_scoped(kind, address, &[])
    }
    fn address_gate_scoped(
        &self,
        kind: &str,
        address: &str,
        paths: &[String],
    ) -> Result<Lease, String> {
        self.address_gate_wait(kind, address, paths, Some(Duration::from_secs(5)))
    }
    fn address_gate_wait(
        &self,
        kind: &str,
        address: &str,
        paths: &[String],
        wait: Option<Duration>,
    ) -> Result<Lease, String> {
        let key = format!("{kind}-{}", sha256(address.as_bytes()));
        let directory = no_symlink_parents(&self.directory, &format!("transaction-gates/{key}"))?;
        fs::create_dir_all(&directory).map_err(|e| e.to_string())?;
        let gate = crate::ownership::DirectoryLease::acquire_local(&directory, true, wait)?
            .ok_or("addressed retention transaction busy")?;
        let path = self.directory.join(&key);
        let mut record = match self.transaction(&key)? {
            Some(record) if record.phase == "retiring" => {
                return Err(
                    "addressed transaction retirement incomplete; resume maintenance".into(),
                );
            }
            Some(record) => record,
            None => {
                if path.exists() {
                    return Err("unregistered retention transaction capability; preserve it".into());
                }
                let record = Transaction {
                    schema: "chrono-output-transaction/v1".into(),
                    key: key.clone(),
                    directory_identity: identity(&self.directory)?,
                    volume_attachment: self.volume_attachment.clone(),
                    lease_id: String::new(),
                    phase: "reserving".into(),
                    paths: paths.into(),
                };
                self.stable(&gate)?;
                write(
                    &self.transaction_path(&key),
                    &serde_json::to_vec(&record).map_err(|e| e.to_string())?,
                )?;
                record
            }
        };
        let lease = Lease::acquire(
            &path,
            (!record.lease_id.is_empty()).then_some(record.lease_id.as_str()),
            record.lease_id.is_empty(),
            true,
            wait,
        )?
        .ok_or("addressed retention transaction busy")?;
        record.lease_id = lease.id().into();
        record.phase = "active".into();
        self.stable(&gate)?;
        write(
            &self.transaction_path(&key),
            &serde_json::to_vec(&record).map_err(|e| e.to_string())?,
        )?;
        Ok(lease)
    }
    /// Explicit owner migration. The caller supplies the exact prior policy bytes;
    /// each selected output and its forward dependencies must still be declared,
    /// and their old producers/readers must be excluded. None selects the inventory.
    /// A creation-window adoption uses the exact physical original's birth time;
    /// missing birth evidence fails. Existing deadlines are never renewed.
    pub fn migrate_policy(
        &self,
        previous_policy: &[u8],
        originals: Option<&[String]>,
    ) -> Result<Value, String> {
        let previous: Policy = decode(previous_policy)?;
        if previous.schema != self.policy.schema {
            return Err("unsupported retention policy migration".into());
        }
        if let Some(originals) = originals {
            self.validate_originals(originals)?;
        }
        for key in if crate::verified_release::global_maintenance(originals) {
            self.transaction_keys()?
        } else {
            Vec::new()
        } {
            let record = match self.transaction(&key)? {
                Some(record) if record.phase == "active" => record,
                _ => {
                    // Only the recovery owner can confirm retirement. A missing
                    // declaration alone does not exclude an admitted publisher.
                    if self.retire_transaction(&key)? {
                        continue;
                    }
                    return Err(format!(
                        "retention transaction {key} is still owned; preserve before policy migration"
                    ));
                }
            };
            let _owner = Lease::acquire(
                &self.directory.join(&key),
                Some(&record.lease_id),
                false,
                true,
                None,
            )?
            .ok_or("live addressed publisher prevents retention migration")?;
        }
        let ids = match originals {
            Some(originals) => originals.to_vec(),
            None => self.partition_ids()?,
        };
        let previous_digest = sha256(previous_policy);
        let current_digest = sha256(&self.policy_bytes);
        let mut preserved = BTreeSet::new();
        let mut roots = BTreeSet::new();
        // Rebinding needs only an output and its forward dependencies. Reverse
        // references and consumer roots are unchanged, so do not expand them as
        // disposal does. Preflight, then reacquire and revalidate before writing.
        // A later interruption may leave old/current components, which the same
        // exact migration request already accepts on reentry.
        for publish in [false, true] {
            let mut seen = BTreeSet::new();
            for id in &ids {
                if seen.contains(id) {
                    continue;
                }
                let gate = self.addressed_gate(&[id.clone()], &[], &[], None, false, true)?;
                let l = self.load_bound(&gate, &previous_digest)?;
                seen.insert(id.clone());
                seen.extend(l.outputs.iter().map(|output| output.id.clone()));
                let mut owners = Vec::new();
                for output in &l.outputs {
                    let capability = self.directory.join(&output.lease);
                    let missing = match fs::symlink_metadata(&capability) {
                        Ok(_) => false,
                        Err(error) if error.kind() == std::io::ErrorKind::NotFound => true,
                        Err(error) => return Err(error.to_string()),
                    };
                    let custody = crate::verified_release::migration_custody(
                        &output.phase,
                        &output.lease_id,
                        missing,
                    );
                    if !custody.admitted {
                        return Err(
                            "output capability identity is unknown; preserve original".into()
                        );
                    }
                    if !custody.acquire {
                        // Reservation preceded capability creation. Its original
                        // metadata exclusion remains held by gate throughout.
                        continue;
                    }
                    owners.push(
                        Lease::acquire(&capability, custody.expected, false, true, None)?
                            .ok_or("live output producer/consumer prevents retention migration")?,
                    );
                }
                let lifetimes = l
                    .outputs
                    .iter()
                    .map(|output| {
                        Ok((
                            output.id.clone(),
                            self.lifetime_for_existing(output, self.policy.max_lifetime_seconds)?,
                        ))
                    })
                    .collect::<Result<BTreeMap<_, _>, String>>()?;
                if publish {
                    for owner in &owners {
                        owner.stable()?;
                    }
                    self.partition_rebind_policy(&gate, &lifetimes)?;
                    preserved.extend(l.outputs.iter().map(|output| output.id.clone()));
                    roots.extend(l.roots.keys().cloned());
                }
            }
        }
        Ok(
            json!({"schema":"chrono-output-policy-migration/v1","previous_policy_sha256":previous_digest,"policy_sha256":current_digest,"outputs_preserved":preserved.len(),"roots_preserved":roots.len(),"effects":"metadata-binding-only","completion":"not-established","scope":{"kind":if originals.is_some(){"declared-components"}else{"registered-inventory"},"complete":false}}),
        )
    }
    /// Enroll exactly the producer-owned path before writing. Caller must exclude old producers
    /// for legacy enrollment; this operation never discovers historical paths by scanning.
    pub fn begin(self, producer: &str, path: &str, outcome: Value) -> Result<Publication, String> {
        self.begin_rooted(producer, path, outcome, &[])
    }
    pub fn begin_rooted(
        self,
        producer: &str,
        path: &str,
        outcome: Value,
        roots: &[String],
    ) -> Result<Publication, String> {
        self.reserve(producer, path, outcome, roots, None, None)
    }
    /// Durable creation intent. No producer-visible output is created until its
    /// inode has been bound at the exact owner staging slot.
    pub fn plan(
        self,
        producer: &str,
        path: &str,
        tree: bool,
        outcome: Value,
    ) -> Result<Publication, String> {
        self.reserve(
            producer,
            path,
            outcome,
            &[],
            Some(NewOutput::Original { tree }),
            None,
        )
    }
    /// A newly allocated business batch owns its directory entries through expiry.
    /// Other batches may add or release names for the same compiled inputs.
    pub fn create_batch(
        self,
        producer: &str,
        path: &str,
        outcome: Value,
    ) -> Result<Publication, String> {
        if self.policy.max_lifetime_seconds.is_none() {
            return Err("batch directory requires a finite creation window".into());
        }
        let publication = self.reserve(
            producer,
            path,
            outcome,
            &[],
            Some(NewOutput::BatchDirectory),
            None,
        )?;
        publication.materialize()?;
        Ok(publication)
    }

    /// Declare both a pending output and its existing domain recovery root.
    pub fn plan_rooted(
        self,
        producer: &str,
        path: &str,
        outcome: Value,
        root: &str,
    ) -> Result<Publication, String> {
        self.reserve(
            producer,
            path,
            outcome,
            &[root.into()],
            Some(NewOutput::Original { tree: true }),
            None,
        )
    }
    /// Read the original owner's current recovery attachment, without finding
    /// operations by traversing unrelated output directories.
    pub fn rooted_original(
        &self,
        producer: &str,
        role: &str,
    ) -> Result<Option<(String, String, String, Value)>, String> {
        let gate = self.addressed_gate(&[], &[], &[role.into()], None, false, true)?;
        let ledger = self.load(&gate)?;
        self.stable(&gate)?;
        let Some(ids) = ledger.roots.get(role) else {
            return Ok(None);
        };
        let [id] = ids.as_slice() else {
            return Err("expected one rooted original".into());
        };
        let output = ledger
            .outputs
            .iter()
            .find(|o| &o.id == id && o.producer == producer)
            .ok_or("rooted original has no matching producer")?;
        Ok(Some((
            output.id.clone(),
            output.path.clone(),
            output.phase.clone(),
            output.outcome.clone(),
        )))
    }

    /// Resume only the original rooted creation, before a domain can have
    /// received its materialized publication. No new attempt is enrolled.
    pub fn materialize_rooted(&self, producer: &str, role: &str) -> Result<(), String> {
        let gate = self.addressed_gate(&[], &[], &[role.into()], None, false, true)?;
        let mut ledger = self.load(&gate)?;
        let ids = ledger
            .roots
            .get(role)
            .ok_or("creation recovery root missing")?;
        let [id] = ids.as_slice() else {
            return Err("creation recovery requires exactly one original".into());
        };
        let id = id.clone();
        let output = ledger
            .outputs
            .iter_mut()
            .find(|o| o.id == id && o.producer == producer)
            .ok_or("creation recovery producer mismatch")?;
        if !output.tree
            || output.creation.is_none()
            || !matches!(output.phase.as_str(), "reserving" | "creating")
        {
            return Err("original is not an interrupted directory creation".into());
        }
        let lease = Lease::acquire(
            &self.directory.join(&output.lease),
            (!output.lease_id.is_empty()).then_some(output.lease_id.as_str()),
            output.lease_id.is_empty(),
            true,
            None,
        )?
        .ok_or("creation has live producer/readers")?;
        output.lease_id = lease.id().into();
        output.phase = "creating".into();
        let initial = Arc::clone(&output.value);
        self.save(&ledger, &gate)?;
        let publication = Publication {
            inventory: Inventory::with_standalone_policy(&self.root, &self.policy_bytes)?,
            id,
            path: initial.path.clone(),
            identity: RefCell::new(initial.identity.clone()),
            tree: true,
            written: Cell::new(0),
            written_nodes: Cell::new(1),
            byte_limit: initial.byte_limit.unwrap_or(self.policy.max_output_bytes),
            initial,
            lease,
        };
        publication.materialize_excluded(&mut ledger, &gate, None, None, None)
    }

    /// The enclosing caller observed this evaluator return. This is separate
    /// from publication facts, API transport and an unobserved process exit.
    pub fn observe_producer_return(
        &self,
        producer: &str,
        path: &str,
        result: Value,
    ) -> Result<(), String> {
        if serde_json::to_vec(&result)
            .map_err(|e| e.to_string())?
            .len()
            > 16384
        {
            return Err("producer return observation byte bound".into());
        }
        let gate = self.addressed_gate(&[], &[path.into()], &[], None, false, true)?;
        let mut ledger = self.load(&gate)?;
        let output = ledger
            .outputs
            .iter_mut()
            .find(|o| o.producer == producer && o.path == path)
            .ok_or("producer return original unavailable")?;
        if output.observed_return.is_some() {
            return Err("original producer return already observed".into());
        }
        output.observed_return = Some(result);
        self.save(&ledger, &gate)
    }

    fn reserve(
        self,
        producer: &str,
        path: &str,
        outcome: Value,
        roots: &[String],
        create: Option<NewOutput>,
        requested_limit: Option<u64>,
    ) -> Result<Publication, String> {
        let (publication, _gate, _ledger) =
            self.reserve_excluded(producer, path, outcome, roots, create, requested_limit)?;
        Ok(publication)
    }
    // Reservation persists intent and capability identity under addressed
    // exclusion before the producer can create or change original content.
    fn reserve_excluded(
        self,
        producer: &str,
        path: &str,
        outcome: Value,
        roots: &[String],
        create: Option<NewOutput>,
        requested_limit: Option<u64>,
    ) -> Result<(Publication, Gate, Ledger), String> {
        let byte_limit = requested_limit.unwrap_or(self.policy.max_output_bytes);
        if byte_limit == 0 || byte_limit > self.policy.max_output_bytes {
            return Err("declared output reservation exceeds policy ceiling".into());
        }
        crate::relative_path(path)?;
        if path == STATE || path.starts_with(&format!("{STATE}/")) {
            return Err("retention metadata is never a producer output".into());
        }
        if path.len() > 4096
            || serde_json::to_vec(&outcome)
                .map_err(|e| e.to_string())?
                .len()
                > 16384
        {
            return Err("output identity/outcome metadata bound".into());
        }
        if !self
            .policy
            .producers
            .get(producer)
            .is_some_and(|scopes| scopes.iter().any(|scope| path.starts_with(scope)))
        {
            return Err(format!(
                "unregistered output producer/scope: {producer}: {path}"
            ));
        }
        // Git source/index facts are independent of inventory admission. Query
        // them before serializing the durable reservation; the destination is
        // still checked and published without replacement under owner exclusion.
        crate::artifact_disposal::source_safe(&self.root, path)?;
        let id = unique_path(&self.directory, "output-", "")?
            .file_name()
            .unwrap()
            .to_str()
            .ok_or("output id UTF8")?
            .to_owned();
        let gate =
            self.addressed_gate(&[], &[path.into()], roots, Some((&id, path)), false, true)?;
        let mut l = self.load(&gate)?;
        if l.outputs.iter().any(|o| {
            o.path == path
                || path.starts_with(&format!("{}/", o.path))
                || o.path.starts_with(&format!("{path}/"))
        }) {
            return Err("overlapping/already enrolled output identity".into());
        }
        let physical = no_symlink_parents(&self.root, path)?;
        let (output_identity, tree) = if let Some(kind) = create {
            match fs::symlink_metadata(&physical) {
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
                Err(e) => return Err(e.to_string()),
                Ok(_) => return Err("creation destination already exists; preserve it".into()),
            }
            (
                String::new(),
                !matches!(kind, NewOutput::Original { tree: false }),
            )
        } else {
            let m = fs::symlink_metadata(&physical).map_err(|e| e.to_string())?;
            if !m.is_file() && !m.is_dir() {
                return Err("output must be a physical file/directory".into());
            }
            (identity(&physical)?, m.is_dir())
        };
        let lease_path = self.directory.join(&id);
        if lease_path.exists() {
            return Err("reserved output capability already exists; preserve it".into());
        }
        let lifetime = self
            .policy
            .max_lifetime_seconds
            .map(|seconds| {
                let created_at = if create.is_some() {
                    now()?
                } else {
                    let created = fs::symlink_metadata(&physical)
                        .map_err(|e| e.to_string())?
                        .created()
                        .map_err(|e| format!("original birth time unavailable: {e}"))?;
                    created
                        .duration_since(UNIX_EPOCH)
                        .map_err(|e| e.to_string())?
                        .as_secs()
                };
                if created_at > now()? {
                    return Err("original birth time is in the future".into());
                }
                Lifetime::new(created_at, seconds)
            })
            .transpose()?;
        let batch_directory = create == Some(NewOutput::BatchDirectory);
        let keep = if batch_directory {
            self.policy
                .diagnostic_keep_seconds
                .max(self.keep_seconds(producer))
        } else {
            self.keep_seconds(producer)
        };
        let requested_expiry = now()?.saturating_add(keep);
        let expires = lifetime.as_ref().map_or(requested_expiry, |window| {
            bounded_expiry(requested_expiry, window.deadline)
        });
        let object = Output {
            id: id.clone(),
            producer: producer.into(),
            path: path.into(),
            identity: output_identity,
            tree,
            batch_directory,
            sha256: None,
            length: None,
            lease: id.clone(),
            lease_id: String::new(),
            outcome,
            phase: "reserving".into(),
            expiring_slot: None,
            observed_return: None,
            expires,
            lifetime,
            references: vec![],
            stack: vec![],
            removed_logical_bytes: 0,
            manifest: Manifest::default(),
            reserved_bytes: byte_limit,
            byte_limit: requested_limit,
            creation: if create.is_some() {
                Some(Creation {
                    parent_identity: identity(physical.parent().ok_or("output parent")?)?,
                    staged: format!("creation-{id}"),
                })
            } else {
                None
            },
            overflow_disposal: false,
        };
        object.admit(now()?)?;
        for role in roots {
            if role.is_empty()
                || role.len() > 256
                || l.roots.contains_key(role)
                || l.roots.len() >= self.policy.max_related_outputs
            {
                return Err("historical/current role identity collision or capacity".into());
            }
            l.roots.insert(role.clone(), vec![id.clone()]);
        }
        l.outputs.push(object.into());
        // Reservation is durable before the capability file is created. No producer
        // receives a capability until its exact identity has been attached.
        self.save(&l, &gate)?;
        let lease = Lease::acquire(&lease_path, None, true, false, None)?
            .ok_or("output publication busy")?;
        let last = l
            .outputs
            .last_mut()
            .ok_or("publication reservation missing")?;
        last.lease_id = lease.id().into();
        last.phase = if create.is_some() {
            "creating"
        } else {
            "publishing"
        }
        .into();
        self.save(&l, &gate)?;
        Ok((
            Publication {
                inventory: self,
                id,
                lease,
                initial: Arc::clone(&l.outputs.last().ok_or("publication missing")?.value),
                byte_limit,
                path: path.into(),
                identity: RefCell::new(
                    l.outputs
                        .last()
                        .ok_or("publication missing")?
                        .identity
                        .clone(),
                ),
                tree,
                written: Cell::new(0),
                written_nodes: Cell::new(1),
            },
            gate,
            l,
        ))
    }
    fn validate_original_reuse(&self, path: &str) -> Result<Option<String>, String> {
        let gate = self.member_gate(&[], &[path.into()])?;
        let l = self.load(&gate)?;
        if let Some(o) = l.outputs.iter().find(|o| o.path == path) {
            o.admit(now()?)?;
            if o.phase == "disposing"
                || identity(&no_symlink_parents(&self.root, path)?)? != o.identity
            {
                return Err("retained original unavailable, disposing or replaced".into());
            }
        }
        self.stable(&gate)?;
        Ok(l.outputs
            .iter()
            .find(|o| o.path == path)
            .map(|o| o.id.clone()))
    }
    pub fn enrolled(&self, path: &str) -> Result<bool, String> {
        let gate = self.member_gate(&[], &[path.into()])?;
        let l = self.load(&gate)?;
        self.stable(&gate)?;
        Ok(l.outputs.iter().any(|o| o.path == path))
    }
    /// A domain may discharge an interim handoff only from the producer's
    /// sealed original, with matching bytes and the original physical inode.
    /// The caller keeps its read capability through the ensuing handoff.
    pub fn published_original(
        &self,
        path: &str,
        digest: &str,
        length: u64,
    ) -> Result<bool, String> {
        let gate = self.member_gate(&[], &[path.into()])?;
        let ledger = self.load(&gate)?;
        let published = match ledger.outputs.iter().find(|o| o.path == path) {
            Some(output) if !output.tree && output.phase == "released" => {
                output.sha256.as_deref() == Some(digest)
                    && output.length == Some(length)
                    && identity(&no_symlink_parents(&self.root, path)?)? == output.identity
            }
            _ => false,
        };
        self.stable(&gate)?;
        Ok(published)
    }
    /// Qualify one explicitly named member of a sealed producer tree. The caller
    /// holds read_guard(tree) through any ensuing handoff; no directory scan or
    /// historical result can substitute for this publication and physical file.
    pub fn published_tree_member(
        &self,
        producer: &str,
        tree: &str,
        member: &str,
        digest: &str,
        length: u64,
    ) -> Result<bool, String> {
        crate::relative_path(tree)?;
        crate::relative_path(member)?;
        if !member.starts_with(&format!("{tree}/")) {
            return Err("original member is outside its declared tree".into());
        }
        let gate = self.member_gate(&[], &[tree.into()])?;
        let ledger = self.load(&gate)?;
        let published = match ledger.outputs.iter().find(|o| o.path == tree) {
            Some(output)
                if output.tree
                    && output.producer == producer
                    && output.phase == "released"
                    && output.manifest.sealed =>
            {
                output.admit(now()?)?;
                if identity(&no_symlink_parents(&self.root, tree)?)? != output.identity {
                    return Err("published tree identity changed; preserve originals".into());
                }
                match output.manifest.entries.iter().find(|e| e.path == member) {
                    Some(entry) if !entry.directory && entry.bytes == length => {
                        Manifest::validate(entry, &self.root)?;
                        let actual =
                            crate::file_identity(&no_symlink_parents(&self.root, member)?)?;
                        Manifest::validate(entry, &self.root)?;
                        actual == (digest.into(), length)
                    }
                    _ => false,
                }
            }
            _ => false,
        };
        self.stable(&gate)?;
        Ok(published)
    }
    pub fn accepts(&self, producer: &str, path: &str) -> bool {
        self.policy
            .producers
            .get(producer)
            .is_some_and(|scopes| scopes.iter().any(|scope| path.starts_with(scope)))
    }
    pub(crate) fn output_limit(&self, producer: &str, path: &str) -> Option<u64> {
        self.accepts(producer, path)
            .then_some(self.policy.max_output_bytes)
    }
    /// Continue the same explicitly staged directory under its original EX
    /// capability. Completed originals are immutable; recovery accounting alone
    /// does not complete an interrupted publication. Domain qualification and
    /// its durable report reference remain the caller's responsibility.
    pub fn resume_unfinished_directory(
        self,
        producer: &str,
        path: &str,
    ) -> Result<Option<Publication>, String> {
        self.recover_unfinished_directory(producer, path, || Ok(()))
    }
    /// Run the owning producer's repair under the exact original exclusive
    /// capability before accounting its finished recovery files.
    pub fn recover_unfinished_directory(
        self,
        producer: &str,
        path: &str,
        repair: impl FnOnce() -> Result<(), String>,
    ) -> Result<Option<Publication>, String> {
        crate::relative_path(path)?;
        if !self.accepts(producer, path) {
            return Ok(None);
        }
        crate::artifact_disposal::source_safe(&self.root, path)?;
        let gate = self.addressed_gate(&[], &[path.into()], &[], None, false, true)?;
        let mut ledger = self.load(&gate)?;
        let output = ledger
            .outputs
            .iter_mut()
            .find(|o| o.path == path)
            .ok_or("staged directory has no original publication")?;
        output.admit(now()?)?;
        if output.producer != producer
            || !output.tree
            || output.creation.is_some()
            || !(output.phase == "publishing"
                || (output.phase == "sealing" && output.outcome["completion"] == "not-established"))
        {
            return Err(
                "directory publication is completed, disposing or not qualified for resumption"
                    .into(),
            );
        }
        let lease = Lease::acquire(
            &self.directory.join(&output.lease),
            Some(&output.lease_id),
            false,
            true,
            None,
        )?
        .ok_or("unfinished directory has live producer/readers")?;
        let physical = no_symlink_parents(&self.root, path)?;
        if !fs::symlink_metadata(&physical)
            .map_err(|e| e.to_string())?
            .is_dir()
            || identity(&physical)? != output.identity
        {
            return Err("unfinished directory identity changed; preserve originals".into());
        }
        repair()?;
        let byte_limit = output.byte_limit.unwrap_or(self.policy.max_output_bytes);
        // Resumption can add domain publication records. Do not reuse a
        // snapshot taken before those writes, or erase the original outcome.
        output.manifest = Manifest::default();
        output.reserved_bytes = byte_limit;
        output.phase = "publishing".into();
        let initial = Arc::clone(&output.value);
        self.save(&ledger, &gate)?;
        drop((gate, ledger));
        let publication = Publication {
            id: initial.id.clone(),
            path: path.into(),
            identity: RefCell::new(initial.identity.clone()),
            tree: true,
            initial,
            lease,
            byte_limit,
            written: Cell::new(0),
            written_nodes: Cell::new(0),
            inventory: self,
        };
        let nodes = publication.inventory.policy.max_nodes_per_round;
        let millis = publication.inventory.policy.max_millis_per_round;
        let (written, written_nodes) = publication.account_rounds(
            None,
            None,
            true,
            || {},
            |began, steps| steps >= nodes || began.elapsed().as_millis() >= millis as u128,
        )?;
        publication.written.set(written);
        publication.written_nodes.set(written_nodes);
        Ok(Some(publication))
    }
    /// A producer selects a finite diagnostic window, including interruption
    /// before completion. Actual caller
    /// and recovery roots remain authoritative and are never released here.
    pub fn retain_diagnostic_path(&self, path: &str) -> Result<(), String> {
        let gate = self.member_gate(&[], &[path.into()])?;
        let mut ledger = self.load(&gate)?;
        let output = ledger
            .outputs
            .iter_mut()
            .find(|output| output.path == path)
            .ok_or("diagnostic original is not enrolled")?;
        output.admit(now()?)?;
        if !matches!(output.phase.as_str(), "publishing" | "released" | "sealing")
            || identity(&no_symlink_parents(&self.root, path)?)? != output.identity
        {
            return Err("diagnostic original is unfinished, disposing or replaced".into());
        }
        output.expires = output.bound_expiry(
            output
                .expires
                .max(now()?.saturating_add(self.policy.diagnostic_keep_seconds)),
        );
        self.save(&ledger, &gate)
    }
    /// The successful local check has published both copies of its report.
    /// Retire only the provisional reader of this exact acquisition and leave
    /// the bytes available through the already registered creation window.
    pub(crate) fn settle_local_acquisition(
        &self,
        receipt: &crate::prepared::Original,
    ) -> Result<(), String> {
        if !self.accepts("check-original", &receipt.path) {
            return Ok(());
        }
        let gate = self.member_gate(&[], std::slice::from_ref(&receipt.path))?;
        let ledger = self.load(&gate)?;
        let Some(output) = ledger.outputs.iter().find(|o| o.path == receipt.path) else {
            return Ok(());
        };
        let id = output.id.clone();
        drop(gate);
        let role = format!("consumer:publication-recheck:{id}");
        let gate = self.addressed_gate_scope(
            std::slice::from_ref(&id),
            std::slice::from_ref(&receipt.path),
            std::slice::from_ref(&role),
            None,
            false,
            true,
            true,
        )?;
        let mut ledger = self.load(&gate)?;
        let Some(members) = ledger.roots.get(&role) else {
            return Ok(());
        };
        let output = ledger
            .outputs
            .iter_mut()
            .find(|o| o.id == id)
            .ok_or("acquisition publication disappeared before handoff")?;
        if members.as_slice() != std::slice::from_ref(&id)
            || output.path != receipt.path
            || output.tree
            || output.producer != "check-original"
            || output.phase != "released"
            || !output.manifest.sealed
            || output.sha256.as_deref() != Some(receipt.sha256.as_str())
            || output.outcome["kind"] != "addressed-original"
            || output.outcome["sha256"] != receipt.sha256
            || identity(&no_symlink_parents(&self.root, &receipt.path)?)? != output.identity
        {
            return Err(
                "local acquisition differs from its sealed publication; preserve it".into(),
            );
        }
        if let Some(window) = &output.lifetime {
            output.expires = window.deadline;
        }
        self.reference_locked(&mut ledger, &role, &[])?;
        self.save(&ledger, &gate)
    }

    /// Explicit original addresses supplied by the actual consumer, never inferred from JSON or names.
    pub fn reference_paths(&self, consumer: &str, paths: &[String]) -> Result<(), String> {
        self.partition_reference_paths(consumer, paths, false)
    }
    /// Release only memberships absent from the consumer's durable declaration.
    /// The caller owns that declaration through this transition and has already
    /// published its shrink. This never admits any newly requested member.
    pub fn prune_reference_paths(&self, consumer: &str, paths: &[String]) -> Result<(), String> {
        self.partition_reference_paths(consumer, paths, true)
    }
    fn extend_reference_path(&self, consumer: &str, path: &str) -> Result<(), String> {
        let gate =
            self.addressed_gate(&[], &[path.into()], &[consumer.into()], None, false, true)?;
        let mut l = self.load(&gate)?;
        let Some(o) = l
            .outputs
            .iter()
            .find(|o| o.path == path && o.phase != "disposing")
        else {
            return Ok(());
        };
        let id = o.id.clone();
        self.admit(&l, std::slice::from_ref(&id))?;
        if !l.roots.contains_key(consumer) && l.roots.len() >= self.policy.max_related_outputs {
            return Err("retention consumer capacity".into());
        }
        let ids = l.roots.entry(consumer.into()).or_default();
        if !ids.contains(&id) {
            ids.push(id);
        }
        self.save(&l, &gate)
    }
    // The live parent publication owns this transition. Exclude only the two
    // endpoint declarations; unchanged outward edges remain durably protected.
    fn extend_dependency(&self, source: &str, target: &str) -> Result<(), String> {
        let gate = self.addressed_gate_scope(
            &[source.into(), target.into()],
            &[],
            &[],
            None,
            false,
            true,
            true,
        )?;
        let mut ledger = self.load(&gate)?;
        self.admit(&ledger, &[source.into(), target.into()])?;
        if !ledger
            .outputs
            .iter()
            .any(|o| o.id == target && o.phase != "disposing")
        {
            return Err("child original unavailable/disposing".into());
        }
        let output = ledger
            .outputs
            .iter_mut()
            .find(|o| o.id == source && o.phase != "disposing")
            .ok_or("parent publication unavailable/disposing")?;
        if !output.references.iter().any(|id| id == target) {
            if output.references.len() >= self.policy.max_related_outputs {
                return Err("caller handoff dependency capacity".into());
            }
            output.references.push(target.into());
            output.references.sort();
        }
        self.save(&ledger, &gate)
    }
    /// Bind a retained report to the exact originals its producer already declares.
    /// Install each new edge before retiring old edges. A failed or concurrent
    /// transition leaves conservative protection, rather than an unprotected gap.
    pub fn dependencies_paths(&self, path: &str, paths: &[String]) -> Result<(), String> {
        for original in paths {
            crate::relative_path(original)?;
        }
        let gate = self.addressed_gate_scope(&[], &[path.into()], &[], None, false, true, true)?;
        let ledger = self.load(&gate)?;
        let Some(output) = ledger.outputs.iter().find(|o| o.path == path) else {
            return Ok(());
        };
        if output.phase == "disposing" {
            return Err("report disposal has started".into());
        }
        let source = output.id.clone();
        let mut expected: BTreeSet<_> = output.references.iter().cloned().collect();
        let owner = Lease::acquire(
            &self.directory.join(&output.lease),
            Some(&output.lease_id),
            false,
            false,
            None,
        )?
        .ok_or("report has an exclusive consumer")?;
        drop(gate);
        let mut desired = BTreeSet::new();
        for original in paths {
            let gate = self.addressed_gate_scope(
                &[source.clone()],
                &[original.clone()],
                &[],
                None,
                false,
                true,
                true,
            )?;
            let mut ledger = self.load(&gate)?;
            let ids: BTreeSet<_> = ledger
                .outputs
                .iter()
                .filter(|o| {
                    o.path == *original || (o.tree && original.starts_with(&format!("{}/", o.path)))
                })
                .map(|o| o.id.clone())
                .collect();
            if ledger
                .outputs
                .iter()
                .any(|o| ids.contains(&o.id) && o.phase == "disposing")
            {
                return Err("report original disposal has started".into());
            }
            let added: Vec<_> = ids.difference(&expected).cloned().collect();
            if !added.is_empty() {
                self.admit(&ledger, &[added, vec![source.clone()]].concat())?;
            }
            let next: BTreeSet<_> = expected.union(&ids).cloned().collect();
            self.replace_dependency_members(&mut ledger, &source, &expected, &next)?;
            self.save(&ledger, &gate)?;
            expected = next;
            desired.extend(ids);
        }
        let obsolete: Vec<_> = expected.difference(&desired).cloned().collect();
        for target in obsolete {
            let gate = self.addressed_gate_scope(
                &[source.clone(), target.clone()],
                &[],
                &[],
                None,
                false,
                true,
                true,
            )?;
            let mut ledger = self.load(&gate)?;
            let mut next = expected.clone();
            next.remove(&target);
            self.replace_dependency_members(&mut ledger, &source, &expected, &next)?;
            self.save(&ledger, &gate)?;
            expected = next;
        }
        owner.stable()
    }
    fn replace_dependency_members(
        &self,
        ledger: &mut Ledger,
        source: &str,
        expected: &BTreeSet<String>,
        next: &BTreeSet<String>,
    ) -> Result<(), String> {
        let output = ledger
            .outputs
            .iter_mut()
            .find(|o| o.id == source && o.phase != "disposing")
            .ok_or("report unavailable/disposing")?;
        if output.references.iter().cloned().collect::<BTreeSet<_>>() != *expected {
            return Err("report dependencies changed concurrently; originals preserved".into());
        }
        if next.len() > self.policy.max_related_outputs {
            return Err("report dependency capacity; originals preserved".into());
        }
        output.references = next.iter().cloned().collect();
        Ok(())
    }
    /// Consumer roles are explicit roots. Replacing/releasing a role releases its prior closure.
    pub fn reference(&self, consumer: &str, ids: &[String]) -> Result<(), String> {
        if consumer.is_empty() || consumer.len() > 256 {
            return Err("invalid retention consumer role".into());
        }
        let gate = self.addressed_gate(ids, &[], &[consumer.into()], None, false, true)?;
        let mut l = self.load(&gate)?;
        self.reference_locked(&mut l, consumer, ids)?;
        self.save(&l, &gate)?;
        drop(gate);
        crate::maintenance_signal::announce_adopted(&self.root, "retention-reference");
        Ok(())
    }
    fn reference_locked(
        &self,
        l: &mut Ledger,
        consumer: &str,
        ids: &[String],
    ) -> Result<(), String> {
        if ids.len() > self.policy.max_related_outputs
            || (ids.is_empty() == false
                && !l.roots.contains_key(consumer)
                && l.roots.len() >= self.policy.max_related_outputs)
        {
            return Err("retention reference capacity".into());
        }
        for id in ids {
            if !l
                .outputs
                .iter()
                .any(|o| o.id == *id && o.phase != "disposing")
            {
                return Err(format!("original output unavailable/disposing: {id}"));
            }
        }
        let added: Vec<_> = ids
            .iter()
            .filter(|id| !l.roots.get(consumer).is_some_and(|old| old.contains(id)))
            .cloned()
            .collect();
        self.admit(l, &added)?;
        if ids.is_empty() {
            l.roots.remove(consumer);
        } else {
            l.roots.insert(consumer.into(), ids.into());
        }
        Ok(())
    }
    fn consumer_role(&self, consumer: &str) -> Result<String, String> {
        if consumer.trim().is_empty() || consumer.len() > 247 {
            return Err("invalid retention consumer identity".into());
        }
        Ok(format!("consumer:{consumer}"))
    }
    fn consumer_ids(&self, originals: &[OriginalIdentity]) -> Result<Vec<String>, String> {
        let ids: BTreeSet<_> = originals.iter().map(|o| o.id.clone()).collect();
        if originals.is_empty()
            || originals.len() > self.policy.max_related_outputs
            || ids.len() != originals.len()
        {
            return Err("consumer originals empty, duplicated or over capacity".into());
        }
        for original in originals {
            crate::relative_path(&original.path)?;
            if original.path.len() > 4096
                || original.id.is_empty()
                || original.id.len() > 256
                || original.identity.len() > 256
            {
                return Err("invalid bounded consumer original identity".into());
            }
        }
        Ok(ids.into_iter().collect())
    }
    fn original_leases(
        &self,
        l: &Ledger,
        originals: &[OriginalIdentity],
        exclusive: bool,
    ) -> Result<Vec<Lease>, String> {
        let mut leases = Vec::new();
        for original in originals {
            let o = l
                .outputs
                .iter()
                .find(|o| o.id == original.id)
                .ok_or("required consumer original is unavailable")?;
            if o.path != original.path
                || o.identity != original.identity
                || !matches!(o.phase.as_str(), "publishing" | "sealing" | "released")
            {
                return Err("required consumer original binding/phase changed".into());
            }
            if !exclusive {
                o.admit(now()?)?;
            }
            let lease = Lease::acquire(
                &self.directory.join(&o.lease),
                Some(&o.lease_id),
                false,
                exclusive,
                None,
            )?
            .ok_or("required consumer original has live producer/readers")?;
            if identity(&no_symlink_parents(&self.root, &o.path)?)? != original.identity {
                return Err("required consumer original identity changed".into());
            }
            leases.push(lease);
        }
        Ok(leases)
    }
    /// The actual producer names its new diagnostic consumer, bound to this exact output.
    pub fn protect_path_consumer(&self, consumer: &str, path: &str) -> Result<(), String> {
        let gate = self.addressed_gate(&[], &[path.into()], &[], None, false, true)?;
        let ledger = self.load(&gate)?;
        let Some(output) = ledger.outputs.iter().find(|o| o.path == path) else {
            return Ok(());
        };
        let originals = vec![OriginalIdentity {
            id: output.id.clone(),
            path: output.path.clone(),
            identity: output.identity.clone(),
        }];
        drop(gate);
        self.protect_consumer(consumer, &originals)
    }
    /// Durable roots survive interrupted repair work; ordinary entry never guesses release.
    /// Existing roots can only be repeated, never silently replaced by a smaller declaration.
    pub fn protect_consumer(
        &self,
        consumer: &str,
        originals: &[OriginalIdentity],
    ) -> Result<(), String> {
        let role = self.consumer_role(consumer)?;
        let ids = self.consumer_ids(originals)?;
        let gate = self.addressed_gate(&ids, &[], &[role.clone()], None, false, true)?;
        let mut l = self.load(&gate)?;
        if l.roots.get(&role).is_some_and(|previous| previous != &ids) {
            return Err("consumer root differs; release its original declaration first".into());
        }
        let _leases = self.original_leases(&l, originals, false)?;
        self.reference_locked(&mut l, &role, &ids)?;
        self.save(&l, &gate)
    }
    /// Transfer an actual caller's root to its already protected output before
    /// releasing the producer handoff. No historical consumer is inferred.
    pub fn transfer_consumer(&self, consumer: &Consumer, destination: &str) -> Result<(), String> {
        self.transfer_consumer_to(consumer, destination, None)
    }
    fn transfer_consumer_to(
        &self,
        consumer: &Consumer,
        destination: &str,
        publication: Option<&Publication>,
    ) -> Result<(), String> {
        if consumer.schema != "chrono-retention-consumer/v1" || consumer.purpose.trim().is_empty() {
            return Err("invalid caller original handoff".into());
        }
        let role = self.consumer_role(&consumer.consumer)?;
        let ids = self.consumer_ids(&consumer.originals)?;
        let gate = self.addressed_gate(
            &ids,
            &[destination.into()],
            &[role.clone()],
            None,
            false,
            true,
        )?;
        let mut l = self.load(&gate)?;
        if l.roots.get(&role) != Some(&ids) {
            return Err("caller original handoff root differs".into());
        }
        let leases = self.original_leases(&l, &consumer.originals, false)?;
        let target = l
            .outputs
            .iter()
            .position(|o| o.path == destination && o.phase != "disposing")
            .ok_or("caller handoff destination unavailable")?;
        let output = &l.outputs[target];
        self.admit(&l, &[ids.clone(), vec![output.id.clone()]].concat())?;
        let protected = if let Some(publication) = publication {
            publication.lease.stable()?;
            if output.id != publication.id
                || output.identity != *publication.identity.borrow()
                || output.lease != publication.initial.lease
                || output.lease_id != publication.lease.id()
                || identity(&self.root.join(destination))? != output.identity
            {
                return Err("caller handoff publication binding changed".into());
            }
            true
        } else {
            l.roots.values().any(|roots| roots.contains(&output.id))
        };
        if ids.contains(&output.id) || !protected {
            return Err("caller handoff requires a distinct protected destination".into());
        }
        let references: BTreeSet<_> = l.outputs[target]
            .references
            .iter()
            .chain(&ids)
            .cloned()
            .collect();
        if references.len() > self.policy.max_related_outputs {
            return Err("caller handoff dependency capacity".into());
        }
        l.outputs[target].references = references.into_iter().collect();
        l.roots.remove(&role);
        self.save(&l, &gate)?;
        drop(gate);
        for lease in &leases {
            let input = l
                .outputs
                .iter()
                .find(|o| o.lease_id == lease.id())
                .ok_or("consumer handoff input capability has no original")?;
            self.remember_input(lease, &input.id)?;
        }
        Ok(())
    }
    /// Called after the responsible consumer's exact, external domain receipt is verified.
    /// Never changes expiry or original outcomes and never declares work complete.
    pub fn release_consumer(
        &self,
        consumer: &str,
        originals: &[OriginalIdentity],
        declaration_digest: &str,
        receipt_digest: &str,
    ) -> Result<Value, String> {
        if !crate::wire::is_digest(declaration_digest) || !crate::wire::is_digest(receipt_digest) {
            return Err("consumer release evidence digest invalid".into());
        }
        let role = self.consumer_role(consumer)?;
        let ids = self.consumer_ids(originals)?;
        let gate = self.addressed_gate(&ids, &[], &[role.clone()], None, false, true)?;
        let mut l = self.load(&gate)?;
        if !l.roots.contains_key(&role) {
            let receipt = l
                .summaries
                .iter()
                .find(|s| {
                    s["schema"] == "chrono-retention-consumer-release/v1"
                        && s["consumer"] == consumer
                        && s["declaration_sha256"] == declaration_digest
                        && s["receipt_sha256"] == receipt_digest
                })
                .ok_or("consumer protection/release receipt unavailable")?
                .clone();
            self.stable(&gate)?;
            drop(gate);
            let mut receipt = receipt;
            receipt["maintenance_request"] =
                crate::maintenance_signal::request_adopted(&self.root, "retention-release");
            return Ok(receipt);
        }
        if l.roots.get(&role) != Some(&ids) {
            return Err("consumer release root differs from exact declaration".into());
        }
        let _leases = self.original_leases(&l, originals, true)?;
        self.reference_locked(&mut l, &role, &[])?;
        let receipt = json!({"schema":"chrono-retention-consumer-release/v1","consumer":consumer,"declaration_sha256":declaration_digest,"receipt_sha256":receipt_digest,"original_count":ids.len(),"effects":"consumer-root-release-only","disposal":"not-attempted","completion":"not-established"});
        l.summaries.push(receipt.clone());
        let excess = l.summaries.len().saturating_sub(self.policy.max_summaries);
        l.summaries.drain(..excess);
        self.save(&l, &gate)?;
        drop(_leases);
        drop(gate);
        let mut receipt = receipt;
        receipt["maintenance_request"] =
            crate::maintenance_signal::request_adopted(&self.root, "retention-release");
        Ok(receipt)
    }
    /// A terminal caller preserves an exact original outside the retired host.
    /// This ends only its explicitly named roots; maintenance still owns disposal.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn release_preserved(
        &self,
        original: &OriginalIdentity,
        roles: &[String],
        survivor_root: &Path,
        survivor_path: &str,
        digest: &str,
        length: u64,
        archived_slot: Option<&ArchivedSlot>,
        current_consumers_released: bool,
        reason: &str,
    ) -> Result<Value, String> {
        if !crate::verified_release::valid_request(
            roles,
            self.policy.max_related_outputs,
            reason.trim(),
            reason.len(),
            current_consumers_released,
            length,
            self.policy.max_output_bytes,
        ) || !crate::wire::is_digest(digest)
            || !survivor_root.is_absolute()
            || fs::canonicalize(survivor_root).map_err(|e| e.to_string())? != survivor_root
        {
            return Err("preserved release requires exact roots, external original and explicit current consumer release".into());
        }
        crate::relative_path(&original.path)?;
        let survivor = no_symlink_parents(survivor_root, survivor_path)?;
        if survivor.starts_with(&self.root) {
            return Err("preserved original must survive outside the retired host".into());
        }
        let verify = |path: &Path| -> Result<String, String> {
            let before = fs::symlink_metadata(path).map_err(|e| e.to_string())?;
            if !before.is_file() || before.file_type().is_symlink() || before.len() != length {
                return Err(
                    "preserved release requires a physical file with the declared length".into(),
                );
            }
            let signature = identity(path)?;
            let file = fs::File::open(path).map_err(|e| e.to_string())?;
            if identity(path)? != signature
                || crate::copy_hashed(&file, std::io::sink())? != (digest.into(), length)
                || identity(path)? != signature
                || before.modified().map_err(|e| e.to_string())?
                    != fs::symlink_metadata(path)
                        .map_err(|e| e.to_string())?
                        .modified()
                        .map_err(|e| e.to_string())?
            {
                return Err("preserved original bytes or identity changed".into());
            }
            Ok(signature)
        };
        let survivor_identity = verify(&survivor)?;
        if !crate::verified_release::independent_original(&original.identity, &survivor_identity) {
            return Err("preserved original must have an independent physical identity; hard links are not a transfer".into());
        }
        let mut receipt = json!({"schema":"chrono-preserved-original-release/v1","id":original.id,
            "original":original,"roles":roles,"survivor_root":survivor_root,
            "survivor_path":survivor_path,"survivor_identity":survivor_identity,
            "sha256":digest,"length":length,"reason":reason,
            "effects":"consumer-root-release-only","disposal":"not-attempted",
            "completion":"not-established"});
        // Use the same lock order as the publisher. Keep the fixed generation
        // excluded through directory synchronization and the durable role update.
        let run_report = format!("{}/report.json", original.path);
        let slot_guard = if let Some(slot) = archived_slot {
            crate::units::artifact_path(&slot.path)?;
            if roles != [current_report_role(&slot.path)]
                || (survivor_path != original.path && survivor_path != run_report)
                || survivor_root.starts_with(&self.root)
                || self.root.starts_with(survivor_root)
            {
                return Err(
                    "archived report requires its exact slot, role and independent mirror".into(),
                );
            }
            receipt["archived_slot"] = json!(slot);
            receipt["effects"] = json!("fixed-slot-retirement-and-consumer-root-release");
            Some(self.address_gate("slot", &slot.path)?)
        } else {
            None
        };
        let gate = self.addressed_gate(
            &[original.id.clone()],
            &[original.path.clone()],
            roles,
            None,
            false,
            true,
        )?;
        let mut ledger = self.load(&gate)?;
        if ledger.summaries.iter().any(|s| s == &receipt) {
            self.stable(&gate)?;
            return Ok(receipt);
        }
        let index = ledger
            .outputs
            .iter()
            .position(|o| o.id == original.id)
            .ok_or("preserved original is unavailable")?;
        let output = &mut ledger.outputs[index];
        // Older installations recorded a finite diagnostic window in policy
        // and a terminal expiry on the run, but no creation deadline.
        if archived_slot.is_some()
            && output.lifetime.is_none()
            && self.policy.max_lifetime_seconds.is_none()
            && output.phase == "released"
            && output.expires <= now()?
        {
            output.lifetime =
                self.lifetime_for_existing(output, Some(self.policy.diagnostic_keep_seconds))?;
        }
        let output = &ledger.outputs[index];
        if output.tree && archived_slot.is_none() {
            return Err("preserved report directory requires its archived slot".into());
        }
        let actual: Vec<_> = ledger
            .roots
            .iter()
            .filter(|(_, ids)| crate::verified_release::contains(ids, &original.id))
            .map(|(role, _)| role.clone())
            .collect();
        if !crate::verified_release::same_members(&actual, roles) {
            return Err(
                "preserved release roots differ from the current original consumers".into(),
            );
        }
        let originals = if archived_slot.is_some() {
            let observed = now()?;
            if output.producer != "check-original"
                || ledger.roots[&roles[0]] != [original.id.clone()]
                || !output
                    .lifetime
                    .as_ref()
                    .is_some_and(|life| life.deadline <= observed)
                || output.path != original.path
                || output.identity != original.identity
                || !crate::verified_release::archived_report_binding(
                    output.tree,
                    survivor_path == run_report,
                    output.references.is_empty(),
                    survivor_path == original.path
                        && output.sha256.as_deref() == Some(digest)
                        && output.length == Some(length),
                )
            {
                return Err("archived slot requires one exact expired report generation".into());
            }
            ledger
                .outputs
                .iter()
                .map(|o| OriginalIdentity {
                    id: o.id.clone(),
                    path: o.path.clone(),
                    identity: o.identity.clone(),
                })
                .collect()
        } else {
            if output.producer == "check-original"
                && roles.iter().any(|r| r.starts_with("current-report:"))
            {
                return Err(
                    "current check report requires its archived slot and sealed inputs".into(),
                );
            }
            vec![original.clone()]
        };
        let leases = self.original_leases(&ledger, &originals, true)?;
        let source_path = if output.tree {
            &run_report
        } else {
            &original.path
        };
        let source = no_symlink_parents(&self.root, source_path)?;
        let source_identity = verify(&source)?;
        if (!output.tree && source_identity != original.identity)
            || !crate::verified_release::independent_original(&source_identity, &survivor_identity)
            || verify(&survivor)? != survivor_identity
        {
            return Err("preserved release original identity changed".into());
        }
        if let (Some(slot), Some(guard)) = (archived_slot, &slot_guard) {
            let path = no_symlink_parents(&self.root, &slot.path)?;
            let slot_owner = self.removal_gate(std::slice::from_ref(&slot.path))?;
            let pointer_digest = if output.tree {
                let archived_slot = no_symlink_parents(survivor_root, &slot.path)?;
                if verify(&archived_slot)? == slot.identity
                    || !self
                        .verified_archive_members(&ledger, slot, survivor_root)?
                        .contains(run_report.as_str())
                {
                    return Err("archived report must include the sealed run and an independent copy of its slot".into());
                }
                (digest.to_owned(), length)
            } else {
                self.verify_check_archive(&ledger, output, slot, survivor_root, digest)?
            };
            match fs::symlink_metadata(&path) {
                Ok(meta) => {
                    if !meta.is_file()
                        || identity(&path)? != slot.identity
                        || crate::file_identity(&path)? != pointer_digest
                    {
                        return Err(
                            "current check pointer changed; preserve the published generation"
                                .into(),
                        );
                    }
                    crate::artifact_disposal::source_safe(&self.root, &slot.path)?;
                    crate::artifact_disposal::dispose_entry(
                        &self.root,
                        &slot.path,
                        &slot.identity,
                        || {
                            guard.stable()?;
                            self.stable(&slot_owner)?;
                            self.stable(&gate)
                        },
                    )?;
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
                Err(e) => return Err(e.to_string()),
            }
            fs::File::open(path.parent().ok_or("report slot parent")?)
                .and_then(|dir| dir.sync_all())
                .map_err(|e| e.to_string())?;
            self.expire_archived_slot_address(
                &slot_owner,
                &slot.path,
                output
                    .lifetime
                    .as_ref()
                    .ok_or("archived slot deadline missing")?
                    .deadline,
            )?;
        }
        for role in roles {
            let remaining = crate::verified_release::without(&ledger.roots[role], &original.id);
            self.reference_locked(&mut ledger, role, &remaining)?;
        }
        for lease in &leases {
            lease.stable()?;
        }
        self.stable(&gate)?;
        ledger.summaries.push(receipt.clone());
        let excess = ledger
            .summaries
            .len()
            .saturating_sub(self.policy.max_summaries);
        ledger.summaries.drain(..excess);
        self.save(&ledger, &gate)?;
        Ok(receipt)
    }
    fn verify_check_archive(
        &self,
        ledger: &Ledger,
        output: &Output,
        slot: &ArchivedSlot,
        archive: &Path,
        digest: &str,
    ) -> Result<(String, u64), String> {
        let pointer = no_symlink_parents(archive, &slot.path)?;
        if identity(&pointer)? == slot.identity {
            return Err("archived check pointer must be an independent file".into());
        }
        let pointer_raw = crate::units::read_bounded(archive, &slot.path, 65536)?;
        let reference: crate::units::ReportReference = decode(&pointer_raw)?;
        if reference.schema != crate::units::REPORT_REFERENCE
            || reference.original.path != output.path
            || reference.original.sha256 != digest
        {
            return Err("archived pointer belongs to another report".into());
        }
        let raw = crate::units::read_bounded(archive, &output.path, 64 * 1024 * 1024)?;
        let report: Value = decode(&raw)?;
        let request: crate::Request = serde_json::from_value(report["request"].clone())
            .map_err(|e| format!("archived check request: {e}"))?;
        let exit_code = output.outcome["exit_code"]
            .as_u64()
            .ok_or("archived check exit code")?;
        let originals =
            crate::scoped_report::archived_inputs(&report["publication"], &slot.path, exit_code)?;
        if sha256(&raw) != digest
            || report["schema"] != crate::scoped_report::SCHEMA
            || report["retained_report"] != output.path
            || request.scope.is_some()
            || request.host_root != self.root
            || output.outcome["request_id"] != request.request_id
        {
            return Err(
                "archived report has a different local publication or unresolved obligations"
                    .into(),
            );
        }
        let members = self.verified_archive_members(ledger, slot, archive)?;
        if originals
            .iter()
            .any(|path| !members.contains(path.as_str()))
        {
            return Err("archived check does not cover its published inputs".into());
        }
        Ok((sha256(&pointer_raw), pointer_raw.len() as u64))
    }

    fn verified_archive_members<'a>(
        &self,
        ledger: &'a Ledger,
        slot: &ArchivedSlot,
        archive: &Path,
    ) -> Result<BTreeSet<&'a str>, String> {
        let mut members = BTreeSet::new();
        let mut source_ids = BTreeSet::from([slot.identity.clone()]);
        let mut archived_ids =
            BTreeSet::from([identity(&no_symlink_parents(archive, &slot.path)?)?]);
        for member in &ledger.outputs {
            if member.phase != "released"
                || !member.manifest.sealed
                || member.manifest.entries.is_empty()
            {
                return Err(format!("unsealed report input: {}", member.path));
            }
            for entry in &member.manifest.entries {
                let source = manifest::observe(&self.root, &entry.path)?;
                let copy = manifest::observe(archive, &entry.path)?;
                if source.identity != entry.identity
                    || source.stamp != entry.stamp
                    || source.identity == copy.identity
                    || source.directory != copy.directory
                    || (!source.directory
                        && (!source.identity.ends_with(":file")
                            || !copy.identity.ends_with(":file")))
                    || source.bytes != copy.bytes
                    || entry.path == slot.path
                    || !members.insert(entry.path.as_str())
                {
                    return Err(format!(
                        "archived entry identity/type differs: {}",
                        entry.path
                    ));
                }
                if !entry.directory {
                    let path = no_symlink_parents(&self.root, &entry.path)?;
                    let archived = no_symlink_parents(archive, &entry.path)?;
                    if crate::file_identity(&path)? != crate::file_identity(&archived)?
                        || manifest::observe(&self.root, &entry.path)?.stamp != source.stamp
                        || manifest::observe(archive, &entry.path)?.stamp != copy.stamp
                    {
                        return Err(format!("archived file content changed: {}", entry.path));
                    }
                    source_ids.insert(source.identity);
                    archived_ids.insert(copy.identity);
                }
            }
        }
        if !source_ids.is_disjoint(&archived_ids) {
            return Err("archive contains a hard link to an original report member".into());
        }
        Ok(members)
    }
    /// Edges are not roots. Released historical cycles can be reclaimed.
    pub fn dependencies(&self, id: &str, references: &[String]) -> Result<(), String> {
        let gate = self.addressed_gate(
            &[references, &[id.into()]].concat(),
            &[],
            &[],
            None,
            false,
            true,
        )?;
        let mut l = self.load(&gate)?;
        if references.len() > self.policy.max_related_outputs
            || references.iter().any(|id| {
                !l.outputs
                    .iter()
                    .any(|o| o.id == *id && o.phase != "disposing")
            })
        {
            return Err("unavailable output dependency".into());
        }
        let existing = l
            .outputs
            .iter()
            .find(|o| o.id == id)
            .ok_or("output unavailable/disposing")?;
        let added: Vec<_> = references
            .iter()
            .filter(|target| !existing.references.contains(target))
            .cloned()
            .collect();
        if !added.is_empty() {
            self.admit(&l, &[added, vec![id.into()]].concat())?;
        }
        let o = l
            .outputs
            .iter_mut()
            .find(|o| o.id == id && o.phase != "disposing")
            .ok_or("output unavailable/disposing")?;
        o.references = references.into();
        self.save(&l, &gate)
    }
    pub fn terminal_limits(&self, producer: &str) -> Option<&TerminalLimits> {
        self.policy.terminal_limits.get(producer)
    }

    /// Observe the real path/object/consumer exclusion boundary in regressions.
    #[cfg(feature = "retention-test")]
    #[doc(hidden)]
    pub fn metadata_observed(
        &self,
        path: &str,
        roles: &[String],
        observe: impl FnOnce(),
    ) -> Result<(), String> {
        let gate = self.addressed_gate(&[], &[path.into()], roles, None, false, true)?;
        observe();
        self.stable(&gate)
    }

    fn keep_seconds(&self, producer: &str) -> u64 {
        self.policy
            .terminal_limits
            .get(producer)
            .map_or(self.policy.keep_seconds, |l| l.keep_seconds)
    }

    // Explicit status/maintenance may enumerate this owner's existing addressed
    // records. Ordinary production never enumerates terminal history.
    fn producer_snapshot(
        &self,
        producer: &str,
    ) -> Result<(Vec<OutputRecord>, bool, Vec<Value>), String> {
        if !self.policy.producers.contains_key(producer) {
            return Err(format!("unregistered retained producer: {producer}"));
        }
        let began = Instant::now();
        let mut outputs = Vec::new();
        let mut errors = Vec::new();
        let mut read_bytes = 0u64;
        let mut complete = true;
        for (n, entry) in fs::read_dir(self.directory.join("objects"))
            .map_err(|e| e.to_string())?
            .enumerate()
        {
            if n >= self.policy.max_nodes_per_round
                || read_bytes >= self.policy.max_metadata_bytes_per_round
                || began.elapsed().as_millis() >= self.policy.max_millis_per_round as u128
            {
                complete = false;
                break;
            }
            let entry = entry.map_err(|e| e.to_string())?;
            let id = entry
                .file_name()
                .into_string()
                .map_err(|_| "retention object address UTF8")?;
            let record = self.object_directory(&id)?.join("record.json");
            let observed = (|| {
                let length = fs::symlink_metadata(&record)
                    .map_err(|e| e.to_string())?
                    .len();
                read_bytes = read_bytes.saturating_add(length);
                if read_bytes > self.policy.max_metadata_bytes_per_round {
                    return Err("producer status metadata byte bound; scope unknown".into());
                }
                let gate =
                    self.addressed_gate(std::slice::from_ref(&id), &[], &[], None, false, false)?;
                let ledger = self.load(&gate)?;
                self.stable(&gate)?;
                Ok::<_, String>(ledger.outputs.iter().find(|o| o.id == id).cloned())
            })();
            match observed {
                Ok(Some(output)) if output.producer == producer => outputs.push(output),
                Ok(_) => (),
                Err(error) => {
                    complete = false;
                    errors.push(json!({"id":id,"error":error}));
                }
            }
        }
        Ok((outputs, complete, errors))
    }

    /// An exact unavailable path is deliberately ambiguous after retirement.
    /// Status never reconstructs success from missing bytes or process identity.
    pub fn producer_status(&self, producer: &str, path: Option<&str>) -> Result<Value, String> {
        let (outputs, complete, errors) = if let Some(path) = path {
            crate::relative_path(path)?;
            if !self.accepts(producer, path) {
                return Err("status path is outside producer scope".into());
            }
            let gate = self.addressed_gate(&[], &[path.into()], &[], None, false, false)?;
            let ledger = self.load(&gate)?;
            self.stable(&gate)?;
            (
                ledger
                    .outputs
                    .into_iter()
                    .filter(|o| o.producer == producer && o.path == path)
                    .collect(),
                true,
                Vec::new(),
            )
        } else {
            self.producer_snapshot(producer)?
        };
        let records: Vec<_> = outputs.iter().map(|o| json!({
            "id":o.id,"path":o.path,"identity":o.identity,"phase":o.phase,
            "outcome":o.outcome,"observed_return":o.observed_return,"sealed":o.manifest.sealed,"expires":o.expires,"lifetime":o.lifetime,
            "logical_bytes":if o.manifest.sealed { Some(o.manifest.bytes) } else { None },
        })).collect();
        Ok(
            json!({"schema":"chrono-retained-producer-status/v1","producer":producer,
            "availability":if path.is_some() && records.is_empty() {"unavailable-or-retired"} else {"observed"},
            "records":records,"scope_complete":complete,"errors":errors,
            "terminal_limits":self.policy.terminal_limits.get(producer),"success_inferred":false}),
        )
    }

    /// One explicit, bounded maintenance action through the current custodian.
    /// Overflow only shortens terminal eligibility; ordinary guards still own
    /// whether any original can actually be removed.
    pub fn maintain_producer(&self, producer: &str) -> Result<Value, String> {
        self.maintain_producer_at(producer, now()?)
    }
    pub fn maintain_producer_at(&self, producer: &str, observed: u64) -> Result<Value, String> {
        if !self.policy.producers.contains_key(producer) {
            return Err("unregistered retained producer".into());
        }
        let round = self.maintain_at(observed)?;
        let quota = &round["terminal_quotas"][producer];
        Ok(json!({"schema":"chrono-retained-producer-maintenance/v1",
            "quota_scope_complete":quota["scope_complete"],"quota_errors":quota["errors"],
            "quota_expired":quota["expired"],"round":round}))
    }
    fn terminal_quota(&self, producer: &str, observed: u64) -> Result<Value, String> {
        let (mut outputs, mut complete, mut errors) = self.producer_snapshot(producer)?;
        outputs.sort_by(|a, b| b.expires.cmp(&a.expires).then_with(|| b.id.cmp(&a.id)));
        let mut count = 0u64;
        let mut bytes = 0u64;
        let mut expired = Vec::new();
        {
            if let Some(limits) = self.policy.terminal_limits.get(producer) {
                let began = Instant::now();
                for output in &outputs {
                    if began.elapsed().as_millis() >= self.policy.max_millis_per_round as u128 {
                        complete = false;
                        break;
                    }
                    if !crate::verified_release::terminal_eligible(
                        output.phase == "released",
                        output.manifest.sealed,
                    ) {
                        continue;
                    }
                    if crate::verified_release::terminal_budget(
                        count,
                        bytes,
                        output.manifest.bytes,
                        limits.max_count,
                        limits.max_bytes,
                    ) {
                        count += 1;
                        bytes += output.manifest.bytes;
                    } else if expired.len() < self.policy.max_nodes_per_round {
                        let updated =
                            self.expire_terminal_output(&output.id, &output.identity, observed);
                        match updated {
                            Ok(true) => expired.push(output.id.clone()),
                            Ok(false) => (),
                            Err(error) => errors.push(json!({"id":output.id,"error":error})),
                        }
                    }
                }
            }
        }
        Ok(json!({"scope_complete":complete,"errors":errors,"expired":expired}))
    }

    fn expire_terminal_output(
        &self,
        id: &str,
        expected_identity: &str,
        observed: u64,
    ) -> Result<bool, String> {
        let gate =
            self.addressed_gate_scope(&[id.to_owned()], &[], &[], None, false, false, true)?;
        let mut ledger = self.load(&gate)?;
        if let Some(current) = ledger.outputs.iter_mut().find(|output| output.id == id) {
            if crate::verified_release::terminal_eligible(
                current.phase == "released",
                current.manifest.sealed,
            ) && current.identity == expected_identity
            {
                if current.expires > observed {
                    current.expires = observed;
                    self.save(&ledger, &gate)?;
                }
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Ordinary entries coalesce concurrent reclamation without waiting behind
    /// another bounded pass. Publication still acquires authoritative admission.
    pub fn maintain(&self) -> Result<Value, String> {
        self.maintain_at(now()?)
    }
    /// Timestamp is a supplied observation for deterministic owner tests, not a live-user heuristic.
    pub fn maintain_at(&self, observed: u64) -> Result<Value, String> {
        let quotas = self.terminal_quotas_at(observed);
        self.maintain_round(observed, None).map(|mut result| {
            result["terminal_quotas"] = json!(quotas);
            result
        })
    }

    fn terminal_quotas_at(&self, observed: u64) -> serde_json::Map<String, Value> {
        let began = Instant::now();
        let mut quotas = serde_json::Map::new();
        for producer in self.policy.terminal_limits.keys() {
            if began.elapsed().as_millis() >= self.policy.max_millis_per_round as u128 {
                quotas.insert(producer.clone(), json!({"scope_complete":false,"expired":[],"errors":["quota observation deadline; scope unknown"]}));
                break;
            }
            let quota = self.terminal_quota(producer, observed).unwrap_or_else(
                |error| json!({"scope_complete":false,"expired":[],"errors":[error]}),
            );
            quotas.insert(producer.clone(), quota);
        }
        quotas
    }
    /// Shared explicit selection bounds for migration and maintenance.
    fn validate_originals(&self, originals: &[String]) -> Result<(), String> {
        if !crate::verified_release::unique_selection(originals, self.policy.max_related_outputs) {
            return Err("explicit originals are empty, duplicated or over capacity".into());
        }
        for id in originals {
            let path = self.object_directory(id)?.join("record.json");
            if !fs::symlink_metadata(path)
                .map_err(|e| e.to_string())?
                .is_file()
            {
                return Err("explicit original declaration is unavailable".into());
            }
        }
        Ok(())
    }
    /// A caller can name its actual remaining originals without re-enumerating
    /// unrelated diagnostic metadata. The same limits and dependency guards apply.
    pub fn maintain_originals(&self, originals: &[String]) -> Result<Value, String> {
        self.maintain_originals_at(originals, now()?)
    }
    /// Use the caller's time observation, as in maintain_at, for the same
    /// addressed maintenance without observing unrelated terminal quotas.
    pub fn maintain_originals_at(
        &self,
        originals: &[String],
        observed: u64,
    ) -> Result<Value, String> {
        self.validate_originals(originals)?;
        self.maintain_round(observed, Some(originals))
    }
    /// Exercise the same addressed round after its preparation time has elapsed.
    #[cfg(feature = "retention-test")]
    #[doc(hidden)]
    pub fn maintain_late_original_at(&self, id: &str, observed: u64) -> Result<Value, String> {
        self.maintain_originals_with_elapsed_at(
            &[id.to_owned()],
            observed,
            Duration::from_millis(self.policy.max_millis_per_round),
        )
    }
    /// Supply a fixed elapsed observation throughout the actual addressed round.
    #[cfg(feature = "retention-test")]
    #[doc(hidden)]
    pub fn maintain_originals_with_elapsed(
        &self,
        originals: &[String],
        elapsed: Duration,
    ) -> Result<Value, String> {
        self.maintain_originals_with_elapsed_at(originals, now()?, elapsed)
    }
    #[cfg(feature = "retention-test")]
    fn maintain_originals_with_elapsed_at(
        &self,
        originals: &[String],
        observed: u64,
        elapsed: Duration,
    ) -> Result<Value, String> {
        self.validate_originals(originals)?;
        self.fixed_round_at(observed, Some(originals), elapsed)
    }
    /// Exercise global discovery at a fixed point in the round's time budget.
    #[cfg(feature = "retention-test")]
    #[doc(hidden)]
    pub fn maintain_with_elapsed_at(
        &self,
        observed: u64,
        elapsed: Duration,
    ) -> Result<Value, String> {
        self.fixed_round_at(observed, None, elapsed)
    }
    #[cfg(feature = "retention-test")]
    fn fixed_round_at(
        &self,
        observed: u64,
        originals: Option<&[String]>,
        elapsed: Duration,
    ) -> Result<Value, String> {
        self.with_round_budget(|| {
            self.round_began.set(Some(RoundClock::Fixed(elapsed)));
            self.partition_round(observed, originals)
        })
    }
    fn maintain_round(&self, observed: u64, originals: Option<&[String]>) -> Result<Value, String> {
        self.with_round_budget(|| self.partition_round(observed, originals))
    }

    fn with_round_budget<T>(
        &self,
        action: impl FnOnce() -> Result<T, String>,
    ) -> Result<T, String> {
        self.round_metadata
            .set(Some(self.policy.max_metadata_bytes_per_round));
        self.round_began.set(Some(RoundClock::start()));
        self.round_node_limit
            .set(Some(self.policy.max_nodes_per_round));
        let result = action();
        self.round_node_limit.set(None);
        self.round_began.set(None);
        self.round_metadata.set(None);
        self.round_verified_left.set(None);
        result
    }
    /// Under admission exclusion, only reverse-reachable outputs can still
    /// consume this original. Keep their exclusive capabilities through the
    /// physical effect; an unknown or live consumer preserves the candidate.
    fn exclude_consumers(
        &self,
        l: &Ledger,
        id: &str,
        consumers: &BTreeMap<String, Vec<String>>,
        began: RoundClock,
    ) -> Result<Vec<Lease>, String> {
        let mut seen = BTreeSet::from([id.to_owned()]);
        let mut pending = consumers.get(id).cloned().unwrap_or_default();
        let mut leases = Vec::new();
        while let Some(consumer) = pending.pop() {
            if !seen.insert(consumer.clone()) {
                continue;
            }
            let Some(output) = l.outputs.iter().find(|o| o.id == consumer) else {
                continue; // This consumer was already retired in the current round.
            };
            if began.elapsed().as_millis() >= self.policy.max_millis_per_round as u128 {
                return Err("bounded consumer exclusion; original preserved".into());
            }
            let lease = Lease::acquire(
                &self.directory.join(&output.lease),
                Some(&output.lease_id),
                false,
                true,
                None,
            )?
            .ok_or("live producer/consumer descendants")?;
            leases.push(lease);
            pending.extend(consumers.get(&consumer).into_iter().flatten().cloned());
        }
        Ok(leases)
    }
    fn retire_transaction(&self, key: &str) -> Result<bool, String> {
        let directory = no_symlink_parents(&self.directory, &format!("transaction-gates/{key}"))?;
        fs::create_dir_all(&directory).map_err(|e| e.to_string())?;
        let Some(gate) = crate::ownership::DirectoryLease::acquire_local(&directory, true, None)?
        else {
            return Ok(false);
        };
        let Some(mut record) = self.transaction(key)? else {
            match fs::symlink_metadata(self.directory.join(key)) {
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => (),
                Err(error) => return Err(error.to_string()),
                Ok(_) => {
                    return Err(format!(
                        "retention transaction {key} has an undeclared capability; preserve it"
                    ));
                }
            }
            self.stable(&gate)?;
            return fs::remove_dir(&directory)
                .map(|()| true)
                .map_err(|e| e.to_string());
        };
        let path = self.directory.join(key);
        match fs::symlink_metadata(&path) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
            Err(e) => return Err(e.to_string()),
            Ok(_) => {
                let Some(owner) = Lease::acquire(
                    &path,
                    (!record.lease_id.is_empty()).then_some(record.lease_id.as_str()),
                    false,
                    true,
                    None,
                )?
                else {
                    return Ok(false);
                };
                record.lease_id = owner.id().into();
                record.phase = "retiring".into();
                self.stable(&gate)?;
                let bytes = serde_json::to_vec(&record).map_err(|e| e.to_string())?;
                self.charge_metadata(bytes.len() as u64)?;
                write(&self.transaction_path(key), &bytes)?;
                crate::artifact_disposal::dispose_entry(
                    &self.directory,
                    key,
                    &identity(&path)?,
                    || {
                        self.stable(&gate)?;
                        owner.stable()
                    },
                )?;
            }
        }
        let declaration = self.transaction_path(key);
        crate::artifact_disposal::dispose_entry(
            &self.directory,
            declaration.file_name().unwrap().to_str().unwrap(),
            &identity(&declaration)?,
            || self.stable(&gate),
        )?;
        fs::remove_dir(&directory)
            .map(|()| true)
            .map_err(|e| e.to_string())
    }
    fn maintain_locked(
        &self,
        observed: u64,
        gate: &Gate,
        admitted: Option<&str>,
    ) -> Result<Value, String> {
        let began = self.round_began.get().unwrap_or_else(RoundClock::start);
        let entered_micros = began.elapsed().as_micros() as u64;
        let mut l = self.load(&gate)?;
        let loaded_micros = began.elapsed().as_micros() as u64;
        let mut metadata_steps = 0usize;
        let mut accounting_errors = Vec::new();
        // Recover only explicit reservations; never discover unknown files by scanning.
        for index in 0..l.outputs.len() {
            if !gate.maintains_output(&l.outputs[index].id) {
                continue;
            }
            if metadata_steps
                >= self
                    .round_node_limit
                    .get()
                    .unwrap_or(self.policy.max_nodes_per_round)
                || !self.metadata_room()
                || began.elapsed().as_millis() >= self.policy.max_millis_per_round as u128
            {
                break;
            }
            if l.outputs[index].phase == "reserving" {
                metadata_steps += 1;
                let path = self.directory.join(&l.outputs[index].lease);
                if let Some(capability) = Lease::acquire(&path, None, true, true, None)? {
                    l.outputs[index].lease_id = capability.id().into();
                    l.outputs[index].phase = if l.outputs[index].creation.is_some() {
                        "creating"
                    } else {
                        "publishing"
                    }
                    .into();
                    self.save(&l, &gate)?;
                }
            }
            if l.outputs[index].phase == "creating"
                && !domain_recovery_rooted(&l, &l.outputs[index])
                && metadata_steps
                    < self
                        .round_node_limit
                        .get()
                        .unwrap_or(self.policy.max_nodes_per_round)
                && self.metadata_room()
                && began.elapsed().as_millis() < self.policy.max_millis_per_round as u128
            {
                let output = l.outputs[index].clone();
                if let Ok(Some(owner)) = Lease::acquire(
                    &self.directory.join(&output.lease),
                    Some(&output.lease_id),
                    false,
                    true,
                    None,
                ) {
                    metadata_steps += 1;
                    match self.recover_creation(&mut l.outputs[index], &gate, &owner) {
                        Ok(()) => self.save(&l, &gate)?,
                        Err(error) => {
                            accounting_errors.push(json!({"id":output.id,"reason":error}))
                        }
                    }
                }
            }
        }
        while metadata_steps
            < self
                .round_node_limit
                .get()
                .unwrap_or(self.policy.max_nodes_per_round)
            && !l.retired_leases.is_empty()
            && self.metadata_room()
            && began.elapsed().as_millis() < self.policy.max_millis_per_round as u128
        {
            metadata_steps += 1;
            let pending = l.retired_leases[0].clone();
            let path = self.directory.join(&pending.path);
            match fs::symlink_metadata(&path) {
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
                Err(e) => return Err(e.to_string()),
                Ok(_) => crate::artifact_disposal::dispose_entry(
                    &self.directory,
                    &pending.path,
                    &pending.identity,
                    || self.stable(gate),
                )?,
            }
            l.retired_leases.remove(0);
            self.save(&l, &gate)?;
        }
        // Accounting is independent of retirement eligibility: a current root
        // may retain a sealed output, but must not defer byte accounting forever.
        // Legacy entries reserve the policy ceiling until this bounded pass seals them.
        let account_order: Vec<_> = (0..l.outputs.len())
            .map(|n| (l.cursor + n) % l.outputs.len().max(1))
            .collect();
        for index in account_order {
            if !gate.maintains_output(&l.outputs[index].id) {
                continue;
            }
            if !self.metadata_room()
                || metadata_steps
                    >= self
                        .round_node_limit
                        .get()
                        .unwrap_or(self.policy.max_nodes_per_round)
                || began.elapsed().as_millis() >= self.policy.max_millis_per_round as u128
            {
                break;
            }
            if l.outputs[index].manifest.sealed
                || domain_recovery_rooted(&l, &l.outputs[index])
                || l.outputs[index].overflow_disposal
                || matches!(l.outputs[index].phase.as_str(), "reserving" | "creating")
            {
                continue;
            }
            let output = l.outputs[index].clone();
            let Ok(Some(_owner)) = Lease::acquire(
                &self.directory.join(&output.lease),
                Some(&output.lease_id),
                false,
                true,
                None,
            ) else {
                continue;
            };
            // A publishing producer which vanished retains its unknown original outcome.
            if l.outputs[index].phase == "publishing" {
                l.outputs[index].outcome = json!({"original":output.outcome,"publication":"interrupted","completion":"not-established"});
                l.outputs[index].phase = "sealing".into();
            }
            while self.metadata_room()
                && !l.outputs[index].manifest.sealed
                && metadata_steps
                    < self
                        .round_node_limit
                        .get()
                        .unwrap_or(self.policy.max_nodes_per_round)
                && began.elapsed().as_millis() < self.policy.max_millis_per_round as u128
            {
                metadata_steps += 1;
                if let Err(error) = l.outputs[index].manifest.step(
                    &self.root,
                    &output.path,
                    self.policy.max_manifest_nodes,
                ) {
                    accounting_errors.push(json!({"id":output.id,"reason":error.into_message()}));
                    break;
                }
                if l.outputs[index].manifest.sealed {
                    l.outputs[index].reserved_bytes = l.outputs[index].manifest.bytes;
                    if crate::verified_release::resumed_seal(
                        l.outputs[index].phase == "sealing",
                        l.outputs[index].manifest.sealed,
                        l.outputs[index].outcome["completion"] == "not-established",
                    ) {
                        l.outputs[index].phase = "released".into();
                    }
                }
                self.save(&l, &gate)?;
            }
            l.cursor = (index + 1) % l.outputs.len().max(1);
        }
        let mut rooted = BTreeSet::new();
        let mut protection_reasons = BTreeMap::new();
        let mut pending: Vec<_> = l.roots.values().flatten().cloned().collect();
        for id in gate.retained_dependencies() {
            pending.push(id.clone());
            protection_reasons.insert(id.clone(), "original outside this retirement target".into());
        }
        for o in &l.outputs {
            if matches!(o.phase.as_str(), "reserving" | "creating") {
                pending.push(o.id.clone());
            }
            // A finite window retains bytes that still exist; it cannot turn an
            // already removed successful fixture into permanent metadata.
            if o.expires > observed {
                let absent = matches!(fs::symlink_metadata(self.root.join(&o.path)),Err(ref e) if e.kind()==std::io::ErrorKind::NotFound);
                if !absent {
                    protection_reasons.insert(o.id.clone(), "retention window".to_string());
                    pending.push(o.id.clone());
                }
            }
        }
        while let Some(id) = pending.pop() {
            if rooted.insert(id.clone()) {
                if let Some(o) = l.outputs.iter().find(|o| o.id == id) {
                    pending.extend(o.references.clone());
                }
            }
        }
        let mut nodes = metadata_steps;
        let mut bytes = 0u64;
        let mut verified_bytes = 0u64;
        let mut protected = vec![];
        let mut disposed = vec![];
        let count = l.outputs.len();
        let start = if count == 0 { 0 } else { l.cursor % count };
        // Retire an unrooted report before the originals it references. This
        // spends a bounded round on retiring the consumer first and prevents
        // an obsolete report from outliving reclaimed inputs. Continue partial
        // disposal before opening new candidates, and prefer independent
        // continuations so a dependency closure cannot consume the whole
        // admission window. Stable sorting preserves the durable cursor among
        // peers; cycles remain reclaimable.
        let mut consumers: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for output in &l.outputs {
            for original in &output.references {
                consumers
                    .entry(original.clone())
                    .or_default()
                    .push(output.id.clone());
            }
        }
        // Compute priorities from each existing output once. Looking up the
        // output inside every comparison makes preparation quadratic and can
        // exhaust a bounded round before any retirement is attempted.
        let mut order: Vec<_> = (0..count)
            .map(|n| {
                let output = &l.outputs[(start + n) % count];
                let has_consumers = consumers.contains_key(&output.id);
                (
                    output.id.clone(),
                    (
                        output.phase != "disposing",
                        has_consumers || !output.references.is_empty(),
                        has_consumers,
                    ),
                )
            })
            .collect();
        order.sort_by_key(|(_, priority)| *priority);
        let prepared_micros = began.elapsed().as_micros() as u64;
        let node_limit = self
            .round_node_limit
            .get()
            .unwrap_or(self.policy.max_nodes_per_round);
        // One node selects the object and another processes its sealed member.
        // An already-spent node or byte allowance cannot authorize the step.
        for (id, _) in order {
            let admitted_member =
                admitted == Some(id.as_str()) && node_limit.saturating_sub(nodes) >= 2;
            let metadata_room = self.metadata_room();
            let elapsed = began.elapsed();
            if let Some(reason) = crate::verified_release::retirement_deferral(
                metadata_room,
                nodes,
                node_limit,
                elapsed.as_millis(),
                self.policy.max_millis_per_round,
                admitted_member,
            ) {
                protected.push(json!({
                    "id": id,
                    "reason": reason,
                    "budget": {
                        "metadata_room": metadata_room,
                        "nodes_used": nodes,
                        "node_limit": node_limit,
                        "time_limit_millis": self.policy.max_millis_per_round,
                        "entered_micros": entered_micros,
                        "loaded_micros": loaded_micros,
                        "prepared_micros": prepared_micros,
                        "elapsed_micros": elapsed.as_micros() as u64
                    }
                }));
                break;
            }
            let i = l
                .outputs
                .iter()
                .position(|o| o.id == id)
                .ok_or("output disappeared")?;
            l.cursor = (i + 1) % count.max(1);
            if rooted.contains(&id) {
                let mut protection = json!({"id":id,"reason":protection_reasons.get(&id).map(String::as_str).unwrap_or("current consumer/reference closure")});
                if let Some(window) = &l.outputs[i].lifetime {
                    if observed >= window.deadline {
                        protection["deadline_missed"] = json!(true);
                        protection["deadline"] = json!(window.deadline);
                    }
                }
                protected.push(protection);
                continue;
            }
            nodes += 1;
            let o = l.outputs[i].clone();
            let lease_path = self.directory.join(&o.lease);
            let lease = match Lease::acquire(&lease_path, Some(&o.lease_id), false, true, None) {
                Ok(Some(v)) => v,
                Ok(None) => {
                    protected.push(json!({"id":id,"reason":"live producer/consumer descendants"}));
                    continue;
                }
                Err(e) => {
                    protected.push(json!({"id":id,"reason":e}));
                    continue;
                }
            };
            let consumer_leases = match self.exclude_consumers(&l, &id, &consumers, began) {
                Ok(leases) => leases,
                Err(error) => {
                    protected.push(json!({"id":id,"reason":error}));
                    continue;
                }
            };
            let selected_at_node = nodes;
            let mut disposal_fact = "verified-absent";
            let effect = (|| -> Result<bool, String> {
                let root = no_symlink_parents(&self.root, &o.path)?;
                match fs::symlink_metadata(&root) {
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                        disposal_fact = crate::verified_release::absent_disposal_fact(&o.phase);
                        return Ok(true);
                    }
                    Err(e) => return Err(e.to_string()),
                    Ok(_) => (),
                }
                if !gate.excludes_path(&o.path) {
                    return Err("retiring report path reappeared; preserve replacement".into());
                }
                if identity(&root)? != o.identity {
                    return Err("output identity changed; preserve replacement".into());
                }
                if l.outputs[i].phase == "publishing" {
                    l.outputs[i].outcome = json!({"original":o.outcome,"publication":"interrupted","completion":"not-established"});
                    l.outputs[i].phase = "sealing".into();
                }
                while self.metadata_room()
                    && !l.outputs[i].manifest.sealed
                    && !l.outputs[i].overflow_disposal
                    && nodes
                        < self
                            .round_node_limit
                            .get()
                            .unwrap_or(self.policy.max_nodes_per_round)
                    && began.elapsed().as_millis() < self.policy.max_millis_per_round as u128
                {
                    nodes += 1;
                    if let Err(error) = l.outputs[i].manifest.step(
                        &self.root,
                        &o.path,
                        self.policy.max_manifest_nodes,
                    ) {
                        if error.permits_overflow(o.tree) {
                            l.outputs[i].overflow_disposal = true;
                            l.outputs[i].phase = "disposing".into();
                            self.save(&l, &gate)?;
                            break;
                        }
                        return Err(error.into_message());
                    }
                    self.save(&l, &gate)?;
                }
                if l.outputs[i].overflow_disposal {
                    while self.metadata_room()
                        && nodes
                            < self
                                .round_node_limit
                                .get()
                                .unwrap_or(self.policy.max_nodes_per_round)
                        && began.elapsed().as_millis() < self.policy.max_millis_per_round as u128
                    {
                        nodes += 1;
                        if l.outputs[i].stack.is_empty() {
                            let entry = manifest::observe(&self.root, &o.path)?;
                            l.outputs[i].stack.push(Node {
                                path: o.path.clone(),
                                identity: o.identity.clone(),
                                entry: Some(entry),
                            });
                            self.save(&l, &gate)?;
                        }
                        let pending = l.outputs[i]
                            .stack
                            .last()
                            .cloned()
                            .ok_or("overflow disposal cursor")?;
                        let physical =
                            crate::artifact_disposal::entry_path(&self.root, &pending.path)?;
                        match fs::symlink_metadata(&physical) {
                            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                                l.outputs[i].stack.pop();
                                self.save(&l, &gate)?;
                                if pending.path == o.path {
                                    return Ok(true);
                                }
                                continue;
                            }
                            Err(e) => return Err(e.to_string()),
                            Ok(_) => (),
                        }
                        if identity(&physical)? != pending.identity {
                            return Err(
                                "overflow descendant identity changed; preserve replacement".into(),
                            );
                        }
                        let entry = pending
                            .entry
                            .as_ref()
                            .ok_or("overflow cursor lacks original entry")?;
                        Manifest::validate_for_disposal(entry, &self.root, o.batch_directory)?;
                        if let Some(known) = l.outputs[i]
                            .manifest
                            .entries
                            .iter()
                            .find(|e| e.path == pending.path)
                        {
                            Manifest::validate_for_disposal(known, &self.root, o.batch_directory)?;
                        }
                        if entry.directory {
                            if let Some(child) =
                                fs::read_dir(&physical).map_err(|e| e.to_string())?.next()
                            {
                                if l.outputs[i].stack.len() >= 128 {
                                    return Err(
                                        "overflow disposal depth capacity; preserve remainder"
                                            .into(),
                                    );
                                }
                                let name = child
                                    .map_err(|e| e.to_string())?
                                    .file_name()
                                    .into_string()
                                    .map_err(|_| "overflow path UTF8")?;
                                let child = manifest::observe(
                                    &self.root,
                                    &format!("{}/{name}", pending.path),
                                )?;
                                l.outputs[i].stack.push(Node {
                                    path: child.path.clone(),
                                    identity: child.identity.clone(),
                                    entry: Some(child),
                                });
                                self.save(&l, &gate)?;
                                continue;
                            }
                        }
                        crate::artifact_disposal::dispose_entry(
                            &self.root,
                            &pending.path,
                            &pending.identity,
                            || {
                                self.stable(gate)?;
                                lease.stable()?;
                                for consumer in &consumer_leases {
                                    consumer.stable()?;
                                }
                                crate::artifact_disposal::source_safe(&self.root, &o.path)?;
                                if identity(&root)? != o.identity {
                                    return Err("output changed before overflow disposal".into());
                                }
                                Manifest::validate_for_disposal(
                                    entry,
                                    &self.root,
                                    o.batch_directory,
                                )
                            },
                        )?;
                        bytes = bytes.saturating_add(entry.bytes);
                        l.outputs[i].removed_logical_bytes = l.outputs[i]
                            .removed_logical_bytes
                            .saturating_add(entry.bytes);
                        l.outputs[i].reserved_bytes =
                            l.outputs[i].reserved_bytes.saturating_sub(entry.bytes);
                        l.outputs[i]
                            .manifest
                            .entries
                            .retain(|e| e.path != pending.path);
                        l.outputs[i].stack.pop();
                        self.save(&l, &gate)?;
                        if pending.path == o.path {
                            return Ok(true);
                        }
                    }
                    return Ok(false);
                }
                if !l.outputs[i].manifest.sealed {
                    return Ok(false);
                }
                l.outputs[i].reserved_bytes = l.outputs[i]
                    .manifest
                    .bytes
                    .saturating_sub(l.outputs[i].removed_logical_bytes);
                let mut first_member = admitted_member;
                let mut entered_disposal = l.outputs[i].phase != "disposing";
                l.outputs[i].phase = "disposing".into();
                while self.metadata_room()
                    && nodes
                        < self
                            .round_node_limit
                            .get()
                            .unwrap_or(self.policy.max_nodes_per_round)
                    && crate::verified_release::retirement_time_available(
                        first_member,
                        began.elapsed().as_millis(),
                        self.policy.max_millis_per_round,
                    )
                {
                    first_member = false;
                    let Some(entry) = l.outputs[i].manifest.entries.last().cloned() else {
                        return Ok(true);
                    };
                    nodes += 1;
                    // 先在预算内接纳这一步，再持久保存意图并执行同一步。
                    // 保存本身耗尽时间片时，不能让已接纳的动作永远只有意图。
                    if entered_disposal {
                        self.save(&l, &gate)?;
                        entered_disposal = false;
                    }
                    let path = crate::artifact_disposal::entry_path(&self.root, &entry.path)?;
                    match fs::symlink_metadata(&path) {
                        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                            l.outputs[i].manifest.entries.pop();
                            crate::verified_release::checkpoint_disposal(
                                (),
                                o.tree,
                                l.outputs[i].manifest.entries.len(),
                                &|()| ((), self.save(&l, &gate)),
                            )
                            .1?;
                            continue;
                        }
                        Err(e) => return Err(e.to_string()),
                        Ok(_) => (),
                    }
                    Manifest::validate_for_disposal(&entry, &self.root, o.batch_directory)?;
                    if !o.tree
                        && o.sha256.is_some()
                        && entry.bytes <= self.policy.max_bytes_per_round
                        && entry.bytes
                            > self
                                .round_verified_left
                                .get()
                                .unwrap_or(self.policy.max_bytes_per_round)
                                .saturating_sub(verified_bytes)
                    {
                        return Err(
                            "output exceeds remaining round byte bound; preserve remainder".into(),
                        );
                    }
                    if !o.tree
                        && o.sha256.is_some()
                        && entry.bytes <= self.policy.max_bytes_per_round
                    {
                        verified_bytes += entry.bytes;
                        if let Some(expected) = &o.sha256 {
                            if crate::file_identity(&path)?
                                != (expected.clone(), o.length.ok_or("output length")?)
                            {
                                return Err("original output content changed".into());
                            }
                        }
                    }
                    crate::artifact_disposal::dispose_entry(
                        &self.root,
                        &entry.path,
                        &entry.identity,
                        || {
                            self.stable(gate)?;
                            lease.stable()?;
                            for consumer in &consumer_leases {
                                consumer.stable()?;
                            }
                            crate::artifact_disposal::source_safe(&self.root, &o.path)?;
                            Manifest::validate_for_disposal(&entry, &self.root, o.batch_directory)?;
                            if identity(&root)? != o.identity {
                                return Err("output changed before disposal".into());
                            }
                            Ok(())
                        },
                    )?;
                    bytes = bytes.saturating_add(entry.bytes);
                    l.outputs[i].removed_logical_bytes = l.outputs[i]
                        .removed_logical_bytes
                        .saturating_add(entry.bytes);
                    l.outputs[i].reserved_bytes =
                        l.outputs[i].reserved_bytes.saturating_sub(entry.bytes);
                    l.outputs[i].manifest.entries.pop();
                    // 已持久的 disposing 意图可恢复缺失项。部分树游标逐步保存；
                    // 最后一项交给下面的终态／引用脱离保存，避免重复落盘空清单。
                    crate::verified_release::checkpoint_disposal(
                        (),
                        o.tree,
                        l.outputs[i].manifest.entries.len(),
                        &|()| ((), self.save(&l, &gate)),
                    )
                    .1?;
                }
                Ok(l.outputs[i].manifest.entries.is_empty())
            })();
            match effect {
                Ok(true) => {
                    if gate.retiring_report(&id) {
                        // The report can no longer be consumed. Keep its
                        // existing disposing declaration until every outgoing
                        // edge is detached, so interruption never leaves an
                        // original with an unavailable reverse-reference owner.
                        l.outputs[i].phase = "disposing".into();
                        l.outputs[i].manifest.entries.clear();
                        l.outputs[i].reserved_bytes = 0;
                        if !l.outputs[i].references.is_empty()
                            && nodes
                                < self
                                    .round_node_limit
                                    .get()
                                    .unwrap_or(self.policy.max_nodes_per_round)
                            && self.metadata_room()
                            && crate::verified_release::retirement_time_available(
                                admitted_member && nodes == selected_at_node,
                                began.elapsed().as_millis(),
                                self.policy.max_millis_per_round,
                            )
                        {
                            nodes += 1;
                            l.outputs[i]
                                .references
                                .retain(|target| !gate.retained_dependencies().contains(target));
                        }
                        if !l.outputs[i].references.is_empty() {
                            self.save(&l, &gate)?;
                            protected.push(json!({"id":id,"reason":"report bytes absent; bounded reference detachment resumes on ordinary entry"}));
                            continue;
                        }
                        if !gate.excludes_path(&o.path) {
                            self.save(&l, &gate)?;
                            protected.push(json!({"id":id,"reason":"report edges detached; final retirement requires path exclusion"}));
                            continue;
                        }
                    }
                    let o = Arc::unwrap_or_clone(l.outputs.remove(i).value);
                    let summary = json!({"id":o.id,"producer":o.producer,"path":o.path,"identity":o.identity,"sha256":o.sha256,"original_outcome":o.outcome,"observed_return":o.observed_return,"original":disposal_fact,"removed_logical_bytes":o.removed_logical_bytes,"physical_bytes_reclaimed":null,"large_original_recheck":if o.length.is_some_and(|n|n>self.policy.max_bytes_per_round) {"sealed-identity-and-content-stamp; digest-not-reread"} else {"not-applicable"}});
                    disposed.push(summary.clone());
                    l.summaries.push(summary);
                    let excess = l.summaries.len().saturating_sub(self.policy.max_summaries);
                    l.summaries.drain(..excess);
                    for output in &mut l.outputs {
                        output.references.retain(|r| r != &id);
                    }
                    l.retired_leases.push(Node {
                        path: o.lease,
                        identity: identity(&lease_path)?,
                        entry: None,
                    });
                    self.save(&l, &gate)?;
                    drop(lease);
                    // The explicit retirement queue survives interruption at either side
                    // of unlink. Its size participates in admission capacity.
                    if nodes
                        < self
                            .round_node_limit
                            .get()
                            .unwrap_or(self.policy.max_nodes_per_round)
                    {
                        nodes += 1;
                        crate::artifact_disposal::dispose_entry(
                            &self.directory,
                            &l.retired_leases.last().ok_or("retirement pending")?.path,
                            &l.retired_leases.last().unwrap().identity,
                            || self.stable(gate),
                        )?;
                        l.retired_leases.pop();
                        self.save(&l, &gate)?;
                    }
                }
                Ok(false) => protected.push(
                    json!({"id":id,"reason":"bounded partial disposal; resumes on ordinary entry"}),
                ),
                Err(error) => protected.push(json!({"id":id,"reason":error})),
            }
        }
        let disposal_finished_micros = began.elapsed().as_micros() as u64;
        self.save(&l, &gate)?;
        let saved_micros = began.elapsed().as_micros() as u64;
        let result = json!({"nodes":nodes,"metadata_inventory_entries":count,"accounting_errors":accounting_errors,"metadata_graph_edges":l.outputs.iter().map(|o|o.references.len()).sum::<usize>(),"removed_logical_bytes":bytes,"verified_bytes":verified_bytes,"protected":protected,"disposed":disposed});
        // Emit after bounded work: sink IO must not consume its disposal window.
        // Every checkpoint uses the same owning round's start, including gates.
        tracing::debug!(
            event_id = "retention.round.component",
            host = %self.root.display(),
            entered_micros,
            loaded_micros,
            prepared_micros,
            disposal_finished_micros,
            saved_micros,
            outputs = count,
            nodes,
            removed_logical_bytes = bytes,
            max_millis_per_round = self.policy.max_millis_per_round,
            "bounded retention component returned"
        );
        Ok(result)
    }

    fn recover_creation(
        &self,
        output: &mut Output,
        gate: &Gate,
        owner: &Lease,
    ) -> Result<(), String> {
        let creation = output.creation.clone().ok_or("creation intent missing")?;
        let target = no_symlink_parents(&self.root, &output.path)?;
        if identity(target.parent().ok_or("output parent")?)? != creation.parent_identity {
            return Err("creation parent identity changed; preserve output".into());
        }
        self.stable(gate)?;
        owner.stable()?;
        match fs::symlink_metadata(&target) {
            Ok(_) if output.identity.is_empty() || identity(&target)? != output.identity => {
                return Err("creation destination identity changed; preserve replacement".into());
            }
            Ok(_) => (),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                // Only this registered empty staging slot is recoverable before
                // inode attachment. Content writes cannot precede attachment.
                let staged = self.directory.join(&creation.staged);
                match fs::symlink_metadata(&staged) {
                    Ok(m) => {
                        let empty = if output.tree && m.is_dir() {
                            fs::read_dir(&staged)
                                .map_err(|e| e.to_string())?
                                .next()
                                .is_none()
                        } else {
                            !output.tree && m.is_file() && m.len() == 0
                        };
                        if !empty
                            || (!output.identity.is_empty()
                                && identity(&staged)? != output.identity)
                        {
                            return Err(
                                "creation staging identity/content changed; preserve original"
                                    .into(),
                            );
                        }
                        crate::artifact_disposal::dispose_entry(
                            &self.directory,
                            &creation.staged,
                            &identity(&staged)?,
                            || {
                                self.stable(gate)?;
                                owner.stable()
                            },
                        )?;
                    }
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
                    Err(e) => return Err(e.to_string()),
                }
            }
            Err(e) => return Err(e.to_string()),
        }
        output.outcome = json!({"original":output.outcome,"publication":"interrupted-creation","completion":"not-established"});
        output.phase = "sealing".into();
        output.creation = None;
        Ok(())
    }
    pub fn acknowledge_delivery(
        &self,
        path: &str,
        digest: &str,
        artifact_id: u64,
        artifact_digest: &str,
    ) -> Result<Value, String> {
        if artifact_id == 0 || !crate::wire::is_digest(artifact_digest) {
            return Err("native artifact delivery identity missing".into());
        }
        let _original = read_guard(&self.root, path)?;
        let raw = fs::read(no_symlink_parents(&self.root, path)?).map_err(|e| e.to_string())?;
        if sha256(&raw) != digest {
            return Err("native delivery report digest differs".into());
        }
        let report: Value = decode(&raw)?;
        let request_id = report["request"]["request_id"]
            .as_str()
            .or(report["request_id"].as_str())
            .ok_or("native delivery request identity")?;
        let role = format!("native-delivery:{request_id}");
        let gate = self.addressed_gate(&[], &[path.into()], &[role.clone()], None, false, true)?;
        let mut l = self.load(&gate)?;
        let o = l
            .outputs
            .iter()
            .find(|o| o.path == path)
            .ok_or("native delivery output not enrolled")?;
        if l.roots.get(&role) != Some(&vec![o.id.clone()]) {
            return Err("native delivery root differs or already released".into());
        }
        let acknowledgement = json!({"schema":"chrono-native-delivery/v1","report":path,"report_sha256":digest,"artifact_id":artifact_id,"artifact_digest":artifact_digest,"original_outcome":o.outcome,"effects":"delivery-root-release-only","completion":"not-established"});
        l.roots.remove(&role);
        l.summaries.push(acknowledgement.clone());
        let excess = l.summaries.len().saturating_sub(self.policy.max_summaries);
        l.summaries.drain(..excess);
        self.save(&l, &gate)?;
        Ok(acknowledgement)
    }
    /// Actual consumers use a shared capability while reading an original.
    pub fn consume(&self, id: &str) -> Result<Lease, String> {
        let gate = self.member_gate(&[id.into()], &[])?;
        let l = self.load(&gate)?;
        let o = l
            .outputs
            .iter()
            .find(|o| o.id == id && o.phase != "disposing")
            .ok_or("original evidence unavailable or disposed")?;
        o.admit(now()?)?;
        let lease = Lease::acquire(
            &self.directory.join(&o.lease),
            Some(&o.lease_id),
            false,
            false,
            None,
        )?
        .ok_or("original evidence disposal busy")?;
        self.stable(&gate)?;
        drop(gate);
        self.remember_input(&lease, id)?;
        Ok(lease)
    }
}
#[cfg(not(verus_keep_ghost))]
fn domain_recovery_rooted(ledger: &Ledger, output: &Output) -> bool {
    let role = output.outcome["recovery_role"].as_str();
    crate::verified_release::domain_recovery(
        role.is_some(),
        role.is_some_and(|role| {
            ledger
                .roots
                .get(role)
                .is_some_and(|ids| ids.contains(&output.id))
        }),
    )
}

#[cfg(not(verus_keep_ghost))]
impl Publication {
    /// Attach the empty inode durably before publishing its exact destination.
    pub fn materialize(&self) -> Result<(), String> {
        self.materialize_for_consumer(None)
    }
    fn materialize_for_consumer(&self, consumer: Option<&str>) -> Result<(), String> {
        self.materialize_with_reference(consumer, None, None)
    }
    /// The owning domain holds its own metadata exclusion and supplies one
    /// durable reference shared by its originals. Attach before exposing bytes;
    /// that owner later narrows the reference from its published domain state.
    pub fn materialize_for_reference(&self, reference: &str) -> Result<(), String> {
        if reference.is_empty() || reference.len() > 256 {
            return Err("invalid original owner reference".into());
        }
        self.materialize_with_reference(None, Some(reference), None)
    }
    fn materialize_with_reference(
        &self,
        consumer: Option<&str>,
        reference: Option<&str>,
        snapshot: Option<&Path>,
    ) -> Result<(), String> {
        self.lease.stable()?;
        let mut roles = consumer
            .map(|c| self.inventory.consumer_role(c))
            .transpose()?
            .into_iter()
            .collect::<Vec<_>>();
        roles.extend(reference.map(str::to_owned));
        // Materializing this producer changes its own fields and the selected
        // role's membership. Existing members keep their outward dependencies.
        let gate = self.inventory.addressed_gate_scope(
            &[self.id.clone()],
            &[],
            &roles,
            None,
            false,
            true,
            true,
        )?;
        let mut l = self.inventory.load(&gate)?;
        self.materialize_excluded(&mut l, &gate, consumer, reference, snapshot)
    }
    fn materialize_excluded(
        &self,
        l: &mut Ledger,
        gate: &Gate,
        consumer: Option<&str>,
        reference: Option<&str>,
        snapshot: Option<&Path>,
    ) -> Result<(), String> {
        self.lease.stable()?;
        if let Some(reference) = reference {
            let mut ids = l.roots.get(reference).cloned().unwrap_or_default();
            if !ids.contains(&self.id) {
                ids.push(self.id.clone());
            }
            self.inventory.reference_locked(l, reference, &ids)?;
        }
        let o = l
            .outputs
            .iter_mut()
            .find(|o| o.id == self.id)
            .ok_or("creation intent missing")?;
        let creation = o.creation.clone().ok_or("output is already materialized")?;
        let target = no_symlink_parents(&self.inventory.root, &o.path)?;
        if identity(target.parent().ok_or("output parent")?)? != creation.parent_identity {
            return Err("creation parent identity changed; preserve output".into());
        }
        self.inventory.stable(gate)?;
        let staged = self.inventory.directory.join(&creation.staged);
        match fs::symlink_metadata(&target) {
            Ok(_) => {
                if o.identity.is_empty() || identity(&target)? != o.identity {
                    return Err(
                        "creation destination identity changed; preserve replacement".into(),
                    );
                }
            }
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                match fs::symlink_metadata(&staged) {
                    Ok(meta) => {
                        let empty = if o.tree && meta.is_dir() {
                            fs::read_dir(&staged)
                                .map_err(|e| e.to_string())?
                                .next()
                                .is_none()
                        } else {
                            !o.tree && meta.is_file() && meta.len() == 0
                        };
                        if !empty || (!o.identity.is_empty() && identity(&staged)? != o.identity) {
                            return Err(
                                "creation staging identity/content changed; preserve original"
                                    .into(),
                            );
                        }
                    }
                    Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                        if !o.identity.is_empty() {
                            return Err("bound creation inode missing; preserve intent".into());
                        }
                        if o.tree {
                            fs::create_dir(&staged).map_err(|e| e.to_string())?;
                        } else if let Some(copy) = snapshot {
                            // Bind the clone's own inode before making it visible.
                            crate::artifact_disposal::publish_entry(copy, &staged)?;
                        } else {
                            fs::OpenOptions::new()
                                .write(true)
                                .create_new(true)
                                .open(&staged)
                                .map_err(|e| e.to_string())?;
                        }
                    }
                    Err(error) => return Err(error.to_string()),
                }
                o.identity = identity(&staged)?;
                fs::File::open(&staged)
                    .and_then(|f| f.sync_all())
                    .map_err(|e| e.to_string())?;
                self.inventory.save(l, gate)?;
                crate::artifact_disposal::publish_entry(&staged, &target)?;
                fs::File::open(target.parent().ok_or("creation parent")?)
                    .and_then(|f| f.sync_all())
                    .map_err(|e| e.to_string())?;
            }
            Err(error) => return Err(error.to_string()),
        }
        let o = l
            .outputs
            .iter_mut()
            .find(|o| o.id == self.id)
            .ok_or("creation intent missing")?;
        if identity(&target)? != o.identity {
            return Err("created output identity changed".into());
        }
        o.creation = None;
        o.phase = "publishing".into();
        let attached = o.identity.clone();
        if let Some(consumer) = consumer {
            let role = self.inventory.consumer_role(consumer)?;
            if l.roots.contains_key(&role) {
                return Err("creation consumer role already exists".into());
            }
            self.inventory
                .reference_locked(l, &role, &[self.id.clone()])?;
        }
        self.inventory.save(l, gate)?;
        *self.identity.borrow_mut() = attached;
        Ok(())
    }
    pub(crate) fn write_destination(&self, path: &Path, length: u64) -> Result<PathBuf, String> {
        let total = self
            .written
            .get()
            .checked_add(length)
            .ok_or("output byte overflow")?;
        self.check_length(total)?;
        if self.written_nodes.get() >= self.inventory.policy.max_manifest_nodes {
            return Err("output node capacity exceeded before writing".into());
        }
        // The live publisher capability excludes disposal of its immutable
        // attachment. Other inventory admissions cannot change this output.
        self.inventory.stable(&self.lease)?;
        if self.identity.borrow().is_empty() {
            return Err("output is not materialized".into());
        }
        let physical = fs::canonicalize(path.parent().ok_or("write parent")?)
            .map_err(|e| e.to_string())?
            .join(path.file_name().ok_or("write name")?);
        let relative = physical
            .strip_prefix(&self.inventory.root)
            .map_err(|_| "write outside adopted output")?
            .to_str()
            .ok_or("write path UTF8")?;
        if relative != self.path
            && (!self.tree || !relative.starts_with(&format!("{}/", self.path)))
        {
            return Err("write outside exact output".into());
        }
        if identity(&self.inventory.root.join(&self.path))? != *self.identity.borrow() {
            return Err("publication output identity changed".into());
        }
        self.written.set(total);
        self.written_nodes.set(self.written_nodes.get() + 1);
        no_symlink_parents(&self.inventory.root, relative)
    }
    /// Reserve bounded bytes for the existing process engine, under this exact
    /// directory capability. Final sealing measures the bytes actually written.
    pub fn reserve_external_file(&self, path: &Path, limit: u64) -> Result<(), String> {
        self.write_destination(path, limit).map(|_| ())
    }
    pub fn create_directory(&self, path: &Path) -> Result<(), String> {
        match fs::symlink_metadata(path) {
            Ok(m) if m.is_dir() => return Ok(()),
            Ok(_) => return Err("fixture directory identity/type changed".into()),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
            Err(e) => return Err(e.to_string()),
        }
        self.create_directory(path.parent().ok_or("fixture directory parent")?)?;
        let path = self.write_destination(path, 0)?;
        fs::create_dir(path).map_err(|e| e.to_string())
    }
    pub fn write_file(&self, path: &Path, bytes: &[u8]) -> Result<(), String> {
        let path = self.write_destination(path, bytes.len() as u64)?;
        let mut file = fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(path)
            .map_err(|e| e.to_string())?;
        file.write_all(bytes).map_err(|e| e.to_string())?;
        file.sync_all().map_err(|e| e.to_string())
    }
    pub fn replace_file(&self, path: &Path, bytes: &[u8]) -> Result<(), String> {
        let path = self.write_destination(path, bytes.len() as u64)?;
        let mut options = fs::OpenOptions::new();
        options.write(true).create(true).truncate(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            options.custom_flags(libc::O_NOFOLLOW | libc::O_CLOEXEC);
        }
        let mut file = options.open(path).map_err(|e| e.to_string())?;
        file.write_all(bytes).map_err(|e| e.to_string())?;
        file.sync_all().map_err(|e| e.to_string())
    }
    pub fn copy_file(&self, input: &Path, destination: &Path) -> Result<(), String> {
        let mut input = fs::File::open(input).map_err(|e| e.to_string())?;
        let metadata = input.metadata().map_err(|e| e.to_string())?;
        if !metadata.is_file() {
            return Err("fixture input must be a regular file".into());
        }
        let path = self.write_destination(destination, metadata.len())?;
        let mut file = fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(path)
            .map_err(|e| e.to_string())?;
        let copied = std::io::copy(&mut (&mut input).take(metadata.len()), &mut file)
            .map_err(|e| e.to_string())?;
        let mut extra = [0];
        if copied != metadata.len() || input.read(&mut extra).map_err(|e| e.to_string())? != 0 {
            return Err("fixture input length changed during bounded copy".into());
        }
        file.set_permissions(metadata.permissions())
            .map_err(|e| e.to_string())?;
        file.sync_all().map_err(|e| e.to_string())
    }
    /// Preserve an exact executable inode while charging its directory entry
    /// and logical length to this live output before the link is created.
    pub fn hard_link_file(&self, input: &Path, destination: &Path) -> Result<(), String> {
        let metadata = fs::symlink_metadata(input).map_err(|e| e.to_string())?;
        if !metadata.is_file() {
            return Err("hard-link input must be a physical regular file".into());
        }
        let path = self.write_destination(destination, metadata.len())?;
        fs::hard_link(input, path).map_err(|e| e.to_string())
    }
    /// An adopted producer checks this reservation before writing new output bytes.
    pub fn byte_limit(&self) -> u64 {
        self.byte_limit
    }
    pub fn check_length(&self, bytes: u64) -> Result<(), String> {
        self.lease.stable()?;
        if bytes > self.byte_limit() {
            return Err("output byte capacity exceeded before writing".into());
        }
        Ok(())
    }
    pub fn id(&self) -> &str {
        &self.id
    }
    /// Transfer an explicitly named consumer before the producer capability ends.
    pub fn protect_consumer(&self, consumer: &str) -> Result<OriginalIdentity, String> {
        self.lease.stable()?;
        let original = OriginalIdentity {
            id: self.id.clone(),
            path: self.path.clone(),
            identity: self.identity.borrow().clone(),
        };
        self.inventory
            .protect_consumer(consumer, &[original.clone()])?;
        Ok(original)
    }
    /// A live producer accepts the caller's exact originals as dependencies.
    /// Its real capability protects the destination without a durable root
    /// that would otherwise survive an interrupted producer indefinitely.
    pub fn accept_consumer(&self, consumer: &Consumer) -> Result<(), String> {
        self.lease.stable()?;
        self.inventory
            .transfer_consumer_to(consumer, &self.path, Some(self))
    }
    /// Keep producer status distinct from storage status; no synthetic success on interruption.
    pub fn complete(self, outcome: Value) -> Result<(), String> {
        self.complete_mode(outcome, None, false, false, || {})
    }
    /// Record the terminal outcome and its diagnostic expiry in the same publication.
    pub fn complete_diagnostic(self, outcome: Value) -> Result<(), String> {
        self.complete_mode(outcome, None, false, true, || {})
    }
    /// Finish the caller's exact publication before a synchronous domain handoff.
    /// Persist each bounded sealing round under the original capability; do not
    /// poll maintenance, drop protection, or start a replacement publication.
    pub fn complete_sealed(self, outcome: Value) -> Result<(), String> {
        self.complete_mode(outcome, None, true, false, || {})
    }
    /// Deterministic round exhaustion for the dedicated regression consumer.
    #[cfg(feature = "retention-test")]
    #[doc(hidden)]
    pub fn complete_sealed_with_round_budget(
        self,
        outcome: Value,
        mut exhausted: impl FnMut(usize) -> bool,
    ) -> Result<(), String> {
        let keep = self.inventory.keep_seconds(&self.initial.producer);
        self.complete_rounds(
            outcome,
            keep,
            None,
            true,
            || {},
            |_, steps| exhausted(steps),
        )
    }
    /// A joined producer can release its own publication consumer after the
    /// actual caller has taken custody. Unsettled or interrupted publication
    /// uses complete and preserves the repair handoff.
    pub fn complete_releasing_consumer(self, outcome: Value, consumer: &str) -> Result<(), String> {
        self.complete_mode(outcome, Some(consumer), false, false, || {})
    }
    /// Deterministic observation at the content-IO boundary for the dedicated
    /// regression consumer; it does not change the publication method.
    #[cfg(feature = "retention-test")]
    #[doc(hidden)]
    pub fn complete_observed(self, outcome: Value, observe: impl FnOnce()) -> Result<(), String> {
        self.complete_mode(outcome, None, false, false, observe)
    }
    fn complete_mode(
        self,
        outcome: Value,
        consumer: Option<&str>,
        seal_all: bool,
        diagnostic: bool,
        observe: impl FnOnce(),
    ) -> Result<(), String> {
        let millis = self.inventory.policy.max_millis_per_round;
        let ordinary = self.inventory.keep_seconds(&self.initial.producer);
        let keep = if diagnostic {
            ordinary.max(self.inventory.policy.diagnostic_keep_seconds)
        } else {
            ordinary
        };
        self.complete_rounds(outcome, keep, consumer, seal_all, observe, |began, _| {
            began.elapsed().as_millis() >= millis as u128
        })
    }
    fn complete_rounds(
        self,
        outcome: Value,
        keep: u64,
        consumer: Option<&str>,
        seal_all: bool,
        observe: impl FnOnce(),
        exhausted: impl FnMut(Instant, usize) -> bool,
    ) -> Result<(), String> {
        // Returning a completed original hands its capability to any enclosing
        // caller before the producer closes. A nested caller may have no durable
        // root left after success, while its parent still needs its exact result.
        self.inventory.remember_output(&self.lease, &self.id)?;
        self.account_rounds(
            Some((outcome, keep)),
            consumer,
            seal_all,
            observe,
            exhausted,
        )?;
        let root = self.inventory.root.clone();
        drop(self);
        crate::maintenance_signal::announce_adopted(&root, "retention-complete");
        Ok(())
    }
    /// The same capability and manifest cursor account either a real completion
    /// or recovery measurement. Only a real completion may release publication.
    fn account_rounds(
        &self,
        completion: Option<(Value, u64)>,
        consumer: Option<&str>,
        seal_all: bool,
        observe: impl FnOnce(),
        mut exhausted: impl FnMut(Instant, usize) -> bool,
    ) -> Result<(u64, usize), String> {
        let (outcome, retention) = completion.unzip();
        let completing = outcome.is_some();
        if serde_json::to_vec(&outcome)
            .map_err(|e| e.to_string())?
            .len()
            > 16384
        {
            return Err("output outcome metadata bound".into());
        }
        self.lease.stable()?;
        // Reservation already returned this producer's exact declaration. Its
        // live capability excludes recovery/accounting of these owned fields;
        // only graph owners may change references before the final merge.
        let mut owned = self.initial.as_ref().clone();
        owned.identity = self.identity.borrow().clone();
        // The producer's exact capability excludes accounting/disposal of this
        // output. Hashing and tree sealing need no enrollment-wide exclusion.
        // Reference owners may update their own edges while these IOs proceed.
        observe();
        let o = &mut owned;
        let path = no_symlink_parents(&self.inventory.root, &o.path)?;
        if identity(&path)? != o.identity {
            return Err("publication output identity changed".into());
        }
        if !o.tree {
            let (digest, length) = crate::file_identity(&path)?;
            o.sha256 = Some(digest);
            o.length = Some(length);
        }
        o.creation = None;
        if let Some(outcome) = outcome {
            o.outcome = outcome;
            o.phase = "sealing".into();
        }
        let mut total_steps = 0;
        loop {
            let o = &mut owned;
            let began = Instant::now();
            let mut steps = 0;
            let mut accounting_error = None;
            while !o.manifest.sealed
                && total_steps < self.inventory.policy.max_manifest_nodes.saturating_mul(4)
                && (!exhausted(began, steps) || (seal_all && steps == 0))
            {
                steps += 1;
                total_steps += 1;
                if let Err(error) = o.manifest.step(
                    &self.inventory.root,
                    &o.path,
                    self.inventory.policy.max_manifest_nodes,
                ) {
                    accounting_error = Some(error.into_message());
                    break;
                }
            }
            let sealed = o.manifest.sealed;
            let measured = (o.manifest.bytes, o.manifest.entries.len());
            if accounting_releases(completing, sealed) {
                o.reserved_bytes = measured.0;
                o.phase = "released".into();
            }
            if let Some(keep) = retention {
                o.expires = o.bound_expiry(now()?.saturating_add(keep));
            } else if sealed && measured.0 <= self.byte_limit() {
                // The caller can still write its domain result. Persist a fresh
                // cursor so the eventual completion must account those bytes too.
                o.manifest = Manifest::default();
                o.phase = "publishing".into();
            }
            self.lease.stable()?;
            let roles = consumer
                .map(|c| self.inventory.consumer_role(c))
                .transpose()?
                .into_iter()
                .collect::<Vec<_>>();
            let gate = self.inventory.addressed_gate_scope(
                &[self.id.clone()],
                &[],
                &roles,
                None,
                false,
                true,
                true,
            )?;
            let mut l = self.inventory.load(&gate)?;
            let current = l
                .outputs
                .iter_mut()
                .find(|o| o.id == self.id)
                .ok_or("publication disappeared while sealing")?;
            if current.path != owned.path
                || current.identity != owned.identity
                || current.lease != owned.lease
                || current.lease_id != owned.lease_id
                || current.lifetime != owned.lifetime
                || current.phase == "disposing"
            {
                return Err("publication binding changed while sealing; preserve originals".into());
            }
            // Keep graph changes made since the original observation. Only this
            // producer owns the outcome, content accounting and completion fields.
            owned.references = current.references.clone();
            owned.observed_return = current.observed_return.clone();
            *current = owned.clone().into();
            let o = l.outputs.iter().find(|o| o.id == self.id).unwrap();
            if let Some(consumer) = consumer.filter(|_| accounting_error.is_none()) {
                // Release only after all original accounting succeeded; any earlier error
                // preserves the root and original partial producer outcome.
                if o.manifest.bytes > self.byte_limit() {
                    self.inventory.save(&l, &gate)?;
                    return Err("output byte capacity exceeded; consumer original preserved".into());
                }
                let role = self.inventory.consumer_role(consumer)?;
                if l.roots.get(&role) != Some(&vec![self.id.clone()]) {
                    return Err("producer consumer root differs".into());
                }
                self.inventory.reference_locked(&mut l, &role, &[])?;
            }
            self.inventory.save(&l, &gate)?;
            if let Some(error) = accounting_error {
                return Err(error);
            }
            if measured.0 > self.byte_limit() {
                return Err(
                "output byte capacity exceeded; original accounted and preserved until released"
                    .into(),
            );
            }
            if sealed || !seal_all {
                return Ok(measured);
            }
            if steps == 0
                || total_steps >= self.inventory.policy.max_manifest_nodes.saturating_mul(4)
            {
                return Err(
                    "publication sealing incomplete; preserve original and resume same attempt"
                        .into(),
                );
            }
            // Drop addressed metadata exclusion before the next content-IO round.
            // The producer capability and persisted manifest cursor remain unchanged.
        }
    }
}
/// Enroll a real producer output in the adopted owner, recovering prior released work first.
#[cfg(not(verus_keep_ghost))]
pub fn begin_adopted(
    root: &Path,
    producer: &str,
    path: &Path,
    outcome: Value,
) -> Result<Option<Publication>, String> {
    let Some(inventory) = Inventory::adopted(root)? else {
        return Ok(None);
    };
    let physical_path = fs::canonicalize(path).map_err(|e| e.to_string())?;
    let relative = physical_path
        .strip_prefix(&inventory.root)
        .map_err(|_| "output is outside adopted host")?
        .to_str()
        .ok_or("output UTF8")?;
    if !inventory.accepts(producer, relative) {
        return Ok(None);
    }
    let roots = if producer == "lifecycle-original" {
        vec![format!("recovery:{relative}")]
    } else {
        Vec::new()
    };
    inventory
        .begin_rooted(producer, relative, outcome, &roots)
        .map(Some)
}
/// Create only after admission and a recoverable owner intent. Unadopted hosts
/// keep their existing output semantics, without enrolling unknown paths.
#[cfg(not(verus_keep_ghost))]
pub fn create_adopted(
    root: &Path,
    producer: &str,
    path: &Path,
    tree: bool,
    outcome: Value,
) -> Result<Option<Publication>, String> {
    create_adopted_with_limit(root, producer, path, tree, outcome, None)
}
/// The producer declares a finite reservation within the host ceiling. Unknown
/// external writers keep the default ceiling; this is not a physical quota.
#[cfg(not(verus_keep_ghost))]
pub fn create_adopted_with_limit(
    root: &Path,
    producer: &str,
    path: &Path,
    tree: bool,
    outcome: Value,
    byte_limit: Option<u64>,
) -> Result<Option<Publication>, String> {
    create_with_consumer(root, producer, path, tree, outcome, byte_limit, None)
}
/// Bind an actual consumer in the existing durable publication, before any
/// content write. The producer supplies the role prefix; the owner mints its
/// independent output identity. No extra inventory transaction is required.
#[cfg(not(verus_keep_ghost))]
pub fn create_adopted_for_consumer(
    root: &Path,
    producer: &str,
    path: &Path,
    tree: bool,
    outcome: Value,
    byte_limit: Option<u64>,
    consumer_prefix: &str,
) -> Result<Option<Publication>, String> {
    if consumer_prefix.trim().is_empty() || consumer_prefix.len() > 210 {
        return Err("invalid bounded creation consumer prefix".into());
    }
    create_with_consumer(
        root,
        producer,
        path,
        tree,
        outcome,
        byte_limit,
        Some(consumer_prefix),
    )
}
#[cfg(not(verus_keep_ghost))]
fn create_with_consumer(
    root: &Path,
    producer: &str,
    path: &Path,
    tree: bool,
    outcome: Value,
    byte_limit: Option<u64>,
    consumer_prefix: Option<&str>,
) -> Result<Option<Publication>, String> {
    let canonical_root = fs::canonicalize(root).map_err(|e| e.to_string())?;
    let physical_path = fs::canonicalize(path.parent().ok_or("output parent")?)
        .map_err(|e| e.to_string())?
        .join(path.file_name().ok_or("output name")?);
    let relative = physical_path
        .strip_prefix(&canonical_root)
        .map_err(|_| "output outside adopted host")?
        .to_str()
        .ok_or("output path UTF8")?;
    crate::relative_path(relative)?;
    if let Some(inventory) = Inventory::adopted(root)? {
        if inventory.accepts(producer, relative) {
            let roots = if producer == "lifecycle-original" {
                vec![format!("recovery:{relative}")]
            } else {
                vec![]
            };
            let (publication, gate, ledger) = inventory.reserve_excluded(
                producer,
                relative,
                outcome,
                &roots,
                Some(NewOutput::Original { tree }),
                byte_limit,
            )?;
            let consumer = consumer_prefix.map(|prefix| format!("{prefix}:{}", publication.id()));
            drop((gate, ledger));
            publication.materialize_for_consumer(consumer.as_deref())?;
            return Ok(Some(publication));
        }
    }
    if tree {
        fs::create_dir(path).map_err(|e| e.to_string())?;
    } else {
        fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(path)
            .map_err(|e| e.to_string())?;
    }
    Ok(None)
}
/// Choose an address without creating it; creation belongs to the same publisher.
#[cfg(not(verus_keep_ghost))]
pub fn unique_path(directory: &Path, prefix: &str, suffix: &str) -> Result<PathBuf, String> {
    static SEQUENCE: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    if prefix.contains('/') || suffix.contains('/') {
        return Err("output address prefix/suffix".into());
    }
    let time = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_err(|e| e.to_string())?
        .as_nanos();
    let directory = fs::canonicalize(directory).map_err(|e| e.to_string())?;
    Ok(directory.join(format!(
        "{prefix}{}-{time}-{}{suffix}",
        std::process::id(),
        SEQUENCE.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    )))
}
#[cfg(not(verus_keep_ghost))]
pub fn copy_adopted(
    publication: Option<&Publication>,
    input: &Path,
    output: &Path,
) -> Result<(), String> {
    if let Some(publication) = publication {
        publication.copy_file(input, output)
    } else {
        fs::copy(input, output)
            .map(|_| ())
            .map_err(|e| e.to_string())
    }
}
#[cfg(not(verus_keep_ghost))]
pub fn write_adopted(
    publication: Option<&Publication>,
    output: &Path,
    bytes: &[u8],
) -> Result<(), String> {
    if let Some(publication) = publication {
        publication.write_file(output, bytes)
    } else {
        fs::write(output, bytes).map_err(|e| e.to_string())
    }
}
#[cfg(not(verus_keep_ghost))]
pub fn directory_adopted(publication: Option<&Publication>, output: &Path) -> Result<(), String> {
    if let Some(publication) = publication {
        publication.create_directory(output)
    } else {
        fs::create_dir_all(output).map_err(|e| e.to_string())
    }
}
/// A registered reader protects an enrolled original. Unknown legacy evidence retains old semantics.
#[cfg(not(verus_keep_ghost))]
pub fn read_guard(root: &Path, path: &str) -> Result<Option<Lease>, String> {
    read_guard_for(root, path, None, &mut |_| {})
}

/// Only a finished producer tree can supply portable originals. A reader of
/// the member takes the owning tree's capability before checking its bytes.
#[cfg(not(verus_keep_ghost))]
pub(super) fn completed_member_identity(
    root: &Path,
    path: &str,
) -> Result<Option<(String, u64)>, String> {
    let Some(inventory) = Inventory::adopted(root)? else {
        return Ok(None);
    };
    let gate = inventory.member_gate(&[], &[path.into()])?;
    let ledger = inventory.load(&gate)?;
    let Some(tree) = ledger
        .outputs
        .iter()
        .find(|output| output.tree && path.starts_with(&format!("{}/", output.path)))
    else {
        return Ok(None);
    };
    if tree.phase == "disposing" {
        return Err("collected original disposal has started".into());
    }
    // Completion persists the producer's outcome before any remaining bounded
    // manifest accounting. Interrupted publications still have phase publishing.
    if !matches!(tree.phase.as_str(), "sealing" | "released") {
        return Ok(None);
    }
    tree.admit(now()?)?;
    let lease = Lease::acquire(
        &inventory.directory.join(&tree.lease),
        Some(&tree.lease_id),
        false,
        false,
        None,
    )?
    .ok_or("collected original has an exclusive consumer")?;
    inventory.stable(&gate)?;
    drop(gate);
    inventory.remember_input(&lease, &tree.id)?;
    if identity(&no_symlink_parents(root, &tree.path)?)? != tree.identity {
        return Err("collected tree identity changed".into());
    }
    let member = manifest::observe(root, path)?;
    if member.directory {
        return Err("collected original must be a regular file".into());
    }
    if tree.manifest.sealed {
        let entry = tree
            .manifest
            .entries
            .iter()
            .find(|entry| entry.path == path)
            .ok_or("collected original missing from sealed tree")?;
        Manifest::validate(entry, root)?;
    }
    let actual = crate::file_identity(&no_symlink_parents(root, path)?)?;
    Manifest::validate(&member, root)?;
    Ok(Some(actual))
}

/// An existing domain owner may finish transferring its already protected,
/// sealed originals after a missed deadline. This never admits a new consumer
/// or adds the old original to an invocation's report dependencies.
#[cfg(not(verus_keep_ghost))]
pub fn consumer_read_guard(
    root: &Path,
    path: &str,
    consumer: &str,
) -> Result<Option<Lease>, String> {
    read_guard_for(root, path, Some(consumer), &mut |_| {})
}

#[cfg(feature = "retention-test")]
#[doc(hidden)]
#[cfg(not(verus_keep_ghost))]
pub fn consumer_read_observed(
    root: &Path,
    path: &str,
    consumer: &str,
    mut observe: impl FnMut(&str),
) -> Result<Option<Lease>, String> {
    read_guard_for(root, path, Some(consumer), &mut observe)
}

#[cfg(not(verus_keep_ghost))]
fn read_guard_for(
    root: &Path,
    path: &str,
    consumer: Option<&str>,
    observe: &mut dyn FnMut(&str),
) -> Result<Option<Lease>, String> {
    let Some(inventory) = Inventory::adopted(root)? else {
        return Ok(None);
    };
    let gate = inventory.member_gate(&[], &[path.into()])?;
    let l = inventory.load(&gate)?;
    let found = l
        .outputs
        .iter()
        .find(|o| o.path == path || (o.tree && path.starts_with(&format!("{}/", o.path))));
    let Some(o) = found else { return Ok(None) };
    if o.phase == "disposing" {
        return Err("original evidence unavailable: disposal has started".into());
    }
    let observed = now()?;
    if let Some(consumer) = consumer.filter(|_| {
        o.lifetime.as_ref().is_some_and(|window| {
            window.created_at.is_some_and(|created| created <= observed)
                && window.deadline <= observed
        })
    }) {
        drop(gate);
        return inventory
            .partition_consumer_read(consumer, o, observe)
            .map(Some);
    }
    o.admit(observed)?;
    let lease = Lease::acquire(
        &inventory.directory.join(&o.lease),
        Some(&o.lease_id),
        false,
        false,
        None,
    )?
    .ok_or("original evidence disposal busy")?;
    inventory.stable(&gate)?;
    drop(gate);
    inventory.remember_input(&lease, &o.id)?;
    Ok(Some(lease))
}

/// The transport supplies exactly this many bytes; the existing reservation owns all writes.
#[cfg(not(verus_keep_ghost))]
pub(super) fn publish_streamed_original(
    root: &Path,
    producer: &str,
    path: &str,
    digest: &str,
    length: u64,
    outcome: Value,
    source: &mut impl Read,
) -> Result<bool, String> {
    publish_owned_with(
        root,
        producer,
        path,
        length,
        digest,
        outcome,
        |file| {
            let (actual, received) = crate::copy_hashed(source, file)?;
            if actual != digest || received != length {
                return Err("original input changed during bounded publication".into());
            }
            Ok(())
        },
        None,
        false,
        None,
    )
}

/// Publish a newly addressed original under its opted-in natural producer.
/// Existing unenrolled originals are verified and reused but require explicit legacy migration.
#[cfg(not(verus_keep_ghost))]
pub fn publish_owned_original(
    root: &Path,
    producer: &str,
    path: &str,
    bytes: &[u8],
    outcome: Value,
) -> Result<bool, String> {
    publish_owned_with(
        root,
        producer,
        path,
        bytes.len() as u64,
        &sha256(bytes),
        outcome,
        |file| file.write_all(bytes).map_err(|e| e.to_string()),
        None,
        false,
        None,
    )
}

#[cfg(feature = "retention-test")]
#[doc(hidden)]
#[cfg(not(verus_keep_ghost))]
pub fn publish_owned_observed(
    root: &Path,
    producer: &str,
    path: &str,
    bytes: &[u8],
    outcome: Value,
    observe: impl FnOnce(),
) -> Result<bool, String> {
    publish_owned_with(
        root,
        producer,
        path,
        bytes.len() as u64,
        &sha256(bytes),
        outcome,
        |file| {
            observe();
            file.write_all(bytes).map_err(|e| e.to_string())
        },
        None,
        false,
        None,
    )
}

#[cfg(not(verus_keep_ghost))]
fn clone_unavailable(error: &std::io::Error) -> bool {
    matches!(
        error.raw_os_error(),
        Some(libc::EXDEV | libc::ENOTSUP | libc::ENOSYS | libc::ENOTTY)
    ) || error.raw_os_error() == Some(libc::EOPNOTSUPP)
        || (cfg!(target_os = "linux") && error.raw_os_error() == Some(libc::EINVAL))
}

#[cfg(all(not(verus_keep_ghost), target_os = "macos"))]
fn clone_into(source: &fs::File, directory: &Path) -> std::io::Result<fs::File> {
    use std::os::{fd::AsRawFd, unix::fs::PermissionsExt};
    const CLONE_NOOWNERCOPY: u32 = 0x0002; // Darwin sys/clonefile.h
    let parent = fs::File::open(directory)?;
    // SAFETY: both descriptors are held open and the new name is a constant
    // relative to the private stage. Do not inherit ownership or the source ACL.
    let rc = unsafe {
        libc::fclonefileat(
            source.as_raw_fd(),
            parent.as_raw_fd(),
            c"bytes".as_ptr(),
            CLONE_NOOWNERCOPY,
        )
    };
    if rc != 0 {
        return Err(std::io::Error::last_os_error());
    }
    let file = fs::File::open(directory.join("bytes"))?;
    file.set_permissions(fs::Permissions::from_mode(0o600))?;
    // clonefile also copies extended attributes. Snapshots contain only data.
    let fd = file.as_raw_fd();
    // SAFETY: a zero-sized request returns the required size.
    let size = unsafe { libc::flistxattr(fd, std::ptr::null_mut(), 0, 0) };
    if size < 0 {
        return Err(std::io::Error::last_os_error());
    }
    if size > 0 {
        let mut attrs = vec![0u8; size as usize];
        // SAFETY: the buffer is writable up to the length passed.
        let count = unsafe { libc::flistxattr(fd, attrs.as_mut_ptr().cast(), attrs.len(), 0) };
        if count < 0 {
            return Err(std::io::Error::last_os_error());
        }
        for key in attrs[..count as usize].split_inclusive(|b| *b == 0) {
            let name = std::ffi::CStr::from_bytes_with_nul(key).map_err(std::io::Error::other)?;
            // SAFETY: name is NUL-terminated, and fd belongs to the clone only.
            if unsafe { libc::fremovexattr(fd, name.as_ptr(), 0) } != 0 {
                return Err(std::io::Error::last_os_error());
            }
        }
    }
    Ok(file)
}

#[cfg(all(not(verus_keep_ghost), target_os = "linux"))]
use self::reflink_into as clone_into;
#[cfg(all(not(verus_keep_ghost), target_os = "linux"))]
fn reflink_into(source: &fs::File, directory: &Path) -> std::io::Result<fs::File> {
    use std::os::{fd::AsRawFd, unix::fs::OpenOptionsExt};
    let file = fs::OpenOptions::new()
        .create_new(true)
        .read(true)
        .write(true)
        .mode(0o600)
        .open(directory.join("bytes"))?;
    // SAFETY: FICLONE takes two open file descriptors, no pointer arguments.
    if unsafe { libc::ioctl(file.as_raw_fd(), libc::FICLONE, source.as_raw_fd()) } != 0 {
        return Err(std::io::Error::last_os_error());
    }
    Ok(file)
}

#[cfg(not(verus_keep_ghost))]
fn stage_snapshot(
    source: &fs::File,
    parent: &Path,
    length: u64,
    digest: &str,
) -> Result<Option<tempfile::TempDir>, String> {
    use std::os::unix::fs::PermissionsExt;
    let dir = tempfile::Builder::new()
        .prefix("retained-input-")
        .permissions(fs::Permissions::from_mode(0o700))
        .tempdir_in(parent)
        .map_err(|e| e.to_string())?;
    let copy = match clone_into(source, dir.path()) {
        Ok(f) => f,
        Err(e) if clone_unavailable(&e) => return Ok(None),
        Err(e) => return Err(format!("clone retained input: {e}")),
    };
    if copy.metadata().map_err(|e| e.to_string())?.len() != length
        || crate::copy_hashed(copy, std::io::sink())? != (digest.to_owned(), length)
    {
        return Err("original input changed during bounded publication".into());
    }
    Ok(Some(dir))
}

// Reserve on the actual destination. An allocation owned by this file is
// visible to other writers on the volume without a process-local counter.
#[cfg(not(verus_keep_ghost))]
fn reserve_payload(file: &fs::File, length: u64) -> Result<(), String> {
    use std::os::fd::AsRawFd;
    if length == 0 {
        return Ok(());
    }
    let size =
        i64::try_from(length).map_err(|_| "original length exceeds filesystem offset range")?;
    #[cfg(feature = "retention-test")]
    if let Some(error) = RESERVATION_ERROR.take() {
        return Err(format!(
            "reserve {length} bytes for retained original: {error}"
        ));
    }
    #[cfg(target_os = "macos")]
    let result = {
        let mut request = libc::fstore_t {
            fst_flags: libc::F_ALLOCATEALL,
            fst_posmode: libc::F_PEOFPOSMODE,
            fst_offset: 0,
            fst_length: size,
            fst_bytesalloc: 0,
        };
        // SAFETY: the descriptor and the writable fstore live through fcntl.
        unsafe { libc::fcntl(file.as_raw_fd(), libc::F_PREALLOCATE, &mut request) }
    };
    #[cfg(target_os = "linux")]
    // SAFETY: this descriptor is open and the checked range starts at zero.
    let result = unsafe { libc::fallocate(file.as_raw_fd(), libc::FALLOC_FL_KEEP_SIZE, 0, size) };
    if result != 0 {
        let e = std::io::Error::last_os_error();
        return Err(format!("reserve {length} bytes for retained original: {e}"));
    }
    Ok(())
}

#[cfg(all(feature = "retention-test", not(verus_keep_ghost)))]
::std::thread_local! {
    static RESERVATION_ERROR: Cell<Option<std::io::Error>> = const { Cell::new(None) };
}

#[doc(hidden)]
#[cfg(all(feature = "retention-test", not(verus_keep_ghost)))]
pub fn fail_next_reservation(error: std::io::Error) {
    RESERVATION_ERROR.set(Some(error));
}

#[cfg(not(verus_keep_ghost))]
fn publish_owned_with(
    root: &Path,
    producer: &str,
    path: &str,
    length: u64,
    digest: &str,
    outcome: Value,
    write_content: impl FnOnce(&mut fs::File) -> Result<(), String>,
    consumer: Option<(&str, bool)>,
    create_parent: bool,
    input: Option<&Path>,
) -> Result<bool, String> {
    let began = Instant::now();
    let Some(inventory) = Inventory::adopted(root)? else {
        return Ok(false);
    };
    if !inventory.accepts(producer, path) {
        return Ok(false);
    }
    if length > inventory.policy.max_output_bytes {
        return Err("output byte capacity exceeded before writing".into());
    }
    tracing::debug!(
        event_id = "retention.original.adopted",
        producer,
        path,
        elapsed_seconds = began.elapsed().as_secs_f64(),
        "original publication policy admission returned"
    );
    let _writer = inventory.address_gate("writer", path)?;
    tracing::debug!(
        event_id = "retention.original.writer_acquired",
        producer,
        path,
        elapsed_seconds = began.elapsed().as_secs_f64(),
        "original publication writer acquisition returned"
    );
    let target = no_symlink_parents(root, path)?;
    let parent = target.parent().ok_or("original parent")?;
    if create_parent {
        fs::create_dir_all(parent).map_err(|e| e.to_string())?;
    } else if !fs::symlink_metadata(parent)
        .map_err(|e| e.to_string())?
        .is_dir()
    {
        return Err("original parent must be an existing physical directory".into());
    }
    match fs::symlink_metadata(&target) {
        Ok(_) => {
            let _input = read_guard(root, path)?;
            if crate::file_identity(&target)? != (digest.to_owned(), length) {
                return Err("addressed original bytes mismatch".into());
            }
            if let Some(id) = inventory.validate_original_reuse(path)? {
                if let Some((prefix, _)) = consumer {
                    inventory.protect_path_consumer(&format!("{prefix}:{id}"), path)?;
                }
            }
            // Reuse leaves the first immutable operation outcome intact.
            tracing::debug!(
                event_id = "retention.original.reused",
                producer,
                path,
                elapsed_seconds = began.elapsed().as_secs_f64(),
                "existing original qualification returned"
            );
            return Ok(true);
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
        Err(e) => return Err(e.to_string()),
    }
    let snapshot = if let Some(input) = input {
        let source = fs::File::open(input).map_err(|e| e.to_string())?;
        let metadata = source.metadata().map_err(|e| e.to_string())?;
        if !metadata.is_file() || metadata.len() != length {
            return Err("original input must be regular and match declared length".into());
        }
        stage_snapshot(&source, parent, length, digest)?
    } else {
        None
    };
    let publication = inventory.plan(
        producer,
        path,
        false,
        json!({"publication":"started","outcome":"not-established"}),
    )?;
    tracing::debug!(
        event_id = "retention.original.reserved",
        producer,
        path,
        elapsed_seconds = began.elapsed().as_secs_f64(),
        "original publication reservation returned"
    );
    let role =
        consumer.map(|(prefix, release)| (format!("{prefix}:{}", publication.id()), release));
    let prepared = snapshot.as_ref().map(|dir| dir.path().join("bytes"));
    publication.materialize_with_reference(
        role.as_ref().map(|(role, _)| role.as_str()),
        None,
        prepared.as_deref(),
    )?;
    tracing::debug!(
        event_id = "retention.original.materialized",
        producer,
        path,
        elapsed_seconds = began.elapsed().as_secs_f64(),
        "original publication materialization returned"
    );
    publication.check_length(length)?;
    let mut file = fs::OpenOptions::new()
        .write(true)
        .open(&target)
        .map_err(|e| e.to_string())?;
    if snapshot.is_none() {
        reserve_payload(&file, length)?;
        write_content(&mut file)?;
    }
    file.sync_all().map_err(|e| e.to_string())?;
    tracing::debug!(
        event_id = "retention.original.content_synced",
        producer,
        path,
        elapsed_seconds = began.elapsed().as_secs_f64(),
        "original publication content synchronization returned"
    );
    match role {
        Some((role, true)) => publication.complete_releasing_consumer(outcome, &role)?,
        _ => publication.complete(outcome)?,
    }
    tracing::debug!(
        event_id = "retention.original.completion_returned",
        producer,
        path,
        elapsed_seconds = began.elapsed().as_secs_f64(),
        "original publication completion method returned"
    );
    Ok(true)
}

/// The final report keeps its publication role until the actual fixed-slot
/// settlement transfers its closure to the current report. A settled failure
/// then has a finite diagnostic window rather than an invented permanent reader.
#[cfg(not(verus_keep_ghost))]
pub fn publish_final_original(
    root: &Path,
    producer: &str,
    path: &str,
    bytes: &[u8],
    outcome: Value,
    succeeded: bool,
) -> Result<bool, String> {
    publish_owned_with(
        root,
        producer,
        path,
        bytes.len() as u64,
        &sha256(bytes),
        outcome,
        |file| file.write_all(bytes).map_err(|e| e.to_string()),
        Some((
            if succeeded {
                "publication-recheck"
            } else {
                "report-recheck"
            },
            false,
        )),
        true,
        None,
    )
}
/// Inputs of an unfinished report stay rooted until the actual fixed-slot
/// publisher hands their closure to a final original. Interruption is not release.
#[cfg(not(verus_keep_ghost))]
pub fn publish_pending_original(
    root: &Path,
    producer: &str,
    path: &str,
    bytes: &[u8],
    outcome: Value,
) -> Result<bool, String> {
    publish_owned_with(
        root,
        producer,
        path,
        bytes.len() as u64,
        &sha256(bytes),
        outcome,
        |file| file.write_all(bytes).map_err(|e| e.to_string()),
        Some(("publication-recheck", false)),
        true,
        None,
    )
}

/// Streaming equivalent for the actual retained-blob publisher.
#[cfg(not(verus_keep_ghost))]
pub fn publish_pending_file(
    root: &Path,
    producer: &str,
    path: &str,
    input: &Path,
    digest: &str,
    length: u64,
    outcome: Value,
) -> Result<bool, String> {
    publish_original_file(
        root,
        producer,
        path,
        input,
        digest,
        length,
        outcome,
        Some(("publication-recheck", false)),
    )
}

/// Streaming publication whose actual caller keeps the returned input scope.
/// No unfinished-report role is invented for an independent input export.
#[cfg(not(verus_keep_ghost))]
pub fn publish_owned_file(
    root: &Path,
    producer: &str,
    path: &str,
    input: &Path,
    digest: &str,
    length: u64,
    outcome: Value,
) -> Result<bool, String> {
    publish_original_file(root, producer, path, input, digest, length, outcome, None)
}

#[cfg(not(verus_keep_ghost))]
fn publish_original_file(
    root: &Path,
    producer: &str,
    path: &str,
    input: &Path,
    digest: &str,
    length: u64,
    outcome: Value,
    consumer: Option<(&str, bool)>,
) -> Result<bool, String> {
    publish_owned_with(
        root,
        producer,
        path,
        length,
        digest,
        outcome,
        |file| {
            let mut source = fs::File::open(input).map_err(|e| e.to_string())?;
            if !source.metadata().map_err(|e| e.to_string())?.is_file() {
                return Err("original input must be regular".into());
            }
            let observed = crate::copy_hashed((&mut source).take(length), file)?;
            let mut extra = [0];
            if observed != (digest.to_owned(), length)
                || source.read(&mut extra).map_err(|e| e.to_string())? != 0
            {
                return Err("original input changed during bounded publication".into());
            }
            Ok(())
        },
        consumer,
        true,
        Some(input),
    )
}

/// Commit exact report edges and the current fixed report slot before publishing its pointer.
/// Pending native delivery is a distinct explicit root; only its owner may acknowledge/release it.
#[cfg(not(verus_keep_ghost))]
pub fn reference_report(
    root: &Path,
    slot: &str,
    original: &str,
    originals: &[String],
    pending_native: Option<&str>,
) -> Result<Option<Lease>, String> {
    let publisher = report_slot(root, slot)?;
    reference_report_held(root, slot, original, originals, pending_native)?;
    Ok(publisher)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn report_slot(root: &Path, slot: &str) -> Result<Option<Lease>, String> {
    crate::relative_path(slot)?;
    Inventory::adopted(root)?
        .map(|inventory| inventory.address_gate("slot", slot))
        .transpose()
}

/// The caller holds report_slot through intent creation, publication and settlement.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn reference_report_held(
    root: &Path,
    slot: &str,
    original: &str,
    originals: &[String],
    pending_native: Option<&str>,
) -> Result<(), String> {
    let Some(inventory) = Inventory::adopted(root)? else {
        return Ok(());
    };
    inventory.dependencies_paths(original, originals)?;
    // Both old and new originals stay rooted until the fixed pointer was written.
    inventory.extend_reference_path(&current_report_role(slot), original)?;
    if let Some(identity) = pending_native {
        inventory.reference_paths(&format!("native-delivery:{identity}"), &[original.into()])?;
    }
    Ok(())
}
/// Name of the existing owner of the originals published to a fixed report slot.
#[cfg(not(verus_keep_ghost))]
pub fn current_report_role(slot: &str) -> String {
    format!("current-report:{}", sha256(slot.as_bytes()))
}

/// Release the previous fixed-slot reference only after its replacement is durably published.
#[cfg(not(verus_keep_ghost))]
pub fn settle_report(root: &Path, slot: &str, original: &str) -> Result<(), String> {
    if let Some(inventory) = Inventory::adopted(root)? {
        let role = current_report_role(slot);
        inventory.reference_paths(&role, &[original.into()])?;
        let gate = inventory.addressed_gate(&[], &[original.into()], &[], None, false, true)?;
        let ledger = inventory.load(&gate)?;
        let outputs = ledger.outputs;
        drop(gate);
        for output in outputs {
            let id = &output.id;
            let diagnostic = format!("consumer:report-recheck:{id}");
            if output.path == original
                && matches!(output.phase.as_str(), "released" | "sealing")
                && ledger.roots.contains_key(&diagnostic)
            {
                if output.outcome["exit_code"] != 0 {
                    inventory.retain_diagnostic_path(&output.path)?;
                }
                inventory.reference(&diagnostic, &[])?;
            }
            inventory.reference(&format!("consumer:publication-recheck:{id}"), &[])?;
        }
    }
    Ok(())
}

/// A second domain may remove a copied body/cache only when the final-original
/// owner has retired every overlapping publication. Hold only an addressed
/// removal capability across the effect; independent publication remains free.
#[cfg(not(verus_keep_ghost))]
pub struct RemovalGuard {
    inventory: Inventory,
    exclusion: Gate,
}
#[cfg(not(verus_keep_ghost))]
impl RemovalGuard {
    /// Recheck the final-original policy immediately before the other owner's effect.
    /// The declared paths exclude overlapping publications through this capability.
    pub fn stable(&self) -> Result<(), String> {
        self.inventory.stable(&self.exclusion)
    }
}
#[cfg(not(verus_keep_ghost))]
pub fn external_removal_guard(root: &Path, path: &str) -> Result<Option<RemovalGuard>, String> {
    external_removal_guards(root, &[path.to_owned()])
}
#[cfg(not(verus_keep_ghost))]
pub fn external_removal_guards(
    root: &Path,
    paths: &[String],
) -> Result<Option<RemovalGuard>, String> {
    for path in paths {
        crate::relative_path(path)?;
    }
    let Some(inventory) = Inventory::adopted(root)? else {
        return Ok(None);
    };
    let paths: Vec<_> = paths
        .iter()
        .cloned()
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    if paths.is_empty() || paths.len() > inventory.policy.max_related_outputs {
        return Err("external removal scope is empty or exceeds capacity".into());
    }
    let exclusion = inventory.external_removal_gate(&paths)?;
    inventory.stable(&exclusion)?;
    Ok(Some(RemovalGuard {
        inventory,
        exclusion,
    }))
}
