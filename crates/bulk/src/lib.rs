//! One call, one private directory. The process owner still owns status, stderr,
//! timeouts and limits. Decode the original payload only after finish succeeds.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub const FRAME: u64 = 80;
pub const MAX_BYTES: u64 = 268_435_456;

/// A small budget can carry a short inline value even when it cannot carry a receipt.
pub fn file_mode(size: u64, pipe: u64, limit: u64) -> (out: Result<bool, &'static str>)
    ensures
        out == if size > limit || size > 268435456 {
            Err::<bool,&str>("bulk payload exceeds negotiated limit")
        } else if size < 67108864 && size <= pipe {
            Ok::<bool,&str>(false)
        } else if pipe < 80 {
            Err::<bool,&str>("bulk receipt exceeds pipe limit")
        } else {
            Ok::<bool,&str>(true)
        },
{
    if size > limit || size > MAX_BYTES { Err("bulk payload exceeds negotiated limit") }
    else if size < 67_108_864 && size <= pipe { Ok(false) }
    else if pipe < FRAME { Err("bulk receipt exceeds pipe limit") }
    else { Ok(true) }
}

pub fn budget(offered: u64, local: u64) -> (n: u64)
    ensures n <= offered, n <= local, n <= 268435456,
        n == offered || n == local || n == 268435456,
{
    let n = if offered < local { offered } else { local };
    if n < MAX_BYTES { n } else { MAX_BYTES }
}

pub fn private_file(regular: bool, own: bool, links: u64, mode: u32, len: u64, limit: u64)
    -> (ok: Result<(), &'static str>)
    ensures ok.is_ok() == (regular && own && links == 1 && mode & 0o077u32 == 0 && len <= limit && len <= 268435456),
{
    if regular && own && links == 1 && mode & 0o077 == 0 && len <= limit && len <= MAX_BYTES {
        Ok(())
    } else {
        Err("invalid or oversized bulk file")
    }
}

pub fn directory_ok(absolute: bool, private: bool, owned: bool, device: u64, inode: u64,
    expected_device: u64, expected_inode: u64) -> (ok: Result<(), &'static str>)
    ensures ok.is_ok() == (absolute && private && owned && device == expected_device && inode == expected_inode),
{
    if absolute && private && owned && device == expected_device && inode == expected_inode {
        Ok(())
    } else { Err("invalid bulk directory identity") }
}

/// A file and an inline payload cannot both satisfy a single transfer.
pub fn accept(size: u64, pipe: u64, limit: u64, file: bool, matches: bool)
    -> (out: Result<(), &'static str>)
    ensures out.is_ok() == (matches && size <= limit && size <= 268435456 &&
        if file { pipe >= 80 && (size >= 67108864 || size > pipe) }
        else { size < 67108864 && size <= pipe }),
{
    match file_mode(size, pipe, limit) {
        Err(error) => Err(error),
        Ok(required) => if required == file && matches { Ok(()) }
            else { Err("bulk channel or receipt mismatch") },
    }
}

/// Never publish a file receipt after a failed write or flush.
pub fn publish<E, F, G>(file: bool, store: F, send: G) -> (out: Result<(),E>)
    where F: FnOnce() -> Result<Vec<u8>,E>, G: FnOnce(Option<Vec<u8>>) -> Result<(),E>,
    requires file ==> store.requires(()),
        !file ==> send.requires((None,)),
        forall|bytes: Vec<u8>| file && #[trigger] store.ensures((), Ok(bytes)) ==> send.requires((Some(bytes),)),
    ensures if !file { send.ensures((None,),out) } else {
        exists|saved: Result<Vec<u8>,E>| #[trigger] store.ensures((), saved) && match saved {
            Err(e) => out == Err::<(),E>(e),
            Ok(frame) => send.ensures((Some(frame),),out),
        }
    },
{
    if !file { return send(None); }
    match store() { Ok(frame) => send(Some(frame)), Err(e) => Err(e) }
}
}

#[cfg(not(verus_keep_ghost))]
pub use native::*;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::*;
    use rustix::fs::{Mode, OFlags, open, openat};
    use serde::{Deserialize, Serialize};
    use sha2::{Digest, Sha256};
    use std::{
        collections::BTreeMap,
        fs::{File, Metadata, Permissions},
        io::{Read, Write},
        os::unix::fs::{MetadataExt, PermissionsExt},
        path::PathBuf,
    };

    pub const ENV: &str = "CHRONO_BULK_V1";
    pub const RECEIPT_PREFIX: &[u8] = b"chrono-bulk-v1 ";
    const REQUEST: &str = "request";
    const RESPONSE: &str = "response";

    #[derive(Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Offer {
        operation: String,
        directory: PathBuf,
        device: u64,
        inode: u64,
        request_bytes: u64,
        request_sha256: [u8; 32],
        pipe_request: u64,
        pipe_response: u64,
        max_response: u64,
    }

    /// The sender keeps an open directory descriptor until the process terminates.
    pub struct Exchange {
        directory: tempfile::TempDir,
        handle: File,
        text: String,
        marker: Option<Vec<u8>>,
        offer: Offer,
    }

    /// The receiver never accepts a path supplied by a reply.
    pub struct Receiver {
        handle: File,
        text: String,
        offer: Offer,
        response_limit: u64,
        file: bool,
    }

    // verus-boundary 5022ca1c8823dfa1ffc98ed70c64f284fcbc13e31d890f98cf51d23f690be663 Bind operation, invocation, direction, descriptor identity, length and original bytes to a single SHA-256 frame.
    fn receipt(text: &str, name: &str, meta: &Metadata, bytes: &[u8]) -> Vec<u8> {
        let mut digest = Sha256::new();
        digest.update(text.as_bytes());
        digest.update(name.as_bytes());
        digest.update(meta.dev().to_be_bytes());
        digest.update(meta.ino().to_be_bytes());
        digest.update((bytes.len() as u64).to_be_bytes());
        digest.update(bytes);
        let hash: String = digest
            .finalize()
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect();
        format!("chrono-bulk-v1 {hash}\n").into_bytes()
    }

    // verus-boundary 72e028aa061f45227356eb4bc8de44de53e37654a175cd022e14cc356db775eb Create only a fixed child of the pinned directory and flush the complete original before computing its receipt.
    fn store(dir: &File, text: &str, name: &str, bytes: &[u8]) -> Result<Vec<u8>, String> {
        let flags =
            OFlags::CREATE | OFlags::EXCL | OFlags::WRONLY | OFlags::CLOEXEC | OFlags::NOFOLLOW;
        let fd = openat(dir, name, flags, Mode::RUSR | Mode::WUSR)
            .map_err(|e| format!("create bulk {name}: {e}"))?;
        let mut file = File::from(fd);
        file.write_all(bytes)
            .and_then(|()| file.flush())
            .map_err(|e| format!("write bulk {name}: {e}"))?;
        let meta = file.metadata().map_err(|e| e.to_string())?;
        Ok(receipt(text, name, &meta, bytes))
    }

    // verus-boundary efbbc0cbdafc813945305388344e2a2437436c9a6459dbea2c20060def798683 Open without following links or blocking on special files, then bound and hash reads of that same descriptor.
    fn load(
        dir: &File,
        text: &str,
        name: &str,
        limit: u64,
        frame: &[u8],
    ) -> Result<Option<Vec<u8>>, String> {
        let flags =
            OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::CLOEXEC | OFlags::NONBLOCK | OFlags::NOCTTY;
        let file = match openat(dir, name, flags, Mode::empty()) {
            Ok(fd) => File::from(fd),
            Err(rustix::io::Errno::NOENT) => return Ok(None),
            Err(e) => return Err(format!("open bulk {name}: {e}")),
        };
        let meta = file.metadata().map_err(|e| e.to_string())?;
        private_file(
            meta.is_file(),
            meta.uid() == rustix::process::geteuid().as_raw(),
            meta.nlink(),
            meta.mode(),
            meta.len(),
            limit,
        )?;
        let mut bytes = Vec::with_capacity(meta.len() as usize);
        file.take(meta.len() + 1)
            .read_to_end(&mut bytes)
            .map_err(|e| format!("read bulk {name}: {e}"))?;
        if bytes.len() as u64 != meta.len() || receipt(text, name, &meta, &bytes) != frame {
            return Err(format!("bulk {name} length or receipt mismatch"));
        }
        Ok(Some(bytes))
    }

    impl Exchange {
        /// Use the actual stream budgets and the independent logical byte limits.
        // verus-boundary 299fe9699525ac01cbcd5fdfece2674599dcb54d59c70ff1d704f7f421f0de52 Create the caller's private directory and serialize its observed identity and request before dispatch.
        pub fn new(
            operation: &str,
            request: &[u8],
            pipe_request: u64,
            pipe_response: u64,
            max_request: u64,
            max_response: u64,
        ) -> Result<Self, String> {
            let request_bytes = request.len() as u64;
            let file = file_mode(request_bytes, pipe_request, max_request)?;
            let directory = tempfile::Builder::new()
                .prefix("chrono-bulk-")
                .permissions(Permissions::from_mode(0o700))
                .tempdir()
                .map_err(|e| e.to_string())?;
            let path = directory.path().canonicalize().map_err(|e| e.to_string())?;
            let handle = File::open(&path).map_err(|e| e.to_string())?;
            let meta = handle.metadata().map_err(|e| e.to_string())?;
            let offer = Offer {
                operation: operation.into(),
                directory: path,
                device: meta.dev(),
                inode: meta.ino(),
                request_bytes,
                request_sha256: Sha256::digest(request).into(),
                pipe_request,
                pipe_response,
                max_response: budget(max_response, MAX_BYTES),
            };
            let text = serde_json::to_string(&offer).map_err(|e| e.to_string())?;
            let marker = file
                .then(|| store(&handle, &text, REQUEST, request))
                .transpose()?;
            Ok(Self {
                directory,
                handle,
                text,
                marker,
                offer,
            })
        }

        /// Scope this setting to the immediate receiver. Replace any stale value.
        // verus-boundary 02ff991806e1866368834da4fd0ac528aded9b87592f3b1e33b5b3a5272d706a Insert the serialized offer into the native command environment.
        pub fn configure(&self, env: &mut BTreeMap<String, String>) {
            env.insert(ENV.to_owned(), self.text.clone());
        }

        // verus-boundary 87a0343744065aa20ea43c86eec16a1a53b089f7cce37d0e2354cbc3958b0d03 Borrow either the receipt prepared by new or the original input slice.
        pub fn input<'a>(&'a self, original: &'a [u8]) -> &'a [u8] {
            self.marker.as_deref().unwrap_or(original)
        }

        /// Call only after successful process and stream verification. Drop on failure.
        // verus-boundary 9ba7545e445158fe7f2f98516a4a30890f575c531534981bd953b0d87327a431 Read the fixed reply once, pass both channel observations to accept and release the private directory.
        pub fn finish(self, stdout: Vec<u8>) -> Result<Vec<u8>, String> {
            let reply = load(
                &self.handle,
                &self.text,
                RESPONSE,
                self.offer.max_response,
                &stdout,
            )?;
            let bytes = reply.as_deref().unwrap_or(&stdout);
            accept(
                bytes.len() as u64,
                self.offer.pipe_response,
                self.offer.max_response,
                reply.is_some(),
                reply.is_some() || !stdout.starts_with(RECEIPT_PREFIX),
            )?;
            self.directory
                .close()
                .map_err(|e| format!("close bulk exchange: {e}"))?;
            Ok(reply.unwrap_or(stdout))
        }
    }

    impl Receiver {
        /// Absence selects the original protocol. Malformed settings are errors.
        // verus-boundary c6bc84c6668304979ca9435b736ab9b1d517d255faf4961b78bcf2830794d48e Read an optional Unicode offer from the immediate process environment.
        pub fn from_env(
            operation: &str,
            max_request: u64,
            max_response: u64,
        ) -> Result<Option<Self>, String> {
            std::env::var_os(ENV)
                .map(|value| {
                    Self::parse(
                        operation,
                        value.to_str().ok_or("non-UTF8 bulk offer")?,
                        max_request,
                        max_response,
                    )
                })
                .transpose()
        }

        // verus-boundary b36f2a17d86a79754e9b7760ecc9d69caa230b0a38def863c505d3e83305c46c Decode the explicit offer, bind its operation and open its private directory by observed device and inode.
        pub fn parse(
            operation: &str,
            text: &str,
            max_request: u64,
            max_response: u64,
        ) -> Result<Self, String> {
            let offer: Offer =
                serde_json::from_str(text).map_err(|e| format!("invalid bulk offer: {e}"))?;
            if offer.operation != operation {
                return Err("bulk operation mismatch".into());
            }
            let file = file_mode(offer.request_bytes, offer.pipe_request, max_request)?;
            let flags = OFlags::DIRECTORY | OFlags::RDONLY | OFlags::CLOEXEC | OFlags::NOFOLLOW;
            let handle = File::from(
                open(&offer.directory, flags, Mode::empty())
                    .map_err(|e| format!("open bulk directory: {e}"))?,
            );
            let meta = handle.metadata().map_err(|e| e.to_string())?;
            directory_ok(
                offer.directory.is_absolute(),
                meta.mode() & 0o077 == 0,
                meta.uid() == rustix::process::geteuid().as_raw(),
                meta.dev(),
                meta.ino(),
                offer.device,
                offer.inode,
            )?;
            let response_limit = budget(offer.max_response, max_response);
            Ok(Self {
                handle,
                text: text.into(),
                offer,
                response_limit,
                file,
            })
        }

        // verus-boundary bd2d622361e8a1bd34643ecb79382cd009b95933f47759f80363da4169456e9a Expose the negotiated bound to native serializers.
        pub fn response_limit(&self) -> u64 {
            self.response_limit
        }

        // verus-boundary 501564181134a755b2dccb3cbcc79e5f5ef03e379d246d3a9ca9e35121ba785f Read through EOF or one excess byte and verify the observed channel, original length and SHA-256.
        pub fn read(&self, input: impl Read) -> Result<Vec<u8>, String> {
            let expected = if self.file {
                FRAME
            } else {
                self.offer.request_bytes
            };
            let mut frame = Vec::with_capacity(expected as usize);
            input
                .take(expected + 1)
                .read_to_end(&mut frame)
                .map_err(|e| e.to_string())?;
            let file = load(
                &self.handle,
                &self.text,
                REQUEST,
                self.offer.request_bytes,
                &frame,
            )?;
            let from_file = file.is_some();
            let bytes = file.unwrap_or(frame);
            accept(
                bytes.len() as u64,
                self.offer.pipe_request,
                self.offer.request_bytes,
                from_file,
                from_file == self.file
                    && bytes.len() as u64 == self.offer.request_bytes
                    && Sha256::digest(&bytes).as_slice() == self.offer.request_sha256,
            )?;
            Ok(bytes)
        }

        // verus-boundary 111817f3526b96668f32a5125c18da6055cbf93325f1e8c18ccbca001f7f7fbd Supply exclusive file creation and the original writer to publish and flush stdout before returning.
        pub fn write(&self, mut output: impl Write, bytes: &[u8]) -> Result<(), String> {
            let file = file_mode(
                bytes.len() as u64,
                self.offer.pipe_response,
                self.response_limit,
            )?;
            publish(
                file,
                || store(&self.handle, &self.text, RESPONSE, bytes),
                |frame| {
                    output
                        .write_all(frame.as_deref().unwrap_or(bytes))
                        .and_then(|()| output.flush())
                        .map_err(|e| e.to_string())
                },
            )
        }
    }
}
