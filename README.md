# Chrono Harness Runner

[简体中文](README.zh-CN.md) · [Development setup](.chrono-harness/USAGE.md) · [Contributor guide](CLAUDE.md) · [Requirements](spec/catalog.json)

Runner provides the `chrono-harness` command and Rust library. Your host selects checks, log destinations and report paths. Runner invokes the registered judges and returns their actual process outcomes and reports.

<a id="使用"></a>
## Get started

Download the binary and `SHA256SUMS` for the desired [release](https://github.com/chrono-harness/chrono-harness-runner/releases). Verify the platform SHA-256 and install the binary as `chrono-harness`. Replace it the same way to upgrade or roll back. Preview tags come from integrated `dev` commits and stable tags from `main`. Builds cover Linux x86_64, Linux arm64 and macOS arm64. For host logging install the pinned `chrono-diagnostics` on PATH.

To build from this repository run `cargo build --locked --package chrono-harness` and then `target/debug/chrono-harness --help`. In a configured host root run `chrono-harness check`. Use `chrono-harness check --unit ID` for a registered unit and `chrono-harness check --collect` for collection. Help and usage messages select the first nonempty value of `LC_ALL`, `LC_MESSAGES` and `LANG`. Use `zh`, `zh-CN` or `zh_CN.UTF-8` for Chinese. Other settings default to English.

<a id="从失败定位进程"></a>
## Trace a failure to its process

1. Read the failed operation, exit code or signal and receipt location in the short check output. Dependencies appear separately. For example, if `verify.arithmetic` exits 1, open the indicated original stderr. For `/tests/executed/1`, open the second execution in `Original report`. If the pointer starts with `expand-scoped-report`, expand the logical report first. `no process receipt` identifies missing evidence and `not run` identifies blocked work.
2. Use chrono-ci's `trace-run-v1` to find the run, producing attempt and unit. Follow the file and JSON pointer in `operations[].source`. Check `operation`, `receipt.plan`, `receipt.digest` and original `status`. Keep each attempt's source. When retries reuse artifacts, trace back to the producing attempt and compare the first failure with later attempts of the same operation.
3. Send one JSON line per request to `chrono-harness judge-evidence-v1` with `operation` set to `process-trace` and `process` set to that `receipt.process`. For Git references also supply the original `request_git_facts`. Exit 0 indicates protocol service success. Check each `Ok` or `Err`. The query checks output digests and returns only process identity, digests, stream completeness, error codes, exit and cleanup status. With access, retrieve the full first error at the same source.

`declared_stdin_sha256` identifies planned input. New receipts include `stdin_write` with bytes accepted by the pipe, prefix digest, completion flag and OS error number. A child can close input early and still exit normally. Older receipts lacking write evidence return null. `stdin_read` remains unknown until a separate observation explicitly binds the read to this operation. A file in a job cannot prove a read.

Apply original access policy. If evidence is restricted, expired or missing, omit the original and set `unavailable` to `restricted`, `expired` or `missing`. The answer contains only unknown and the gap. Queries never read paths, recover originals or rerun jobs.

## Execute and observe commands

### Local bulk queries

Use [chrono-bulk](crates/bulk/src/lib.rs) at **both** ends of a one-shot JSON query.
The caller creates an `Exchange` with the final request, each pipe budget and each
logical size limit. Pass `configure` to the immediate child's environment and send
`input` through the usual command. The receiver calls `Receiver::from_env` with
the operation and its own limits, reads once, runs the original decoder and sends
the encoded result with `write`. Without an offer the original protocol applies.
Check the process outcome before `finish`. Drop the exchange on any failure.
Never retry the command to switch channels.

Each direction uses a file at 64 MiB or above, or above the smaller pipe budget.
The caller owns a private temporary directory even for inline traffic. File mode
requires room for an 80-byte `chrono-bulk-v1 ` SHA-256 receipt on that stream.
That prefix is reserved. Fixed names, private permissions, one link, observed
device and inode, operation, original request identity and byte length bind the
receipt. Each peer can impose a smaller logical limit than 256 MiB. Existing
command, Git and business limits still apply. Use matched endpoints before
enabling large values. The command record contains the actual transport bytes.

The `CHRONO_BULK_V1` offer belongs to one operation. Replace or remove it for
nested queries. Runner sets `CHRONO_BULK_DATA_SHA256` to the digest of its
data offer. If an evaluator forwards the unchanged offer to a different Runner
service, the service uses its own ordinary streams. A new offer or one addressed
to that service must pass normal validation before use.
An ordinary inherited command drops both ambient transport variables. Supply a
new offer in the command header. Runner marks a matching single-operation offer
and records the environment actually sent. Digest-bound commands keep exactly
their declared environment.
An opted-in `installed-query-v1` opens a separate exchange for
its inner operation after selecting the environment. The first stage of
`judge-pipeline` binds `prepare-command-v1`, including an adapter that replaces
itself with another program. Subsequent data calls bind their own operation.
The outer sealed judge request and recorded evidence keep their original limits.
Prepared short checks advertise `ci_response_original` in their observations.
If the final response exceeds the pipe budget or reaches 64 MiB, a supporting
judge may return a short response with the content address, length and digest
of the complete response. The single original is limited to 64 MiB, including
the newline. Runner verifies both responses, archives the original and its
dependencies, and keeps stdout exactly as received for replay.
One-shot JSON calls to `compiler-output-v1`, `observed-tool-v1`,
`source-coverage-v1` and `judge-evidence-v1` accept the same offer. Keep the
final newline and the 128 MiB frame limit for evidence. Leave the offer unset
for interactive sessions and the Cargo archive and executable selectors.

Run these subcommands through `chrono-harness` from the working directory. Each of the first three accepts a JSON header of at most 1 MiB on the first stdin line and up to 64 MiB of raw child input after it.

- `run-command-v1` accepts a CommandSpec with command, environment, timeout and output limits. Optionally pin the program with `expected_sha256`. On successful execution read one JSON line with `exit_code`, `stdout_length` and `stderr_length`, then raw stdout and stderr in order. Executor failures exit 2 with the original error on stderr.
- `observed-command-v1` streams release traffic and a receipt. Supply `command`, `expected_sha256` and `timeout: {"secs": ..., "nanos": ...}`. Read a type byte, eight-byte big-endian length and payload per frame. O and E carry bounded live stdout and stderr. The sole terminal T frame contains JSON with stream lengths, SHA-256 values, completeness flags, PID, execution identity, exit code, signal and execution errors. Prelaunch and transport failures exit 2 with stderr.
- `record-command-v1` lets the registration judge migrate historical formats. Use the run-command header with required `expected_sha256`. Stdout carries a complete JSON record from the executor including actual launch, child reaping, original output and status. Inspect child failures there. Failures before record acquisition exit 2 with stderr.
- `inherited-descriptors-v1` verifies and reports inherited ownership descriptors. `exec-with-descriptors-v1 PROGRAM [ARGS...]` passes leases to the actual program and executes under the same PID with caller directory, environment and standard streams.
- `installed-query-v1` runs an installed JSON query with declared directory, program, operation and environment, retaining original output. Use `inherited` for original launch settings or `search-path` to inherit PATH alone for a registered query.

On Unix, read the current leases from `CHRONO_PROCESS_FDS`. Keep those descriptors open while the command or its descendants need the leases. Managed launches replace inherited numbers and leave the parent's flags unchanged. Private copies start at 202 and skip 255. Only a high-range `EMFILE` allows a free slot from 10 through 197. If no safe slot remains, the launch fails with the native error.

Product and test manifests share the root Cargo.lock. Host logging uses the pinned diagnostics command's `cli-events-v1` with the actual PID, spans, exit and diagnostics in host-selected rolling files. On native output publication failure the caller retains the same Rust IO error and Diagnostics receives the error record through its explicit stderr interface.

## Invoke judges and inspect evidence

`chrono-harness judge-command-v1 NAME VERSION PROGRAM OPERATION ERROR_CODE --protocol chrono-judge/v1` sends the same sealed request to a separately installed judge. Runner decodes and verifies the seal, resolves host configuration, enforces process limits and writes the native response. PROGRAM reads `request` and host-selected `protocol` from stdin and returns `status`, `findings` and `outputs` on stdout. The caller specifies the external admission or transport error code. Optional `evidence` lists generated file paths, SHA-256 values and kinds. Omission means no files.

- Use `--inherited` to keep original launch coordinates and environment. The evaluator receives `{"request":...}` after verification. Admission failure returns fail with the original error prefix.
- With `--admission-result`, pass `{"request":...,"admission":{"Ok":null}}` or an admission `{"Err":"..."}` with the original error. Judges may apply their registered finding and severity.
- `prepare-command-v1 PROGRAM OPERATION` applies the same request and process bounds. It accepts a pipeline producer response bound to request_id, including recorded outputs on business failure.
- `judge-pipeline NAME VERSION PRODUCER OPERATION EVALUATOR OPERATION --protocol chrono-judge/v1` sends the sealed request to a producer under registered limits and environment. It returns request ID, observed outputs and prepared JSON or original error. The evaluator reads only that JSON and returns status, findings and outputs. Both communicate on standard streams with shared request identity. Duplicate output keys fail.

Register installed judges at `.chrono-harness/bin/<program>`. A leaf link may target an external regular file of the same name. Use judge registry schema 2 and `chrono-initial-check/v2`. Judge bindings contain id, executable, argv, selector, after and modes. For installed links, Runner keeps the complete successful `--version` observation in `process.judge_version_process` and checks that the same image runs. The report's `judge_sha256` covers the ordered id and observed SHA-256 pairs of executed judges. Archive readers need only the original request, registration and report. Ordinary in-host files retain direct invocation.

### Evidence operations

Send JSON Lines to `judge-evidence-v1`. Each reply is `{"Ok":...}` or `{"Err":"..."}`.

| Operation | Use |
| --- | --- |
| `bound-judge-path` | Supply `binding` at the candidate root. Compare the returned absolute executable path after path validation with your execution identity. |
| `registry-identity`, `report-paths` | Resolve fixed registry configuration and check report and evidence path conflicts. |
| `validate-git-declaration`, `validate-preparation-declaration`, `credential-environment` | Apply Runner rules to original configuration documents. |
| `expand-record`, `check-process`, `report-transport-bytes`, `retained-judges` | Replay workflow reports. The last validates sealed request, registry order, actual streams and replies, returning selected judge inputs and aggregate status. |
| `validate-initial-request`, `validate-initial-profile` | Verify single-endpoint request seal, execution limits and judge registration. |
| `decode-json`, `validate-request`, `required-units` | Decode strictly, validate the original request and calculate units for the selection. |
| `unit-tests`, `collection-paths`, `artifact-directories`, `retained-entry` | Let the projects collector check registered tests, collection paths and sealed launch commands. |
| `scoped-report-path`, `scoped-reference-publication`, `checkout-index-issue` | Query profile publication contracts and verify fixed checkout index flags. |

`selected-host-config-v1` reads a relative host configuration path on stdin and outputs the platform selection. `check-invocation-v1` validates original entry, argument template and bindings in `template` mode. The `request` mode checks sealed request, canonical host entry and short preparation originals. Success returns JSON null. Failure exits 2 with a reason. In `scoped-request` mode send the complete scoped request, registered configuration and `admit_entry`. Local execution and offline collection check the applicable original arguments and preparation identity through this entry. Optional worktree integration uses `{"mode":"local-preparation","request":...}` to validate input, profile and original bindings and return null. `{"mode":"participation","config":...}` returns the registered participation action or null.

### Read scoped reports

Direct scoped checks without preparation inherit the caller environment. Returned and stored `judge.environment` maps names to SHA-256 values. `judge.environment_representation` is sha256. `judge.environment_digest` binds the full effective environment. For explicit units, `judge.unit_environment_digest` binds the ordered JSON triple of original environment digest, per-value identities and program candidates. For bare names `judge.program_candidates_sha256` records the JCS SHA-256 of each absolute candidate in producer PATH order. Paths containing a slash use null in the triple. Preserve original stdout and stderr.

When full reports with execution units exceed budget Runner uses `chrono-scoped-report/v1`. Verify the physical file digest and use `report-transport-bytes` to check file bytes plus all original judge outputs. If compressed output still exceeds budget, the error itemizes request, Git observations, embedded compressed streams and judge output fields. `other_metadata` plus `judge_stored_hex` equals physical size. Add original judge stdout and stderr lengths for the charged total.

Pass `report` to `expand-scoped-report` to reconstruct responses from retained process stdout and repeated aggregate fields from `derived_fields`. Then verify requests and processes with `retained-judges`. Published inline reports remain readable. Archive, transport and recovery use the original physical file digest.

## Retain and reclaim originals

Initialize policy with `chrono-harness retention --host-root . --install-default .chrono-harness/default-retention.json` after installation. The host template supplies the default. First installation publishes a complete file without overwrite. Existing regular files retain their bytes. Directories and links exit 1. Success is silent.

For local reports send `{"operation":"maintain","expire_local_check_slots":[".chrono-harness/state/collection/check.json"]}` in the request file for `chrono-harness retention --host-root . --request PATH`. Set finite `max_lifetime_seconds`. Full reports must match sealed successful originals byte for byte. A `retained-reference/v2` entry must match original path and digest. Reading the entry and original uses one shared byte budget. Expiry starts at original creation. Maintenance checks generation, publication, holders and readers before releasing an expired local slot. Ordinary cleanup can then reclaim unreferenced originals. Copy durable results within the window and honor external handoffs. Inspect each slot in `local_check_slots`. Later passes may retry.

### Hand off a local check that still has a reader

Runner 0.3.0 adds `check-handoff` for results that need independent custody, including terminal failures. On earlier versions, retain the source until you upgrade. Leave disposable successes to ordinary expiry. Run the trusted `chrono-harness retained-artifacts-v1` in the source host. Send one line and keep stdin open.

```json
{"operation":"inventory","fact":{"action":"check-handoff","slot":".chrono-harness/state/collection/check.json"}}
```

1. Require `Ok` with schema `chrono-check-handoff/v1`. The session holds the publication slot and existing readers for this generation. It adds no consumer and never renews the deadline. Check `outcome`, `lifetime` and `original` against the selected check. For a separate source reader use `{"operation":"publication","action":{"kind":"read-selected","slot":"S","path":"P"}}` with the actual slot and retained path. Require a numeric token. Close with `release-read` and that token or end the session.
2. The receiver owns storage, expiry and access. In a canonical absolute directory outside and disjoint from the source host, preserve `archived_slot.path` and every `members` entry at its original relative path. Use `path`, `identity`, `directory` and `bytes` to check the source. Include the original report and entire sealed directories, even siblings omitted from `publication.originals`. Use independent physical files. Sync, read back and verify lengths, digests and bytes. Switch real readers to that address. Close stdin and verify the session exit.
3. After expiry and release of source readers, use `chrono-harness retention --host-root SOURCE --request REL`. In the host-relative request set `operation` to `release-preserved`. Copy only `original`, `roles`, `archived_slot`, `sha256` and `length` from the snapshot. Supply `survivor_root` (the independent directory), `survivor_path` (the value of `original.path`), a concrete `reason` and `current_consumers_released: true` after confirming the switch.

The v1 report and slot must be byte-identical and together fit the smaller of `max_bytes_per_round` and 64 MiB. A v2 reference retains its 65,536-byte limit. Keep the original exit including failure (1) or transport error (2). On error preserve both locations and the request. After interruption reuse the exact request. A missing v1 slot requires the saved retirement identity. The bounded receipt records slot and role release only. Verify later reclamation and continued access at the receiver separately.

### Keep a session open

`chrono-harness retained-artifacts-v1` holds a read scope in the current repository. Send one JSON request per line and read a Result line with `Ok` or `Err`. Host retention policy covers staging, original writes, dependency registration, reading and consumer custody. Read capability normally lasts until stdin closes. Actual downstream consumers release durable claims through retention commands.

- Register worktree files, directories and reading operations in one session. After `explicit-read-scopes`, open and close each operation's scope. For a fixed report register slot and original with `reference` or `reference-held`. Write and sync it, then call `settle` for the same session, slot and original. Settlement releases ordinary references. Release held handles via `release-read`.
- Bootstrap uses `publication` to create or adopt a registered directory, holding leases, diagnostics and report references through sealing. Closing unfinished publication releases use and leaves original state with the custodian. Set `consumer_prefix` to register consumers awaiting review alongside the directory. `create-member` creates subdirectories within quota. `complete` with `seal: true` checks and seals final member identities.
- To pass new leases to native children, use an anonymous Unix socket as stdin and keep JSON Lines on stdout. `scoped-descriptors` returns up to 32 descriptors from `offset`. Positive counts send byte `01` and `SCM_RIGHTS` over that socket. Request another batch after 32.
- `open-removal` registers host-relative paths. True means custody holds removal leases until input closes. Call `check-removal` immediately before deletion. Pass the original descriptors via the same session when delegating. `checked-path` checks registered relative paths for symlinks and retains leases through EOF.
- When all targets are physical directories, a remover that rechecks idle time can set `observe_writes: true` on `check-removal`. A successful check returns the new path metadata entries and directly changed parents recorded by this acquisition. Compare each relative `path`, `identity` (device, inode, type) and `stamp` (length, mtime seconds and nanoseconds, ctime seconds and nanoseconds) exactly and continue scanning children. A later check never refreshes these observations. An ordinary check still returns null.
- Send `open-removal` as the first request to include inventory directories created when the session started and their directly changed parents. A failed or unrelated first request consumes that opportunity. Later acquisitions can report only their own writes.
- `observe-maintenance` emits `{"observation":...}` lines before the final summary or error, allowing incremental inventory writes. For arbitrary-length originals, `publish-stream` supplies producer, path, length, sha256 and outcome. On `{"receive":length}` send exactly that many bytes and read the final result. Early rejection, reuse and content failure are distinct.
- A maintenance service holding a round uses `retained-artifacts-v1 --maintenance-round` for its inventory and reports. They seal normally. Completion and reference operations within this session suppress new events back to the service until closure. Concurrent business sessions continue sending requests through the ordinary entry.

### Prepare, execute and collect

Use `validate-preparation-request` to check the current checkout request and obtain its retention directory. `retain-original-text` registers UTF-8 originals by content. `identify-original` and `verify-original` obtain and check paths and digests. `validate-preparation-result` checks result, request and actual originals.

Open an originals directory with `begin-directory`, write intent and result with `write-directory` and execute once with `execute-retained` under command, SHA-256, timeout and output limits. Preserve stdout, stderr and launch.json. Recheck custody budget with `check-directory-write`. After the business process ends, `finish-directory` seals the final result and input dependencies. Projects assign generations, evaluate execution and decide release timing.

To register consumers before creation, set `rooted:true` on `begin-directory` and keep the inventory ID. Each `create-directory-member` permits one execution with its own streams and launch.json. Reserve bytes and nodes through `reserve-directory-file` before writing. Check exact original paths and SHA-256 via `validate-launch`, seal with `seal-directory` and query or reference via `inventory`. The process holds active read leases through session end.

Use `directory-evidence` for original stream sizes and custody records, `process-completion` for termination, `compact-process` to keep original fields with compressed streams and `check-artifact-path` for registered relative addresses. After a successful canonical compiler command writes its results, `dispose-compiler-originals` verifies same-run library and dependency lengths and SHA-256 before policy-based release.

During collection, use `resolve-map`, `transport-map` and `restage-map` for registered originals, `artifact-identity` for digest and length, `read-artifact-text` for original text and `read-bounded-text` for bounded local reads. `check-preparation` verifies sealed preparation inputs, optional transport location and original mappings.

Offline collectors use `validate-portable-binding` for preparation and optional transport directory and `restore-scoped-process` for receipts within remaining bytes. For each `{"read_original":{"path":"...","sha256":"..."}}`, hold a read lease and check path and quota. Reply with `{"Ok":length}` or `{"Err":"read error"}`. After `{"send_original":true}`, write exactly the requested original bytes. A final Ok result or Err validation message ends the operation.

## Read Git facts and execution context

For schema 5, list CI identity and scheduling variables in `canonical_check.inputs.inherit_environment`. Preparation receives actual values. Receipts store SHA-256 per value. Business processes and endpoint snapshots use `environment.inherit`. Put `CHRONO_CHECK_SOURCE` in the one location that needs the selector. Duplicate registration or conflicting fixed values fail.

`chrono-harness git-facts-v1` opens a session at the current host. Exchange JSON Lines with a 64 MiB input limit per line and one `{"Ok":...}` or `{"Err":"diagnostic"}` per request. Start with `{"mode":"config","config":"...","base":"full OID","candidate":"full OID"}` or `{"mode":"request","request":...}` containing a sealed request. Success supplies `{"bound":true|false}`. With `observe_failure:true` an opening failure also returns original Git observations. After an operation error retrieve existing observations, close stdin and wait for exit.

### Choose a reading mode

- `config` lets CI verify configuration against commits via `verify-config`, read HEAD, parents, original files and changes, and fetch registered history by full commit ID from origin. Use `observation` for original process records.
- Registration judges use `observed` with config, candidate, original observations and optional base. Runner rechecks the observed tool and configuration. `checkout-root` reads its reported root. `candidate-inventory` supplies kind, mode and delta per path, with null delta for initial registration.
- `{"mode":"history"}` reads caller-supplied branch history without configuration. `blob-bytes` takes a full OID and repository-relative path. Sealed request reads use the same host-bound Git records.
- CI judges can open `{"mode":"scoped","config":null,"base":null,"candidate":"full OID"}` for ordinary Git. Provide config for registered observations, also returned on open failure. For `prepared-collection` supply config, base, candidate, context, scope and target judge. The reply contains sealed request, selected config and bound. `tree-entries` returns mode, kind and OID per endpoint path. `registry-at` returns original and effective configuration at a registry path. `blob-batch` preserves input path order. All reads enter observation.

### Query a session

Set `op` to `delta`, `observation` or an endpoint operation. For `verify-tree`, `registry-snapshot`, `checked-out-snapshot` and `json-blob`, provide `endpoint` as base or candidate. Supply a relative `path` for json-blob. Snapshots include registries and independent unit configuration selected by `canonical_check.profile`. Read originals, values, effective_path and selection. Checkout snapshots also check HEAD and configuration bytes.

Each endpoint includes the FILEMAP root and case-sensitive `filemap.*.json` siblings sorted by filename. For another root send `{"op":"filemap-at","endpoint":"candidate","path":"maps/FILEMAP.json"}`, or choose base. Read original texts and parsed values per file.

For cross-platform `unit-registry-snapshot` supply endpoint and the source job's `source_selection` and `source_binding` in a fixed base and candidate session. Local Git reads the fixed commits and returns the source job's originals, values, effective_path and selection. Check candidate selector digest, source platform and configuration path. Version 1 permits only platform selection and rejects an extra registry path. Versions 2 and 3 also check the selector's Git program and digest. Pass the endpoint's normalized `source_selection` to `judge-evidence-v1 registry-identity`. Direct configuration uses null.

Use `verify-commit` or `ancestors` with full `commit`, `check-branch-name` with `branch`, and `shallow-boundaries` for Git's shallow history file. Bound `observation.shallow_reads` preserves the actual path, file status and Ok or Err in order. Missing and empty files both yield empty boundaries with status absent and present respectively. Read failures yield error.

`{"op":"reachable-difference-count","include":"full OID","exclude":"full OID"}` returns the unsigned count reachable from include but unreachable from exclude. For known commits zero means include equals or precedes exclude in its ancestry. Failed Git commands and invalid output return errors.

`checkout-excluding` takes registered `artifacts` and returns fixed HEAD, tracked changes, untracked paths outside scope and index flags. The projects judge uses one session before and after execution and includes observations in its response.

Gitlinks must match the parent stage 0 index and appear in the same commit's regular .gitmodules blob. Empty uninitialized directories verify only the parent gitlink. Initialized submodules require the pinned commit, matching index and files, and no untracked files including ignored ones. Missing entries, index or commit changes, hidden index entries and nested gitlinks report the parent path. Parent tree entries retain `160000`, `commit` and the original OID. Register child file inputs separately.

### Baseline lifetime and replay

Finish reading the prepared baseline before closing session stdin. `prepared-collection` creates a private directory under `.chrono-harness/state/collection-baselines/` with a single `.owner-v1` record and no inventory entries for temporary members. The matching `full-original` policy bounds exported bytes. Runner rechecks directory identity and reclaims the tree on session closure or error. Formal reports, recovery originals and handoffs retain their custody policy. Registered maintenance reclaims retained objects on schedule after the last read lease. Ordinary temporary directories are released at session exit.

After forced termination the next collection or an explicitly selected maintenance pass checks the marker age (at least 24 hours) and the latest write in the directory tree (at least six hours ago). Reclaim only with exclusive lock, original collection parent gone, no protected Git index or commit source and matching identity. Judge CI's Reader starts Runner directly and exec preserves the PID. Callers must live through consumption. Preserve on PID reuse or uncertainty. Leave unmarked older directories, replacements and unexpected siblings untouched.

For a host with retention enabled, the coordinator holding the machine lock can send this line to its existing `retained-artifacts-v1` session.

```json
{"operation":"observe-maintenance","expire_local_check_slots":[".chrono-harness/state/collection/check.json"],"expire_collection_baselines":true}
```

Both selections default to off. Selected slots use the same checks as explicit maintenance before one inventory sweep. Inspect `local_check_slots` in the final result. Each `collection-baseline` observation names the path, status and reason. The final `collection_baselines` counts removed, retained and failed entries. A missing selected result, a slot marked `not-established` or a positive failure count means incomplete maintenance. Upgrade Runner before enabling either option.

New sealed unit requests record snapshot reading in `observations.verified_registry_batches`. Bound Git verifies commit and tree through actual processes and batches endpoint documents and FILEMAP shards. Judges receive original bytes and parsed values. Reconstruct duplicated stdout by original length and digest.

In judge replies `chrono-request-git-process/v1` can bind observed stdout to the same request's `observations.git_facts.processes[stdout_from_request]`. Each call keeps separate arguments, exit, stderr, stdout length and digest. For raw bytes pass `process` and original `request_git_facts` to `judge-evidence-v1` operation `expand-process`. When requests select `git_environment_from_request`, later processes use `environment_from_request` for the original process with identical environment. Check that process's environment digest on replay and preserve independent identities. Oversize errors include metadata bytes and actual stdout and stderr lengths per judge.

<a id="按操作登记工具版本"></a>
### Register versions per operation

Use schema 5 with only `path` under `runner`. Select policy paths by platform with `chrono-git-configs/v1`. Historical selectors can identify data in a fixed baseline. Keep tool `version_argv` and input locations and presence. Remove `expected_version`, declared executable and input digests, and exact judge versions, including nulls. The first controlled launch supplies the digest used for this execution. A new independent run observes its own installation.

For a version-dependent capability, omit the exact version and supply nonempty `version_requirements`. Each unique consumer and feature pair names `facts_git`, the input producer or worktree participation operation in `consumer` and the capability in `feature`. Use three unsigned decimal components without leading zeros for `minimum`, each at most u64 max. Only affected operations compare versions. Recognized output includes a bare version, tool name followed by version, Git's `git version` form or a complete GNU Bash version banner with a release build number. A v prefix and annotations such as `(Apple Git-154)` are allowed. Prerelease or ambiguous output cannot establish a minimum.

Send a JSON object such as `{"requirements":[{"consumer":"prepare.local","feature":"read-manifest","minimum":"0.2.0"}],"consumers":["prepare.local"],"stdout":"producer 0.2.1\n"}` to `chrono-harness tool-version-v1` and close stdin. The complete request, including whitespace, must fit in 64 MiB. A read error, a second value or an oversized request exits 2 without a success reply. Success prints `{"ok":true}` and exits 0. Registration errors, insufficient versions or uncertainty give a reason on stderr and exit 2. Empty consumers check syntax alone. Callers verify references, probe success and process identity.

## Verify compiler outputs and libraries

Bootstrap sends compiler contracts, original Cargo-Verus lines, dep-info and file bindings to `compiler-output-v1`. Use `validate-contract`, `proof-rows`, `dependency-paths`, `dependency-header` and `dependency-matches`. For lifecycle `managed_process` records, `judge-evidence-v1` operation `expand-process` checks compressed streams and original format, then returns raw stdout, stderr, failure cause and exit code.

- `canonical` checks whether arguments name registered compiler output. `observe` reads declared dependency files in the original working directory, checks actual library SHA-256 and length and retains the original decision on process failure.
- Register `--crate-type=lib` or `--crate-type=cdylib` under the same argument order and whole-crate contract. `-o` and `--emit=link=…` identify one library. Append `.d` for dep-info. For operation directory templates `compiler-output-v1 bind` expands lib to .rlib and cdylib to .so or .dylib and binds both outputs. Keep both originals until registered consumers finish and release by original digest and length.
- For `source-declarations`, supply files with verification declarations, registered operations and references in `files`, `operations` and `reference_paths`. Runner verifies declarations and proof-root operations, returning a canonicality boolean per reference in input order. Invalid declarations return the original filename and error.
- CI verifies compiler outputs in the fixed candidate Git session. Set `retain_output_modes=true` on candidate `tree-entries`. Register planned methods and FILEMAP through `prepare-output-binding`. Use `bind-operation-output` per operation to check arguments, termination, applicable compilation reports, library and candidate source. Blocked and successful ordinary operations return JSON null. The session returns original errors.

Hosts can load an observed library in an ordinary consumer operation. In a SPEC release query the observer verifies the same open descriptor, invokes the C ABI symbol and records actual arguments, result, registered candidate and producer identity. Preserve public output format using existing stdout or stderr originals for receipts. The observer checks candidate, producer and library identity and returns nonzero for acceptance cases never invoked. Runner constrains the actual source and library compiled by Verus. Consumer receipts cover only observed calls.

### Inspect dependency records

`dependency-header` reads the primary target including literal spaces in the first native dep-info rule. It decodes source order and escaped spaces, returning `[target bytes, source byte arrays]` or null for invalid data. The reading host verifies target identity against current Cargo-selected dep-info.

`dependency-matches` checks target, source order, lengths and SHA-256. Rust 1.95 separates target rules with a blank line. Verus 2026-11-29 with Rust 1.100 emits adjacent rules. Preserve original .d, target and source digests. Replay the same compiler-output request. To isolate layout differences change only spacing in a separate copy and verify rejection of removed or reordered sources and changed digests. Use original files for release acceptance. See [observations](https://github.com/chrono-harness/chrono-harness-runner/issues/245).

`chrono-harness compiler-output-v1 select-cargo-bin MANIFEST [SOURCE]` reads all JSON output from a single successful Cargo build and matches literal manifest and optional source. One matching compiler-artifact with exactly `["bin"]` and executable returns raw path bytes on stdout. Decode failure, no match or duplicates exit 5. A unique record without executable exits 1. Argument and output errors exit 2. A match still requires checking the remaining input. Callers verify Cargo exit and applicable execution permissions.

## Check native sources

Run `chrono-harness native-source-v1` from the repository root with one of these operations.

- `lean-check SOURCE CONSUMER` reads registered HEAD files. For a Lean consumer begin with nonempty lines `import Project.Module` and `#check Project.declaration` in order. End the source path with `Project/Module.lean`. Supply imports through the project's Lake environment. Runner compiles in isolation and checks type assertions and examples, declaration ownership and actual imports from this build. Warnings and type errors fail. Success records both Git file digests, compilation and check processes and compressed .olean. For fixed `ByteArray → String` cases use a JSON consumer with symbol, input and expected_utf8.
- `lean-import SOURCE CONSUMER SOURCE_MODULE CONSUMER_MODULE` requires filenames ending in their module paths. Compile the candidate source and check original consumer code under its original name. Retain object digest and the same Lean executable and search path's original `--deps` result proving direct import of this object. For Reader importing Artifacts, pass `Component/Artifacts.lean Component/Reader.lean Component.Artifacts Component.Reader`.
- `python-case SOURCE.py SUITE.py Class.test_method` loads candidate files, runs only the named test and records actual source calls. Missing or skipped tests and no calls to the selected source fail.
- `lake-config pkg/lakefile.lean tests/Scope.lean Scope` uses the same Lean compiler's `--print-prefix` to locate the bundled Lake plugin. Compile original configuration and verify the consumer imports the resulting lakefile.olean. Keep original prefix, compilation, direct import and execution processes.
- Register each actual test as `native-test` rooted at the source with the source's `native-program` operation. For example, test_math.py and its root math_impl.py both select `native-source-v1 python-unittest math_impl.py test_math.py`. Selecting the test executes that operation and binds both Git contents. Duplicate declarations and receipts registering only the test side fail.

Independent routes uses `source-coverage-v1` with fixed endpoints, affected nodes, registered owner, tool and operation plus selected proof argv, output contract and bound. Runner returns both commits, Git observations and first verification error. Git sources support sealed judge requests, existing observations and older unbound reads. Full inventory and selected roots share continuity evidence.

<a id="验证"></a>
## Verify Runner

Run `mise exec -- ./check.sh` at the repository root. Clean development branches select registered checks from the merge base with local `origin/dev`. Integrated candidates use their first parent. Replay a push or PR with `CHRONO_CHECK_BASE="$base_oid" mise exec -- ./check.sh`. Pending edits select formatting, locked build, native tests and whole-crate proofs. Use Rust 1.100.1 and cargo-verus from Verus 0.2026.12.06.d8ac11a. The local entry requires Python 3.8+ and a local filesystem supporting BSD flock.

Pinned Host Bootstrap native-scratch allocates an exclusive directory under `target/native-checks/` per worktree check and prints it on stderr. Successful native and Verus runs release it once leases end. Keep caller-managed `CARGO_TARGET_DIR` elsewhere. Reproducible failed or interrupted directories have a default 24-hour window starting at process return or last modification respectively. Copy needed diagnostics elsewhere and verify digests by reading back. Run `./check.sh --maintain` to reclaim expired directories. Checks and descendants retaining leases stay protected.

Hosts with automatic maintenance register this command in an exclusive round. Business events wake the coordinator, which drains queued events and exits. Idle expiry waits for another event or manual maintenance. See [macOS and Linux event services](https://github.com/chrono-harness/chrono-harness-example/pull/232).

The first check links `target/native-check-bootstrap` to the external installation. Shared tooling checks marker and directory identity for new allocations. Scheduled maintenance first uses the bundled Rust tool for older 32-character lowercase hexadecimal directories, checking leases, time and Git tracking. Then the existing allocator link handles new directories. Initial maintenance can run offline without mise on PATH. Both binaries come from [Host Bootstrap 0.1.29](https://github.com/chrono-harness/chrono-harness-host-bootstrap/releases/tag/v0.1.29). Earlier `target/check.*` directories lack leases. Confirm ownership and termination of old checks before reclamation.

### Proof roots and boundaries

The [Cargo workspace](Cargo.toml) shares one root lockfile across Runner, tests, a process stand-in and three proof packages. The proof packages register Cargo library targets for chrono-identifiers, chrono-verifier and remaining roots. Production, native tests and Verus use the same sources. Runner adapts fixed Git endpoints and the verifier evaluates observations.

| Roots | Consumers and limits |
| --- | --- |
| `chrono_identifiers`, `identifiers_tests` | Decode commit OIDs, request headers, state paths and digests. The verifier uses the same dependency for text and byte identity. |
| `chrono_verifier`, `verifier_tests` | compiler-output-v1 checks versions, commit, whole-root reports and original compiler output. Tests also cover fixed source continuity and candidate decisions. |
| `runner_paths`, `runner_paths_tests` | Admit publication, retention and output paths component by component, including links and publication errors. Host operations verify.report-paths and verify.report-paths-tests return root and source digests. Local native checks use both registered Cargo examples. |
| `runner_status`, `runner_status_tests` | Judge replies, fixed Git facts and runtime status interpreted from observed endpoints and results. |
| `runner_limits`, `runner_limits_tests` | Positive timeouts, output bounds, request headers, input bounds, actual collection deadline, blocking waits after child status and worktree descriptor copying, removal session opening and batch transfers. |
| `retention_release`, `retention_release_tests` | Select, acquire and release custody objects. Adapters observe and operate on the external filesystem. |
| `runner_git_binding`, `runner_git_binding_tests` | Bind Git tool and registrations. Reject invalid versions, selectors and input edges. |
| `runner_cli`, `runner_cli_tests` | Command choice, argument decoding, judge request and output. Preserve write or flush stage. Diagnostic receipts match queue head by code, native code and message. Rust callers receive actual write errors first. Preserve both output failures and show failed or blocked operations with report paths. |
| `runner_fixture_tests` | Native test process stand-ins and expected inputs used by the test framework. |

Registered whole-root operations name roots via `check.sh --cargo-verus-roots ROOT ...` and declare Verus version and commit. Stdout carries compressed original output, build receipts and compiler dep-info per root from one serial Cargo invocation. Runner checks them against FILEMAP and fixed Git source. Run `mise exec -- ./check.sh --native` for all native root reports.

[Runner check](.chrono-harness/runner-check) supplies Rust source and bundled macOS arm64, Linux x86_64 and Linux arm64 programs. Direct and registered Bash entries select the platform binary on first checkout. Check Cargo records and root sources in [registered order](.chrono-harness/runner-check/sources.json). Host Bootstrap publishes both older-format maintenance binaries.

See [Cargo targets](crates/proofs/expectations/Cargo.toml) and [native and proof checks](.chrono-harness/runner-check/src/native.rs) for actual inputs. Native tests check observable results after system interface substitution. Verus conclusions depend on registered tools, compiler and external models. Adopters check their registries. Worktree, CI generator and installer each own their command mock assertions.

CI reads DELTA from the fixed merge candidate and first parent or push before and after commits. When a registered operation builds candidate Runner, it checks the same pair again. Reports and operation originals go under `.chrono-harness/state/`.

Update behavior, acceptance and prerequisites in the implementation PR. Run `mise exec -- chrono-spec list runner` from the organization entry repository. See the [product catalog](spec/catalog.json) and [SPEC protocol](https://github.com/chrono-harness/chrono-harness-main/blob/dev/spec/graph.md).
