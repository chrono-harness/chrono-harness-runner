# Develop chrono-harness-runner

[简体中文](USAGE.zh-CN.md) · [Product guide](../README.md) · [Contributor guide](../CLAUDE.md) · [Project directory](https://github.com/chrono-harness/chrono-harness-main)

Use `dev` for development and pull requests. Stable versions ship from `main`.

## Install the tools

From the checkout root, trust this configuration once. At the start of a task, run setup and reread [AGENTS.md](../AGENTS.md) or [CLAUDE.md](../CLAUDE.md) after it succeeds. Setup refreshes the managed English instructions.

```sh
mise trust
mise run harness-setup
```

Each setup selects the latest public stable release of each selected Chrono tool. It checks the platform digests before publishing `.chrono-harness/state/tool-selection/versions.toml`. The [mise selector](../.config/mise/conf.d/selected-chrono-harness.toml) reads that receipt for subsequent commands. The [base recipe](../.config/mise/conf.d/chrono-harness.toml) supplies defaults before the first successful installation and keeps Rust paired with Verus.

To try previews once, run `CHRONO_TOOL_CHANNEL=preview mise run harness-setup`. This override also accepts `stable` or an exact `v` tag published for every selected tool. Run ordinary setup to restore the repository selection. For a persistent override, keep `tool_versions` in [template answers](template-answers.yml) and the corresponding [request](installer/request.json) selectors in sync. These choices apply on branches, tags and detached HEAD.

If installation fails, inspect the error before retrying. The previous receipt may still be active. Check `mise which chrono-harness` and `mise exec -- chrono-harness --version`. Commit any refreshed guide with the candidate before checking it. [CI](../.github/workflows/check.yml) installs its released tools through separately pinned Actions updated by Dependabot.

<a id="本仓验证"></a>
## Verify a change

From the repository root run `mise exec -- ./check.sh`. See the [product](../crates/runner) and [native tests](../crates/runner-tests).

PRs check the candidate with a released Runner and [check.json](check.json). For a committed development branch, the baseline is the merge base with local `origin/dev`. An integrated commit uses its first parent. Uncommitted changes select native checks of the current source.

To reproduce a fixed range from a clean candidate, set `base_oid` to the full ID of an available baseline and run `CHRONO_CHECK_BASE="$base_oid" mise exec -- ./check.sh`. Supply a fixed baseline when the target branch or parent is missing. For a full native check of current source, run `mise exec -- ./check.sh --native`.

## Check a pull request

Run `mise exec -- chrono-pr pr-reminders` for local reminders. Query GitHub with `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA` using the PR number and full head commit.

<a id="工作树自动维护"></a>
## Automatic worktree maintenance

Running `mise run harness-setup` from the main checkout installs the [pinned worker](maintenance-worker.toml). Every two hours it checks this repository's [cleanup policy](cleanup.json). After six continuous idle hours in a linked worktree, the worker checks for active users and preserves the source before cleanup. The original branch stays unchanged. Protected directories stay in place. For recovery, use the [worktree instructions](https://github.com/chrono-harness/chrono-harness-worktree/blob/v0.1.36/README.md#到期工作树在哪一轮进入清理) to find the original commit, index and working tree references in the receipt.

CI and linked checkouts skip installation. `CHRONO_WORKTREE_TIMER=off mise run harness-setup` skips installation for this invocation only. To disable an installed service, run `mise exec -- chrono-worktree host-maintenance-uninstall --host-root . --label-prefix chrono.worktree` from the main checkout.

During idle cleanup, the worker keeps the offline `target/native-check-bootstrap` symlink, the PR reminder database and its SQLite sidecars in place. A match protects the checkout from removal. Other undeclared files still block preservation. Independent caches keep their existing release and age checks. Remove the in-place rules before downgrading below Worktree 0.6.0.

### Clean native scratch in linked checkouts

After setup in the primary checkout, run `mise run harness-bind-scratch`. Repeat after changing the selected Host Bootstrap version or installation path. This records only the verified absolute executable path in `.chrono-harness/state/linked-scratch-producer`. The scheduled worker needs no mise lookup. Missing bindings and digest mismatches preserve the scratch directory. Rerun setup and binding in the primary checkout to recover.

Worktree 0.6.0 or later reads the [linked maintenance selection](worktree.json) and runs the [adapter](maintain-linked.sh) on handed-off checkouts with a populated `.chrono-harness/state` while holding the machine and checkout leases. Host Bootstrap checks legacy scratch in `target/native-checks` first, then current scratch after success. Each requires 86400 seconds after the last write or failure and the producer's ownership, reader and diagnostic checks.

This host also selects `--cargo-incremental`. The adapter checks `target`, `target/native-cargo`, `target/<number>-<task>` and `.chrono-harness/state/<number>-<task>/target` for Cargo's cache tag and debug lock file. It uses Git and lsof to check tracking and readers. Only single-link rustc objects, pre-LTO bitcode and cache tables in `debug/incremental` qualify after a full day without changes. Links, another checkout, recent writes or an inconclusive reader check prevent cleanup. Build scripts, failure binaries, reports, lock files, shared metadata and other outputs stay in place. Cargo rebuilds missing incremental data on demand. Remove the argument to stop this selection.

Inspect `linked_scratch_maintenance` and the process streams in the scheduled receipt. An executed operation may report zero removals. Remove the selection from the coordinator commit before downgrading the worker.
