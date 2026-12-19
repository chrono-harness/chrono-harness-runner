# Develop chrono-harness-runner

[简体中文](USAGE.zh-CN.md) · [Product guide](../README.md) · [Contributor guide](../CLAUDE.md) · [Project directory](https://github.com/chrono-harness/chrono-harness-main)

Use `dev` for development and pull requests. Stable versions ship from `main`.

## Install the tools

From the checkout root, trust this configuration once. At the start of a task, run setup and reread [AGENTS.md](../AGENTS.md) or [CLAUDE.md](../CLAUDE.md) after it succeeds. Setup refreshes the managed English instructions.

```sh
mise trust
mise run harness-setup
```

The default `pinned` policy reads the [mise recipe](../.config/mise/conf.d/chrono-harness.toml). In [template answers](template-answers.yml), `tool_versions` selects `stable`, `preview` or an exact tag per tool. To try each selected organization tool's latest preview, run `CHRONO_TOOL_CHANNEL=preview mise run harness-setup`. Substitute `stable` or an exact `v` tag as needed. Restore the repository selection with ordinary setup. The same rules apply on branches, tags and detached HEAD.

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
