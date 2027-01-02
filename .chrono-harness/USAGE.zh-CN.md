# chrono-harness-runner 使用说明

[English](USAGE.md) · [产品指南](../README.zh-CN.md) · [贡献说明](../CLAUDE.zh-CN.md)

## 安装与版本选择

组件的用途、开发仓库和示例见 [Chrono Harness 用户与开发者入口](https://github.com/chrono-harness/chrono-harness-main/blob/dev/README.zh-CN.md)。

`chrono-harness-runner` 提供 `chrono-harness` 命令和同名 Rust 库。宿主提供检查配置，runner 调用判官并返回真实退出状态与报告。

开发分支为 `dev`。日常 PR 合入开发分支，正式版从 `main` 发布。

首次检出运行 `mise trust` 和 `mise run harness-setup`。每次安装默认选择各项 Chrono 工具最新的公开正式版，核验平台摘要后写入 `.chrono-harness/state/tool-selection/versions.toml`。[mise 选择配置](../.config/mise/conf.d/selected-chrono-harness.toml)供后续命令读取收据。[基础配方](../.config/mise/conf.d/chrono-harness.toml)提供首次安装前的默认值并保持 Rust 和 Verus 配对。

临时试用测试版可运行 `CHRONO_TOOL_CHANNEL=preview mise run harness-setup`。也可指定 `stable` 或所有已选工具均已发布的精确 `v` 标签。再次运行普通安装可恢复仓库选择。长期覆盖单项选择时，保持[模板答案](template-answers.yml)中 `tool_versions` 与[安装请求](installer/request.json)的对应选择一致。分支、标签和 detached HEAD 遵循同一顺序。

安装失败时先检查错误，旧收据可能仍在生效。用 `mise which chrono-harness` 和 `mise exec -- chrono-harness --version` 核对实际命令。若指南有更新，随候选提交后再验证。[CI](../.github/workflows/check.yml) 的发行工具由独立固定的 Action 安装，通过 Dependabot 更新。

开始任务时运行 `mise run harness-setup` 刷新根指南，成功后重新阅读本仓的 `AGENTS.md` 或 `CLAUDE.md`。[中文贡献说明](../CLAUDE.zh-CN.md)列出本仓开发步骤和同版本中文规则的读取方式。

用 `mise exec -- chrono-pr pr-reminders` 查看本地提醒，再运行 `mise exec -- chrono-pr pr-status --pr NUMBER --head-sha SHA` 查询 GitHub。

## 本仓验证

产品位于 [`crates/runner`](../crates/runner)。原生测试位于 [`crates/runner-tests`](../crates/runner-tests)。检查配置位于 [`.chrono-harness/check.json`](../.chrono-harness/check.json)，本仓 PR 会用已发布的 runner 检查候选。在仓库根目录运行 `mise exec -- ./check.sh`。已提交的开发分支以本地 `origin/dev` 的共同祖先为基线，已合入的提交检查其第一父提交。工作树有待提交文件时，执行当前源码的原生检查。

本仓 PR 使用已发布的 runner 核对候选。复验特定范围时，在干净候选检出中运行 `CHRONO_CHECK_BASE="$base_oid" mise exec -- ./check.sh`。没有本地目标分支或父提交时，提供已有的固定基线。要执行当前源码的完整原生检查，运行 `mise exec -- ./check.sh --native`。

## 工作树自动维护

在主检出运行 `mise run harness-setup` 会安装[固定版本](maintenance-worker.toml)的维护程序，每两小时检查一次[本仓登记](cleanup.json)。关联工作树连续闲置六小时后，维护程序核对使用者并先保全源码。原分支保持不变。未解除保护的目录继续保留。需要恢复时按[工作树恢复说明](https://github.com/chrono-harness/chrono-harness-worktree/blob/v0.1.36/README.md#到期工作树在哪一轮进入清理)读取回执中的原提交、暂存和工作区引用。

CI 和关联检出跳过安装。`CHRONO_WORKTREE_TIMER=off mise run harness-setup` 只跳过本次安装。停用已有服务请从主检出执行 `mise exec -- chrono-worktree host-maintenance-uninstall --host-root . --label-prefix chrono.worktree`。

空闲清理会原址保留离线链接 `target/native-check-bootstrap`、PR 提醒库及其 SQLite 伴件。命中时保留整棵工作树。其他未声明的文件仍会阻止保全。独立缓存沿用原有交接和期限条件。降级到 Worktree 0.6.0 之前的版本前，先移除原址保护声明。

### 清理关联工作树的原生检查暂存

主检出完成安装后，运行 `mise run harness-bind-scratch`。Host Bootstrap 选版或安装位置变化时重新运行。该操作只将核实过的程序绝对路径写入 `.chrono-harness/state/linked-scratch-producer`，定时服务无须调用 mise。缺少绑定或摘要不符时保留原目录。在主检出重新安装并绑定即可恢复。

Worktree 0.6.0 及以上版本读取[维护配置](worktree.json)，持有机器与检出租约时运行[适配脚本](maintain-linked.sh)。仅对已交接且 `.chrono-harness/state` 非空的检出派发。Host Bootstrap 先处理 `target/native-checks` 的旧格式，成功后处理当前格式。两者都要求距最后写入或失败已满 86400 秒，且通过生产者的归属、读者和诊断交接检查。

本仓另选 `--cargo-incremental`。适配脚本在 `target`、`target/native-cargo`、`target/<编号>-<任务>` 和 `.chrono-harness/state/<编号>-<任务>/target` 下核对 Cargo 缓存标记和调试构建锁文件，用 Git 与 lsof 核实跟踪及占用情况。仅在 `debug/incremental` 已满一天无改动后回收 rustc 的单链接对象、预链接位码和增量缓存表。遇到符号链接、其他检出、近期写入或占用不明时保留。构建脚本、故障程序、报告、锁文件、共享元数据及其他产物保留原位。Cargo 可按需重建缺失的增量数据。移除该参数即可停止这项选择。

在定时回执的 `linked_scratch_maintenance` 和进程输出中核实结果。执行成功时清理数量可能为零。降级工作器前，先在协调根提交中移除该配置。
