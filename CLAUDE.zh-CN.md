# chrono-harness/chrono-harness-runner 工作说明

[English](CLAUDE.md)

组件的用途、开发仓库和示例见 [Chrono Harness 用户与开发者入口](https://github.com/chrono-harness/chrono-harness-main/blob/dev/README.zh-CN.md)。

`chrono-harness-runner` 提供 `chrono-harness` 命令和同名 Rust 库。宿主提供检查配置，runner 调用判官并返回真实退出状态与报告。

## 本仓开发

本仓安装和 PR 查询命令见 [USAGE.zh-CN.md](.chrono-harness/USAGE.zh-CN.md)。

产品位于 [`crates/runner`](crates/runner)。原生测试位于 [`crates/runner-tests`](crates/runner-tests)。检查配置位于 [`.chrono-harness/check.json`](.chrono-harness/check.json)，本仓 PR 会用已发布的 runner 检查候选。在仓库根目录运行 `mise exec -- ./check.sh`。已提交的开发分支以本地 `origin/dev` 的共同祖先为基线，已合入的提交检查其第一父提交。工作树有待提交文件时，执行当前源码的原生检查。

复验特定范围时，在干净的候选检出中运行 `CHRONO_CHECK_BASE="$base_oid" mise exec -- ./check.sh`。

本仓逐文件登记受 Git 跟踪的输入。升级模板或切换选项时，在同一提交更新 [FILEMAP](.chrono-harness/FILEMAP.json)，登记新增、删除或改名的文件，包括规则选择和随附许可。CI 用变更前后两个提交各自的登记检查实际文件。

日常开发和 PR 使用 `dev`，正式版本从 `main` 发布。

首次检出时，在仓库根目录安装本仓选定的工具。

```sh
mise trust
mise run harness-setup
```


本仓选装的工具为 `cache`、`ci`、`diagnostics`、`distribution`、`harness`、`host-bootstrap`、`host-release`、`inputs`、`instructions`、`judge-ci`、`judge-cost`、`judge-filemap`、`judge-mixed`、`judge-projects`、`registration`、`judge-routes`、`judge-workflow`、`pr`、`test-git`、`worktree`、`verus`。

本仓安装选择保存在 `.chrono-harness/template-answers.yml`。默认跟随各项 Chrono 工具的正式版，`.config/mise/conf.d/selected-chrono-harness.toml` 读取安装收据中的版本和校验值。`.config/mise/conf.d/chrono-harness.toml` 保持 Rust 和 Verus 配对。

## 基础指令

默认采用上游全部现有规则和以后新增的规则。`.chrono-harness/rules.json` 中的 `{"mode":"all"}` 表示全选。要屏蔽个别规则，在 all 模式设置 `exclude`。要只选几条，设置 `mode` 为 `only` 并填写 `include`。要关闭继承，使用 `{"mode":"off"}`。

在仓库根目录运行 `mise run harness-setup` 刷新英文主指南。上游不可达时，命令报告失败并保留已有正文。宿主追加说明写在生成块外。查阅[中文来源说明](docs/licenses/methodology-attribution.zh-CN.md)、[英文来源说明](docs/licenses/methodology-attribution.md)和 [Apache-2.0](docs/licenses/trureturing-Apache-2.0.txt)。

按[本仓选择](.chrono-harness/rules.json)读取[同次发布的完整中文规则](https://github.com/chrono-harness/chrono-harness-instructions/blob/8dcd13aca90e4ec070799c7b94e22cfcf90b0835/rules.json)。安装命令生成英文主指南，中文规则保留在相同发布提交的独立文件中。
