# Chrono Harness Runner

[English](README.md) · [开发与安装](.chrono-harness/USAGE.zh-CN.md) · [贡献说明](CLAUDE.zh-CN.md) · [产品规范](spec/catalog.zh-CN.json)

`chrono-harness-runner` 提供 `chrono-harness` 命令和同名 Rust 库。宿主提供检查配置，runner 调用判官并返回真实退出状态与报告。

## 使用

预览版从已合入 dev 的提交打标签，正式版从 main 发布。每个版本在本仓构建 Linux x86_64 和 macOS arm64 的单个 `chrono-harness` 二进制，并附 SHA256SUMS。下载所需标签的二进制和校验文件，验算目标平台的 SHA-256 后将它安装为 `chrono-harness`。升级或回退时按同样方式替换该程序。宿主启用运行日志时，runner 通过已安装的 chrono-diagnostics 命令写入日志。

在仓库根运行 `cargo build --locked --package chrono-harness`，再运行 `target/debug/chrono-harness --help`。日志和报告的位置由调用宿主选择。

在已配置的宿主根目录运行 `chrono-harness check`。可用 `chrono-harness check --unit ID` 单独检查已登记的单元，或用 `chrono-harness check --collect` 收集结果。帮助和用法提示依次采用 `LC_ALL`、`LC_MESSAGES`、`LANG` 中首个非空值。使用 `zh`、`zh-CN` 或 `zh_CN.UTF-8` 查看中文，其他设置默认英文。

## 从失败定位进程

短命令 `chrono-harness check` 优先显示失败操作、退出码或信号及该次操作的记录，另列依赖阻塞。
例如 `verify.arithmetic` 退出 1 时，可从行内的原件路径查看验证进程的 stderr。
如果显示 `/tests/executed/1`，请打开 `Original report` 指向的报告，按这个 JSON 指针读取第二个执行记录。
指针前有 `expand-scoped-report` 时，先用上方同名操作恢复逻辑报告，再按指针读取。
没有进程回执时显示 `no process receipt`，阻塞而未运行时显示 `not run`。

用 chrono-ci 的 `trace-run-v1` 找到运行、生产尝试和单元。按 `operations[].source` 的文件和 JSON 指针取出当次操作，核对 `operation`、`receipt.plan`、`receipt.digest` 和原始 `status`。每次尝试各保留自己的来源。重试沿用旧产物时仍以生产尝试为准。按同一操作分别查看首次失败和后续尝试。

向 `chrono-harness judge-evidence-v1` 逐行发送 JSON，指定 `operation` 为 `process-trace`，将该项 `receipt.process` 放入 `process`。Git 引用还需传入原请求的 `request_git_facts`。退出 0 表示协议服务正常，逐行查看 `Ok` 或 `Err`。查询核对原始输出摘要，仅返回进程标识、摘要、流完整性、错误码、退出和收尾状态。按同一来源可在有权读取时回查完整首错。

`declared_stdin_sha256` 标识计划输入。新回执的 `stdin_write` 给出管道接受的字节数、前缀摘要、完成标志与系统错误号。子进程可以主动关闭输入并正常退出。旧回执无写入证据时返回 null。`stdin_read` 保持 unknown。只有输入观察明确绑定这次操作时，才能另行认定实际读取。作业内出现文件不能证明这一点。

调用方按原保管政策决定访问范围。受限、过期或缺件时省略原件，改传 `unavailable` 的 `restricted`、`expired` 或 `missing`，结果只有 unknown 及对应缺口。查询不读取路径、不恢复原件、不重跑任务。

## 执行命令和记录进程

### 本地批量查询

一次性 JSON 查询的两端都使用 [chrono-bulk](crates/bulk/src/lib.rs)。调用方用最终请求、各方向的管道预算和业务上限创建 `Exchange`，用 `configure` 设置直接子进程的环境，用原命令发送 `input`。接收方把操作名和自身上限交给 `Receiver::from_env`，读取一次后沿用原解码器，最后用 `write` 写出编码结果。未协商仍走原协议。调用方先核实进程终态，再用 `finish` 取回原始响应。失败时释放本次交换，禁止为切换通道重放命令。

请求和响应各自达到 64 MiB 或超过较小管道预算时走文件。即使走管道也要为本次协商创建私有临时目录。文件方式要求对应流能装下 80 字节的 SHA-256 回执，保留前缀 `chrono-bulk-v1 `。校验固定文件名、私有访问权限、单一硬链接、设备号、inode、操作、原请求身份和字节长度。两端都能设定小于 256 MiB 的业务上限。命令、Git 和业务约束继续有效。发送大载荷前应先部署支持该协议的接收方。进程记录保留实际传输字节。

`CHRONO_BULK_V1` 仅供当前操作使用。嵌套查询应替换或移除它。Runner 用 `CHRONO_BULK_DATA_SHA256` 记录发给数据操作的协商全文摘要。判官若把这份协商原样转交另一项 Runner 服务，该服务使用自己的普通输入输出。新协商或直接发给本服务的协商仍须通过完整验证。

普通命令继承环境时移除这两个传输变量。通过命令头指定新的协商。Runner 仅为匹配单一操作的协商补充作用域，并记录实际发给子进程的环境。绑定程序摘要的命令继续严格使用声明的环境。

协商后的 `installed-query-v1` 在选择目标环境后为内部操作另建交换。`judge-pipeline` 的准备阶段统一绑定 `prepare-command-v1`，允许适配器原地替换为另一程序。后续数据命令绑定各自的操作名。外层判官密封请求和证据保留原有上限。

已准备的短检查通过 `ci_response_original` 声明接收能力。最终响应超过管道预算或达到 64 MiB 时，判官可返回含完整响应路径、长度与摘要的短响应。单件原件连同末尾换行仍受 64 MiB 限制。Runner 分别核验两份响应，归档完整原件及其依赖，保留进程实际写入的标准输出供回放。
一次性 JSON 查询 `compiler-output-v1`、`observed-tool-v1`、`source-coverage-v1` 与 `judge-evidence-v1` 支持同一协商。证据帧仍包含末尾换行且不超过 128 MiB。持续交互的会话、Cargo 归档与可执行文件选择不设置该变量。

`chrono-harness run-command-v1` 在当前目录按宿主提供的命令、环境、时限和输出限额运行外部程序。stdin 第一行是 JSON CommandSpec，另可提供 `expected_sha256` 固定程序身份。其余字节原样送入子进程。命令头最多 1 MiB，输入最多 64 MiB。执行成功后，首行 JSON 含 `exit_code`、`stdout_length` 和 `stderr_length`，随后依次为原始 stdout 和 stderr。执行器失败返回 2，在 stderr 输出原错误。

`chrono-harness observed-command-v1` 用于发布流程的实时转发和进程回执。请求首行含 `command`、`expected_sha256`、`timeout: {"secs": ..., "nanos": ...}`，其余字节是原 stdin。大小限制同上。回复每帧为一个类型字节、八字节大端长度和载荷。O 和 E 分别是当场读取的有界 stdout、stderr。唯一末帧 T 是 JSON，含两流的长度、SHA-256、完整性标记、实际 PID、执行身份、退出码、信号和执行错误。启动前失败或传输错误在 stderr 报告，程序退出 2。

登记判官在历史格式迁移时调用 `chrono-harness record-command-v1`。命令使用与 `run-command-v1` 相同的有界请求头和原始 stdin，必须提供 `expected_sha256`。stdout 返回执行引擎生成的完整 JSON 进程记录，包括实际启动信息、子进程回收结果、原始输出及退出状态。消费者从记录读取子进程的失败。获取记录前发生的错误写到 stderr，CLI 退出 2。

`chrono-harness inherited-descriptors-v1` 校验并报告当前是否继承了所有权描述符。`chrono-harness exec-with-descriptors-v1 PROGRAM [ARGS...]` 将租约交给实际程序，在同一 PID 上执行它，沿用调用方提供的当前目录、环境和标准流。

`installed-query-v1` 按调用方声明的工作目录、程序、操作与环境执行已安装的 JSON 查询，保留原输出。调用方用 `inherited` 保留启动坐标，或用 `search-path` 指定登记查询只继承 PATH。

在 Unix 上，从 `CHRONO_PROCESS_FDS` 读取当前租约。命令或后代仍需租约时，应保持这些描述符打开。受管启动替换继承编号，父进程的标志保持不变。私有副本从 202 起分配并跳过 255。只有高位分配返回 `EMFILE` 时才尝试 10 至 197 的空位。没有安全空位时，启动失败并保留系统原错。

runner 的生产和专属测试包各有 Cargo manifest，构建时读取仓库根目录的 Cargo.lock。使用宿主日志时，在 PATH 中安装本仓清单固定的 chrono-diagnostics。它通过 cli-events-v1 写入宿主选择的滚动文件，接收真实进程的 PID、span、退出状态和诊断。原生输出发布失败时，runner 把同一个 Rust I/O 错误留给调用方，并将错误记录送到 diagnostics 的显式 stderr 输出接口。

## 判官调用与证据

`chrono-harness judge-command-v1 NAME VERSION PROGRAM OPERATION ERROR_CODE --protocol chrono-judge/v1` 将同一个已封存请求交给单独安装的判官。runner 负责解析请求、校验封存、解析宿主配置、限制进程以及写出原生响应。PROGRAM 的 stdin 含 `request` 和从该宿主选出的 `protocol`，stdout 返回 `status`、`findings` 和 `outputs`。调用方声明接纳或传输失败时对外使用的错误码。`prepare-command-v1 PROGRAM OPERATION` 使用同一套请求和进程限制，接收绑定 request_id 的 judge-pipeline 输入生产者响应，包括业务失败时已记录的 outputs。

已安装的外部判官可将协议处理交给 `chrono-harness judge-pipeline NAME VERSION PRODUCER OPERATION EVALUATOR OPERATION --protocol chrono-judge/v1`。runner 在已登记的限额与环境下，向输入生产者发送封存请求。生产者返回请求 ID、观察到的输出以及准备好的 JSON 或原错误。求值程序只读取该 JSON，返回状态、findings 与 outputs。两个程序均通过标准输入输出通信，响应共享请求身份，重复输出键会报错。

`judge-command-v1` 的 `--inherited` 选项供保留原启动坐标和环境的判官使用。它将已核验的请求作为 `{"request":...}` 传入求值命令；准入失败使用 fail 和原错误前缀。

`judge-command-v1` 的 `--admission-result` 选项将 `{"request":请求,"admission":{"Ok":null}}` 或带原错误的 `{"Err":"…"}` 交给独立判官。判官可对准入失败使用其已登记的 finding 和严重程度。

安装的判官通过 `judge-command-v1` 返回决策时，可以在 `evidence` 数组里列出已生成的证据文件。runner 将其路径、SHA-256 和种类随判官响应交给实际调用方，省略该字段表示没有证据文件。

独立安装的判官在宿主 `.chrono-harness/bin/<程序名>` 登记入口。末端链接可指向工作树外同名普通文件。判官表使用 schema 2，初始配置使用 `chrono-initial-check/v2`。独立安装的判官先保存 `--version` 的完整输出，再按本次观察的程序摘要执行，执行中变化会使本次证据失效。报告中的 `process.judge_version_process` 保存版本进程原件，归档读取只需原请求、登记和报告。宿主内普通文件沿用直接调用。

登记判官可以在候选根目录向 `judge-evidence-v1` 提交 `{"operation":"bound-judge-path","binding":...}`。成功返回经过路径安全检查的可执行文件绝对路径，调用方据此核对自己的执行身份。登记判官通过 `judge-evidence-v1` 的 `registry-identity` 解析固定登记文档的配置身份，通过 `report-paths` 检查报告路径与证据路径冲突。`validate-git-declaration`、`validate-preparation-declaration` 和 `credential-environment` 接受原配置文档并执行 runner 的对应规则。

`chrono-harness judge-evidence-v1` 读取逐行 JSON 并逐行回复 `{"Ok":值}` 或 `{"Err":"错误"}`。workflow 通过 `expand-record`、`check-process`、`report-transport-bytes` 和 `retained-judges` 重放 runner 报告。`retained-judges` 校验封存的原请求、登记顺序、每个实际进程的原始流与响应，返回所选判官的输入请求和汇总状态。首次登记判官通过 `validate-initial-request` 和 `validate-initial-profile` 校验单端点请求的封存身份、执行限制及判官登记。协议还提供严格 JSON 解码（`decode-json`）、原请求校验（`validate-request`）和按选择计算执行单元（`required-units`）。`retained-artifacts-v1` 的 `checked-path` 核对已登记相对路径的符号链接，读取租约仍由同一保管会话持有至 EOF。

项目收集器通过 `judge-evidence-v1` 的 `unit-tests`、`collection-paths`、`artifact-directories` 和 `retained-entry` 核对已登记的测试、收集路径与封存的启动命令。`selected-host-config-v1` 从标准输入读取宿主配置的相对路径，输出当前平台选中的配置。

`check-invocation-v1` 在 `template` 模式核对原始入口、参数模板和绑定，在 `request` 模式核对封存请求、宿主配置的规范入口和短式准备原件。成功输出 JSON null，失败返回 2 并写明原因。

工作树参与本地完整检查时，`check-invocation-v1` 接受 `{"mode":"local-preparation","request":...}`，按 runner 的当前合同核对输入、选定 profile 和原件绑定并返回 `null`。`{"mode":"participation","config":...}` 返回配置中登记的工作树参与动作或 `null`。两者均为可选的 runner 检查集成。

scoped CI 在 `judge-evidence-v1` 中使用 `scoped-report-path` 和 `scoped-reference-publication` 查询当前 profile 的发布合同，使用 `checkout-index-issue` 核对固定工作树的 index 标志。`check-invocation-v1` 的 `scoped-request` 模式接收完整 scoped request、其登记配置和 `admit_entry`。本地执行和离线收集由同一入口核对适用的原调用参数和准备阶段身份。

直接运行 scoped 检查且配置没有准备阶段时，判官继承调用者环境。返回和落盘的报告在 judge.environment 中按变量名保存值的 SHA-256，judge.environment_representation 标为 sha256。judge.environment_digest 绑定运行时的完整有效环境。显式 unit 的 judge.unit_environment_digest 绑定三个按顺序排列的 JSON 元素：原始环境摘要、逐值身份对象、程序候选列表。裸程序名的 judge.program_candidates_sha256 按生产者 PATH 顺序记录每个候选绝对路径的 JCS SHA-256；含斜杠的登记路径在三元组中使用 null。 判官的 stdout 和 stderr 保留原始内容。

带执行单元的完整报告超过登记预算时，Runner 使用 `chrono-scoped-report/v1`。收集方先核对物理文件的摘要，
并用登记的 `report-transport-bytes` 核对文件字节和各判官原始输出的总量。
压缩后仍超限时，错误给出请求、Git 观察、内嵌压缩流和判官输出字段各占的字节数。
其中 `other_metadata` 加 `judge_stored_hex` 等于物理报告大小，物理报告大小加各判官原始 stdout、stderr 长度等于计费总量。
`judge-evidence-v1` 的 `expand-scoped-report` 操作接受 `report`，从保留的进程标准输出恢复判官响应，
并按 `derived_fields` 恢复重复的汇总字段。随后用 `retained-judges` 验证原始请求和进程。
已发布的内联报告也可以读入。归档、传输和恢复使用原始物理文件的摘要。

## 原件保管与回收

宿主安装了 runner 后，使用 `chrono-harness retention --host-root . --install-default .chrono-harness/default-retention.json` 初始化保留策略。默认文件由宿主模板提供。已有普通策略保留原字节，初次安装以无覆盖的写入发布完整文件。目录与符号链接会导致退出 1。成功时不输出内容。

开发机可在现有 `chrono-harness retention --host-root . --request PATH` 的 `maintain` 请求中选定成功的本地检查报告，例如 `{"operation":"maintain","expire_local_check_slots":[".chrono-harness/state/collection/check.json"]}`。宿主需启用有限的 `max_lifetime_seconds`，维护按当前发布格式校验入口。完整报告须与封存的成功原件逐字节相同，`retained-reference/v2` 的引用须匹配原件路径和摘要。读取入口与原件共用本轮字节预算。保留期限从原件创建时计算。维护在到期后核对当前代际、发布状态、持有者及读者，释放已结束的本地入口，普通回收随后清理无引用的原件。需要长期使用的结果应在窗口内转存；有外部交接义务的结果沿已有交接流程。每个槽位的处置由本轮 `local_check_slots` 报告，后续维护可重试。

### 交接仍有读者的本地检查

Runner 0.3.0 新增 `check-handoff`，用于需要独立保存的检查结果（含终态失败）。使用旧版时请保留源端原件，升级后再交接。无须保留的成功报告按普通流程到期。在源宿主目录运行受信的 `chrono-harness retained-artifacts-v1`，发送一行并保持标准输入打开。

```json
{"operation":"inventory","fact":{"action":"check-handoff","slot":".chrono-harness/state/collection/check.json"}}
```

1. 确认返回 `Ok`，格式为 `chrono-check-handoff/v1`。会话持有发布槽和本代已有的读取保护，不新增消费者或延长期限。按选定的检查核对 `outcome`、`lifetime` 和 `original`。另一个源端读者可用实际槽位和原件路径替换 `{"operation":"publication","action":{"kind":"read-selected","slot":"S","path":"P"}}` 中的 S 和 P。确认返回数字令牌。用 `release-read` 和该令牌释放，或结束会话。
2. 接收者负责存储、有效期和访问管理。选择与源宿主互不包含的规范绝对目录，按原相对路径保存 `archived_slot.path` 和全部 `members`。按 `path`、`identity`、`directory`、`bytes` 核实源对象，保留原报告及整个密封目录，包括 `publication.originals` 没列出的同级文件。使用物理独立的文件，持久化后读回，核实长度、摘要和字节。将实际读者切换到新地址，再关闭标准输入并核验会话退出状态。
3. 到期且源端读者退出后，调用 `chrono-harness retention --host-root SOURCE --request REL`。请求文件路径相对源宿主。`operation` 设为 `release-preserved`，从快照原样取出 `original`、`roles`、`archived_slot`、`sha256` 和 `length` 五项。另填 `survivor_root`（独立目录）、`survivor_path`（取 `original.path` 的值）和具体 `reason`。确认切换后才填 `current_consumers_released: true`。

v1 报告和槽位须逐字节相同，两者合计不得超过 `max_bytes_per_round` 与 64 MiB 中的较小值。v2 引用仍限 65536 字节。保留原退出码，包括检查失败 1 和传输错误 2。发生错误时保留两端和请求。中断后用原请求恢复，v1 缺槽时必须有已记录的同代退槽身份。有限回执只证明槽位和角色释放，后续回收及接收端能否持续读取分别核验。

### 保持会话打开

`chrono-harness retained-artifacts-v1` 为外部生产者在当前仓库保持一次读取作用域。每行一个 JSON 请求，回复一行 `Ok` 或 `Err`。涉及创建暂存、写原件、依赖登记、读取与消费者保管的操作使用宿主已有 retention 策略。读取能力持续到调用方关闭 stdin。持久消费者由后续的实际使用方通过原有 retention 命令释放。

bootstrap 通过 `retained-artifacts-v1` 中的 `publication` 操作创建或接管宿主登记的目录，保留读取租约、诊断和报告引用，并在完成后封存。关闭未完成的发布会释放使用权，原始状态继续交给保管者处理。需要把新取得的租约交给原生子进程时，调用方将匿名 Unix socket 用作会话 stdin，stdout 仍返回逐行 JSON。`scoped-descriptors` 从给定 `offset` 返回最多 32 个描述符。计数大于零时，同一个 socket 传递一个字节 `01` 和相应的 `SCM_RIGHTS`。计数达到 32 时，调用方继续读下一批。

同一会话可以在创建 publication 时传入 `consumer_prefix`，将待复核的消费者与目录一起登记。`create-member` 在该目录的配额内建子目录；`complete` 的 `seal: true` 核对及封存最后的成员身份。

工作树启用原件保管时，在同一 `retained-artifacts-v1` 会话中登记文件、目录及读取它们的操作。普通 JSON 请求每行返回一个 `Result`。显式发出 `explicit-read-scopes` 后，调用方为每次操作打开并关闭自己的读取范围。固定报告先用 `reference` 或 `reference-held` 登记槽位和原件。写入固定报告并同步后，用同一会话、槽位和原件调用 `settle`。普通引用随成功结算释放，`reference-held` 的句柄由调用方用 `release-read` 释放。

`observe-maintenance` 先逐行发出 `{"observation": ...}`，最后返回本轮汇总或错误。维护进程可以边读边写 inventory。对于任意长度的原件，`publish-stream` 请求给出 producer、path、length、sha256 和 outcome。收到 `{"receive": length}` 后发送恰好 length 字节，再读取最终结果。提前拒绝、复用已有原件及内容校验失败都有明确返回值。

维护服务在持有执行轮次时，用 `chrono-harness retained-artifacts-v1 --maintenance-round` 保管本轮的清单与报告。这些原件正常封存。该会话关闭前，它自身的完成和引用操作不向同一服务发送新事件。并发业务会话使用普通入口，继续发送维护请求。

工作树清理器使用 `retained-artifacts-v1` 的 `open-removal` 登记一组宿主相对路径。返回 true 时，保管进程持有这组路径的删除租约，直到输入关闭。调用方在实际删除前用 `check-removal` 再次核对租约。若要将保护传给子进程，调用方通过同一 Unix 会话的 `scoped-descriptors` 接收并传递原文件描述符。

目标均为物理目录时，复查闲置时间的清理方可在 `check-removal` 中请求 `observe_writes: true`。核对成功后返回本次申请时实际新建的路径条目和直接受影响的父目录。逐项核对相对路径 `path`、`identity`（设备、inode 和类型）以及 `stamp`（长度、修改时间秒和纳秒、状态变动时间秒和纳秒），仍需检查所有子项。再次核对不会刷新这些观测。普通核对仍返回 null。

将 `open-removal` 放在会话的第一条请求，才能同时核对会话启动时新建的保管目录和直接受影响的父目录。若首条请求失败或执行其他操作，后续申请只会报告各自的写入。

CI 输入生产者可用 `validate-preparation-request` 核对当前检出的请求并取得保留目录，使用 `retain-original-text` 按内容登记 UTF-8 原件。`identify-original` 和 `verify-original` 分别取得及核对路径与摘要。`validate-preparation-result` 核对返回结果、所用请求与实际原件。

`retained-artifacts-v1` 的外部执行者用 `begin-directory` 打开原件目录，`write-directory` 在登记目录中写入意图和结果，`execute-retained` 按命令、SHA-256、超时与输出上限执行一次，并保留 stdout、stderr 和 launch.json。`check-directory-write` 再核对保管预算。`finish-directory` 接受最终结果和输入依赖，在业务进程已结束后封存。生成分配、判定执行结果与决定释放时机由项目负责。 当外部生产者需要在创建前登记消费者时，`begin-directory` 接受 `rooted:true` 并返回库存 ID。用 `create-directory-member` 创建多个成员，每个成员可单独执行一次，stdout、stderr 和 launch.json 均归属该成员。生产者用 `reserve-directory-file` 在写入前按字节和节点占用预算，用 `validate-launch` 核对精确原件路径与 SHA-256，用 `seal-directory` 封存结果。库存查询与消费引用通过 `inventory` 操作执行，活跃读取租约由该进程持有到会话结束。

执行者用 `retained-artifacts-v1` 的 `directory-evidence` 读取操作的 stdout、stderr 原件大小与保管记录，用 `process-completion` 判断子进程是否已结束。`compact-process` 保留原字段及压缩流。`check-artifact-path` 检查登记的相对地址。规范编译命令成功返回并写入结果后，`dispose-compiler-originals` 核对同次执行的库和依赖文件的长度及 SHA-256，依照宿主保管政策释放它们。

在报告收集过程中，同一个 `retained-artifacts-v1` 会话提供 `resolve-map`、`transport-map` 和 `restage-map` 处理已登记原件，`artifact-identity` 核对摘要与长度，`read-artifact-text` 读取原文，`read-bounded-text` 执行有上限的本地读取。调用 `check-preparation` 核验准备阶段的封存输入、可选转运位置和原件映射。

离线 CI 收集器使用 `validate-portable-binding` 核验准备结果和可选转运目录，使用 `restore-scoped-process` 按调用方给定的剩余字节数重建进程回执。两项操作逐件发出 `{"read_original":{"path":"…","sha256":"…"}}`。收集器持有读取租约、核对宿主路径与配额，回复一行 `{"Ok":字节数}` 或 `{"Err":"读取错误"}`。runner 接受长度后发出一行 `{"send_original":true}`，收集器随后写入指定长度的原始字节。最后一行 `{"Ok":结果}` 或 `{"Err":"校验错误"}` 结束本次操作。

## Git 事实与执行上下文

宿主可在 `canonical_check.inputs.inherit_environment` 中单独登记 `CHRONO_CHECK_SOURCE`。输入生产者读取选择器并保留实际值的摘要。业务检查需要读取它时，宿主可选择在 `environment.inherit` 中登记。两个位置只能选择一个。

需要读取作业身份、调度结果等 CI 输入的宿主，可在 schema 5 的 `canonical_check.inputs.inherit_environment` 中列出变量名。准备器接收实际值，原始进程回执记录各值的 SHA-256。业务进程及两端输入快照继续使用 `environment.inherit`；同名重复登记或同时设置固定值会报错。

`chrono-harness git-facts-v1` 在当前宿主打开一次 Git 读取会话。stdin 和 stdout 使用逐行 JSON，每行请求得到一个 `{"Ok":...}` 或 `{"Err":"原始诊断"}`，关闭 stdin 会结束会话。首行是 `{"mode":"config","config":"…","base":"完整提交 ID","candidate":"完整提交 ID"}`，或 `{"mode":"request","request":封存请求}`。打开成功返回 `{"bound":true|false}`。单行输入上限为 64 MiB。

登记判官用 `observed` 模式提交 `config`、`candidate`、原请求的 `observations` 和可选 `base`。runner 再次核对已观察的 Git 工具与配置。`checkout-root` 读取该工具报告的检出根。`candidate-inventory` 返回候选树中各路径的 `kind`、`mode` 以及相对基线的 `delta`。首次登记没有基线，此时 `delta` 为 null。

后续请求的 `op` 可取 `delta`、`observation`，或带 `endpoint`（`base` 或 `candidate`）的 `verify-tree`、`registry-snapshot`、`checked-out-snapshot`、`json-blob`。`json-blob` 另需相对路径 `path`。快照包含登记表和独立宿主通过 `canonical_check.profile` 指定的单元配置。它返回 `originals`、`values`、`effective_path`、`selection`，检出快照还核对 HEAD 和配置原字节。发生操作错误后仍可读取该会话已执行的 Git 观察，再关闭输入并等待进程退出。

每个端点的登记快照包含 FILEMAP 根和同目录下所有匹配 `filemap.*.json` 的文件，按文件名排序。匹配区分大小写。按配置选择其他根的判官可以发送 `{"op":"filemap-at","endpoint":"candidate","path":"maps/FILEMAP.json"}`，从 `originals` 和 `values` 中逐文件取回原始文本与解析值。基线请求将 `endpoint` 改为 `base`。

跨平台汇总可在固定基线和候选的 Git facts 会话中发送 `unit-registry-snapshot`。传入 `endpoint`、来源作业记录的 `source_selection` 与 `source_binding`，取得该作业在对应端点的 `originals`、`values`、`effective_path` 和 `selection`。汇总进程用本机 Git 读取固定提交。Runner 核对候选选择表的摘要、来源平台和配置路径。v1 只按平台选取配置，禁止另传登记路径。v2 和 v3 还核对选择表中的 Git 程序与摘要。调用 `judge-evidence-v1 registry-identity` 读取这些已采集的文档时，传入该端点返回的归一 `source_selection`。直接配置的选择为 `null`。

CI 提供者用 `git-facts-v1` 的 `config` 模式打开登记的 Git 配置。它可以验证配置与提交的一致性（`verify-config`），读取 HEAD、父提交、原始文件及差异路径，按完整提交 ID 从 origin 获取已登记历史。所有原执行记录通过同一会话的 `observation` 返回。设置 `observe_failure:true` 时，打开失败也返回原始 Git 观察。

公开的 Git 会话也接受 `verify-commit` 和 `ancestors`（参数 `commit` 为完整 OID）、`check-branch-name`（参数 `branch`）及 `shallow-boundaries`。已封存请求内的读取使用同一个宿主绑定的 Git 进程记录。只检查调用方给出的分支上下文时，可以用 `{"mode":"history"}` 打开无配置的历史读取会话。历史调度可用同一会话的 `blob-bytes` 读取完整提交 ID 与仓内相对路径指定的 Git 原字节。

工作流判官可用 `{"op":"reachable-difference-count","include":"<完整 OID>","exclude":"<完整 OID>"}` 查询从 include 可达且从 exclude 不可达的提交数。会话返回无符号整数。对于已确认存在的提交，返回零表示 include 是 exclude 的祖先或与它相同。Git 退出失败或输出无效时，会话返回错误。

workflow 判官通过同一会话的 `shallow-boundaries` 读取 Git 报出的浅历史边界文件。已绑定会话的 `observation.shallow_reads` 按读取顺序保留实际路径、文件状态和当时返回的 `Ok` 或 `Err`。文件缺失和空文件的边界列表均为空，状态分别为 `absent` 和 `present`。读取失败的状态为 `error`。

`git-facts-v1` 的 `checkout-excluding` 接收宿主登记的 `artifacts` 路径列表，返回当前固定候选的 HEAD、跟踪变更、范围外的未跟踪路径和 index 标志。项目判官在执行前后使用同一 Git 读取会话核对候选输入，并将 Git 观察纳入响应。

候选树的 gitlink 必须与父仓 stage 0 索引一致，并在同一提交的普通 `.gitmodules` blob 中声明。空的未初始化目录只验证父仓 gitlink。已初始化的子模块还须在固定提交上，索引和实际文件须匹配子树，且不能有未跟踪文件，包括忽略文件。缺失、索引或提交变动、隐藏索引条目及嵌套 gitlink 均按父仓路径报告。`tree-entries` 保留父树的 `160000`、`commit` 和原 OID。读取子文件的操作另需登记其输入。

CI 判官通过同一 `git-facts-v1` 进程读取两个固定提交的原件。开场 `{"mode":"scoped","config":null,"base":null,"candidate":"完整 OID"}` 使用普通 Git。登记了 Git 观察时提供 `config`，打开失败会返回原观察。需要为收集准备请求时，使用 `prepared-collection`，提供 `config`、`base`、`candidate`、`context`、`scope` 和目标 `judge`。回复同时包含封存的 `request`、选定的 `config` 和读取绑定 `bound`。后续 `tree-entries` 返回指定端点每个路径的 mode、kind、OID，`registry-at` 按给定登记路径返回原文和有效配置，`blob-batch` 按输入路径顺序返回原始字节。所有这些读取都记入该进程的 `observation`。

`prepared-collection` 的基线树只供本次采集使用。调用方须在关闭会话前完成读取。Runner 在 `.chrono-harness/state/collection-baselines/` 下创建独占目录，继续按匹配的 `full-original` 策略限制导出字节数。每个目录有一份 `.owner-v1` 记录，不为临时成员登记清单。会话关闭或返回错误时，Runner 核对目录身份后回收整棵树。正式检查的报告、恢复原件和交接仍按原保管策略管理。

采集进程被强制终止后，下一次采集或显式选择的维护轮次会检查标记是否已满 24 小时，目录内最近写入是否已满 6 小时。只有独占锁可用、发起采集的父进程已退出、Git 索引与提交没有受保护的源码且身份仍匹配时才回收。Judge CI 的 Reader 直接启动 Runner，沿用同一 PID 的 exec 转交。调用方须在消费完毕前存活。PID 复用或无法核对时保留。旧版无标记目录、目录替换和额外的同级文件均不自动处置。

在已采用保留策略的宿主上，持有机器锁的协调者可向已有 `retained-artifacts-v1` 会话发送一行请求。

```json
{"operation":"observe-maintenance","expire_local_check_slots":[".chrono-harness/state/collection/check.json"],"expire_collection_baselines":true}
```

两个选项默认均关闭。选中的报告槽先按独立维护的同一条件判断，再统一遍历一次账本。末行结果的 `local_check_slots` 记录各槽状态。每条 `collection-baseline` 观察给出路径、状态和原因，末行 `collection_baselines` 汇总 removed、retained 和 failed 数量。选中项缺结果、槽状态为 `not-established` 或存在失败项都表示维护不完整。先升级 Runner，再启用选项。

收集会话持有准备出来的基线快照，直至宿主关闭 stdin。启用保管政策时，最后一个读取租约结束后由已登记的维护程序按期回收。普通宿主的临时目录在会话退出时回收。

新封存的执行单元请求在 `observations.verified_registry_batches` 登记固定端点的快照读取方式。绑定的 Git 读取器用实际进程验证该提交和树，再批量取得该端点的登记文档与 FILEMAP 分片。判官收到每个文件的原始字节与解析值。批次与封存请求重复的 stdout 继续按原有摘要和长度恢复。

在执行单元的判官响应中，Git 进程记录可用 `chrono-request-git-process/v1` 将本次观测的 stdout 绑定到同一请求的 `observations.git_facts.processes[stdout_from_request]`。每次调用保留自己的参数、退出、stderr、stdout 长度和摘要。调用 `judge-evidence-v1` 的 `expand-process` 时传入这条 `process` 和原请求的 `request_git_facts` 即可读取原始字节。请求选择 `git_environment_from_request` 时，后续 Git 进程用 `environment_from_request` 标记与它环境完全相同的原请求进程。重放时对照该进程的环境摘要，并保留本次进程的独立身份。超限错误显示报告元数据字节和各判官实际 stdout、stderr 的长度。

### 按操作登记工具版本

v5 的 `runner` 只保留 `path`，`tools` 保留 `version_argv`。按平台选择配置使用 `chrono-git-configs/v1`。删除 `expected_version`、预存摘要和判官版本字段，填 `null` 也会被拒绝。首个受控进程提供本次执行的程序摘要。每次独立运行都重新观察。版本适配器支持 GNU Bash 发布版的完整多行输出。

需要某个版本引入的功能时，在工具行填写非空的 `version_requirements` 数组，省略精确版本。每项用 `consumer` 标明 `facts_git`、输入生产者或工作树参与动作的 `operation`，用 `feature` 命名功能。每个调用方的同一功能只登记一次。`minimum` 为三段不带前导零的十进制无符号整数，各段最大为 u64 上限。只有相关操作才比较版本。版本输出可为单个版本、工具名加版本或 Git 的 `git version` 加版本，支持 `v` 前缀和 `(Apple Git-154)` 这类括号注解。预发布或含糊的输出无法证明满足最低版本。

判官将一个 JSON 对象写入 `chrono-harness tool-version-v1` 的标准输入并关闭输入。含空白在内的完整请求最多 64 MiB。若读取失败、存在第二个值或请求超限，命令退出 2，不输出成功结果。例如 `{"requirements":[{"consumer":"prepare.local","feature":"read-manifest","minimum":"0.2.0"}],"consumers":["prepare.local"],"stdout":"producer 0.2.1\n"}`。成功输出 `{"ok":true}` 并退出 0。登记错误、版本不足或无法确认时在标准错误给出原因并退出 2。空 `consumers` 只核对登记语法。调用方负责核对引用、实际探测成功及进程身份。

## 编译器输出与库

独立 bootstrap 通过 `compiler-output-v1` 提交编译器合同、原始 Cargo-Verus 输出行、dep-info 和逐文件绑定。操作为 `validate-contract`、`proof-rows`、`dependency-paths`、`dependency-header`、`dependency-matches`。对生命周期报告中的 `managed_process`，`judge-evidence-v1` 的 `expand-process` 校验压缩流和原进程格式，返回 stdout、stderr 原始字节、失败原因和退出码。

`compiler-output-v1` 的 `canonical` 操作返回参数是否对应登记的编译器输出；`observe` 在原工作目录读取声明的依赖文件并核对库的实际 SHA-256 与长度，在进程失败时保留原始判断结果。

同一个 Verus 操作可登记 `--crate-type=lib` 或 `--crate-type=cdylib`。参数顺序和完整 crate 验证合同相同。`-o` 和 `--emit=link=…` 指定同一个库，`dep-info` 使用库路径加 `.d`。对操作目录模板，`compiler-output-v1 bind` 为 `lib` 展开 `.rlib`，为 `cdylib` 展开 `.so` 或 `.dylib`，并同时绑定库和 dep-info。生产者须保留两份原件直到依赖它们的已登记操作结束，再按原摘要和长度释放。

宿主可在正常的消费操作里加载已观测的库。以 SPEC 发行查询为例，观察程序打开并核对同一文件描述符，调用 C ABI 符号，并记录实际参数、返回值、已登记候选及生产操作身份。消费操作可在既有 stdout 或 stderr 原件中留下收据，保留公开查询的输出格式。宿主观察程序负责检查候选、生产者和库身份，并对未实际调用的验收场景返回非零。runner 的编译证据约束 Verus 实际编译的源文件和输出库。消费收据的范围由实际观察的调用决定。

登记判官通过 `compiler-output-v1` 的 `source-declarations` 操作提交带有验证声明的文件、已登记操作及引用路径（`files`、`operations`、`reference_paths`）。runner 校验每项声明及证明根所用操作，并按输入顺序返回每条引用路径的规范性布尔值。无效声明返回原文件名和错误。

CI 的编译器输出由固定候选的 `git-facts-v1` 会话核验。候选 `tree-entries` 传入 `retain_output_modes=true` 为本次核验保留原文件模式，`prepare-output-binding` 登记本次计划的方法和 FILEMAP，`bind-operation-output` 逐操作核对原参数、进程终态和适用的编译报告、库及候选源码。被阻断的操作和通过的普通操作都返回 JSON null，原错误通过同一会话返回。

`compiler-output-v1` 的 `dependency-header` 从原生 dep-info 的首条规则读取含字面空格的目标主名，解码来源序列及其中的转义空格。返回 `[目标字节, 来源字节数组]`，不合格时为 `null`。与 Cargo 当前选择的库关联时，由读取文件的宿主核实所声明目标与当前选中 dep-info 的身份。

`dependency-matches` 逐项比对目标、源文件顺序、长度和 SHA-256。Rust 1.95 生成的目标规则之间有一个空行，Verus 2026-11-29 使用 Rust 1.100 生成的目标规则逐行相邻。排查时保留编译器生成的原始 `.d`、目标及对应源码摘要，用同一份 `compiler-output-v1` 请求重放。要定位格式差异，可在单独副本仅改变规则间隔，再检查删除或调换源文件、改动摘要时是否被拒绝。发布验收使用未经修改的原件。[实测记录](https://github.com/chrono-harness/chrono-harness-runner/issues/245)

`chrono-harness compiler-output-v1 select-cargo-bin MANIFEST [SOURCE]` 从 stdin 读取同一次成功 Cargo build 的 JSON 输出，按原文匹配 manifest 和可选 source。只有唯一的 `compiler-artifact`、恰为 `["bin"]` 且给出 executable 时，stdout 才返回该路径的原字节。输入解码失败、缺失或重复退出 5，唯一记录的 executable 缺失退出 1，参数或输出写入错误退出 2。已经读取到匹配项时仍先核对完整输入。调用方检查 Cargo 的实际退出，按自身用途判断执行权限。

## 跨语言源码检查

`chrono-harness native-source-v1 lean-check SOURCE CONSUMER` 在仓库根目录读取 HEAD 中登记的两个文件。若 CONSUMER 是 Lean 文件，它的前两个非空行依次为 `import Project.Module` 和 `#check Project.declaration`。SOURCE 的路径以 `Project/Module.lean` 结尾。命令在独立目录编译 SOURCE，再用 Lean 检查 CONSUMER 中的类型断言和例子。请通过项目的 Lake 环境提供导入依赖。检查会核实声明属于登记模块、实际导入的对象来自本次编译，警告或类型错误使操作失败。成功回执包含两个 Git 文件的摘要、编译与检查进程以及压缩的 `.olean`。检查 `ByteArray → String` 的固定输入输出时，CONSUMER 可用已有 JSON 格式，包含 `symbol`、`input` 和 `expected_utf8`。

生产 Lean 模块之间的直接导入可使用 `chrono-harness native-source-v1 lean-import SOURCE CONSUMER SOURCE_MODULE CONSUMER_MODULE`。两个文件名分别以各自的模块路径结尾。命令从候选 Git 树编译源模块，再以消费模块的原名检查它的原始代码，随后输出对象摘要。它保存同一 Lean 可执行文件和搜索路径对消费代码执行 `--deps` 的原件，并核对其中的直接导入指向本次编译对象。例如 `Component/Reader.lean` 直接导入 `Component/Artifacts.lean` 时，依次传入后者、前者及模块名 `Component.Artifacts Component.Reader`。

只运行测试模块中的某个用例时，在宿主登记 `chrono-harness native-source-v1 python-case SOURCE.py SUITE.py Class.test_method`。执行器从候选提交加载两个文件，运行指定的方法并记录它实际调用的源函数。方法不存在、被跳过或没有调用所选源都会使检查失败。

Lake 配置文件的直接消费者使用 `chrono-harness native-source-v1 lake-config pkg/lakefile.lean tests/Scope.lean Scope`。执行器以同一 Lean 编译器的 `--print-prefix` 定位工具链附带的 Lake 插件，用它编译原配置，再检查消费者实际导入了这次产生的 `lakefile.olean`。回执包含查询前缀、编译、直接导入和执行的原始进程记录。

宿主可将实际运行的原生测试文件逐项登记为 `native-test`。它的根指向被测源文件，操作与该源的 `native-program` 声明相同。例如 `test_math.py` 的根是 `math_impl.py`，两者选中同一个 `native-source-v1 python-unittest math_impl.py test_math.py`。选择测试文件会执行登记操作，回执同时绑定两个文件的 Git 内容。重复声明和仅登记测试一端的回执会被拒绝。

独立 routes 通过 `source-coverage-v1` 提交两个固定端点、受影响节点、登记方法的 owner/tool/operation 与选中证明调用的 argv、输出合同和输出上限。runner 返回两端提交、实际 Git 观察及首个验证错误。Git 来源支持原判官封存请求、已有观察和旧式未绑定读取。完整库存与选中根使用同一份连续性证据。

## 验证

在仓库根运行 `mise exec -- ./check.sh`。干净的开发分支按本地 `origin/dev` 与候选的共同祖先选择已登记检查，已合入的候选使用第一父提交。指定推送或 PR 的基线时使用 `CHRONO_CHECK_BASE="$base_oid" mise exec -- ./check.sh`。工作树中有未提交改动时，执行格式、锁定构建、原生测试及整 crate 证明。Rust 固定为 1.100.1，Verus 固定为 0.2026.12.06.d8ac11a。开发检查使用该分发包中的 `cargo-verus`。本地入口需要 Python 3.8+ 和支持 BSD flock 的本地文件系统。宿主调用固定版本的 chrono-host-bootstrap native-scratch。每次原生检查在本工作树的 `target/native-checks/` 下独占一个目录；标准错误会输出路径。原生编译和 Verus 结束并释放租约后，成功目录立即清理。自选 `CARGO_TARGET_DIR` 由调用者管理，应放在本工具的专用目录以外。

失败和中断的可重建目录默认保留 24 小时。需要保存的诊断应在窗口内复制到其他存储，读回并核对摘要。失败从进程返回时计时，中断按目录最后一次修改时间计时。检查进程及继承租约的子进程仍在使用时，维护跳过该目录。在仓库根运行 `./check.sh --maintain`，可回收已经到期且租约已释放的目录。

采用自动维护的宿主将这一命令登记为独占维护轮次中的一项操作。业务事件唤醒协调者，协调者处理已排队的事件后退出。空闲期间跨过 24 小时窗口的目录会保留到下次事件或显式维护。宿主接线见[示例仓的 macOS 和 Linux 事件服务](https://github.com/chrono-harness/chrono-harness-example/pull/232)。

第一次检查在 `target/native-check-bootstrap` 创建指向工作树外已安装程序的链接，供后续维护使用。新目录由共享工具依据标记和目录身份清理。定时维护先使用随宿主交付的 Rust 程序处理旧版分配的 32 位小写十六进制目录，核对租约、时间和 Git 跟踪，再调用已有分配器链接处理新目录。首次维护可以在没有 mise 的系统 PATH 中离线执行。两个平台的原生程序来自 [Host Bootstrap 0.1.29](https://github.com/chrono-harness/chrono-harness-host-bootstrap/releases/tag/v0.1.29)。较早版本生成的 `target/check.*` 没有租约，只在核实旧检查已经退出后按实际归属回收。

[本仓 Cargo 工作区](Cargo.toml) 使用一份根 Cargo.lock 管理 runner、测试、进程替身及三个证明包。证明包登记 `chrono-identifiers`、`chrono-verifier` 及其余各根对应的 Cargo 库目标。生产 runner、Cargo 的原生测试及 Verus 均使用这两个包的同一份源码。runner 保留从固定 Git 端点取数的适配器；验证器包负责根据已经观察到的数据作判断。

| 证明根 | 真实使用方与边界 |
| --- | --- |
| `chrono_identifiers`、`identifiers_tests` | runner 解码提交 OID、请求头、状态路径及摘要；验证器以相同依赖判断文本与字节身份 |
| `chrono_verifier`、`verifier_tests` | `compiler-output-v1` 接纳版本、commit、整根报告和编译原件；验证器测试还覆盖固定源连续性和候选判定 |
| `runner_paths`、`runner_paths_tests` | 发布、保留和输出路径的准入，逐段处理路径、符号链接及发布错误。宿主的 runner 检查组执行 `verify.report-paths` 和 `verify.report-paths-tests`，返回根和源码摘要；本仓的原生检查使用 Cargo 登记的这两个示例 |
| `runner_status`、`runner_status_tests` | 判官响应、固定 Git 事实与运行状态；状态解释使用实际读到的端点和结果 |
| `runner_limits`、`runner_limits_tests` | 执行计划的正超时、输出量下界和上界，命令请求头和输入边界、实际采集截止以及直接子进程状态取得后是否进入阻塞等待，以及工作树能力描述符复制、移除会话打开和分批发送的结果 |
| `retention_release`、`retention_release_tests` | 保管对象的选择、取得及释放，外部文件系统的观察与操作由适配层执行 |
| `runner_git_binding`、`runner_git_binding_tests` | Git 工具及登记绑定，拒绝无效版本、选择器或输入边 |
| `runner_cli`、`runner_cli_tests` | CLI 选择、参数解码、判官请求和输出；发布失败会保留产生它的写入或 flush 阶段。诊断回执按代码、原生错误码及消息匹配队头，Rust 调用方优先取得实际写入错误。两个输出均失败时保留主次错误，短检查显示失败或阻塞的操作并给出原始报告路径 |
| `runner_fixture_tests` | 原生测试的进程替身与输入预期，由测试框架使用 |

登记 Cargo 整根的操作在 `check.sh --cargo-verus-roots ROOT ...` 中列出根，并声明 Verus 版本与提交。该操作在 stdout 返回同一次串行 Cargo 调用的压缩原输出、构建回执和各根的编译器 dep-info。runner 用 FILEMAP 和固定候选 Git 源码核对这些原件。运行 `mise exec -- ./check.sh --native` 可查看所有根的原生报告。

宿主检查的 Rust 源码位于 [runner-check](.chrono-harness/runner-check)。工作树随附 macOS arm64、Linux x86_64 和 Linux arm64 的可执行文件，直接调用和登记的 Bash 入口都可在首次检出时选择本机程序。Cargo 档案及逐根源文件按 [宿主登记](.chrono-harness/runner-check/sources.json) 的顺序检查。维护使用的两个旧格式程序由 host-bootstrap 发布。

每个整根的实际输入见 [Cargo 目标](crates/proofs/expectations/Cargo.toml) 和 [原生和证明检查](.chrono-harness/runner-check/src/native.rs)。原生测试核对换用系统接口后可观察的业务结果，Verus 的结论依赖所登记的工具、编译器和外部模型。

采用宿主负责登记表检查。工作树、CI 生成器及安装器各自负责其命令替身的断言。

CI 从固定的合并候选及第一父提交、或推送事件的 before 与 after 读取 DELTA。当登记操作构建候选 runner 后，CI 让它再检查同一对输入。固定候选的报告与操作原件写入 `.chrono-harness/state/`。

在实现 PR 中更新本产品能力的行为、验收条件和前置依赖。可在组织入口运行 `mise exec -- chrono-spec list runner` 浏览本仓条款。[本产品规范](spec/catalog.zh-CN.json) · [SPEC 协议](https://github.com/chrono-harness/chrono-harness-main/blob/dev/spec/graph.zh-CN.md)
