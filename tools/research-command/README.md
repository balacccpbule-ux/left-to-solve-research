# 数学研究指挥工具

为 Left to Solve 研究项目维护本地成果看板，逐文件核对 GitHub 投稿和网站直接收件。选题、Lean 核验和正式发送由研究者操作；工具负责把回执与通过核验的文件对上。[值班说明](值班说明.md)

## 从一条公开回执开始

需要 Python 3.10 或更新版本。核对 GitHub PR 还需要已登录的 GitHub CLI（`gh`）。以下 PowerShell 命令在本仓库根目录运行。示例使用本项目公开的小素数平方因子证明，显示的是查询当时的状态。

```powershell
Set-Location tools/research-command
$data = Join-Path (Resolve-Path ../..) '.oma/research-command'
$receipts = Join-Path $data 'receipts/example'
New-Item -ItemType Directory -Force $receipts | Out-Null
Copy-Item examples/receipt.json (Join-Path $receipts 'small-prime-square.json')
python -X utf8 audit.py --formal-only
python -X utf8 desk.py
Invoke-Item (Join-Path $data 'index.html')
```

接入自己的项目时，设置 `MATH_COMMAND_HANDLE` 为投稿人的 GitHub 账号，`MATH_COMMAND_REPOSITORY` 为研究仓库的 `owner/repo`。默认使用本仓库的公开账号和项目。项目根目录和本地数据目录可分别通过 `MATH_COMMAND_PROJECT`、`MATH_COMMAND_DATA` 设置。示例回执中的哈希属于示例作者；登记自己的证明时请换成实际通过 Lean 核验并提交的字节。

## 选题和提交

1. 领题前用完整上游路径查 main、开放批量 PR 的实际文件改动，以及网站直接投稿。对命中项记录路径、作者、首次出现该文件的版本、提交时间及状态。批次索引或文件分页缺失时，记录尚未覆盖的范围。[查重步骤](值班说明.md)
2. Lean 和公理审计通过后立即发送该题。使用上游客户端时确认文件已发出；仍在本地暂存的，执行 `tools/oma.sh send`。论文和其他题可以随后整理。
3. 在数据目录的 `receipts/<研究组>/<记录名>.json` 保存正式入口和每个文件的 `upstream_path`、`git_blob`、`sha256`。批次 PR 使用原 PR 地址，网站直投使用该文件的 `https://lefttosolve.com/r/<seq>`。各份独立网站回执分别建档。
4. 运行 `audit.py --formal-only` 和 `desk.py` 更新本地看板。检查器会回读 PR 的完整文件分页、指定提交里的 blob 和对应队列。网站回执按账号、回执号、路径、Git blob 及 SHA-256 核对。网络故障或证据不全时显示“待核对”。候选队列、Lean 验核、合并及记分是不同阶段。

Git blob 和 SHA-256 都取自提交的精确字节。换行转换会改变哈希。已有核验版本在 Git 中时，可用 `git rev-parse <commit>:<path>` 获取 blob ID。

## 可选的本机功能

| 命令 | 用途 |
|---|---|
| `python desk.py` | 生成一次本地 HTML 看板，可用于没有 Codex 会话数据库的环境。 |
| `python audit.py` | 核对正式投稿，同时检查研究仓库链接和上游讨论。 |
| `python desk.py --chats` | 使用当前项目的 Codex 桌面本地数据库和记录文件读取会话进度。若客户端数据库结构不兼容，可继续使用单次成果看板。 |
| `python desk.py --chats --binary <Codex程序路径>` | 对当前项目会话同步标题。 |
| `python network.py monitor` | 在 Windows 前台按本机网卡计数器采样。用 `python network.py check` 读取放行状态。 |
| `python resources.py monitor` | 在 Windows 前台采样 CPU 和物理磁盘。用 `python resources.py check` 合并磁盘与网络采样，状态暂不满足时返回 75。 |

运行两种 Windows 采样器前安装可选依赖 `python -m pip install psutil`。复制 [磁盘策略示例](examples/resource-policy.json) 到数据目录的 `resource-policy.json`，并将两个物理磁盘实例名改为本机性能计数器中的名称。两个采样器都运行且计数器达到阈值后，可用 `resources.py run <数据目录/work/作业目录> -- <命令> ...` 串行执行重任务。前台监测可以用 Ctrl+C 结束。Windows 上 `desk.py --watch` 可持续刷新看板。

本地运行产生的回执、会话状态、网络采样和 HTML 默认存放在仓库已忽略的 `.oma/research-command/`。
