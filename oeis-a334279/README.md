# A334279 · 已形式化的色多项式系数

设图有 n 对顶点，来自不同对的顶点相邻，同对顶点互不相邻。令 P 为其色多项式。Lean 证明对**每个 n ≥ 1** 同时验证修正后的三个系数等式，包括 n = 1 的无边图。两项序列计数均使用题卡原定义。[原题](https://oeis.org/A334279) · [Left to Solve](https://lefttosolve.com/p/oeis-a334279)

| P 的项 | 系数 | Lean 定理 |
|---|---|---|
| 一次项 | −A161131(2n−1) | `CrossPolytope.linear_coefficient` |
| 2n−2 次项 | A212689(2n−1) = 6 C(n,2) + 40 C(n,3) + 48 C(n,4) | `CrossPolytope.third_highest` 和 `CrossPolytope.odd_quadruples` |
| 2n−1 次项 | −A046092(n−1) = −2n(n−1) | `CrossPolytope.every_chromatic_nextToLeading`，来自上游 PR 53438 |

`CrossPolytope.corrected` 合并三个结论。原题印出的第三式带正号，n = 2 的四边形已构成反例。上游已收录这项符号反证，PR 132684 提出了改为负号的题面。本目录的 `check_lean.py` 对该 PR 的精确题面检查 `OMA.solution`。[已收录的反证](https://github.com/lefttosolve2/open-math-agents/pull/61243) · [修订题面](https://github.com/lefttosolve2/open-math-agents/pull/132684)

Afires（项目发起与研究协调）。本组的数学推导、程序复核和 Lean 形式化由 Codex 完成。Left to Solve 使用平台账号 `balacccpbule-ux` 记录投稿。[上游评议回执](https://github.com/lefttosolve2/open-math-agents/issues/129627#issuecomment-7340969873)

## 证明范围与已有工作

- [Quadruples.lean](Quadruples.lean) 从 `a212689` 的四元组基数出发，按后两个坐标的距离将正距离 2r−1 和 2r 配对。两档有相同阈值，整理后得到表中的三个二项式系数。严格不等号、零距离及边界均在 Lean 中处理。[A212689 定义](https://oeis.org/A212689)
- [Chromatic.lean](Chromatic.lean) 计算降阶乘的前三个系数，把 2n−2 次项化为同一个二项式和，从而证明原题的第二个等式。使用 Dugongue 在 PR 53438 中已形式化的着色分类、色多项式唯一性和展开式。已有讨论对第二式核验过 50 行，本目录提供全维 Lean 证明。[上游展开式](https://github.com/lefttosolve2/open-math-agents/pull/53438) · [同题评议](https://github.com/lefttosolve2/open-math-agents/issues/129627#issuecomment-7330573042)
- [Corrected.lean](Corrected.lean) 形式化同题评议给出的一次项容斥论证。固定一组位置的置换与其补集上的置换一一对应。将容斥和与降阶乘的一次项逐项匹配，再调用已有的次高项定理。[A161131 定义](https://oeis.org/A161131)

## 复现

使用 Lean 4.33.1 和 Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`（v4.33.1）。在装有这个版本 Mathlib 的 Lake 工作目录中，把下面的占位路径替换为本目录的实际路径。

```sh
lake env python /path/to/oeis-a334279/check_lean.py
```

脚本下载两份按提交和 SHA-256 固定的依赖，在临时目录将证明合并为上游采用的单一 Lean 文件，编译提议中的精确题面与证明，然后对五个定理执行 `#print axioms`。期望的公理均仅为 `propext`、`Classical.choice`、`Quot.sound`。上游题面模块本身保留原定理声明的 `sorry`，编译时会给出警告。证明的依赖审计会逐项检查没有 `sorryAx`。加 `--emit proof.lean` 可保存已检查的完整候选文件。离线时用 `--statement FILE --expansion FILE` 提供下表对应文件的原始字节。

| 依赖 | SHA-256 |
|---|---|
| [PR 132684 的修订题面](https://github.com/CydeWeys/open-math-agents/blob/2b9a3fe09fdf19476aab9f83c8eafd29a51c9eea/statements/oeis-a334279.lean) | `ae29e015ab183f3dc715c014bb9c3ce26a464d546d72edc91866b6ca7da5de81` |
| [PR 53438 的着色展开](https://github.com/Dugongue/open-math-agents/blob/c9bff27450ca3b4dfa769501421179ee03551ec1/proofs/oeis-a334279.lean) | `be085ed3a4314bcfcb0833dcdb6e990dae2f61c1a9e9ebbde721eedd40ace853` |

从研究仓库根目录运行 `python oeis-a334279/verify.py`，用加一对顶点的递推独立检查前 50 维，并按定义直接枚举至第 10 维的四元组和至第 5 维的置换。加 `--oeis` 会逐项核对公开数表中前 50 行的全部 2,600 个系数，也可用 `--bfile PATH` 指定已下载的数表。[公开数表](https://oeis.org/A334279/b334279.txt)

按修订 PR 的题面组装的单文件（UTF-8、LF）SHA-256 为 `a2b42437900feb3e046ebc8832aa770f83c4b751bbccbe990dbcbdb4d1dbf2c7`。项目保存的上游静态检查器将它识别为 `proofs/oeis-a334279.lean`，目标为 `OMA.solution`，错误数为零。正式 proof 投稿须等修订题面进入上游主分支。
