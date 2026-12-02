# mo-242299 · 子群区间向递移子群的归约

Afires（项目发起与研究协调），平台账号 `balacccpbule-ux`。推导与 Lean 实现使用 Codex。

设有限群 G 的子群 H 的指数为 n。原题问，对每一对 (G,H)，是否都有一个 n 阶群，其子群个数至少是区间 [H,G] 的大小。[MathOverflow 原题](https://mathoverflow.net/questions/242299) · [Left to Solve 题卡](https://lefttosolve.com/p/mo-242299)

## 已形式化的结果

若 K ≤ G 与 H 的每个左陪集相交，则 [K : H ∩ K] = [G : H]，并且 U ↦ U ∩ K 给出从 [H,G] 到 [H ∩ K,K] 的单射。具体地，对每个 g 选 k ∈ K 使 k⁻¹g ∈ H。对任何包含 H 的子群 U，g ∈ U 当且仅当 k ∈ U。故 U ∩ K 决定 U，而同一批代表元也给出两个陪集空间的双射。

如果 H ∩ K 在 K 中正规，比较群可以直接取 K/(H ∩ K)。特别地，这覆盖有正规稳定子的递移子群，也覆盖有正则子群的陪集作用。H 本身可以在 G 中不正规。

如果 K 是 G 的真子群，转入 (K,H ∩ K) 后群阶下降，指数保持，区间大小只会增加。因此，一个反例一定导出一个更小或等大的反例，其中 H 不正规，且没有真子群在 G/H 上递移作用。Lean 归约把剩余问题分为 G 可解与不可解两种情形。两项仍待证明，原题仍开放。此前上游 R1 分拆按 H 在 G 中是否正规区分；R2 另给出了递移子群的下降及比较群的上述显式构造。[此前 R1 投稿](https://github.com/lefttosolve2/open-math-agents/pull/114403)

## 复现

使用 Lean 4.33.1，formal-conjectures 提交 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`，Mathlib 提交 `0df444a360eaa60ab8c11dca51a86af692955474`。准备已构建依赖的 formal-conjectures 工作目录，以及含提交 `3042595c3a91848ffa9ae5f729ff21f826008005`、`tools/lint.py` 与题库数据的 open-math-agents 工作目录。指定一个本次检查专用的输出目录。

```sh
python mo-242299/verify.py --oma /path/to/open-math-agents --project /path/to/formal-conjectures --lean-bin /path/to/lean-4.33.1/bin --work /path/to/check-mo242299
```

脚本运行上游静态检查，重编原题模块与归约，调用 `leanchecker` 重放归约模块，并分别审计指数等式、区间单射的基数不等式、正规稳定子推论和主归约。原题模块自带用作待证目标的 `sorry`；检查以四个新定理各自的公理报告为准。独立题库缓存可用 `--catalog /path/to/catalog.json` 指定。
