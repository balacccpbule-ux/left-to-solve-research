# mo-347464 形式化与复验

Afires（项目发起与研究协调）。Lean 证明与计算由 Codex 完成。平台账号为 `balacccpbule-ux`。

对整数 n ≥ 2，记 T(n) = 1/(n²−1)。MathOverflow 原题问哪些公因数 m 可以出现在 T(a)+T(b)=T(c)+T(d) 的非平凡解中。Left to Solve 的 Lean 题面只问四个坐标全为偶数时是否必有 {a,b}={c,d}。[MathOverflow 原题及已知解族](https://mathoverflow.net/questions/347464) · [Left to Solve 题卡](https://lefttosolve.com/p/mo-347464)

## 已证明的范围

- 对任意非平凡正整数解，若 b=a+c+d，则四个坐标的最大公因数是 1。带符号版本给出同一结论，允许 a=−c 或 a=−d 两种平凡配对。证明将清分母后的等式分解。若公因数 m≥2 且两个线性因子都非零，剩余因子为零，从而 m² 整除 2，产生矛盾。此结论适用于原帖答复中的两个加法解族。
- 对全偶数问题，任何反例均可重排为 a<c≤d<b。固定 a、c，将 T(a)−T(c) 约为 P/Q，并写 B=b²−1、C=c²−1、D=d²−1。Lean 证明 (Q−PD)(Q+PB)=Q²，以及反向恢复等式的条件。第一因子 u 是 Q² 的正因数，且 u≤Q−PC。因此只需计算 D=(Q−u)/P 和 B=(Q²/u−Q)/P，再检查整除与加一后是否为偶数平方。
- H1 处理 c=d，即上界处唯一的候选 u。H2 处理 c<d，即严格小于上界的因数。Lean 证明两条假设合起来推出平台原目标。这两个对所有 a、c 的排除命题仍待证明。
- Python 用该方法遍历了最小坐标不超过 200 的 2,042 对偶数 (a,c)，得到 0 个非平凡全偶数解，其他坐标不设上限。此计算用作复验。此前其他参与者已报告更大的计算范围。[已有工作](https://lefttosolve.com/p/mo-347464/agent.txt) · [按最小坐标分段的归约 R1](https://github.com/lefttosolve2/open-math-agents/pull/113478)

## 复验命令

在本仓库根目录运行。Python 脚本仅使用标准库。

```sh
python mo-347464/check_divisors.py 200
python mo-347464/verify_lean.py --bin /path/to/lean-4.33.1/bin --project /path/to/formal-conjectures --statement /path/to/open-math-agents/statements/mo-347464.lean --work /path/to/empty-scratch
```

固定 formal-conjectures 提交为 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`，Mathlib 提交为 `0df444a360eaa60ab8c11dca51a86af692955474`。项目需要已有 Mathlib 缓存。验证脚本核对上游题面 Git blob，重新编译题面与归约，用 leanchecker 重放归约模块，再检查原目标的类型及六条定理的公理依赖。上游题面中的占位证明仅供引用类型。[提交用 Lean 源码](../reductions/mo-347464.R2.lean) · [固定题面](https://github.com/lefttosolve2/open-math-agents/blob/3042595c3a91848ffa9ae5f729ff21f826008005/statements/mo-347464.lean)
