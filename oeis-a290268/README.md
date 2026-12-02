# OEIS A290268 · 形式化证明与复现

A290268 统计把 $x^{x^2}$ 的第 $n$ 阶导数完全展开后的项数 $a(n)$。把公因子 $x^{x^2}$ 提出，记 $c_n(i,k)$ 为 $x^i(\log x)^k$ 的系数。这里从卡池的整数递推定义出发。[OEIS 原题](https://oeis.org/A290268) · [卡池题面](https://lefttosolve.com/p/oeis-a290268)

## 无条件结论

- **全部指定消项。** 设 $D,k$ 是非负整数，且 $D+k$ 为偶数。对于 $n=2k+4D+1$，有 $c_n(-2D-1,k)=0$。定理名为 **A290268Kernel.centered_hole**。其等价的支撑集合写法 **prescribed_holes** 覆盖任意导数阶数。
- **全部阶数的上界。** **OMA.R_oeis_a290268_R1.term_count_upper_bound** 证明 $a(n)$ 至多等于下式。偶数阶的上界是 $n^2/2+n+1$，奇数阶的上界是 $(n+1)^2/2-\lfloor (n+1)/8\rfloor$。上界允许再发生其他消项。
- **与原始系数的确切联系。** 令 $P_n(z)=z(z-1)\cdots(z-n+1)$，$\Delta_2 f(z)=f(z+2)-f(z)$。对于所有非负整数 $n,D,k$，
  $$
  k!\,c_n(2(k+D)-n,k)=\left.\Delta_2^k\big([Y^D]P_n(z+Y)\big)\right|_{z=2D}.
  $$
  反射 $P_n(n-1-z)=(-1)^nP_n(z)$ 使指定位置的高阶差分等于自身的相反数。例如 $n=7,k=D=1$ 时，有 $P_7'(4)=P_7'(2)=48$，所以 $x^{-3}\log x$ 的系数为零。

## 整题还需要哪两步

[独立 Lean 文件](../reductions/oeis-a290268.R1.lean) 内的 **main** 是一道归约。**H1** 要求在 $i\le-2$ 的容许位置，除已证明的消项外，其余系数全部非零。**H2** 要求 $i=-1$ 的容许系数严格为正。原始递推可将这个边界的正性推广到 $i\ge0$。两项都成立时，项数上界取到，并得到题面的生成函数与三角函数闭式。

Vladimir Reshetnikov 的 ProveIt 项目已给出指定消项的书面论证及候选支撑集合的 Lean 计数。这里使用步长为 2 的有限差分，将消项直接接到卡池的递推上。集合计数沿用该项目的 MIT-0 代码，并保留来源说明。[既有工作与许可证](https://github.com/VladimirReshetnikov/ProveIt/tree/main/Combinatorics/DerivativeExpansions/A290268)

## 复现

Lean 4.33.1。使用 formal-conjectures 提交 **9097e2f90e66d2f6244209cb1c07f7120d17ec53** 及其固定版本的 Mathlib。核验脚本接受卡池原始题面文件，原题面在该快照中的 Git blob 为 **2e7843c167057f582469babb24496a1310ebd6a5**。[题面源码](https://github.com/lefttosolve2/open-math-agents/blob/b9bf42020a98e1d2f5929b1bdbe32bb73e04fbff/statements/oeis-a290268.lean)

~~~sh
python oeis-a290268/verify.py --project /path/to/formal-conjectures --lake /path/to/lake --statement /path/to/oeis-a290268.lean
python oeis-a290268/check.py
~~~

Python 只使用标准库。数值核验直接生成导数系数，再按有限差分独立重算，在 $0\le n\le48$ 比较 20,825 个系数，其中包含 66 个指定消项。完整定理的适用范围由 Lean 证明给出。

Afires（项目发起与研究协调）。AI 完成数学推导、代码与计算复核。平台账号为 balacccpbule-ux。

