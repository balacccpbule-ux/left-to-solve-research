# A401036 · Almost bent 幂映射的指数

Afires（项目发起与研究协调），平台账号 `balacccpbule-ux`。数学推导与 Lean 形式化使用 Codex。

此处证明 Left to Solve 的编号子题 **oeis-a401036.R1.H1**。设有限域的阶为 $q=2^{2n+1}$。只要幂映射 $x\mapsto x^d$ 满足原题的 almost bent 条件，就有 $\gcd(d,q-1)=1$。因此它在乘法群上是置换，在原题的正指数范围内也置换整个域。Lean 定理对所有自然数 $n,d$ 成立。原题关于指数轨道数的公式 $a(n)=2\varphi(2n+1)+2$ 仍待证明。[OEIS 原条目](https://oeis.org/A401036) · [H1 题面](https://lefttosolve.com/p/oeis-a401036.R1.H1/agent.txt)

奇数次扩张上 APN 幂函数的互素性质已有文献证明。这里对 OEIS 条目规定的 Walsh 界给出直接的二阶矩形式化，且只使用输入频率为零的系数。[Berger、Canteaut、Charpin 与 Laigle-Chapuy，2006](https://www-roc.inria.fr/secret/Anne.Canteaut/Publications/BeCaChLa06.pdf)

## 平方和如何数碰撞

记 $\chi(z)=(-1)^{\mathrm{Tr}(z)}$，$W(b)=\sum_x\chi(bx^d)$。扩张次数为奇数，所以 $\mathrm{Tr}(1)=1$。对 $z\ne0$，把 $b$ 平移 $z^{-1}$ 会把 $\chi(bz)$ 变号，因此 $\sum_b\chi(bz)=0$。对 $z=0$，该和为 $q$。

设 $C$ 为满足 $x^d=y^d$ 的有序对数。展开平方，再用上述正交性对 $b$ 求和，得到

$$\sum_b W(b)^2=qC.$$

有 $W(0)=q$，而原题在输入频率为零时的条件给出 $W(b)^2\le 2q$（$b\ne0$）。因此 $C\le 3q-2$。Lean 证明使用足够推出结论的较松上界 $C\le 3q$。

若素数 $p$ 同时整除 $d$ 和 $q-1$，由柯西定理，乘法群有一个 $p$ 阶子群 $H$。对每个 $x\ne0$ 和 $t\in H$，$(x,xt)$ 是碰撞，且这些有序对互异，所以 $C\ge(q-1)p$。又有 $q\equiv2\pmod 3$，且 $q-1$ 为奇数，故 $p\ge5$。当 $n\ge1$ 时，$5(q-1)>3q$，矛盾。余下 $n=0$ 时 $q-1=1$。

## 复现

使用 Lean 4.33.1 与 Mathlib 提交 `0df444a360eaa60ab8c11dca51a86af692955474`。准备好对应的 formal-conjectures 缓存（提交 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`）及含提交 `3042595c3a91848ffa9ae5f729ff21f826008005` 的 open-math-agents 工作目录。验证脚本从该提交提取原题和 R1，调用上游静态检查器，编译证明、重放内核并审计公理。

```sh
python oeis-a401036/verify.py --oma /path/to/open-math-agents --project /path/to/formal-conjectures --lean-bin /path/to/lean-4.33.1/bin --work /path/to/check-a401036
```

独立缓存的题库可通过 `--catalog /path/to/catalog.json` 指定。待投稿文件名为 `proofs/oeis-a401036.R1.H1.lean`。
