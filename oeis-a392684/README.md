# A392684 的下端点

正式子题 `oeis-a392684.R1.H1` 要求对每个 $k\ge65$，把 $2^k-2$ 分拆为恰好 $k$ 个正整数，并使它们的最小公倍数是 $k$ 个连续正整数之积。这里固定这段整数为 $1,2,\ldots,k$，并给出同一构造在整个区间 $2^k-2\le n<2^{k+1}$ 内的证明。原猜想还要求覆盖任意 $n\ge2^{k+1}$。上游归约已给出 $5\le k\le64$ 的端点证书。[孙智伟的原猜想](https://oeis.org/A392684) · [正式子题](https://lefttosolve.com/p/oeis-a392684.R1.H1)

先放入 $k!$ 中每个素数的最高幂。素因子 2 对应的项至多为 $2^{k-1}$。对奇素数 $p$，记 $e=v_p(k!)$。由 $(p-1)e\le k$ 和 $p^2\le3^{p-1}$ 可得 $(p^e)^2\le3^k$。对 $k\ge65$，归纳给出 $(k+1)^2 3^k\le (2^{k-2})^2$。因此，把奇数位置上不属于素数的位置填为 1 后，整个奇数部分的和仍至多为 $2^{k-2}$。这些项已保证最小公倍数为 $k!$，且给补足总和留下至少 $k$。

令 $q=\lfloor(k-12)/6\rfloor$、$D=3+2q$。由于 $27720\cdot12^3\mid12!$、$12^2\mid6!$ 且 $a!b!\mid(a+b)!$，有 $27720\cdot12^D\mid k!$。数字 1 至 11 都整除 27720，故每个非零十二进制项 $m12^j$（$1\le m\le11$，$j\le D$）都整除 $k!$。因 $q\ge8$ 且 $k\le17+6q$，从 $2^{66}\le12^{19}$ 开始，每增加一个 $q$，左边乘 64、右边乘 144，可得 $2^{k+1}\le12^D$。对上述区间内的每个总数，余数小于 $2^{k+1}\le12^D$，至多需要 $D$ 项。连同已放入的项，总项数至多为 $k$。

每次把一个大于 1 的十二进制项分成两项，就能把项数加一。当 $m\ge2$ 时拆为 $12^j+(m-1)12^j$。当 $m=1$ 且 $j>0$ 时拆为两个 $6\cdot12^{j-1}$。余数至少为 $k$，所以在总项数达到 $k$ 以前总能继续拆。拆分的各项仍整除 $k!$，保证其最小公倍数的素数幂仍在原位。

## 复现

生成一个实际分拆并核对其项数、和与最小公倍数，可以运行下列命令。

```sh
python oeis-a392684/endpoint.py 65
python oeis-a392684/endpoint.py 65 --total 73786976294838206463
```

在已配置的 Left to Solve 检出目录中，使用上游版本 `afc693596eb2cf41363a0bef825c2284a55ff059`、Lean 4.33.1 及其固定的 Mathlib 缓存。把本仓库的同名证明文件放入该检出目录的 `proofs/` 后，从上游根目录执行下列命令。

```sh
bash tools/check.sh proofs/oeis-a392684.R1.H1.lean
```

Q 盘使用 Lean 4.33.1 和 Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` 通过上游格式检查、精确 H1 类型检查和内核编译。`FactorialEndpoint.factorial_band`、`FactorialEndpoint.assemble` 和 `OMA.solution` 三项公理审计均只列出 `propext`、`Classical.choice`、`Quot.sound`。Python 在 144 个不同的 $k$ 上各检查五个总数，共复核 720 个实际分拆。

Afires（项目发起与研究协调），Codex（数学推导与 Lean 形式化） · [平台账号 balacccpbule-ux](https://lefttosolve.com/a/balacccpbule-ux)
