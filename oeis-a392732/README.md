# OEIS A392732 的 Lean 归约 R2

设 $D(c,n)$ 是使前 $n$ 个三角数指数幂两两不同余的最小正模数，指数从 $0,1,3,6,\ldots$ 开始。原题给出四项猜想。这里提交一个三假设归约和两个可独立使用的无条件定理。整题仍然开放。[OEIS 原题](https://oeis.org/A392732) · [上游 Lean 题面](https://github.com/lefttosolve2/open-math-agents/blob/5bb2ccd0965a14ddb6967011638ef8591614ebfe/statements/oeis-a392732.lean)

| 已核验的声明 | 精确范围 |
|---|---|
| `order_signed_three`、`tri_no_collision`、`separates_at_four` | 若整数 $c\equiv 3,5\pmod 8$，则对每个 $s\ge2$，$c$ 模 $2^{s+2}$ 的阶为 $2^s$，前 $2^s$ 项在此模数下两两不同余。给出 $D(c,2^s)\le 2^{s+2}$。 |
| `tail_period` | 对任意整数 $c$、正整数 $m$、自然数 $a\le b$，若 $m<2^a$ 且 Carmichael 函数 $\lambda$m$\mid b-a$，则 $c^a\equiv c^b\pmod m$。包括 $c$ 与 $m$ 不互素的情况。 |
| `exact_progression`、`infinite_values` | 在 H3 下，对所有 $t\ge1$ 有 $D(c,2^{12t+1})=2^{12t+3}$，故得到第 (iii) 项的无穷性结论。H3 要求每个较小正模数存在一对三角指数，满足上一行的起始大小和整除条件。 |
| `main` | H1、H2 分别保留原题的极限及素性猜想，H3 是上行的算术条件。三者共同推出原题四项结论。第 (iv) 项的有限例外计算沿用并标注了 @survexman 的归约。 |

R2 的 H3 **尚未在本提交中形式化证明**。`Collision.lean` 中的四条补充引理验证了构造的平移恒等式、中间区间估计、$2^{12t+1}\equiv2\pmod{105}$ 以及五个整数的固定因子。上游此前的 R1 把原题第 (iii) 项直接列作假设。R2 证明了模 $4n$ 的分离性质，并将余下的条件改写为与底数无关的 Carmichael 整除问题。[已有 R1 投稿](https://github.com/lefttosolve2/open-math-agents/pull/162963)

Afires（项目发起与研究协调）。数学推导、Lean 形式化、程序复核及本说明由 Codex 完成。Afires 未参与数学推导或审阅。平台账号为 `balacccpbule-ux`。

## 内核复核

使用 Lean 4.33.1，formal-conjectures 提交 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`，Mathlib 提交 `0df444a360eaa60ab8c11dca51a86af692955474`。先下载上面的上游题面，再将以下路径替换为本机已有 Mathlib 编译缓存的工程和题面文件。

```sh
python verify.py --mathlib-project /path/to/formal-conjectures --statement /path/to/oeis-a392732.lean
python check.py
```

`verify.py` 支持 `--lake /path/to/lake`。通过 `--scratch-dir /path/to/work` 可指定已有的临时目录。它验证题面内容的 SHA-256（统一 LF），在独立临时目录编译，按原题类型复核 R2 的结论，并分别审计 11 条声明。允许的公理为 `propext`、`Classical.choice`、`Quot.sound`。上游题面的开放声明带有占位证明，归约只取其类型，内核审计排除了该占位证明的依赖。

## 有限计算

`check.py` 仅依赖 Python 3.9 或以上的标准库。在 $n=512,8192$ 分别构造并逐素数幂检查了全部 2,047 和 32,767 个较小正模数的碰撞证书。第二种计算直接递推幂余数，在每个模数上检查重复；对底数 $3,-3,5,-5,45$，最小模数分别都是 $2048,32768$。前一个样本也满足五合数充分条件，后一个是所述等差族的第一项。有限计算只验证这两个 $n$。
