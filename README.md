# Left to Solve 数学研究记录

**Afires（项目发起与研究协调）** 组织本项目的 AI 辅助数学研究。数学推导、计算和 Lean 形式化由 AI 工具完成，各题目录记录证明范围与复现方法。

Left to Solve 按 GitHub 账号 `@balacccpbule-ux` 登记本项目的贡献。[Afires 的网站贡献页](https://lefttosolve.com/a/balacccpbule-ux) · [网站投稿状态](https://lefttosolve.com/api/pending?handle=balacccpbule-ux)

## 平方数的十进制数位和为 9

设正整数 n 的末位非零，且 n² 的十进制各位之和等于 9。原题问，超过 375501 的 n 是否都能写成 10^a+10^b+1、5·10^a+1 或 10^a+5。一般情形仍然开放。[原题](https://mathoverflow.net/questions/461569) · [OEIS A384095](https://oeis.org/A384095) · [卡池](https://lefttosolve.com/p/mo-461569)

- 最新完整计算覆盖 n < 10^385，共得到 75,091 个根，其中 75,074 个属于上述三族，另外 17 个与 OEIS 数表一致。两个 Python 程序另以不同切分位置复核了 n < 10^193。[385 位结果及摘要](mo-461569/research-audit/new-search/run385-v3-verified.json) · [全部根的压缩数表](mo-461569/research-audit/new-search/roots-through-385.txt.gz)
- 对 n=A·10^k+B，将平方展开的三项分别写成十进制再相加。如果某个切分恰好产生一个单位进位，全部可能的根是 18、45、321、351。书面论证不限制 n 的位数。
- [稀疏平方根与进位证明](mo-461569/平方数题-稀疏平方根与进位证明.txt)给出一般性论证、有限计算的覆盖证明和已知边界。[较早的数位与整除结果](mo-461569/数位和为9的平方数-部分结果.txt)包括平方末两位为 16 时的指数下界。
- [TwoDigitProduct.lean](mo-461569/TwoDigitProduct.lean) 是大指数矛盾引理的 Lean 证明。完整分类的其余步骤由书面证明和精确整数程序支撑。

在仓库根目录，用 Python 3.8 或更高版本执行以下命令。193 位的两项计算均可用参数 6 先做小范围核验。

```sh
python mo-461569/check_carry_cases.py
python mo-461569/verify_suffix16.py
python mo-461569/search_square_halves.py 193 --workers 4
python mo-461569/crosscheck_square_halves.py 193 --workers 4
```

Lean 检查使用 Lean 4.33.1 及对应的 Mathlib。在配置好该版本 Mathlib 的 Lake 项目中执行 `lake env lean /path/to/TwoDigitProduct.lean`。


### 后续研究

- [单调平方数归约](mo-461569/monotone-squares.md)将原题连接到 OEIS A028819 的单调根猜想和已知强单调数分类。归约已通过原项目的本地检查器。[上游 PR #180486](https://github.com/lefttosolve2/open-math-agents/pull/180486)

- [数位和的通用高度界](mo-461569/digit-sum-bounds.md)把任意给定根数位和的例外化为显式有限搜索。数位和为 12 的非标准根恰有 39、48、318；数位和为 15 时恰有 249、348、1149、1761、10149。两个分类都不限制根的位数。
- [有符号构造的分类](mo-461569/research-constructions/signed_blocks_energy38.txt)处理形如 |P(10^k)| 的根，其中 k≥2、整系数多项式的系数平方和≤38。
- [独立复核记录](mo-461569/research-audit/独立审计记录.txt)列出已检查的证明步骤与计算边界。[C++ / GMP 搜索](mo-461569/research-audit/new-search/square_search.cpp)完成了 385 位的全范围检查；每个根又由 Python 重算其平方。全部 225 位前缀与较早运行逐根一致。[复跑说明](mo-461569/research-audit/new-search/复跑说明.txt)


- 全部至多七个非零数字的平方根，已由稀疏界和 385 位计算共同分类。[书面证明](mo-461569/平方数题-稀疏平方根与进位证明.txt) · [短间距推广](mo-461569/research-audit/多个短间距推广.txt)
- [至多四个数字游程的完整分类](mo-461569/signed-run-bound.md)允许任意长的相同数字串，并用到[五项有符号多项式引理](mo-461569/research-theory/signed-five-proof.txt)。
- [三项平方等式](mo-461569/research-theory/three-term-square-proof.txt)给出了最高项为平方时的一个全指数分类。[完整 Lean 证明](mo-461569/research-theory/ThreeTermSquare.lean) · [末尾分支引理](mo-461569/research-theory/SuffixExclusions.lean) · [内核审计记录](mo-461569/research-theory/verification-log.txt)

### 任意位数的完整子类

| 根的条件 | 全部解或范围 | 可复核材料 |
|---|---|---|
| 数位和等于 18 | 549 乘以任意非负整数次幂的 10 | [证明及复跑](mo-461569/research-constructions/weight18/方法与复算.txt) |
| 数位和等于 21 | 375501 乘以任意非负整数次幂的 10 | [证明及复跑](mo-461569/research-constructions/weight21/方法与复算.txt) |
| 数位和等于 24 | 无解 | [完整搜索证书](mo-461569/research-constructions/weight24/results.json) |
| 根里没有 0 | 22 个解，最大 14499 | [完整分类](mo-461569/research-audit/zero-free/零自由根完整分类.txt) |
| 根里至多一个 0，且末位非零 | 30 个解，最大 375501 | [完整分类](mo-461569/research-audit/one-zero/至多一个零的完整分类.txt) |
| 根里至多两个 0，且末位非零 | 37 个解，最大 375501 | [完整分类](mo-461569/research-audit/two-zeros/至多两个零的完整分类.txt) |
| 根的数字均不超过 3 | 去尾零后，只有三幂标准族与 321 | [逐列证明](mo-461569/research-constructions/digits_at_most_three.txt) |

新的非标准根若存在，去末尾零后必超过 385 位、数位和至少 27，且至少有三个数字 0。上述完整子类由书面证明与精确整数计算支持。
## 只含 2、3、6 的整数

OEIS A394227 收集能被各位数字之积整除、且仅含 2、3、6 的正整数。这里给出一个 33 位实例 322236222362262362223323262222336，证明对所有 B ≤ 10^19 均有大于 B 的实例。OEIS 的既有数表也已蕴含这个有限结论。序列的无穷性仍然开放。[Lean 证明](proofs/oeis-a394227.R1.H1.lean) · [既有数表](https://oeis.org/A394227/b394227.txt)

该 Lean 文件使用 Left to Solve 的 OMAReductions.R_oeis_a394227_R1 模块。[上游归约](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a394227.R1.lean)


## A144014 的渐近式

对于 A′=1+xA⁴、A(0)=1，已有公开研究笔记给出主渐近式。此处独立核验其解析细节，推导更高阶修正并提供 30 位小数的严格半径包围。[解析证明与归属](oeis-a144014/analytic-proof.txt) · [仅用整数的半径证书](oeis-a144014/radius-certificate.md) · [推广至 A′=1+x^qA^p](oeis-a144014/general-pq-theorem.txt)

## 五边形三角剖分 A341920

OEIS 所列的两个猜测现有对全部 n≥1 的书面推导。从 Tutte 对带固定外边界的真实剖分计数出发，分离嵌套的三角形，得到简单强剖分的生成函数 R=T+2T²−4T³，其中 T=x(1+T)³。Lagrange 反演给出下式及其一阶递推：

$$a_n=\frac{5(5n-3)\binom{3n}{n}}{(n+1)(2n+1)(2n+3)}.$$

[全体 n 的证明](oeis-a341920/proof.txt) · [精确复核程序](oeis-a341920/check.py) · [原题](https://oeis.org/A341920) · [Tutte 原论文](https://doi.org/10.4153/CJM-1962-002-9)

计数关系从经典定理导出；500 个公开表项提供独立的一致性检查。尚未完成从平面剖分到上述公式的整链 Lean 形式化。
