# Left to Solve 数学研究记录

**Afires（项目发起与研究协调）** 组织本项目的 AI 辅助数学研究。数学推导、计算和 Lean 形式化由 AI 工具完成，各题目录记录证明范围与复现方法。

Left to Solve 按 GitHub 账号 `@balacccpbule-ux` 登记本项目的贡献。[Afires 的网站贡献页](https://lefttosolve.com/a/balacccpbule-ux) · [网站投稿状态](https://lefttosolve.com/api/pending?handle=balacccpbule-ux)

[数学研究指挥工具](tools/research-command/README.md)提供本地成果看板、逐文件收件核对和投稿操作说明。

## 研究成果索引

截至 2026 年 12 月 2 日，本仓库收录本批 **18 篇英文研究稿**及其可编辑源码。点击题号可查看证明文件、复现命令和先行文献。表中写明每项证明覆盖的参数范围，以及哪些结论仍依赖未证假设。

### 整题、修正题面与已证的正式子题

| 题目与复现材料 | 已证明的范围 | 英文研究稿 |
| --- | --- | --- |
| [MO 180976 · 加权生成树](mo-180976/README.md) | 对任意允许的图和边权上界，给出拉普拉斯主余子式的全部取值及各值出现的次数。 | [PDF](mo-180976/paper.pdf) · [源码](mo-180976/paper.typ) |
| [MO 434911 · 置换计数](mo-434911/README.md) | 从原始整数递推出发，证明 A329369 猜想 5 的三重求和公式及其简化式，覆盖原题全部参数。 | [PDF](mo-434911/One-Zero-Excedance-Words.pdf) · [源码](mo-434911/One-Zero-Excedance-Words.typ) |
| [A334279 · 色多项式](oeis-a334279/README.md) | 证明修正题面的三个系数等式，对所有 $n\ge1$ 成立。原题印刷的第三式符号已有反例。 | [PDF](oeis-a334279/paper.pdf) · [源码](oeis-a334279/paper.typ) |
| [A265233 · 三行平衡数组](oeis-a265233/README.md) | 形式化 Jin 已发表的显式和，证明修正递推从 $n=4$ 起成立，并核验初值。旧题面误含 $n=3$。 | [PDF](oeis-a265233/paper.en.pdf) · [源码](oeis-a265233/paper.en.typ) |
| [A238194.R1.H1 · 素数平方](oeis-a238194/README.md) | 证明正式子题 H1。在 $p\le83$ 的素数中，只有 59 和 83 的平方能整除序列中的项；大素数情形仍开放。 | [PDF](oeis-a238194/small-prime-squares.pdf) · [源码](oeis-a238194/small-prime-squares.typ) |
| [A392684.R1.H1 · 阶乘与分拆](oeis-a392684/README.md) | 对每个 $k\ge65$，构造恰好 $k$ 个正整数，其和可取 $[2^k-2,2^{k+1})$ 内的每个整数，最小公倍数为 $k!$。H1 已有他人先行投稿。 | [PDF](oeis-a392684/factorial-lcm-partitions.pdf) · [源码](oeis-a392684/factorial-lcm-partitions.typ) |
| [A401036.R1.H1 · 二元域幂映射](oeis-a401036/README.md) | 证明奇数扩张次数的二元域上，almost bent 幂映射的指数与乘法群阶互素。轨道总数问题仍开放。 | [PDF](oeis-a401036/WalshCollisions.pdf) · [源码](oeis-a401036/WalshCollisions.typ) |

### 独立定理与归约

| 题目与复现材料 | 已证明的范围 | 英文研究稿 |
| --- | --- | --- |
| [MO 224253 · 奇向量分拆](mo-224253/README.md) | 证明任意正维数下欧拉对数级数的首项及鞍点尺度；对角系数的完整渐近式还依赖三项估计。 | [PDF](mo-224253/odd-vector-euler-log.pdf) · [源码](mo-224253/odd-vector-euler-log.typ) |
| [MO 242299 · 子群区间](mo-242299/README.md) | 给出保持指数的子群区间单射，将原题缩小到稳定子不正规的极小递移情形。 | [PDF](mo-242299/TransitiveRestriction.pdf) · [源码](mo-242299/TransitiveRestriction.typ) |
| [MO 265658 · 图块不等式](mo-265658/README.md) | 针对第二问，求出固定可实现块割树和总阶时的精确最大值与全部取等配置。图的实现构造见书面论证。 | [PDF](mo-265658/sharp-block-inequality.pdf) · [源码](mo-265658/sharp-block-inequality.typ) |
| [MO 347464 · 丢番图方程](mo-347464/README.md) | 证明满足 $b=a+c+d$ 的正整数解均为本原解，并将一般全偶数情形归约为两个待证的因数命题。 | [PDF](mo-347464/primitive-additive-solutions.pdf) · [源码](mo-347464/primitive-additive-solutions.typ) |
| [MO 485413 · 随机投影](mo-485413/README.md) | Lean 证明两个实正交投影的全幂次迹上界。三维及高维概率结果另有书面推导，高维概率极限的完整形式化仍有缺口。 | [PDF](mo-485413/projection-trace-bounds.pdf) · [源码](mo-485413/projection-trace-bounds.typ) |
| [MO 497283 · 带孔棋盘](mo-497283/README.md) | 把任意有限棋盘上互不攻击的车与匹配建立双射，并证明状态递推。另给出原图参数的车多项式及走廊模型的适用条件。 | [PDF](mo-497283/paper.en.pdf) · [源码](mo-497283/paper.en.typ) |
| [MO 506044 · 互补切片](mo-506044/README.md) | 证明互补切片可逐项重现得分，从而各阶矩和最优常数相等。McKay 关于最优边权形状的猜想仍开放。 | [PDF](mo-506044/complementary-pair-scores.pdf) · [源码](mo-506044/complementary-pair-scores.typ) |
| [A137295 · 有限博弈](oeis-a137295/README.md) | 证明每个正偶数单堆必胜，给出奇数堆必胜的充要判据。必败堆是否有限仍依赖两个覆盖命题。 | [PDF](oeis-a137295/sparse-atomic-wari.pdf) · [源码](oeis-a137295/sparse-atomic-wari.typ) |
| [A290268 · 高阶导数项数](oeis-a290268/README.md) | 从原递推证明非零项数对所有阶数均不超过猜测值。要证明处处相等，还需解决两个系数区域。 | [PDF](oeis-a290268/Derivative-Term-Counts.pdf) · [源码](oeis-a290268/Derivative-Term-Counts.typ) |
| [A331404 · 系数符号](oeis-a331404/README.md) | 证明数列从第 0 项起永久按“正、正、负、负”重复，且每项绝对值模 6 余 1。原生成函数问题的先行证明另有署名。 | [PDF](oeis-a331404/A331404-signs.pdf) · [源码](oeis-a331404/A331404-signs.typ) |
| [A392732 · 三角数指数](oeis-a392732/README.md) | 给出一族底数下的无条件模区分上界及周期引理；要得到无穷多个精确等式，还需证明碰撞条件。 | [PDF](oeis-a392732/paper.en.pdf) · [源码](oeis-a392732/paper.en.typ) |

### Left to Solve 投稿

截至本次更新，上游批次含 **3 份证明、1 份题面和 9 份归约**。三份证明分别对应 MO 180976 的计数公式、A238194.R1.H1 和 A401036.R1.H1。归约证明给出的假设足以推出目标，剩余假设列在各题目录。站方的检查、合并和记分进度可从上游记录查看。[PR #180486 的文件清单](https://github.com/lefttosolve2/open-math-agents/pull/180486/files) · [站方投稿规则](https://lefttosolve.com/join.txt)

MO 434911 的旧题面和 A334279 的印刷符号均涉及更正，已验证文件与评议记录保存在各自目录。A392684.R1.H1 的研究稿列出了先行投稿与本组构造的区别。[MO 434911 更正回执](https://github.com/lefttosolve2/open-math-agents/issues/126530#issuecomment-7340401295) · [A334279 修订题面](https://github.com/lefttosolve2/open-math-agents/pull/132684) · [A392684.R1.H1 的先行 PR](https://github.com/lefttosolve2/open-math-agents/pull/183381)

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
- [平方末位为 4 的归约](reductions/mo-461569.R1.H3.R1.lean)将相应的大根情形化为两个数位和为 5 的二次乘积问题和两个指数方程。这四个剩余命题仍开放。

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

$$
a_n=\frac{5(5n-3)\binom{3n}{n}}{(n+1)(2n+1)(2n+3)}.
$$

[全体 n 的证明](oeis-a341920/proof.txt) · [精确复核程序](oeis-a341920/check.py) · [原题](https://oeis.org/A341920) · [Tutte 原论文](https://doi.org/10.4153/CJM-1962-002-9)

计数关系从经典定理导出，500 个公开表项提供了独立复核。Lean 已验证公式的系数运算，并证明在有限剖分模型中，各三角环的内侧面集彼此嵌套或不交，可以同时收缩极大分离三角形并恢复原带标号面族。要完成计数分解的整链形式化，还需验证重新编号后的圆盘公理，以及独立填充与收缩在同构类上互逆。[核心收缩证明](oeis-a341920/lean/CoreCollapse.lean) · [Lean 形式化范围](oeis-a341920/lean/README.md)
