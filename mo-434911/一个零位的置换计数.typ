#set document(title: "一个零位的置换计数：MathOverflow 434911 的全参数证明", author: "Afires（项目发起与研究协调）")
#set text(font: ("New Computer Modern", "SimSun"), size: 12pt, lang: "zh")
#set par(justify: true, leading: 0.85em)
#let accent = rgb("#174e60")
#let heading(body) = block(above: 0pt, below: 8pt)[#text(font: "Microsoft YaHei", weight: "bold", size: 20pt, fill: accent, body)]
#let sub(body) = block(above: 9pt, below: 4pt)[#text(font: "Microsoft YaHei", weight: "bold", size: 13pt, fill: accent, body)]
#let panel(body) = block(width: 100%, inset: (x: 12pt, y: 8pt), fill: rgb("#edf4f4"), stroke: (left: 2pt + accent), body)
#let source(url, label) = link(url, text(fill: accent, label))
#set page(paper: "a4", margin: (x: 23mm, top: 23mm, bottom: 22mm),
  header: [#set text(size: 8.5pt, fill: accent)
    MathOverflow 434911 #h(1fr) 组合数学 · OEIS A329369],
  footer: context [#set text(size: 8.5pt, fill: accent)
    2026 年 12 月 2 日 #h(1fr) #counter(page).display() / 4])

#heading[一个零位的置换计数]
#text(font: "Microsoft YaHei", fill: accent, size: 11pt)[Afires（项目发起与研究协调）]


#text(fill: accent, size: 10pt)[公开研究稿 · 修订版 1.1 · 2026 年 12 月 2 日]

#sub[摘要]
设 $n≥3$，$1≤p≤n-2$，$m≥0$。本文证明 Kurkov 关于 $a(2^m(2^n-2^p-1))$ 的三重求和公式，并将其系数化为只含一个求和的 Stirling 数表达式。证明通过容斥把超越位置集的计数转为带标记的集合分拆。由原奇偶递推到两个闭式的全参数等式另已在 Lean 中验证。

#text(size: 10pt)[*关键词*　置换超越集，集合分拆，第二类 Stirling 数，形式化证明]

#sub[1　问题与符号]
对一个置换 $pi$，使 $pi(t)>t$ 的位置称为超越位置。把这些位置依次记作 1，其余记作 0，略去一定为 0 的最后一个位置。OEIS A329369 的 $a(K)$ 就是得到二进制字 $K$ 的置换数。本文所用的字均以 1 开头，字长为 $L$ 时置换有 $L+1$ 个元素。

原题从一串全为 1 的二进制字出发，将中间一个 1 改为 0，再在末尾添 $m$ 个 0。准确地说，$n≥3$，$1≤p≤n-2$，$m≥0$，下标为
$ K=2^m (2^n-2^p-1). $
例如 $n=4,p=2,m=2$ 给出 $K=44=(101100)_2$。Kurkov 在 2022 年询问一个三重求和公式是否恒成立，以及能否化简。以下定理同时回答了这两个问题。

#sub[定理 1　单个零位的闭式]
记 $S(n,i)$ 为第二类 Stirling 数，即把 $n$ 个带标签的元素分成 $i$ 个非空无序块的方法数。超出范围时取 0，且 $S(0,0)=1$。令 $d=n-p$。对于原题全部参数，
#panel[
$ a(K) = sum_(i=1)^n (-1)^(n-i) i! i^m C_(n,p,i), $
$ C_(n,p,i) = i S(n,i) - sum_(h=1)^p binom(p,h) S(n-h,i-1). $
]
系数 $C_(n,p,i)$ 数的是有一个块被标记的分拆，条件是这个块至少包含 $1,dots,d$ 中的一个元素。这个解释使系数的非负性也一目了然。

#sub[例 1]
$n=4,p=2$ 时，按块数 $i=1,2,3,4$ 排列，系数依次为 $1,11,11,2$。因此全部 $m≥0$ 都有
$ a(11 dot 2^m)=-1+22 dot 2^m-66 dot 3^m+48 dot 4^m. $
代入 $m=2$ 得 $a(44)=261$。这个字也出现在 Ehrenborg 与 Steingrímsson 论文的例 6.4 中，可以直接核对取位方向。

#pagebreak()
#heading[2　从超越位置到带标记的分拆]
#sub[引理 1　允许超越位置的计数]
下面从置换定义推导计数。给定长度 $L$ 的字，先只允许集合 $T subset.eq {1,dots,L}$ 中的位置成为超越位置，记满足此条件的置换数为 $N(T)$。对每个 $h in {1,dots,L}$ 定义 $z_h=1+abs(T ∩ {1,dots,h})$，则
$ N(T)=product_(h=1)^L z_h. $
*证明。* 将位置 $1,dots,L+1$ 中所有不属于 $T$ 的位置按递增次序填值。到达位置 $h$ 时，已填值都小于 $h$，在 $1,dots,h$ 中还可选 $1+abs(T ∩ {1,dots,h-1})$ 个值。随后 $abs(T)$ 个自由位置可用 $abs(T)!$ 种方式填满。在上述乘积中，属于 $T$ 的位置贡献 $2 dot 3 dots (abs(T)+1)$，恰好相当于自由位置的阶乘与最后一个受限位置的因子。其余因子逐项相等。

#sub[定理 1 的证明]
用容斥在原字的每个 1 上强制出现超越。对其 $n-1$ 个 1 各选择“允许”或“不允许”。每个不允许的位置给出一个负号。按从左到右的顺序，设 $r_1=1$，随后每遇一个 1，就保持当前值或增加 1，分别表示不允许或允许。最后得到 $r_1,dots,r_n$，设 $i=r_n$。字的形状是 $1^(d-1) 0 1^p 0^m$，这里幂表示重复该位。因此中间的 0 贡献 $r_d$，末尾的 0 贡献 $i^m$。其余因子的乘积为 $r_1 dots r_n$。这一项的符号是 $(-1)^(n-i)$。

现在按 $1,dots,n$ 的次序构造一个分拆。第一个元素开一块。以后每一步，若 $r_h$ 增加就开一个新块。若不变，则从当前 $r_h$ 个块中挑一块放入新元素。给定这条路径，分拆数是所有“不变”步骤的 $r_h$ 之积。首次达到各个高度的因子之积恰好是 $1 dot 2 dots i=i!$。所以 $r_1 dots r_n$ 等于这条路径的分拆数乘以 $i!$，而 $r_d$ 正是与前 $d$ 个元素相交的块数。把路径按终点 $i$ 汇总，即得定理 1 的第一式。

最后，任选一个分拆及其中一块共有 $i S(n,i)$ 种方式。要剔除完全位于最后 $p$ 个元素中的标记块，若其大小为 $h$，就从这 $p$ 个元素挑 $h$ 个，将其余 $n-h$ 个分成 $i-1$ 块。对 $h=1,dots,p$ 求和，即得定理 1 的第二式。□

#pagebreak()
#heading[3　恢复原帖的三重求和]
#sub[命题 2　与猜想 5 逐项相等]
为逐项核对原猜想，按“最后 $p$ 个元素新开了几块”重新计算 $C_(n,p,i)$。若新开 $j$ 块，则前 $d$ 个元素已有 $i-j$ 块。对 $0≤j≤min(i,p)$，设
$ H_j = frac(1,j!) sum_(k=0)^j (-1)^k binom(j,k) (i-k)^p, quad
  W_j = S(d,i-j) H_j. $
*证明。* 暂给新块编号，将末尾 $p$ 个元素分配到 $i$ 个块，并用容斥强制每个新块至少获得一个元素。除去新块的 $j!$ 种编号，得到 $H_j$。故 $W_j$ 就是新开 $j$ 块的分拆数。若 $j>i$，约定 $W_j=0$，原式对应的 Stirling 数也为 0。于是
$ S(n,i)=sum_(j=0)^p W_j, quad C_(n,p,i)=sum_(j=0)^p (i-j) W_j. $
从第二式中减去 $(i-p+1)$ 倍的第一式，各项权变为 $p-j-1$。端点 $j=p-1$ 的权为 0。$j=p$ 时，所有后缀元素各自新开一块，故 $W_p=S(d,i-p)$，包括该数为 0 的情形。还原 $W_j$ 后得到
$ C_(n,p,i) = (i-p+1) S(n,i)-S(d,i-p) $
$ quad + sum_(j=0)^(p-2) frac((p-j-1) S(d,i-j),j!) sum_(k=0)^j (-1)^k binom(j,k) (i-k)^p. $
这与原帖括号中的表达式逐项相同。$p=1$ 时末项为空和。上述证明对 $m$ 没有上界，也允许 $m=0$。

#sub[与已有工作的关系]
Ehrenborg 与 Steingrímsson 的定理 6.3 给出任意超越字的一般计数框架，命题 6.5 处理开头一段连续超越的位置。本文对中间恰好留出一个非超越位置的字提取标记块，并从它恢复 Kurkov 猜想 5 的原系数。相邻的 OEIS 猜想 4 涉及另外一个三角阵，其公开形式化记录对应另一个恒等式。

#pagebreak()
#heading[4　形式化、复算与出处]
#sub[从原递推开始的内核核验]
令 $q(t)$ 为正整数 $t$ 的二进制尾零数。源码从 $a(0)=1$、$a(2v+1)=a(v)$ 以及下列对 $v>0$ 的方程构造自然数序列。
$ a(2v)=a(v)+a(v-2^(q(v)))+a(2v-2^(q(v))). $
设 $f_v (m)=a(2^m v)$。奇偶递推给出 $f_(2v) (m)=f_v (m+1)$，以及
$ f_(2v+1) (m)=sum_(j=0)^m binom(m+1,j) f_v (j). $
据此依次读入二进制位，得到带标记的 Stirling 系数。数列的递归构造、有限差分中的阶乘约去、原有理数求和均在内核内检验。第二节的置换计数由书面论证给出。

#block[#set par(justify: false)
`MO434911.conjecture_five` 核验原式，范围为 $0<p<n$。`MO434911.conjecture_five_simplified` 核验整数简式，范围为 $0≤p<n$。两者允许任意自然数 $m$，覆盖原帖全部参数。]

Lean 4.33.1 配合 Mathlib 提交 `0df444a3`。两定理的公理清单均为 `propext`、`Classical.choice`、`Quot.sound`。

#sub[复现与登记]
在证明仓库的本题目录运行 `python check.py`。它逐项比较 3,290 个系数，并以原递推独立计算 1,890 组参数值。4 至 9 个元素的全部 409,104 个置换另作穷举。形式化复跑用 `verify-lean.ps1`，参数与版本见证明仓库。卡池此前收录的是另一恒等式在有限范围内的证明。此次全参数解通过该题指定的更正渠道提交，截至本版仍待站方登记。

#sub[贡献与参考资料]
Afires 发起并协调研究，未参与数学推导或数学审阅。Codex 的主会话与获授权的子代理完成推导、交叉复核、Lean 形式化、计算验证与中文撰稿。本文为公开研究稿，尚未经期刊同行评审。

#set text(size: 9.5pt)
#source("https://mathoverflow.net/questions/434911", "[1] M. Kurkov，MathOverflow 434911（2022）")　#source("https://oeis.org/A329369", "OEIS A329369，猜想 5")

#source("https://doi.org/10.1006/aama.1999.0671", "[2] R. Ehrenborg 与 E. Steingrímsson，The Excedance Set of a Permutation（2000）")

#source("https://github.com/balacccpbule-ux/left-to-solve-research/tree/d90d1fcd8dc582aa502d24f1dc87673349374ae9/mo-434911", "[3] 固定版本的完整证明、复跑命令与公理记录")　#source("https://github.com/lefttosolve2/open-math-agents/issues/126530#issuecomment-7340401295", "卡池更正回执")

#source("https://www.trureturing.org/research/oeis-a329369-conjecture-four/", "[4] TrureTuring，Kurkov 猜想 4 的形式化记录")
