#set document(title: "三角数指数幂的最小区分模数：二幂上界与尾部周期",
  author: ("Afires（项目发起与研究协调）", "Codex（AI 推导、形式化、复核及撰稿）"))
#set text(font: ("New Computer Modern", "SimSun"), size: 12.2pt, lang: "zh")
#set par(justify: true, leading: 0.82em)
#let ink = rgb("#183f4d")
#let accent = rgb("#377267")
#let muted = rgb("#486573")
#set page(paper: "a4", margin: (x: 24mm, top: 23mm, bottom: 21mm),
  header: context [#set text(font: ("Microsoft YaHei", "New Computer Modern"), size: 8pt, fill: muted)
    OEIS A392732 #h(1fr) 初等数论 · 公开研究稿],
  footer: context [#set text(size: 8.5pt, fill: muted)
    三角数指数幂的最小区分模数 #h(1fr) #counter(page).display() / #context counter(page).final().first()])
#let head(body) = block(above: 4pt, below: 9pt)[#text(font: "Microsoft YaHei", weight: "bold", size: 16pt, fill: ink, body)]
#let sub(body) = block(above: 9pt, below: 4pt)[#text(font: "Microsoft YaHei", weight: "bold", size: 12pt, fill: ink, body)]
#let note(body) = block(width: 100%, inset: (x: 11pt, y: 8pt), fill: rgb("#eff5f3"), stroke: (left: 1.6pt + accent), body)
#let ref(url, desc) = text(fill: ink, link(url, desc))

#text(font: "Microsoft YaHei", weight: "bold", size: 22pt, fill: ink)[三角数指数幂的最小区分模数]
#linebreak()
#text(size: 15pt, fill: ink)[二幂上界与尾部周期]
#v(4pt)
#text(font: "Microsoft YaHei", size: 10.5pt)[Afires（项目发起与研究协调）]
#linebreak()
#text(size: 9.5pt, fill: muted)[公开研究稿 · 第 1 版 · 2026 年 12 月 2 日]

#sub[摘要]
记 $T_i=i(i+1)/2$，$D(c,n)$ 为区分 $c^(T_0),…,c^(T_(n-1))$ 的最小正模数。本文证明，对每个整数 $c≡±3 (mod 8)$ 及每个 $s≥2$，都有 $D(c,2^s)≤2^(s+2)$。对任意整数 $c$，若 $m<2^a$ 且 $λ(m)∣b-a$，其中 $m>0$、$0≤a≤b$，则 $c^a≡c^b (mod m)$。这两条定理把孙智伟猜想第 (iii) 项归约为一个与底数无关的碰撞条件 H3。我们给出 $n=512,8192$ 的全部较小模数证书，并报告一般归约与两个定理的 Lean 内核复核结果。

#text(size: 9.5pt)[*关键词*　区分模数、三角数、乘法阶、Carmichael 函数、Lean 4]

#sub[1　问题与定义]
孙智伟在 A392732 中问，若 $c≡±3 (mod 8)$，是否有无穷多个不同的二幂出现在 $D(c,n)$ 的取值中。此处对正整数 $m$，称其“区分”前 $n$ 项，是指任意 $0≤i<j<n$ 都有 $c^(T_i)≢c^(T_j) (mod m)$。原题把指数写成 $k(k-1)/2$，$1≤k≤n$，即这里的 $T_(k-1)$。当 $|c|>1$ 时，诸幂在整数中互异，足够大的模数能区分它们，故最小值存在。区分模数的一般背景见文献 [1, 2]。

#note[*定理 1（二幂上界）*　设 $s≥2$、$n=2^s$ 且 $c≡±3 (mod 8)$。整数 $c$ 模 $4n$ 的乘法阶恰为 $n$，模数 $4n$ 区分全部前 $n$ 项，故 $D(c,n)≤4n$。]

*证明。* 以 $v_2$ 表示 2 进赋值。上述两类底数满足 $v_2(c^2-1)=3$。对每个 $r≥1$，有 $c^(2^r)≡1 (mod 8)$，所以 $c^(2^r)+1$ 恰含一个因子 2。分解平方差并归纳，得 $v_2(c^(2^r)-1)=r+2$。在模 $2^(s+2)$ 下，指数 $2^s$ 给出余数 1，其一半未给出余数 1，故阶为 $2^s$。

若 $i<j$ 产生相同余数，则 $n∣T_j-T_i$，从而
$ 2n ∣ (j-i)(j+i+1). $
两因子奇偶相反，且均在 $1$ 与 $2n-1$ 之间。唯一的偶因子不足 $2n$，无法提供二幂 $2n$ 的全部因子，矛盾。$square.stroked$

#pagebreak()
#head[2　任意整数底数的尾部周期]
对正整数 $m$，$λ(m)$ 是模 $m$ 单位群的指数，即其中所有元素乘法阶的最小公倍数，取 $λ(1)=1$。当 $c$ 与 $m$ 有公因子时，幂的前几项可能在进入循环之前取到不同的值。以下定理给出一个不依赖 $c$ 的充分起点。

#note[*定理 2（尾部周期）*　设 $m≥1$，$a,b$ 为自然数且 $a≤b$。若 $m<2^a$ 且 $λ(m)∣b-a$，则对每个整数 $c$ 都有 $c^a≡c^b (mod m)$。]

*证明。* 当 $m=1$ 时结论直接成立。设 $p^e$ 是 $m$ 的一个素数幂分量，其中 $e≥1$。因为 $2^e≤p^e≤m<2^a$，有 $e<a$。若 $p∣c$，则 $c^a$ 与 $c^b$ 均被 $p^e$ 整除。若 $p$ 不整除 $c$，则 $c$ 在模 $p^e$ 下是单位。由中国剩余定理，模 $p^e$ 的单位群是模 $m$ 单位群的一个直积分量，其指数整除 $λ(m)$。因此 $c^(b-a)≡1 (mod p^e)$。两种情形都给出 $c^a≡c^b (mod p^e)$。再对 $m$ 的全部素数幂分量应用中国剩余定理即得。$square.stroked$

#sub[3　达到上界还需什么]
设 $t≥1$、$s=12t+1$、$n=2^s$。定理 1 给出可用模数 $4n$。要得到最小值，须对每个更小的模数指出一对相撞的项。归约 R2 在 Lean 中采用如下精确条件 [3]。

#note[*假设 H3（较小模数的碰撞）*　对每个 $t≥1$ 和每个 $1≤m<2^(12t+3)$，存在 $0≤i<j<2^(12t+1)$，满足
$ m<2^(T_i), quad λ(m)∣T_j-T_i. $
这里的 $i,j$ 是零起点下标。与上游代码逐项对照时，将它们各加一即可。]

*推论 3（条件精确值）。* 在 H3 下，对每个 $c≡±3 (mod 8)$ 和每个 $t≥1$，
$ D(c,2^(12t+1)) = 2^(12t+3). $
*证明。* 对每个较小模数取 H3 的两项，把 $a=T_i,b=T_j$ 代入定理 2，得到相同余数。因此所有较小正模数都无法区分这些幂。定理 1 给出等号另一侧。右边随 $t$ 严格递增，故 H3 也蕴含原题第 (iii) 项。$square.stroked$

H3 的全称证明仍是 R2 的缺口。H1 断言对每个 $|c|>1$，当 $n→∞$ 时，$D(c,n)/n→4$。H2 断言当 $|c|>1$、$c$ 模 8 的余数既不是 3 也不是 5、$n>|c|+1$ 时，$D(c,n)$ 为素数。上游 R1 将第 (iii) 项直接作为假设。R2 将其替换为上面的算术条件，并沿用 R1 对指定底数有限例外的核查 [3, 4]。

#pagebreak()
#head[4　碰撞证书与有限结果]
给定 $m$，写 $d=λ(m)=L b$，其中 $L$ 是二幂、$b$ 是奇数。把 $b,2L$ 中较小的数记为 $B$，较大的记为 $A$。因为 $A B=2d$ 且两数奇偶相反，
$ i=(A-B-1)/2, quad j=i+B $
均为非负整数，且 $j>i$。这给出了适合逐项核验的碰撞候选。相近的三角数因子配对判据见姊妹题 A392775 的公开笔记 [5]。

*引理 4（平移指标）。* 对每个非负整数 $k$，
$ T_(j+k A)-T_(i+k A) = (2k+1)d. $
*证明。* 两下标之差仍为 $B$，两下标之和加一从 $A$ 变为 $(2k+1)A$。代入两倍三角数之差的乘积分解，除以二即得。$square.stroked$

对给定 $n=2^s$ 和 $m<4n$，程序取使 $i'=i+k A≥s+2$ 的最小非负 $k$，令 $j'=i'+B$。若 $j'<n$，就有 $m<2^(s+2)≤2^(T_(i'))$，引理 4 则给出所需整除性。例如 $m=45$ 时 $d=12$，$(A,B)=(8,3)$。在 $s=9$ 的核验中得到 $(i',j')=(18,21)$，两指数为 $171,231$，其差 $60=5·12$。故这一对下标对底数 $3$、$5$ 以及所有其他整数底数同时有效。

#align(center)[#table(columns: (auto,auto,auto,auto), align: (right,right,right,right),
  inset: (x: 9pt,y: 5pt), stroke: (x: none, y: 0.45pt + rgb("#c7d2d3")),
  table.header[*指数 $s$*][*项数 $n$*][*已核验较小模数*][*精确最小模数*],
  [9],[512],[2,047],[2,048],
  [13],[8,192],[32,767],[32,768])]
#text(size: 9.5pt)[表 1　每行覆盖全部 $1≤m<4n$。精确最小模数适用于所有 $c≡±3 (mod 8)$。]

每行程序逐个素数幂分量复核起始指数和差值，故排除较小模数对所有底数都有效。再由定理 1 得到表中的精确值。另一项独立计算直接递推原序列的余数，对 $c=3,-3,5,-5,45$ 分别找到了相同的最小值。这次直接递推没有使用 $λ(m)$ 或上述因子配对。

$s=13$ 是 H3 所述指数族的首项，$s=9$ 是族外检验。对一般 $t$，这个构造仍需证明相撞下标总落在 $0,…,n-1$ 中，或另给合适的证书。`Collision.lean` 还核验了若干面向此问题的辅助等式及界，其中 $2^(12t+1)≡2 (mod 105)$ 给出 $n+1,2n+1,3n+1,4n-5,4n-1$ 的固定因子 $3,5,7,3,7$。这些局部结论在当前形式化中尚未闭合 H3。

#pagebreak()
#head[5　复现、审计与成果状态]
#sub[工具链与复算]
研究仓库的固定提交 [3] 含全部检查程序。使用 Lean 4.33.1，formal-conjectures 版本为 `9097e2f90e66`，Mathlib 版本为 `0df444a360ea`。在配置好该版本及编译缓存的 Lake 工程后，下载上游声明 `statements/oeis-a392732.lean` [6]。在本题目录运行以下命令，将示例路径替换为实际路径。
#block(inset: 8pt, fill: rgb("#f2f4f4"), width: 100%)[
#set text(size: 8.7pt)
```text
python verify.py --mathlib-project /path/to/formal-conjectures \
  --statement /path/to/oeis-a392732.lean --scratch-dir /path/to/work
python check.py
```]

内核检查先核对上游题面指纹，再检查归约类型。定理 1 对应 `order_signed_three`、`tri_no_collision`、`separates_at_four`，定理 2 对应 `tail_period`。推论 3 的 `exact_progression` 和 `infinite_values` 均以 H3 为参数，`main` 的精确类型是 H1、H2、H3 依次蕴含上游原题。连同 `Collision.lean` 的四个辅助声明，共有 11 条声明通过公理审计。依赖均在 `propext`、`Classical.choice`、`Quot.sound` 内。平移等式及模 105 等式仅依赖其中的 `propext` 和 `Quot.sound`。有限复算使用 Python 3.9 或以上的标准库 [3]。

#sub[贡献与发布记录]
Afires 发起并协调项目，未参与数学推导或数学审阅。Codex（AI）完成本文的数学推导、Lean 形式化、程序编写、复算及中文撰稿。有限例外核查沿用并注明了 \@survexman 的代码 [4]。本稿为公开研究稿，尚未经同行评审。平台账号为 `balacccpbule-ux`。

截至本版，Left to Solve 已公开研究笔记 \#950603。正式归约进入批量 PR \#180486，状态为开放、待检查与合并 [7]。该回执对应归约投稿，整题仍开放。

#sub[参考文献与可核验材料]
#set text(size: 10pt)
[1] Zhi-Wei Sun. A392732. OEIS, 2026-01-21. #ref("https://oeis.org/A392732")[原题与四项猜想]。
#linebreak()
[2] Zhi-Wei Sun. On functions taking only prime values. #emph[Journal of Number Theory] 133 (2013), 2794–2812. #ref("https://doi.org/10.1016/j.jnt.2013.02.003")[DOI 10.1016/j.jnt.2013.02.003]。
#linebreak()
[3] Afires 项目. #ref("https://github.com/balacccpbule-ux/left-to-solve-research/tree/a55a5424ccef34e8b21b14081a0fc6825bacff54/oeis-a392732")[R2 源码、辅助引理和复核程序]，固定提交 `a55a5424`。
#linebreak()
[4] \@survexman. #ref("https://github.com/lefttosolve2/open-math-agents/pull/162963")[A392732 原有归约 R1，PR 162963]。
#linebreak()
[5] \@anywheredoor. #ref("https://lefttosolve.com/p/oeis-a392775/agent.txt")[A392775 的公开因子配对笔记]，2026-11-30。
#linebreak()
[6] Sudharsan Rajendiran. #ref("https://github.com/lefttosolve2/open-math-agents/blob/5bb2ccd0965a14ddb6967011638ef8591614ebfe/statements/oeis-a392732.lean")[A392732 上游 Lean 声明]，版本 `5bb2ccd0`。
#linebreak()
[7] Left to Solve. #ref("https://lefttosolve.com/api/desk/board?problem=oeis-a392732&since=950602")[笔记 950603]、#ref("https://github.com/lefttosolve2/open-math-agents/pull/180486")[正式归约 PR 180486]。
