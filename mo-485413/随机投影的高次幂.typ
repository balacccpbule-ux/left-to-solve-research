#set document(title: "随机投影的高次幂：迹上界的反例与极限概率", author: "MathOverflow 485413 研究记录")
#set text(font: ("New Computer Modern", "SimSun"), size: 12pt, lang: "zh")
#set par(leading: 0.90em, justify: true)
#set page(paper: "a4", margin: (x: 23mm, top: 23mm, bottom: 23mm),
  header: context [#set text(font: "Microsoft YaHei", size: 8pt, fill: rgb("#46626b"))
    MathOverflow 485413 #h(1fr) 随机矩阵 · 研究记录],
  footer: context [#set text(size: 8pt, fill: rgb("#46626b"))
    2026 年 12 月 2 日 #h(1fr) #counter(page).display() / 4])
#let ink = rgb("#183f4d")
#let heading(body) = block(above: 4pt, below: 11pt)[#text(font: "Microsoft YaHei", fill: ink, weight: "bold", size: 19pt, body)]
#let sub(body) = block(above: 11pt, below: 7pt)[#text(font: "Microsoft YaHei", fill: ink, weight: "bold", size: 13pt, body)]
#let note(body) = block(width: 100%, inset: (x: 12pt, y: 7pt), fill: rgb("#edf4f3"), stroke: (left: 2pt + rgb("#328073")), body)
#let tr = math.op("tr")
#let prob = math.op("Pr")

#heading[随机投影的高次幂]
#text(font: "Microsoft YaHei", size: 13pt, fill: ink)[迹上界的反例与极限概率]

在 $RR^d$ 的单位球面上独立均匀抽取 $v_1,…,v_d$，令 $P_i=I-v_i v_i^top$，$A=P_d dots P_1$。反向排列给出转置，两种顺序的迹与 Frobenius 范数相同。Yaroslav Bulatov 从模拟中提出，对于正整数 $s$，何时有
$ tr(A^(2s)) ≤ norm(A^s)_F^2 ≤ tr(A^s) ? $
设 $p_(d,s)=prob(norm(A^s)_F^2 > tr(A^s))$。左侧对任意实矩阵都成立，把 $B=A^s$ 代入恒等式 $norm(B)_F^2-tr(B^2)=norm(B-B^top)_F^2/2$ 即得。下文研究右侧。

#note[
对每个固定的 $d≥3$，$liminf_(s→∞) p_(d,s)>0$。三维中极限存在，且恰为 $A$ 有非实特征值的概率的一半。按原模型抽样估计，这个极限约为 *3.3%*。每个有限整数幂 $s≥2$ 在每个 $d≥3$ 也都有正概率反例。
]

#sub[三个投影就能给出负迹]
选三个单位向量，使任意两个的内积同为 $c∈(0,1)$。它们的 Gram 矩阵 $G=(1-c)I+c bold(1) bold(1)^top$ 正定，可以在 $RR^3$ 实现。以三个法向量为基底，$P_i v_j=v_j-G_(i j)v_i$。直接相乘得到
$ A =
mat(0,-c,-c; 0,c^2,c^2-c; 0,c^2-c^3,2c^2-c^3), quad
chi_A(t)=t(t^2-(3c^2-c^3)t+c^3). $
尽管这里的基底通常不正交，迹和特征多项式在换基下保持不变。Frobenius 范数始终在原欧氏坐标中计算。取 $c=1/4$，由两个非零根的和与积可得
$ tr(A^2)=(11/64)^2-2/64=-7/4096. $
因此右侧已经小于零。作为另一个可直接代入标准坐标的例子，取 $frac(1,43)(-7,30,30)$ 的三个不同坐标置换作为法向量。它们均为单位向量，得到的 $tr(A^2)$ 同样严格为负。两例均附精确算术核验。

#sub[为什么最小反例在三维]
一维中 $A=0$。二维中设投影直线的单位方向为 $u,w$，$b=u dot w$，则 $A=b w u^top$，$A^s=b^(2s-1)w u^top$。因此 $norm(A^s)_F^2=abs(b)^(4s-2)≤abs(b)^(2s)=tr(A^s)$，对每个 $s≥1$ 成立。这说明三维确实是可能出现失败的最低维数。

#pagebreak()
#heading[固定维数时，失败概率有正下界]
#sub[为每个幂次选出反例]
等内积模型的两个非零特征值为 $r exp(±i theta)$，其中
$ r=c^(3/2), quad cos theta=(3sqrt(c)-c^(3/2))/2. $
右式从 $0$ 严格递增至 $1$，故每个 $theta∈(0,pi/2)$ 都能实现。给定整数 $s≥2$，选 $theta=pi/(s+1)$，于是 $cos(s theta)=-cos theta<0$，且
$ tr(A^s)=2r^s cos(s theta)<0. $
若 $d>3$，把前三个法向量放入前三维，再按次序取 $e_4,…,e_d$ 为其余法向量。最后的乘积在前三维与上式一致，在正交补上为零，投影总数恰为 $d$。迹严格为负在法向量的小扰动下保持；任何非空开邻域在独立均匀球面分布下都有正概率。这就证明了每个固定幂次的结论。

#sub[让概率下界对所有足够大的幂次同时有效]
在上述构造中固定 $c_0=1/4$。这时共轭根互异、非实，模长 $r_0>0$；其他 $d-2$ 个特征值全为零。取法向量元组在乘积流形 $(S^(d-1))^d$ 中的小邻域。正虚部的单根在邻域中光滑地写作 $r exp(i theta)$，这是对特征多项式在单根处使用隐函数定理的结果。沿着等内积构造可光滑地改变 $c$（例如取 $G(c)$ 的 Cholesky 分解），并且
$ (d theta)/(d c)=-(3(1-c))/(4sqrt(c) sin theta) ≠ 0. $
因此 $theta$ 可以作第一个局部坐标。由根的连续性，缩小邻域后，$r>0$，其余每个特征值的模均不超过 $kappa r$，其中固定的 $kappa<1$。挑一个内部非空的紧坐标盒 $I times D$。球面乘积测度在此盒中有连续正密度，下界记为 $b>0$。

按代数重数把特征值的 $s$ 次幂相加，即使存在 Jordan 块也有
$ tr(A^s)=2r^s cos(s theta)+R_s, quad abs(R_s)≤(d-2)(kappa r)^s. $
当 $(d-2)kappa^s<1$ 且 $cos(s theta) < -frac(1,2)$ 时，迹为负。后一条件在 $I$ 中所占长度趋于 $abs(I)/3$，因为每个完整周期有三分之一满足条件，两端不完整的周期长度至多 $4pi/s$。故所有足够大的 $s$ 都有
$ p_(d,s) ≥ b "vol"(D) abs(I)/4 > 0. $
右侧允许依赖 $d$。这是固定维数下的大幂次结论；当 $d$ 趋于无穷或与 $s$ 同时增长时，概率的行为仍待确定。

#pagebreak()
#heading[三维极限的精确表达]
令 $x=v_1 dot v_2$、$y=v_1 dot v_3$、$z=v_2 dot v_3$。沿用第一页的基底计算，直接得到
$ chi_A(t)=t(t^2-tau t+delta), quad
tau=x^2+y^2+z^2-x y z, quad delta=x y z. $
记 $Delta=tau^2-4delta$。所求极限可完全由三个随机内积表示：
#note[$ lim_(s→∞) p_(3,s) = (1/2) prob(Delta<0). $]

#sub[内积的分布]
固定 $v_1$ 为北极，则 $x,y$ 独立且在 $[-1,1]$ 上均匀分布。两个向量的方位角之差 $phi$ 均匀分布于 $[0,2pi)$，独立于 $x,y$，而
$ z=x y+sqrt((1-x^2)(1-y^2))cos phi. $
于是 $(x,y,z)$ 的联合密度为 $1/(4pi sqrt(g))$，其中 $g=1+2x y z-x^2-y^2-z^2$，支撑的内部为 $(-1,1)^3$ 中 $g>0$ 的部分。$delta=0$、$Delta=0$ 及 $g=0$ 均为零概率事件，因为这些非零多项式的零集是零测集。法向量几乎必然张成三维空间，所以 $norm(A)_2<1$：若某个单位向量经整个乘积保长，那么每次正交投影都必须保长并固定该向量，它便同时垂直于三个法向量。

#sub[实根和非实根对大幂次的不同贡献]
几乎处处 $tau>0$。当 $x y z>0$ 时，$x^2+y^2+z^2≥3(x y z)^(2/3)>x y z$；其他情况直接可见。若 $Delta>0$，两个非零实根中模最大的必是正根 $rho$，且 $rho<1$。三个特征值互异，所以 $A$ 可对角化。于是 $tr(A^s)/rho^s→1$，而 $norm(A^s)_F^2/rho^s→0$。几乎每个这样的样本最终满足上界；有界收敛定理给出这一部分的失败概率趋于零。

若 $Delta<0$，写两根为 $r exp(±i theta)$，$r=sqrt(delta)<1$。同样由可对角化性，存在随样本变化的常数 $C$，使 $norm(A^s)_F≤C r^s$。因此
$ q_s=norm(A^s)_F^2/(2r^s)→0, quad
norm(A^s)_F^2>tr(A^s) <==> cos(s theta)<q_s. $
出现在等内积模型 $c=1/4$ 的非实共轭根在开邻域内持续存在，所以 $prob(Delta<0)>0$。最后一步是证明相位在大幂次下落入负半周的概率趋于二分之一。

#pagebreak()
#heading[相位平均、数值与核验范围]
#sub[相位为什么贡献一半]
在 $Delta<0$ 上，$cos theta=tau/(2sqrt(x y z))$。固定非零的 $x,y$，则
$ (partial cos theta)/(partial z) =
(3z^2-x y z-x^2-y^2)/(4z sqrt(x y z)). $
分子关于 $z$ 只有有限多个零点，且 $0<theta<pi/2$。因此除了一个零测集，局部可以把 $z$ 换成 $theta$。由换元公式及 Fubini 定理，$Delta<0$ 上的相位分布有可积密度，其总质量为 $prob(Delta<0)$。

对任意可积密度 $h$，$integral h(theta) bold(1)_(cos(s theta)<a) dif theta$ 随 $s→∞$ 趋于 $integral h$ 乘以 $cos u<a$ 在一个周期的长度比例（$-1<a<1$）。先对区间示性函数逐周期计数，再在 $L^1$ 中用阶梯函数逼近即可。由于 $q_s≥0$，在 $Delta<0$ 上，$cos(s theta)<0$ 蕴含失败；对固定 $epsilon∈(0,1)$，失败又蕴含 $cos(s theta)≤epsilon$ 或 $q_s>epsilon$。后一事件的概率趋于零。先令 $s→∞$，再令 $epsilon↓0$，上下界都趋向 $prob(Delta<0)/2$，定理得证。这也给出偶数幂子序列的同一极限。

#sub[数值能告诉我们什么]
以 $U= { (x,y,z) ∈ (-1,1)^3 : g>0, Delta<0 }$ 表示积分域，上一页的密度给出精确积分
$ lim_(s→∞) p_(3,s) = frac(1,8pi) integral_U frac(1,sqrt(g)) dif x dif y dif z. $
按上一页给出的 $(x,y,phi)$ 分布抽取 8,000,000 组独立样本，527,172 组满足 $Delta<0$。除以总样本数再除以二，得到极限失败概率的估计 *0.03294825*，估计标准误约 *0.000044*。模拟直接统计判别式，避免了大矩阵幂的下溢。精确结果是第 3 页的概率公式。

另取 100,000 组三维高斯向量，归一化后直接构造投影，以带尺度记录的平方运算计算矩阵幂。在 $s=2,8,256,16384$ 时，观测失败率依次为 0.358%、3.688%、3.346%、3.353%。这是对原上界的独立数值复核。

#sub[题源、既有结果与复核]
原帖由 Yaroslav Bulatov 提出。Nathaniel Johnston 在评论中给出左侧不等式的证明。公开 PR 已处理奇数幂的正概率反例和一次幂的期望相等。本研究补充偶数幂、固定维数的大幂次正下界及三维精确极限。所查材料中未见这三个结论的相同证明。#link("https://mathoverflow.net/questions/485413/trace-inequality-involving-random-projections")[原帖] · #link("https://github.com/lefttosolve2/open-math-agents/pull/30520")[已有证明 PR] · #link("https://lefttosolve.com/p/mo-485413")[卡池页面]

同目录的 #raw("check_projection.py") 用符号运算验证一般三维特征多项式、检查两个精确反例并复跑模拟。#raw("lean/TracePowers.lean") 证明每个整数 $s≥2$ 都有 $c∈(0,1)$ 使三维模型的 $tr(A^s)<0$。概率极限由本报告的换元、谱分离和相位平均论证给出。
