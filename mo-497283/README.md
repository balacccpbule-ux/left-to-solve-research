# 带孔棋盘的车多项式

Afires（项目发起与研究协调），项目账号 balacccpbule-ux。数学推导、形式化、程序及计算核验由 Codex 完成。以下是带复现材料的研究记录。

## 一般棋盘的精确递推

给定任意有限单位格集合 $B$。两车在同一行或同一列，且两格之间的这一段全部属于 $B$ 时，才会互相攻击。记 $r_k$ 为互不攻击的 $k$ 车配置数，$R_B(T)=\sum_k r_k T^k$。空棋盘也满足 $R_B(T)=1$。原帖问带矩形孔的棋盘如何计算此多项式，并给了一张 39 格的例图。[MathOverflow 497283](https://mathoverflow.net/questions/497283/mathcalp-rook-polynomial-of-a-grid)

把每行切成极大的连续段，每列也如此。每个可用格是一个水平段和一个垂直段的交点；反过来，这两个段至多交于一格。因此车配置对应二部图的匹配，两类顶点分别为水平段和垂直段。原帖评论已经指出这种匹配解释。另有研究把 grid polyomino 的车多项式联系到坐标环的 h 多项式。[原帖讨论](https://mathoverflow.net/questions/497283/mathcalp-rook-polynomial-of-a-grid) · [相关论文](https://arxiv.org/abs/2309.01818)

给水平段编号 $1,\ldots,H$，以 $N_i$ 表示第 $i$ 段所交的垂直段集合。令 $D_i(S)$ 是仅使用前 $i$ 个水平段、占用的垂直段集合恰为 $S$ 的配置数，则

$$D_0(S)=[S=\varnothing],\quad
D_i(S)=D_{i-1}(S)+\sum_{v\in S\cap N_i}D_{i-1}(S\setminus\{v\}),\quad
r_k=\sum_{|S|=k}D_H(S).$$

在第 $i$ 段上，要么不放车，要么在一个确定的 $v$ 上放一辆。后一情形删去这辆车后，已有车恰好占用 $S\setminus\{v\}$；在两段唯一的交点补回车即可得到逆映射。分支互不重叠，因此全部 $k$ 的系数同时确定。若垂直段数为 $V$，只保存前后两层需要 $O(2^V)$ 个整数；稠密状态表用 $O(2^V(H+|B|))$ 次整数运算。可先转置棋盘，使状态集合取段数较少的一侧。[精确整数实现](rook.py)

## 走廊宽度任意时的有限公式

在 $m\times n$ 矩形中保留某些整行和整列的并集。设选了 $h$ 行、$v$ 列，未选列数为 $p=n-v$，未选行数为 $q=m-h$。把选定行的极大连续段长度记作 $a_1,\ldots,a_u$，把选定列的极大连续段长度记作 $b_1,\ldots,b_w$。定义完整矩形的车多项式

$$K_{a,b}(T)=\sum_{j=0}^{\min(a,b)}{a\choose j}{b\choose j}j!T^j.$$

在每组高度为 $a$ 的相邻整行中，指定 $i$ 行留给整行、整列的交点。其余 $a-i$ 行在 $p$ 个非整列上可放的车，组成一张完整的 $(a-i)\times p$ 棋盘。每个这样的列在该行组内连续，且与其他行组之间有断点。列组有对称的描述。令

$$H_s(T)=[z^s]\prod_i\left(\sum_{j=0}^{a_i}{a_i\choose j}z^j K_{a_i-j,p}(T)\right),$$

$$V_s(T)=[z^s]\prod_i\left(\sum_{j=0}^{b_i}{b_i\choose j}z^j K_{b_i-j,q}(T)\right).$$

那么整块棋盘的多项式为

$$\boxed{R_B(T)=\sum_{s=0}^{\min(h,v)}s!\,T^s H_s(T)V_s(T).}$$

**证明。** 按配置内位于整行与整列交点的车数 $s$ 分类。这些车占用 $s$ 个选定行和 $s$ 个选定列，给定两集合后有 $s!$ 种配对。其余车分两类：整行、非整列，以及非整行、整列。两类之间行列均不同。第一类各组间的竖向视线由缺格截断，第二类各组间的横向视线同理。给定交点配对后，各组均可独立选择。因此乘积中的每次选择恰好还原一个原棋盘的配置。空组、零行和零列均按空积等于 1 处理。

这也给出最大放车数的简单公式。记 $A=\sum_i\min(a_i,p)$，$D=\sum_j\min(b_j,q)$。把车按“位于整行”或“位于非整行”分组，前者至多 $h$ 辆，后者至多 $D$ 辆；按列分组又得到上界 $v+A$。先在各个局部矩形取最大匹配，共有 $A+D$ 辆，剩余 $h-A$ 个整行和 $v-D$ 个整列都可任意配对。于是两个上界中较小的一个可以达到：

$$\deg R_B= A+D+\min(h-A,v-D)=\min(h+D,v+A).$$

## 一格宽的走廊与原图

若所选整行两两不相邻，且所选整列也两两不相邻，每个行组、列组都只有一个成员。公式简化为

$$\boxed{R_B(T)=\sum_{s=0}^{\min(h,v)}{h\choose s}{v\choose s}s!\,T^s
(1+pT)^{h-s}(1+qT)^{v-s}.}$$

原图的行列从 0 编号，整行是 0、4、7，整列是 0、3、7。代入 $h=v=3,p=q=5$ 得

$$R_B(T)=(1+5T)^6+9T(1+5T)^4+18T^2(1+5T)^2+6T^3$$

$$=1+39T+573T^2+4036T^3+14325T^4+24375T^5+15625T^6.$$

放六辆车时，每个整行和整列各容纳一辆，交点上不能再放车；六辆车各有五个位置可选。这直接解释了最高项 $5^6$。上游已有待审 PR 核验图中这一组数，其目标固定为这张棋盘。本目录另证任意有限棋盘的递推，并给出上述适用于整个走廊族的公式。[上游例图题面](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-497283.lean) · [已有例图 PR #183109](https://github.com/lefttosolve2/open-math-agents/pull/183109)

## 数值复核

运行 `python -B mo-497283/verify.py`。程序逐一穷举 512 种 $3\times3$ 子棋盘的真实格子配置，并检查所有 $0\le m,n\le4$ 的 961 种行列选择，将走廊公式与通用递推逐系数比较。39 格原图还单独核对了全部系数。[复核程序](verify.py)

## 形式化范围与复现

[总定理](BoardDP.lean) 从真实格子集合与遮挡规则出发，对任意有限棋盘及任意非负的 k 证明 k 车放法数等于状态求和。[可独立编译的总证明](standalone/GeneralBoard.lean) 只导入 Mathlib。[走廊模型](Corridors.lean) 的形式化从核心的部分双射及私有边选择出发；几何棋盘拆成该模型及任意宽带公式的对应关系见上文的书面证明。[原图参数](Example.lean) 在该模型中由 Lean 展开到完整多项式。

使用 Lean 4.33.1，在本仓库根执行 `python mo-497283/check_lean.py --project /path/to/formal-conjectures --lake /path/to/bin/lake`。脚本在空目录编译并核查公理，`--emit` 可导出通用证明的相同字节。[版本、哈希和审计输出](verification.txt) · [上游研究补充 #183504](https://github.com/lefttosolve2/open-math-agents/issues/183504)
