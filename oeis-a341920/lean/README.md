# 固定边界五边形的三角剖分计数

Afires（项目发起与研究协调）发起并协调本项目。数学推导、形式化和验证由 AI 完成。Afires 未参与推导或数学审阅。平台账号为 balacccpbule-ux。

`CountingPrototype.lean` 从有限三角面族定义带标记外边界的剖分。边界上的五个顶点逐点固定，同构可以重命名内点。强剖分排除连接两个边界点的内部弦。简单剖分还要求每个三角环都是面，三角形外边界本身例外。对象必须满足圆盘所需的边、顶点链、连通性和欧拉示性数条件。同构类的基数定义了真实的组合计数 `pentagonCount`。零内点时，强五边形计数为零。

`pentagonConjectures_of_tutte` 的前提是这个对象上的三个有限计数命题。它们分别给出允许分离三角形的三角边界数和五角边界数，以及按核心的各个面分配额外内点的求和式。结论同时给出实际商集计数对每个正指标的闭式和一阶递推。Lean 中这三个命题仍待证明。从面族公理到拓扑圆盘的等价也尚待形式化。经典计数输入见 Tutte 第 24、31–32 页的式 (2.5)、(5.11)、(5.13)。[Tutte 原文](https://doi.org/10.4153/CJM-1962-002-9)

| 文件 | 证明的步骤 |
|---|---|
| [CountingPrototype.lean](../audit/CountingPrototype.lean) | 定义有限同构商及三个枚举命题，证明零内点情形。 |
| [AlgebraBridge.lean](AlgebraBridge.lean) | 参数多项式恒等式、零常数项下三叉树方程的唯一性、可逆换元的消去。 |
| [Coefficients.lean](Coefficients.lean) | 从三个二项式的系数组合推到闭式和递推，包含负下标为零的边界情形。 |
| [TreeCoefficients.lean](TreeCoefficients.lean) | 从树方程和 Pascal 恒等式归纳推出任意正分叉数的树幂系数，并求出四叉森林的阶乘式。 |
| [CountingSeries.lean](CountingSeries.lean) | 用复合逆构造参数级数，并从参数化的 Tutte 恒等式推出系数结论。 |
| [DiskSeries.lean](DiskSeries.lean) | 用指标双射把有限的面填充数写成级数乘积的系数，从有限分离公式得到代换恒等式。 |
| [TutteInputs.lean](TutteInputs.lean) | 用无分离限制的两条阶乘计数公式确定参数级数，得到以三个计数命题为前提的最终定理。 |

## 核心切割与恢复

把外部区域也当作对偶图的一个节点。给定剖分图上的三角环，禁止沿对偶图跨越其三条边，从外部到不了的面组成 `interiorFaces`。以下结论直接使用有限剖分模型的公理，均不调用 `TutteCountingInputs`。

| 文件 | 在核心分解中的作用 |
|---|---|
| [SeparatorRegion.lean](SeparatorRegion.lean) | 在模 2 系数下，每个边循环恰是一条面链的边界。证明用顶点链的连通性将边界边上的信息传播到所有面，再用欧拉示性数确定维数。 |
| [TriangleCut.lean](TriangleCut.lean) | 从对偶图删去三条跨越环边的通道后，恰有两个连通分支。面链在内侧取 1，外部节点取 0。 |
| [SeparatorLaminar.lean](SeparatorLaminar.lean) | 任意两条三角环的内侧面集包含、被包含或不交。不同极大分离环所围的面集两两不交。它们可以共用边或顶点。把取出的原始面放回可恢复原带标号面族。 |
| [CoreCollapse.lean](CoreCollapse.lean) | 同时以一个面替换各个极大区域后，核心没有外边界弦，核心图中的每个三角环都是面。 |

这已给出从输入剖分提取核心面族的方法。核心仍沿用原顶点编号。要取得同构类上的填充双射，还须删去闲置顶点并证明核心和各个填充物满足完整圆盘公理，构造从任意核心与独立三角填充出发的反向粘合，证明两种操作互逆并在固定边界同构下良定义。按面数和内点分配取基数，才能得到 `TutteCountingInputs.separator` 的等式。

## 复现

使用 Lean 4.33.1，Mathlib 修订 `0df444a360eaa60ab8c11dca51a86af692955474`。已配置的 formal-conjectures 项目修订为 `9097e2f90e66d2f6244209cb1c07f7120d17ec53`。从研究仓库根目录运行

```sh
python oeis-a341920/lean/check_kernel.py /path/to/formal-conjectures
python oeis-a341920/lean/check_kernel.py /path/to/formal-conjectures --separator
python oeis-a341920/check.py --core-degree 65 --oeis
```

前两条命令各自在新建的临时目录中逐个编译并检查公理依赖。第二条专门核验切割、极大区域和核心收缩。第三条命令独立按分离公式重建到 65 阶，再用 Andrew Howroyd 提供的 OEIS 数表比较闭式的前 500 项。脚本优先读取本地缓存，缺少缓存时下载公开数表。[OEIS 数表](https://oeis.org/A341920/b341920.txt)
