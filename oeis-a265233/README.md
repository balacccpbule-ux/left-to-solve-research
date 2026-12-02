# A265233　三行平衡数组

**Afires（项目发起与研究协调）**。数学推导、Lean 编写、计算复核由 Codex 完成。平台账号为 balacccpbule-ux。

对于三行 n 列的数组，要求 0、1、2 各出现 n 次，每列相邻两格不同，并按逐行读取时首次出现的顺序标号。记数组数为 a(n)。前五项是 1、1、7、56、495，首项对应空数组。

## 两个起点

Juntao Jin 在 2026 年发表了显式求和式、递推及渐近主项的证明。原卡池形式化把递推写成对 n≥3 成立，而代入 n=3 得到 −240。Jin 的定理从 n=4 起成立。这一区别来自规范标号：非空平衡数组的每种规范标号对应六种带标签数组，空数组只有一种。[原题](https://oeis.org/A265233) · [Jin 定理 1](https://cs.uwaterloo.ca/journals/JIS/VOL29/Jin/jin48.pdf) · [已合并的旧题面反例](https://github.com/lefttosolve2/open-math-agents/pull/47006)

对 n≥4，递推为

$$n^2 a(n)=(19n^2-19n+6)a(n-1)-96(n-1)^2a(n-2)+144(n-1)(n-2)a(n-3).$$

证据从真实数组的有限基数出发。把每列中 0 和 1 的个数各减一，得到二维格点上的一步。十二种合法列中，六种对应零步，其余六种各对应一个不同的非零步。平衡等价于整条路径回到原点。归一化中每种颜色的首次出现位置按行序比较。

| 文件 | 数学内容 |
|---|---|
| [ColumnCount.lean](ColumnCount.lean)、[RawArray.lean](RawArray.lean) | 带标签数组的计数等于列多项式幂的常数项。 |
| [ConstantTerm.lean](ConstantTerm.lean)、[LabelledFranel.lean](LabelledFranel.lean) | 分解列多项式并取常数项，得到 Franel 数的二项式变换。 |
| [FranelRecurrence.lean](FranelRecurrence.lean) | 通过有限求和恒等式从显式和推出递推。 |
| [RowMajor.lean](RowMajor.lean)、[Corrected.lean](Corrected.lean) | 原题的逐行标号规则、六重计数、正宽度显式和及修正起点的递推。 |
| [LogTransfer.lean](LogTransfer.lean) | 对任意阶数精确提取对数奇点的幂级数系数。 |

原始数组谓词及计数定义沿用上游的 @ivillar 版本。正式题面的原始 Git blob 是 e6f18f4baf182a80a824b47131c81c88afc7b49e。此目录内的证明独立于原卡池含占位符的定理。[上游题面快照](https://github.com/lefttosolve2/open-math-agents/blob/3042595c3a91848ffa9ae5f729ff21f826008005/statements/oeis-a265233.lean)

## 渐近结果

三行情形的相对修正依次为 0、1/3、2/3、2、70/9，对应 n 的负一次至负五次幂。附录给出任意固定阶的系数公式及固定 q≥3 行时的渐近主项。解析延拓、误差转移和一般行数的局部极限定理属于书面推导。Lean 所覆盖的解析相关步骤是其中的精确系数恒等式。[推导及误差范围](asymptotics.md)

## 复算

在有 Python 3.9 或更高版本的环境运行以下命令。第一项仅用标准库。第二项的参数是已有 Mathlib 构建的 Lake 项目；脚本在独立的临时目录中编译本题模块，并检查两个组合主定理和对数系数引理的公理报告。

~~~sh
python oeis-a265233/verify.py
python oeis-a265233/check_lean.py /path/to/formal-conjectures --lake /path/to/lean/bin/lake
~~~

使用的 Lean 版本为 4.33.1。formal-conjectures 版本是 9097e2f90e66d2f6244209cb1c07f7120d17ec53；Mathlib 版本是 0df444a360eaa60ab8c11dca51a86af692955474。检查器支持通过 --scratch-parent 指定临时文件的位置。
