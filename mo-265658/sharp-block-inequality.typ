#set document(title: "Sharp allocation bounds for a graph-block inequality", author: "Afires", keywords: ("block-cut tree", "strict convexity", "finite optimization", "Lean"))
#set page(paper: "a4", margin: (x: 23mm, top: 19mm, bottom: 20mm), numbering: "1")
#set text(font: "New Computer Modern", size: 11.15pt, lang: "en")
#set par(justify: true, leading: 0.73em, spacing: 0.88em)
#set heading(numbering: "1.")
#set math.equation(numbering: "(1)")
#show heading.where(level: 1): set text(size: 14pt)
#let name = [Afires — Project initiation and research coordination.]
#let stmt(label, body) = block(above: 7pt, below: 6pt)[#strong(label + ".") #body]
#align(center)[
  #set par(justify: false)
  #text(size: 19pt, weight: "bold", hyphenate: false)[Sharp allocation bounds #linebreak() for a graph-block inequality]
  #block(above: 7pt, below: 2pt)[#name]
  #text(size: 10pt)[Public research manuscript · 2 December 2026]
]

*Abstract.* Fix the block-cut incidence tree and the order of a finite connected graph. For any exponent $p>1$, we determine the maximum of the weighted sum of the $p$th powers of the numbers of non-cut vertices in its blocks. Above the minimum feasible order, every maximizer assigns all additional vertices to a single block. At $p=281/100$ we give an integer rule for choosing that block, including all ties. These results answer the numerical second question in MathOverflow 265658. We also classify strictness and equality as a fixed profile of private vertices is scaled. The convex bound and equality conditions are formalized in Lean. Five exact endpoint comparisons give the integer rule.

*Keywords.* Block-cut tree, strict convexity, sharp upper bound, equality cases.

= The extremal problem

Singh [1] asks which block sizes $n_i$ and cut counts $t_i$ satisfy
$ sum_i 2^(t_i) (n_i-t_i)^p < n^p, quad p=281/100. $ <source>
Here $n$ is the total order of the graph and $t_i$ counts the cut vertices in block $i$. A bridge counts as a two-vertex block. Singh, Vijay and Bapat [2, Eq. (6)] study a related complexity estimate with $n_i^p$ in the summand. We treat the private count $n_i-t_i$ appearing in [1].

Suppose the graph has $k>=2$ blocks and $c$ distinct cut vertices. The block-cut tree has $k+c$ nodes and $sum_i t_i$ edges, so $c=1+sum_(i) (t_i-1)$. Every vertex outside the cut set belongs to just one block. In particular $n=c+sum_(i) (n_i-t_i)$. For a connected graph with just one block, the two sides of @source are equal.

Put $b_i=max(0,2-t_i)$, the minimum private count needed for a block of order at least two. Write $n_i-t_i=b_i+u_i$ and $R=n-c-sum_i b_i$. At a feasible order the allocations are exactly the nonnegative integer vectors with $sum_i u_i=R$. To see realizability on a given incidence tree, take one vertex per cut node and make each block a clique on its incident cut vertices and its allotted private vertices. Removing a cut separates its incident branches, and any two distinct blocks meet in at most one vertex.

#stmt("Theorem 1", [Write $w_i=2^(t_i)$, $B=sum_i w_i b_i^p$ and $G_i=w_(i) ((b_i+R)^p-b_i^p)$. At fixed order and incidence tree the exact maximum of the left side of @source is $B+max_i G_i$. If $R>0$, an allocation attains it precisely when all $R$ surplus vertices go to one index $j$ of maximal gain $G_j$. For $R=0$ the only allocation has value $B$.])

#pagebreak()
= Proof and the maximizing block

*Proof of Theorem 1.* For $0<=u_i<=R$ and $R>0$, strict convexity of $z mapsto (b_i+z)^p$ bounds its value by the chord between $0$ and $R$. Thus
$ w_(i) (b_i+u_i)^p <= w_i b_i^p + (u_i/R) G_i. $
The inequality is strict for $0<u_i<R$. On summing, the gains occur with nonnegative weights $u_i/R$ of total one. Their weighted mean is at most their maximum. Placing the entire surplus at a maximizing index attains the upper bound. Splitting a positive surplus makes at least one chord inequality strict. Concentrating it at an index of smaller gain gives a smaller vertex value. This proves both assertions. The same proof works for real allocations. $square$

Since each $t_i>=1$, a leaf block ($t_i=1$) has gain $2((1+R)^p-1)$. An internal block ($t_i>=2$) has gain $2^(t_i)R^p$. If all the blocks are leaves they share one cut vertex, and the maximum is $2(k-1+(1+R)^p)$. For a mixture, let $T$ be the largest internal cut count.

#stmt("Corollary 2", [For positive integer $R$ and $p=281/100$, the table lists all eligible maximizing blocks. Within the internal class only blocks with $t_i=T$ qualify. Every listed block achieves the same maximum as the others in its class.])

#align(center)[#table(columns: (auto,auto,auto), align: center, inset: (x: 13pt,y: 4pt), stroke: 0.4pt + gray,
  table.header([*Largest internal count*], [*Leaf wins*], [*Internal wins*]),
  [$T=2$], [$1<=R<=3$], [$R>=4$],
  [$T=3$], [$R=1$], [$R>=2$],
  [$T>=4$], [never], [$R>=1$],
)]

*Proof.* Divide each gain by $R^p$. The internal gain is $2^T$ and the leaf gain is $2((1+1/R)^p-(1/R)^p)$. The leaf gain decreases strictly with $R$ because the derivative of $(x+1)^p-x^p$ on $x>0$ is $p((x+1)^(p-1)-x^(p-1))>0$. It therefore suffices to compare the gains at $(R,T)=(3,2),(4,2),(1,3),(2,3),(1,4)$. Their respective leaf-minus-internal signs are $+, -, +, -, -$. To verify them exactly, for $m=1,2,3,4,5$ use the respective lower numerators $100,701,2191,4918,9206$. Each numerator $a$ satisfies $a^100 <= 100^100 m^281 < (a+1)^100$, so $m^p$ lies in $[a/100,(a+1)/100)$. Substitution gives strict comparisons at all five endpoints. $square$

For any fixed feasible order, all its allocations satisfy @source exactly when $B+max_i G_i<n^p$. This test only requires the largest gain. For a specified profile of sizes one can instead classify every admissible scaling at once.

#pagebreak()
= Scaling a prescribed profile

#stmt("Proposition 3", [Let the private counts be $h v_i$, where the $v_i$ are nonnegative integers and $h$ ranges over positive integers giving legal block sizes. Set $V=sum_i v_i$ and $D=(sum_i 2^(t_i) v_i^p)^(1/p)-V$. Then @source holds exactly when $h D<c$. Equality holds exactly when $h D=c$.])

*Proof.* The total graph order is $c+h V$. Taking the positive $p$th root on both sides of @source, and using the homogeneity of the left side, gives $h(D+V)<c+h V$. The same calculation preserves equality. When $D<=0$ every feasible scale satisfies the strict inequality. When $D>0$ the feasible strict scales are the integers $h<c/D$. Every nonzero private-count vector lies on such a ray, uniquely after dividing its entries by their greatest common divisor. $square$

*Example.* Glue two cliques of orders $h+1$ and $4h+1$ at one cut vertex. The normalized comparison is $2(1+4^p)<(5+1/h)^p$. Indeed
$ (36/7)^p < 100 < 2(1+4^p) < 201/2 < (31/6)^p. $
Raising to the 100th power verifies the outer comparisons. The middle ones follow from $49^100<4^281<(197/4)^100$. The strict inequality holds precisely at $h=1,dots,6$ and reverses for every $h>=7$.

= Formal scope and reproducibility

The numerical Lean development [3] proves the sharp envelope, its equality characterization, attainability, the zero-surplus case and the scale test. The declarations `blockOrder`, `blockEnvelope` and `blockRay` specialize the bookkeeping and the inequalities to natural vertex counts. The general `incrementStrictMono` proof uses strict convexity. The table and the two-clique example use the exact integer certificates in `check_example.py`. Graph realization on an incidence tree is the written argument on page 1. The independent first question about which incidence data arise in graphs is outside the formal theorem here.

With Lean 4.33.1 and Mathlib revision #raw("0df444a360eaa60ab8c11dca51a86af692955474"), run the following from a prepared Mathlib environment with the source directory as working directory.
#raw("lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false BlockInequality.lean\npython check_example.py", block: true)
The ten exported declarations listed in `axioms.txt` use only `propext`, `Classical.choice` and `Quot.sound`. Desk note 962726 records these results. The desk card has no merged second-question target. Upstream PR 116927 proposes a first-question statement [4].

*Contributions.* Afires initiated and coordinated the project and did not perform the mathematical derivation or mathematical review. OpenAI Codex derived the bounds, wrote and checked the Lean proofs and exact certificates, and prepared this manuscript. This is a public research manuscript without peer review.

*References.* [1] R. Singh, #link("https://mathoverflow.net/questions/265658")[An inequality on graph with blocks], MathOverflow 265658 (2017). [2] R. Singh, V. Vijay and R. B. Bapat, #link("https://arxiv.org/abs/1810.04670")[Algorithm for B-partitions, parameterized complexity of the matrix determinant and permanent], arXiv:1810.04670. [3] #link("https://github.com/balacccpbule-ux/left-to-solve-research/tree/107ba6aade4a4f4bb1020d71e1ad2a222be8c6f9/mo-265658")[Proof, axiom audit and certificates], commit `107ba6a`. [4] #link("https://github.com/lefttosolve2/open-math-agents/pull/116927")[First-question statement], Left to Solve.
