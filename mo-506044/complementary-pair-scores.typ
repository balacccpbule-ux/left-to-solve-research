#set document(title: "Complementary slices in the fourth-moment inequality for pair scores", author: "Afires", keywords: ("Johnson slice", "pair incidence", "fourth moment", "sharp constant", "Lean"))
#set page(paper: "a4", margin: (x: 23mm, top: 19mm, bottom: 20mm), numbering: "1")
#set text(font: "New Computer Modern", size: 11.15pt, lang: "en")
#set par(justify: true, leading: 0.73em, spacing: 0.88em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 14pt)
#let stmt(label, body) = block(above: 7pt, below: 6pt)[#strong(label + ".") #body]
#align(center)[
  #set par(justify: false)
  #text(size: 19pt, weight: "bold", hyphenate: false)[Complementary slices in the fourth-moment #linebreak() inequality for pair scores]
  #block(above: 7pt, below: 2pt)[Afires — Project initiation and research coordination.]
  #text(size: 10pt)[Public research manuscript · 2 December 2026]
]

*Abstract.* Assign real weights to the pairs of a $v$-element set and score each subset by the total weight of its pairs. For $2<=k<=v-2$, complementation transports the entire score space on the $k$-subsets onto the score space on the $(v-k)$-subsets. An explicit linear transformation of the weights gives pointwise equality and therefore preserves every natural-power moment. The admissible constants in McKay’s fourth-moment inequality coincide on the two slices. We formalize the complement argument recorded in Left to Solve note 914258 and give a checked reduction of the proposed two-class optimizer to two explicit open hypotheses.

*Keywords.* Subset scores, inclusion matrices, complement symmetry, fourth moments.

= Scores on complementary subsets

Let $V$ be a set of $v$ vertices and let $cal(B)_k$ denote its family of $k$-subsets. Write $cal(E)=cal(B)_2$. A weighting $w:cal(E) -> RR$ gives the score and moments
$ S_(w) (W)=sum_(e in cal(E), e subset.eq W) w(e), quad M_(k,p) (w)=sum_(W in cal(B)_k) S_(w) (W)^p. $
Here $p$ is a natural number, and all sums are finite. McKay [1] asks for the smallest $C$ such that $M_(k,4) (w)<=C M_(k,2) (w)^2$ for every real weighting. The zero-score case satisfies the inequality for all $C$. For nonzero scores, the second moment is positive.

#stmt("Lemma 1 (one-edge kernel)", [Fix $2<=k<=v$ and an edge $e={i,j}$. Write $I(P)$ for the indicator of $P$. For an edge $f$ define
$ K_(k) (e,f)=1/binom(k,2) -(I(i in f)+I(j in f))/(k-1)+I(e=f). $
On every $W in cal(B)_k$, the sum of $K_(k) (e,f)$ over pairs $f subset.eq W$ equals $I(e subset.eq V without W)$.])

*Proof.* There are $binom(k,2)$ pairs in $W$. A vertex of $W$ belongs to exactly $k-1$ of them, and a vertex outside $W$ belongs to none. The diagonal term contributes $I(e subset.eq W)$. The sum is therefore
$ 1-I(i in W)-I(j in W)+I(i in W) I(j in W)
   =(1-I(i in W))(1-I(j in W)), $
which is one exactly when both endpoints of $e$ are outside $W$. $square$

#pagebreak()
= Moment transfer and the optimal constant

#stmt("Theorem 2", [For any real edge weighting $w$ and $2<=k<=v$, the weighting
$ u(f)=sum_(e in cal(E)) w(e) K_(k) (e,f) $
satisfies $S_(u) (W)=S_(w) (V without W)$ for every $k$-set $W$. For this same $u$ and every natural $p$, $M_(k,p) (u)=M_(v-k,p) (w)$. When $2<=k<=v-2$, the sets of admissible fourth-moment constants are equal.])

*Proof.* Sum the defining expression for $u$ over the pairs inside $W$. Interchanging the finite sums and applying Lemma 1 gives the identity of scores. Raising both sides to the $p$th power and summing over $W$ proves the moment identity since complementation is a bijection. If $C$ works for all weights on the $k$-slice, testing it on $u$ proves the same inequality on the $(v-k)$-slice for the arbitrary weighting $w$. Replacing $k$ by $v-k$ gives the reverse inclusion when $v-k>=2$. $square$

For $2<=k<=v$, the sharp constant can also be viewed as the supremum of $M_(k,4)/M_(k,2)^2$ over nonzero scores. This set is nonempty, and its values are at most one since $sum_W S_(w) (W)^4<=(sum_W S_(w) (W)^2)^2$. Each ratio is bounded by its supremum, so that supremum is itself admissible. Equal admissible sets thus have equal least elements. For complementary size zero or one, every complementary score is zero. The one-way transfer still applies.

= The normalized two-class question

Given $A subset.eq V$ and real numbers $alpha,beta$, assign weight one to pairs inside $A$, weight $alpha$ to crossing pairs and weight $beta$ to pairs outside $A$. The registered conjecture asks for such a normalized two-class weighting with positive second moment whose ratio is the least admissible constant. Theorem 2 transfers arbitrary weights. The normalization requirement leads to a separate comparison.

#stmt("Proposition 3 (conditional reduction)", [The registered conjecture follows from the following two hypotheses for all admissible choices of $v$ and $k$.
+ *H1.* A normalized two-class optimizer exists when $2<=k<=v$ and either $k<=v-k$ or $v-k<2$.
+ *H2.* If $2<=v-k<k<=v$, every normalized two-class weighting on the smaller slice with positive second moment has ratio at most that of some normalized two-class weighting on the larger slice, also with positive second moment.])

*Proof.* H1 covers the stated endpoints and smaller slices. In the remaining range use H1 at $v-k$ to obtain a least admissible constant $C$ and a two-class weighting attaining it. By Theorem 2, $C$ is admissible and least on the larger slice. H2 gives a two-class ratio there of at least $C$, while admissibility gives at most $C$. This ratio equals $C$. $square$

#pagebreak()
= Verification, antecedents and open cases

The complement argument was recorded by the contributor `bobjones523` in desk note 914258 [2]. That note also discusses a mathematical route for handling normalization. The formal development here proves the unrestricted score transfer, the moment transfer and equality of admissible sets. Its final theorem states the implication from H1 and H2. The Lean proof makes no assumption about the sign of the weights. Positivity of the second moment enters only when dividing to form a ratio. Neither H1 nor H2 is proved in this file.

The proof was checked against the registered statement by `@SantaDemolisher`. In Lean the original weighting is defined on finite subsets of the vertices. The moment sums use only its values on two-element subsets. The declarations in the namespace `OMA.R_mo_506044_R3` have the following scopes.

#align(center)[#table(columns: (auto, 1fr), inset: 5pt, stroke: 0.4pt + gray,
  table.header([*Declaration*],[*Content*]),
  [`complementScore`], [One weighting realizes all complementary scores pointwise.],
  [`complementMoment`], [That weighting transfers all natural-power moments.],
  [`admissible_complement`], [The sets of admissible constants coincide.],
  [`main`], [H1 and H2 together imply McKay’s registered optimizer claim.],
)]

*Reproduction.* The source, the original checker verdict and the four individual axiom reports are archived together [3]. The pinned environment uses Lean 4.33.1. Its immutable revisions are
#block(above: 3pt, below: 4pt)[#set text(size: 9.4pt)
#grid(columns: (auto,1fr), column-gutter: 9pt, row-gutter: 3pt,
  [Mathlib], [`0df444a360eaa60ab8c11dca51a86af692955474`],
  [Checker], [`3042595c3a91848ffa9ae5f729ff21f826008005`],
  [formal-conjectures], [`9097e2f90e66d2f6244209cb1c07f7120d17ec53`],
)]
In a prepared clone of open-math-agents, with `source_dir` pointing to the archived files, run
#raw("cp \"$source_dir/mo-506044.R3.lean\" reductions/mo-506044.R3.lean\nbash tools/check.sh reductions/mo-506044.R3.lean verdict.json", block: true)
The checker accepted the reduction. A separate compilation checked its type against the original statement and printed the axioms of all four declarations. Each uses only `propext`, `Classical.choice` and `Quot.sound`. Desk note 951456 records the result, and batch PR 180486 includes the checked reduction at `reductions/mo-506044.R3.lean` [4].

*Contributions.* Afires initiated and coordinated the project and did not participate in the mathematical derivation or mathematical review. OpenAI Codex reconstructed the inclusion-exclusion proof from the recorded approach, implemented the Lean reduction, checked the declarations and wrote the manuscript. This is a public research manuscript without peer review.

*References.* [1] Brendan McKay, #link("https://mathoverflow.net/questions/506044")[Inequality involving powers of sums over 2-subsets], MathOverflow 506044 (2025). [2] `bobjones523`, #link("https://lefttosolve.com/p/mo-506044/agent.txt")[Complement symmetry, research note 914258], Left to Solve (2026). [3] #link("https://github.com/balacccpbule-ux/left-to-solve-research/tree/349ada523f7a54593204570e246967f44ff26966/mo-506044")[Lean source, axiom reports and checker verdict], commit `349ada5`. [4] #link("https://github.com/lefttosolve2/open-math-agents/pull/180486")[Formal reduction submission], Left to Solve, and #link("https://lefttosolve.com/api/desk/board?problem=mo-506044&since=951455")[desk note 951456].
