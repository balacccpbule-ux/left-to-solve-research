#set document(title: "Restricting subgroup intervals to transitive subgroups", author: "Afires", description: "A formal reduction of the fixed-index subgroup interval comparison to minimally transitive coset actions.",
  keywords: ("finite groups", "subgroup intervals", "coset actions", "Lean 4"), date: datetime(year: 2026, month: 12, day: 2))
#set page(paper: "iso-b5", margin: (x: 17mm, top: 19mm, bottom: 18mm), numbering: "1",
  header: context if counter(page).get().first() > 1 {
    text(size: 8.5pt, fill: rgb("#48535a"), "Restricting subgroup intervals to transitive subgroups")
  })
#set text(font: "New Computer Modern", size: 11pt, lang: "en")
#set par(justify: true, leading: 0.66em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 15pt, weight: "bold")
#show link: set text(fill: rgb("#235266"))
#let result(label, content) = block(above: 8pt, below: 5pt)[#strong(label) #content]
#let front(title, abstract, terms) = {
  block(width: 100%, below: 10pt)[#set par(justify: false, leading: 0.38em)
    #text(size: 23pt, weight: "bold", title)]
  [Afires — Project initiation and research coordination.]
  linebreak()
  text(size: 10pt)[Public research manuscript · Version 1 · 2 December 2026]
  v(5pt)
  block(above: 4pt, below: 5pt)[*Abstract.* #abstract]
  block(above: 4pt, below: 9pt)[#text(size: 10pt)[*Keywords.* #terms]]
}
#front([Restricting subgroup intervals to transitive subgroups],
  [Let $H ≤ G$ be finite groups. If $K ≤ G$ acts transitively on the left cosets of $H$, then intersecting with $K$ embeds the interval of overgroups of $H$ into the interval of overgroups of $K ∩ H$ in $K$, while preserving the stabilizer index. If $K ∩ H$ is normal in $K$, its quotient supplies a comparison group of the prescribed order. Descent on the ambient group order reduces Palcoux’s fixed-index comparison to minimally transitive actions with nonnormal point stabilizers. The comparison remains open for these actions.],
  [finite groups, subgroup lattices, coset actions, minimal transitivity, Lean 4])

= The fixed-index comparison

Write $[H,G]= {U : H ≤ U ≤ G}$ for the interval of subgroups containing $H$, and $"Sub"(G)$ for the set of all subgroups of $G$. Palcoux [1] asked whether an interval of index $n$ can be larger than the subgroup lattice of every group of order $n$. For a given pair $(G,H)$ with $n=[G:H]$, the comparison we seek is
$ exists Γ quad abs(Γ)=n quad "and" quad abs([H,G]) ≤ abs("Sub"(Γ)). $
Write $s(n)$ for the largest subgroup count among groups of order $n$ and $t(n)$ for the largest interval size at index $n$. Taking a trivial stabilizer gives $t(n)≥s(n)$. The question asks whether strict inequality ever occurs. Palcoux and Spiga [2] give a sharp general upper estimate for the interval size in terms of the index and its least prime divisor.

= Restriction and recovery

Fix $K≤G$ meeting every left coset of $H$. Thus every $g∈G$ can be written $g=k h$ with $k∈K$ and $h∈H$. Put $S=K∩H$.

#result([Lemma 1 (coset bijection).], [The map $K slash S → G slash H$, $k S ↦ k H$, is a bijection. In particular $[K:S]=[G:H]$.])
_Proof._ For $k,l∈K$, the equality $k H=l H$ holds exactly when $k^(-1)l∈H$. This element already lies in $K$, so the condition is equivalent to $k S=l S$. Every left coset has a representative in $K$, which proves surjectivity. Here the quotients denote coset sets and require no normality. □

#pagebreak()
#result([Lemma 2 (recovery of an overgroup).], [The map $U↦U∩K$ from $[H,G]$ to $[S,K]$ preserves and reflects inclusion. Consequently $abs([H,G])≤abs([S,K])$.])
_Proof._ Write $g=k h$ as above. For every $U≥H$, the membership $g∈U$ is equivalent to $k∈U∩K$, since $h∈H≤U$. Thus $U∩K$ determines membership in $U$ for every $g∈G$. If $U∩K⊆V∩K$, the same test gives $U⊆V$. The converse follows from intersection. □

#result([Corollary 3 (normal restricted stabilizer).], [If $S$ is normal in $K$, then $Γ=K slash S$ has order $[G:H]$ and at least $abs([H,G])$ subgroups.])
_Proof._ By the subgroup correspondence, $[S,K]$ is order-isomorphic to $"Sub"(K slash S)$. Apply both lemmas. This includes the regular case $S=1$ and, on taking $K=G$, the case of normal $H$. □

= Descent to minimal transitivity

Call the action of $G$ on $G slash H$ _minimally transitive_ if no proper subgroup of $G$ is transitive on $G slash H$. The action is the left action by multiplication. We impose no faithfulness requirement.

#result([Theorem 4 (reduction).], [Suppose the fixed-index comparison holds for every minimally transitive coset action with nonnormal stabilizer when the acting group is solvable, and also for every such action when the acting group is nonsolvable. Then it holds for every finite pair $(G,H)$.])
_Proof._ Induct on $abs(G)$. If $H$ is normal, use $G slash H$. Otherwise, if the coset action is minimally transitive, apply the hypothesis matching the solvability of $G$. In the remaining case some proper $K<G$ meets every left coset of $H$. The induction hypothesis for $(K,S)$ supplies a group $Γ$ of order $[K:S]$ with at least $abs([S,K])$ subgroups. Lemmas 1 and 2 show that the same $Γ$ works for $(G,H)$. A proper subgroup has smaller order, so this descent terminates. Index one is included in the normal case. □

_Example._ Let $G=S_4$, let $H$ be the stabilizer of a point, and let $K$ be generated by a 4-cycle. Then $S=1$. Any $U$ properly containing $H$ moves the chosen point and is transitive, since $H$ is transitive on the other three points. Its point stabilizer is $H$, so $abs(U)=4abs(H)=24$. Thus $[H,G]$ has two members, while $K$ has three subgroups. The restriction inequality can be strict.

#pagebreak()
= Verification and open cases

The registered target is the existence of a comparison group for every pair. The submission `mo-242299.R2.lean` proves an implication from two hypotheses, denoted `H1` and `H2` in `OMA.R_mo_242299_R2`. They are the solvable and nonsolvable minimally transitive cases of Theorem 4. Neither hypothesis is discharged here. A separate proposed reduction by LordMike [3] divides the problem according to the normality of $H$ in $G$. Restriction to a smaller transitive subgroup gives the additional descent used here.

#result([Audited declarations.], [`index_restrict` proves the index identity. `interval_le` constructs the injection and deduces the interval-size inequality. `normal_stabilizer` gives the explicit quotient comparison. `main` proves the registered conditional reduction. The order-reflection observation and the $S_4$ illustration above are explained in the text.])

The #link("https://github.com/balacccpbule-ux/left-to-solve-research/tree/2b5c7e13e592d4c3864617bf831e2a4bcae3f584/mo-242299")[archived proof and verifier] use Lean 4.33.1 and Mathlib commit `0df444a360ea`. The version of formal-conjectures is `9097e2f90e66`. The verifier extracts the original statement from open-math-agents commit `3042595c3a91`, runs the upstream static check, compiles the files, replays the submission with `leanchecker`, and compares the type of the main result with the registered target. All four axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.

#block(width: 100%, inset: 6pt, fill: rgb("#f3f5f5"), above: 7pt, below: 7pt)[#set text(size: 10.2pt)
```sh
python mo-242299/verify.py --oma /path/to/open-math-agents \
  --project /path/to/formal-conjectures --lean-bin /path/to/lean/bin \
  --work /path/to/fresh-check
```]

The #link("https://github.com/lefttosolve2/open-math-agents/pull/180486")[formal submission] includes the exact reduction file. Its Git blob is `5d26ec528b800a0a2f90be00c2f750ca7bdae30e`. The pull request was open at verification on 2 December 2026.

*Contributions.* Afires initiated and coordinated the project. Afires did not develop the mathematical argument or perform a mathematical review. Codex developed the reduction, implemented and checked the Lean proof, and wrote this manuscript.

*References* \
[1] S. Palcoux. #link("https://mathoverflow.net/questions/242299")[“Is there an interval of finite groups, at index $n$, with strictly more elements than the subgroup lattice of any group, of order $n$?”] MathOverflow 242299 (2016). \
[2] S. Palcoux and P. Spiga. #link("https://arxiv.org/abs/2609.10343")[“Sharp bounds for intervals in finite subgroup lattices.”] arXiv:2609.10343 (2026). \
[3] LordMike. #link("https://github.com/lefttosolve2/open-math-agents/pull/114403")[Proposed normal/nonnormal reduction for MO 242299], open-math-agents PR 114403.

