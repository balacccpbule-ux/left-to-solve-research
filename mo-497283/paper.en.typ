#set document(title: "Rook polynomials of boards with holes: run matchings and corridor formulas", author: "Afires", keywords: ("rook polynomial","bipartite matching","finite board","Lean 4"))
#set text(font: "New Computer Modern", size: 11.3pt, lang: "en", fill: rgb("#202428"))
#set par(justify: true, leading: 0.72em)
#let ink=rgb("#254e60")
#set page(paper:"a4", margin:(x:24mm, top:22mm, bottom:23mm),
 header:[#text(size:8.4pt,fill:ink)[Rook polynomials · Enumerative combinatorics] #h(1fr) #text(size:8.4pt)[Public research manuscript]],
 footer:context [#text(size:8.4pt)[Afires · 2 December 2026] #h(1fr) #text(size:9pt)[#counter(page).display()] ])
#show heading.where(level:1): it => block(above:9pt,below:5pt)[#text(size:16pt,fill:ink,weight:"bold")[#it.body]]
#let ref(url,label)=link(url,text(fill:ink,label))
#block[#set par(justify:false)
#text(size:22pt,weight:"bold")[Rook polynomials of boards with holes: run matchings and corridor formulas]]
#text(size:12pt,fill:ink)[Afires — Project initiation and research coordination.]
#v(2pt)
Public research manuscript · Version 1.0 · 2 December 2026

*Abstract.* For any finite set of unit cells, two rooks attack along an uninterrupted row or column. We prove in Lean that the number of legal placements of each size is a sum of subset dynamic-programming states indexed by occupied vertical runs. For the union of selected full rows and columns we derive a finite polynomial formula depending only on corridor band lengths and the numbers of unselected lines. It gives the degree directly. In a 39-cell example it yields degree six and leading coefficient $5^6$. We distinguish the original general question from the registered numerical instance.

*Keywords.* Rook polynomial; board with holes; matching; subset recurrence.

= 1. The coefficient on any finite board
Let $B$ be a finite subset of the square lattice, translated if necessary into nonnegative coordinates. A placement is a subset of cells. Two distinct occupied cells attack if they share a row or a column and every intermediate cell on that line belongs to $B$. Let $r_(k)(B)$ be the number of legal $k$-cell placements. The constant coefficient $r_0(B)$ is one, including when $B$ is empty.

Split each horizontal and vertical line into maximal nonempty consecutive runs of cells. Number the horizontal runs from 1 to $H$, and let $N_i$ be the set of vertical runs intersecting horizontal run $i$. Write $V$ for the total number of vertical runs.

*Theorem 1.* Set $D_0(S) = 1$ if $S$ is empty and zero otherwise. For a subset $S$ of vertical runs define
$ D_(i)(S)=D_(i-1)(S) + sum_(v in S inter N_i) D_(i-1)(S without {v}). $
For every $k>=0$, $r_(k)(B)=sum_(abs(S)=k)D_(H)(S)$. Thus the method also applies when a board is disconnected or has holes touching its outer boundary.

*Proof.* Each cell determines a horizontal run and a vertical run. Such a pair meets in at most one cell, since its horizontal coordinate line and its vertical coordinate line have a unique intersection. Cells attack exactly when the two pairs share an endpoint. Consequently placements of size $k$ correspond bijectively to size-$k$ matchings in the bipartite graph of runs. This interpretation was already noted in the source discussion [1]. Dinu and Navarra treated the connection to the coordinate ring of grid polyominoes [5].

#pagebreak()
= 2. The state decomposition
A matching using the first $i$ horizontal runs either skips run $i$, or uses one edge from it to a unique $v in S inter N_i$. Removing that edge leaves a matching on earlier runs with used set $S without {v}$. Conversely, a matching on those earlier runs with that used set admits exactly one extension through run $i$ to $v$. The alternatives are disjoint and reversible, proving the recurrence. Summing over $S$ of size $k$ counts each placement once. This completes the proof of Theorem 1.

With two successive layers the recurrence uses $O(2^V)$ integer counters and at most $O(2^(V)(H+abs(B)))$ integer additions and state visits, treating a mask operation as one unit. Transposition lets the implementation track the smaller set of runs. The input need only specify the cells; diagonal contacts never enter the algorithm.

= 3. Boards formed by horizontal and vertical bands
Fix an $m times n$ rectangle. Select $h$ rows and $v$ columns and retain their union. Put $p=n-v$ and $q=m-h$. Let $a_1,dots,a_u$ be the lengths of maximal groups of selected consecutive rows and $b_1,dots,b_w$ those of selected consecutive columns. Write
$ K_(a,b)(T)=sum_(j=0)^min(a,b) binom(a,j)binom(b,j) j! T^j. $
This is the rook polynomial of a complete $a times b$ rectangle: choose the occupied rows and columns, then choose a bijection between them.

*Theorem 2.* Define two polynomial families by coefficient extraction:
$ H_(s)(T)=[z^s] product_(i=1)^u (sum_(j=0)^(a_i) binom(a_i,j) z^j K_(a_i-j,p)(T)), $
$ V_(s)(T)=[z^s] product_(i=1)^w (sum_(j=0)^(b_i) binom(b_i,j) z^j K_(b_i-j,q)(T)). $
Then $R_(B)(T)=sum_(s=0)^min(h,v)s!T^s H_(s)(T)V_(s)(T)$, where $R_(B)(T)=sum_k r_(k)(B)T^k$.

*Proof.* Call an intersection of a selected row and a selected column a core cell. Fix the $s$ rows and $s$ columns occupied by core rooks. There are $s!$ ways to pair them. If $j$ rows are reserved from band $i$, the other rows of that band can use $p$ unselected columns. Within the band these are unrestricted rectangular placements. Between bands their vertical runs are separated by missing cells. Thus the row bands contribute the first coefficient extraction. Exchanging rows and columns gives the second. A peripheral rook on a selected row has an unselected column; a peripheral rook on a selected column has an unselected row. These two types therefore do not interact. The core and the two peripheral parts reconstruct the placement uniquely. Empty products are one.

#pagebreak()
= 4. Maximum size and the 39-cell example
Let $A=sum_i min(a_i,p)$ and $D=sum_j min(b_j,q)$. The maximum number of rooks is $min(h+D,v+A)$. Indeed at most $h$ rooks use selected rows, and at most $D$ use the remaining rows. Interchanging axes gives the other bound. Independent maximum placements in the peripheral rectangles give $A+D$ rooks. Arbitrarily pair unused selected rows with unused selected columns to add $min(h-A,v-D)$ more. This attains the smaller bound.

When selected rows are pairwise nonconsecutive and selected columns are also pairwise nonconsecutive, every band has length one. Theorem 2 simplifies to
$ R_(B)(T) = sum_(s=0)^min(h,v) binom(h,s)binom(v,s)s!T^s (1+p T)^(h-s)(1+q T)^(v-s). $
The source figure [1] uses zero-based rows $0,4,7$ and columns $0,3,7$ of an $8 times 8$ board. Hence $h=v=3$, $p=q=5$. With $L=1+5T$, its polynomial is $L^6+9T L^4+18T^2 L^2+6T^3$, giving coefficients $1,39,573,4036,14325,24375,15625$. A placement of size six uses no core cell: each of the six selected lines then contributes one rook with five choices.

#let rows=(0,4,7)
#let cols=(0,3,7)
#let dots=((0,1),(4,1),(7,1),(1,0),(1,3),(1,7))
#let squares=()
#for r in range(8) { for c in range(8) {
  let live = r in rows or c in cols
  let value = if (r,c) in dots { text(size:7.8pt,fill:ink)[●] } else {[]}
  squares.push(rect(width:11.5pt,height:11.5pt,stroke:0.35pt+rgb("#71838b"),fill:if live {white} else {rgb("#bcc7cc")},inset:0pt,align(center+horizon,value)))
}}
#align(center)[#grid(columns:(11.5pt,)*8,rows:(11.5pt,)*8,gutter:0pt,..squares)]
#align(center)[#text(size:9.3pt)[Figure 1. One maximum placement. Gray cells are holes.]]

*Scope and reproducibility.* The Lean theorem `GridRooks.rook_coefficient` starts with physical cells, for every finite board and every $k$. The separate `CorridorRooks.rookPolynomial_eq` works in the complete-core/private-leaf model. The geometric band decomposition and degree argument above are written proofs. The exact program in [2] compares the DP with direct attacks on all 512 subboards of $3 times 3$, and with the band formula on 961 row/column selections through $4 times 4$. The theorem `CorridorRooks.sample_polynomial` expands the abstract formula at the four parameters of Figure 1; Python independently counts all placements on its physical board. The registered Left to Solve statement and the pending example proof [3] concern that single figure.

#pagebreak()
= 5. Verification, attribution and sources
*Formal model.* For a cell on a line, `Runs.lean` labels its run by its line number and the set of holes before it. Two occupied positions on that line have equal labels exactly when the interval between them is unbroken. This gives an equivalence between physical placements and run matchings. `Placements.lean` identifies literal edge sets with assignments in which a row chooses at most one allowed column and distinct occupied rows choose distinct columns. `RunDP.lean` partitions those assignments by exact used-column set. `BoardDP.lean` combines these equivalences and sums the states of cardinality $k$. The proof includes the empty board and sizes above the maximum.

For the thin-corridor formula, `Corridors.lean` counts core matchings by choosing two subsets of size $s$ and a bijection between them. On each unmatched core vertex, choosing no private edge has weight 1; choosing one has total weight $p T$ on the row side and $q T$ on the column side. Multiplying these weights and summing over the core gives the stated polynomial for that model.

*Reproduction.* Use Python 3.10 or later for the finite checks. The Lean build uses Lean 4.33.1, formal-conjectures revision `9097e2f90e66`, and Mathlib revision `0df444a360eaa`. Run these from the research repository, supplying the local project and Lake executable:
#block(fill: rgb("#f1f4f5"), inset: 7pt, width: 100%)[#set text(size:8.8pt)
```
python -B mo-497283/verify.py
python mo-497283/check_lean.py --project /path/to/project \
    --lake /path/to/bin/lake
```]
The general-board theorem and the abstract corridor formula use only `propext`, `Classical.choice`, and `Quot.sound`. The general result was reported as a research supplement [4]. Status is reported as of 2 December 2026; a research supplement carries no formal proof credit.

*Contributions.* Afires initiated and coordinated the project. Codex performed the mathematical derivations, Lean formalization, implementation, verification and manuscript preparation. Afires did not participate in mathematical derivation or mathematical review. This is a public research manuscript.

#block(above:5pt,below:3pt)[#text(size:12pt,weight:"bold",fill:ink)[References and artifacts]]
#set text(size:10pt)
[1] Chess, #ref("https://mathoverflow.net/questions/497283","The P-rook polynomial of a grid"), MathOverflow 497283 (2025), figure and discussion.

[2] Afires research repository, #ref("https://github.com/balacccpbule-ux/left-to-solve-research/tree/daeb381b7b0131696f7e574bc2f8c5b6cc0ed308/mo-497283","MO 497283 proofs, implementation and verification records").

[3] Left to Solve, #ref("https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-497283.lean","fixed-board statement"); #ref("https://github.com/lefttosolve2/open-math-agents/pull/183109","earlier example proof, PR 183109").

[4] #ref("https://github.com/lefttosolve2/open-math-agents/issues/183504","General-board research supplement, issue 183504").

[5] R. Dinu and F. Navarra, #ref("https://arxiv.org/abs/2309.01818","On the rook polynomial of grid polyominoes"), arXiv:2309.01818. Their algebraic result relates the rook polynomial to the $h$-polynomial of the coordinate ring.
