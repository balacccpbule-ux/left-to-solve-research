#set document(title: "Counting the values of a weighted Laplacian cofactor", author: "Afires — Project initiation and research coordination.", description: "Exact frequencies for independently weighted graph Laplacian cofactors.", keywords: ("graph Laplacian", "integer edge weights", "formal verification"), date: datetime(year: 2026, month: 12, day: 2))
#set text(font: "New Computer Modern", size: 11.65pt, lang: "en", fill: rgb("#1c2829"))
#set par(justify: true, leading: 0.79em)
#let accent = rgb("#245855")
#let light = rgb("#d4e2df")
#let headfont = "New Computer Modern"
#set page(paper: "a4", margin: (left: 23mm, right: 23mm, top: 22mm, bottom: 22mm),
  header: [#set text(size: 8.3pt, fill: accent)
    Weighted Laplacian cofactors #h(1fr) MathOverflow 180976 #v(3pt) #line(length: 100%, stroke: .45pt + light)],
  footer: context [#line(length: 100%, stroke: .45pt + light) #v(2pt)
    #text(size: 8pt, fill: accent)[Public research manuscript] #h(1fr) #text(size: 8pt)[#counter(page).display() / #counter(page).final().first()]])
#show heading.where(level: 1): it => block(above: 13pt, below: 5pt)[#text(size: 16pt, weight: "bold", fill: accent, it.body)#v(3pt)]
#show heading.where(level: 2): it => block(above: 8pt, below: 3pt)[#text(size: 12pt, weight: "bold", it.body)#v(3pt)]
#show link: set text(fill: accent)
#set table(inset: (x: 5pt, y: 4pt), stroke: (x: none, y: .45pt + light))
#let claim(body) = block(width: 100%, inset: (x: 9pt, y: 7pt), fill: rgb("#eff5f3"), stroke: (left: 1.3pt + accent), body)
#let top(title, ver) = [
  #block(above: 0pt, below: 7pt)[#set par(justify: false, leading: .48em)
    #text(size: 23pt, weight: "bold", hyphenate: false, title)#v(2pt)]
  Afires — Project initiation and research coordination. \
  #text(size: 9pt, fill: accent)[Public research manuscript · #ver · 2 December 2026]
  #v(6pt)
]
#let cmd(x) = block(above: 6pt, below: 7pt, inset: (x: 6pt, y: 3pt), fill: rgb("#f3f5f5"), x.split("\n").map(l => text(font: "Consolas", size: 9.5pt, l)).join(linebreak()))
#let refnum(x) = text(fill: accent, weight: "bold")[#x.]

#let research = "https://github.com/balacccpbule-ux/left-to-solve-research/tree/4e14ab8ab871e8ab1492d14f4dd63acb24d455fd/mo-180976"
#let mainfile = "https://github.com/balacccpbule-ux/left-to-solve-research/blob/4e14ab8ab871e8ab1492d14f4dd63acb24d455fd/mo-180976/statements/mo-180976.lean"
#top[Counting the values of a\
weighted Laplacian cofactor][Version 1.0]

*Abstract.* Let $G$ be a finite, labelled, biconnected simple graph with $m$ edges. Assign each edge an integer weight between $1$ and $N$, independently. We give the set of all attainable principal Laplacian cofactors and the number of assignments attaining each integer. Fixing the weights on all but one edge incident to the deleted vertex gives an arithmetic progression of $N$ cofactors. Two determinants determine each progression. Summing its explicit membership counts over the $N^(m-1)$ choices of the other weights gives the exact multiplicity. The counting formula, its support criterion and its total mass are verified in Lean.

*Keywords.* Weighted graph Laplacian, cofactor, edge weights, exact enumeration.

= 1. The distribution

Maurice de Koning asked for the values and multiplicities when the edges of one graph range over all $N^m$ weight assignments [1]. We count assignments to the individual edges, including assignments related by a graph automorphism. The weighted matrix-tree theorem identifies each principal cofactor with the weighted spanning-tree sum [2], so any vertex may be used as the root.

Choose a root $r$ and an incident edge $e={r,p}$. For every assignment $z$ on $E(G) without {e}$, let $M_z$ be the reduced Laplacian obtained by setting the weight of $e$ to zero and deleting row and column $r$. Let $E_(p p)$ be the matrix with a single 1 in position $(p,p)$. Define
$ a_z = det M_z, quad s_z = det(M_z + E_(p p)) - a_z. $

#claim[
*Theorem 1.* For $N≥1$, let $H(t)$ be the number of assignments with principal cofactor $t in ZZ$. Then $H(t)=sum_z h_N (a_z,s_z,t)$, where
$ h_N (a,s,t) = cases(
  N &"if" s=0 "and" t=a,
  1 &"if" s≠0 "and" s divides (t-a) "and" 1≤(t-a)/s≤N,
  0 &"otherwise".) $
The attainable integers are exactly those with $H(t)>0$, and their multiplicities sum to $N^m$.
]

The formula can be evaluated for a single requested integer. To obtain the full distribution, group equal pairs $(a_z,s_z)$ and combine the corresponding progressions, counting an overlap once for each assignment producing it.

#pagebreak()
= 2. Proof and a worked example

*Lemma 2.* For fixed $z$ and integer weight $x$ on $e$, the principal cofactor is $a_z+s_z x$.

*Proof.* Orient each edge temporarily. Its contribution to the Laplacian is $w b b^"T"$, where $b$ is its signed incidence column. After the root coordinate is deleted, the column for $e$ has a single nonzero entry of absolute value 1 at $p$. The reduced matrix therefore equals $M_z+x E_(p p)$. Only row $p$ depends on $x$. Write that row as its original row plus $x$ times the unit row at $p$. By linearity of the determinant in one row, the determinant is affine in $x$. Its values at $0$ and $1$ give the intercept and slope stated in the lemma. $square$

*Proof of Theorem 1.* With the other weights fixed, the permitted choices $x=1,…,N$ give $a_z+s_z, …, a_z+N s_z$. A constant progression contributes all $N$ assignments to its one value. For a nonzero step there is at most one possible choice, $x=(t-a_z)/s_z$. It is admissible precisely when it is an integer in $[1,N]$. Different assignments $z$ index disjoint groups, and every complete assignment belongs to exactly one group. This gives the formula and the support criterion. Each of the $N^(m-1)$ groups has $N$ members, giving the claimed mass. $square$

For a positive weighting on a connected graph, the matrix-tree theorem gives a second interpretation of the slope. It is the sum, over spanning trees containing $e$, of the products of their other edge weights. This sum is positive since any edge of a connected simple graph extends to a spanning tree. The proof above also covers the zero-slope case algebraically.

== Example 3. A triangle with two available weights
Let $x$ be the distinguished weight and $u,v$ the other two. The weighted spanning-tree sum is $u v+(u+v)x$. With $N=2$ the four groups give

#table(columns: (1fr,1fr,1fr,1.5fr), align: center,
 table.header([$(u,v)$], [Intercept], [Step], [Values at $x=1,2$]),
 [$(1,1)$], [1], [2], [3, 5],
 [$(1,2)$ or $(2,1)$], [2], [3], [5, 8 for each],
 [$(2,2)$], [4], [4], [8, 12])
The values $3,5,8,12$ consequently have multiplicities $1,3,3,1$. This recovers the earlier triangle calculation [3]. The theorem permits arbitrary input graphs in the stated class and arbitrary $N$.

== Cost of generating the table
The implementation needs at most $2N^(m-1)$ integer determinants. It uses fraction-free elimination [4]. Combining progressions also costs time, which depends on how many distinct progressions and values occur. The method remains exponential in $m$ for fixed $N>1$.

#pagebreak()
= 3. Formal verification and reproduction

The #link(mainfile)[Lean statement] represents the vertices by #raw("Fin (n+1)"), with $n≥2$. The root has index 0. The hypotheses require a connected graph that stays connected after deletion of any vertex, a positive $N$, and adjacency of the root to the selected vertex #raw("p.succ"). A value of #raw("Fin N") represents an edge weight after adding 1. The type #raw("Other G p") contains the remaining undirected edges, each listed once in increasing endpoint order.

The precise checked declaration is
#cmd("theorem OMA.solution : type_of% @OMA.S_mo_180976.main")
Its three conclusions assert the exact cardinality of every cofactor fiber, an equivalence between attainability and positive frequency, and the sum over the finite image. The proof uses the explicit incidence-column formula for the reduced matrix. A clean build in a fresh directory with Lean 4.33.1 and Mathlib v4.33.1 (revision #raw("0df444a360ea")) reported exactly #raw("propext"), #raw("Classical.choice") and #raw("Quot.sound"). The proof has no dependency on the placeholder in the statement template. The #link(research)[versioned source directory] contains the statement, proof and checker.

Run the first command in a Lake project with that Mathlib revision, replacing the path with the research checkout. Run the other two from its root.
#cmd("lake env python /path/to/mo-180976/check_lean.py\npython mo-180976/histogram.py\npython mo-180976/check_examples.py")
The last command directly enumerates weighted spanning trees for every labelled connected simple graph on 2–4 vertices, every root, and $N=1,2,3$. Its 498 comparisons reproduce the histogram. These finite checks exercise the implementation. The all-size result is Theorem 1.

== Scope, record and contributions
The original request is answered for each labelled assignment of bounded positive integer weights. Optimization beyond the stated determinant bound is outside the theorem. The #link("https://lefttosolve.com/api/desk/board?problem=mo-180976&since=959681")[Left to Solve research note 959682] records the result. Formal submission is coordinated separately. This public manuscript has received no peer review.

Afires initiated and coordinated the project and did not participate in the mathematical derivation or mathematical review. Codex (AI) developed the counting argument, wrote the Lean formalization and Python implementation, performed the computational checks, and drafted the manuscript.

== References
#set text(size: 9.5pt)
#refnum[1] M. de Koning. #link("https://mathoverflow.net/questions/180976")[Weighted graph similarity]. MathOverflow, question 180976. \
#refnum[2] S. Chaiken. #link("https://doi.org/10.1137/0603033")[A combinatorial proof of the all minors matrix tree theorem]. _SIAM J. Algebraic Discrete Methods_ 3 (1982), 319–329. \
#refnum[3] Genbox. #link("https://github.com/lefttosolve2/open-math-agents/pull/109579")[Triangle statement] and #link("https://github.com/lefttosolve2/open-math-agents/pull/110012")[the corresponding proof]. Open Math Agents. \
#refnum[4] E. H. Bareiss. #link("https://doi.org/10.2307/2004533")[Sylvester's identity and multistep integer-preserving Gaussian elimination]. _Math. Comp._ 22 (1968), 565–578.
