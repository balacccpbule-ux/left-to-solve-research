#set document(title: "Three chromatic coefficients of the cross-polytope graph", author: "Afires — Project initiation and research coordination.", description: "Counting the third-highest coefficient of the cross-polytope chromatic polynomial by ordered quadruples.", keywords: ("chromatic polynomial", "cross-polytope", "finite enumeration", "Lean"), date: datetime(year: 2026, month: 12, day: 2))
#set text(font: "New Computer Modern", size: 11.65pt, lang: "en", fill: rgb("#1c2829"))
#set par(justify: true, leading: 0.79em)
#let accent = rgb("#245855")
#let light = rgb("#d4e2df")
#let headfont = "New Computer Modern"
#set page(paper: "a4", margin: (left: 23mm, right: 23mm, top: 22mm, bottom: 22mm),
  header: [#set text(size: 8.3pt, fill: accent)
    Chromatic coefficients of the cross-polytope #h(1fr) OEIS A334279 #v(3pt) #line(length: 100%, stroke: .45pt + light)],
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

#let oe(n) = math.upright("A" + n)
#let research = "https://github.com/balacccpbule-ux/left-to-solve-research/tree/00a9d3757e6e1c6188533109d59935a9d1b5d8bf/oeis-a334279"
#top[Three chromatic coefficients of the\
cross-polytope graph][Revised English edition, version 2.0]

*Abstract.* Let $G_n$ be the complete multipartite graph on $n≥1$ pairs of vertices, with each pair an independent set. We prove the three coefficient identities proposed for its chromatic polynomial in OEIS A334279, with the previously reported sign correction in the third identity. The third-highest coefficient counts ordered quadruples satisfying a strict inequality between coordinate differences. Counting those quadruples directly gives the same three binomial terms as counting edge pairs and triangles in the graph. We also supply a Lean proof of all three identities against the exact proposed corrected statement.

*Keywords.* Chromatic polynomial, cross-polytope, inclusion–exclusion, OEIS A334279.

= 1. The coefficient identities
Write $P_n (q)$ for the polynomial that counts proper colorings of $G_n$ using a palette of $q$ labelled colors, and put $T(n,k)=[q^k]P_n (q)$. For $n≥2$, $G_n$ is the skeleton of the $n$-dimensional cross-polytope. The first row uses the OEIS convention $G_1=2K_1$, so $P_1 (q)=q^2$. Peter Kagey proposed the following three sequence comparisons in 2020 [1]. Chao and Novacky studied the associated graphs in their work on chromatic properties [3].

#claim[
*Theorem 1.* For all $n≥1$, with $binom(n,k)=0$ for $k>n$,
$ T(n,1) &= -oe("161131") (2n-1), \
  T(n,2n-2) &= oe("212689") (2n-1) = 6 binom(n,2)+40 binom(n,3)+48 binom(n,4), \
  T(n,2n-1) &= -oe("046092") (n-1) = -2n(n-1). $
]

The positive sign printed in the third conjecture fails already for the square, whose chromatic polynomial is $q^4-4q^3+6q^2-3q$. Earlier submissions identified the sign and derived the linear coefficient. The additional step here is the all-dimension calculation from Kimberling's defining quadruple count [2, 4, 5].

== The coefficient two degrees below the leading term
Inclusion–exclusion on monochromatic edges gives $P_G (q)=sum_(F subset.eq E) (-1)^(abs(F)) q^(c(F))$, with isolated vertices included in the component count $c(F)$. On $v$ vertices, $v-c(F)=2$ permits exactly two disjoint edges, a two-edge path, or a triangle as the nontrivial part. Every unordered pair of edges thus contributes $+1$ and every triangle contributes $-1$.

#pagebreak()
= 2. Counting by vertex pairs and by distances

*Lemma 2.* The coefficient $T(n,2n-2)$ equals $6binom(n,2)+40binom(n,3)+48binom(n,4)$.

*Proof.* Fix the parts of $G_n$ that contain the endpoints of an unordered pair of distinct edges. With two parts, choose any two of the four edges of $K_(2,2)$, giving six. With three parts, choose the part shared by the two edge types in three ways, then one of four edges of each type. Subtract the eight triangles on these three parts to obtain $3 dot 4^2-2^3=40$. With four parts there are three pairings of the parts and four edges for each matched pair, giving $3 dot 4^2=48$. Choosing the parts proves the assertion. $square$

*Lemma 3.* For $m=2n-1$, the number of ordered quadruples $(w,x,y,z) in {1,…,m}^4$ satisfying $2abs(w-x)>m+abs(y-z)$ equals the expression in Lemma 2.

*Proof.* Write $e=abs(y-z)$. Because the inequality is strict, it requires $abs(w-x)≥n+ceil(e/2)$. For any threshold $1≤D≤m$, the number of ordered pairs with distance at least $D$ is
$ sum_(d=D)^(m-1) 2(m-d) = (m-D)(m-D+1). $
When $e=0$, the last two coordinates agree, giving $m$ choices. The threshold is $n$, hence the contribution is $(2n-1)n(n-1)$.

For $1≤r≤n-1$, the two distances $e=2r-1$ and $e=2r$ have the same threshold $n+r$. Put $t=n-r$. The combined number of choices for $(y,z)$ is $2(m-2r+1)+2(m-2r)=2(4t-1)$, and the number for $(w,x)$ is $t(t-1)$ at either distance. Thus
$ oe("212689") (2n-1)=(2n-1)n(n-1)+sum_(t=1)^(n-1)2(4t-1)t(t-1). $
The diagonal and band contributions expand in the binomial basis.
$ (2n-1)n(n-1) &= 6binom(n,2)+12binom(n,3), \
  2(4t-1)t(t-1) &= 28binom(t,2)+48binom(t,3). $
Summation by Pascal's identity gives the three coefficients $6,40,48$. For $n=1$, the band sum is empty and both counts vanish. $square$

*Example.* For $n=3$, the octahedral graph has 12 edges and eight triangles. Its coefficient is $binom(12,2)-8=58$. The quadruple count with $m=5$ gives 30 from equal last coordinates and 28 from distances 1 and 2. Larger distances contribute zero.

#pagebreak()
= 3. The linear and next-to-leading coefficients

*Lemma 4.* The linear coefficient of $P_n$ is the negative of the number of permutations of $1,…,2n-1$ having no odd fixed point.

*Proof.* Choose the $j$ opposite pairs whose endpoints share a color. The resulting $2n-j$ color classes must all receive distinct colors. With $(q)_s=q(q-1)⋯(q-s+1)$, this gives the falling-factorial expansion [4]
$ P_n (q)=sum_(j=0)^n binom(n,j)(q)_(2n-j). $
For $s≥1$, the coefficient of $q$ in $(q)_s$ is $(-1)^(s-1)(s-1)!$. Consequently
$ -T(n,1)=sum_(j=0)^n (-1)^j binom(n,j)(2n-1-j)!. $
There are $n$ odd positions. Requiring any chosen $j$ of them to be fixed leaves precisely $(2n-1-j)!$ permutations. Inclusion–exclusion gives the displayed sum and identifies it with Deutsch's sequence A161131 [2]. This argument for the linear coefficient was given in the earlier review [4]. $square$

*Completion of Theorem 1.* Lemmas 2 and 3 give the middle identity, and Lemma 4 gives the first. In the edge inclusion–exclusion formula, a term of degree $2n-1$ comes from a single edge. Its coefficient is $-abs(E(G_n))=-4binom(n,2)=-2n(n-1)$. The entry A046092 at index $n-1$ is $2n(n-1)$ [2]. This proves the corrected third identity as well. $square$

== Independent computation
A separate check adjoins one opposite pair at a time. Its two vertices either share one color or use two distinct colors. The old graph may use none of those colors, giving, from $P_0=1$,
$ P_n (q)=q P_(n-1) (q-1)+q(q-1)P_(n-1) (q-2). $
All 2,600 coefficients of rows 1–50 agree with Kagey's published table [1]. Direct enumeration also checks the quadruple inequality for $n≤10$ and the odd-fixed-point condition for $n≤5$.

== Relation between the written and formal proofs
The formal proof of Lemma 2 uses Dugongue's coloring expansion and polynomial uniqueness [4]. In that expansion, only terms with $j≤2$ can contribute at degree $2n-2$. Lean computes the needed coefficients of the falling factorials. The proof of Lemma 3 uses the original strict integer inequality, separating the diagonal and pairing consecutive distances. Thus the graph argument of Lemma 2 provides an independent check on the algebraic route.

#pagebreak()
= 4. Formal statement and reproducibility

The declaration #raw("CrossPolytope.corrected") quantifies over every natural number $n≥1$ and every polynomial $P in ZZ[q]$ whose value at each natural palette size is the number of proper colorings of the specified graph. Its conclusion is the conjunction of the three signed OEIS equalities in Theorem 1. In #raw("Fin (2*n-1)"), even zero-based indices encode odd positions in the one-based permutation definition. The zero-based shift of all four quadruple coordinates preserves both distances.

The single-file form typechecks as
#cmd("theorem OMA.solution : type_of% @OMA.S_oeis_a334279.main")
against CydeWeys's #link("https://github.com/CydeWeys/open-math-agents/blob/2b9a3fe09fdf19476aab9f83c8eafd29a51c9eea/statements/oeis-a334279.lean")[specific corrected statement] from PR 132684. The #link(research)[research checkout] fixes that statement and Dugongue's source by content hash. Five declarations, including the quadruple formula, the graph coefficient and the combined solution, were audited in Lean 4.33.1 with Mathlib v4.33.1 (revision #raw("0df444a360ea")). The reported axioms are exactly #raw("propext"), #raw("Classical.choice") and #raw("Quot.sound").

Run the first command in that Lake environment and the second from the research repository root. Substitute the location of the research checkout in the first command.
#cmd("lake env python /path/to/oeis-a334279/check_lean.py\npython oeis-a334279/verify.py --oeis")
The first script builds the exact proposed theorem. Supplying local copies of the two pinned inputs also permits an offline run. The second script compares the recurrence with the public coefficient table.

== Scope, record and contributions
All three corrected identities are proved for every positive dimension. The site records the earlier refutation of the positive sign. The corrected full proof was attached to #link("https://github.com/lefttosolve2/open-math-agents/issues/129627#issuecomment-7340969873")[the review thread]. At this revision the replacement statement is awaiting maintainer review [5]. This manuscript has received no peer review.

Afires initiated and coordinated the project and did not participate in the mathematical derivation or mathematical review. Codex (AI) supplied the additional counting proof, formalized the results with the cited upstream lemmas, performed the computational checks, and wrote and revised the manuscript.

== References
#set text(size: 9.4pt)
#refnum[1] P. Kagey. #link("https://oeis.org/A334279")[OEIS A334279] and the #link("https://oeis.org/A334279/b334279.txt")[table of its first 50 rows]. \
#refnum[2] C. Kimberling, #link("https://oeis.org/A212689")[OEIS A212689]. E. Deutsch, #link("https://oeis.org/A161131")[OEIS A161131]. N. J. A. Sloane and E. W. Weisstein, #link("https://oeis.org/A046092")[OEIS A046092]. \
#refnum[3] C.-Y. Chao and G. A. Novacky Jr. #link("https://doi.org/10.1016/0012-365X(82)90200-X")[On maximally saturated graphs]. _Discrete Mathematics_ 41 (1982), 139–143. Related graph-theoretic literature cited in A334279. \
#refnum[4] Dugongue, #link("https://github.com/lefttosolve2/open-math-agents/pull/53438")[coloring expansion and next-to-leading coefficient]. ssepic, #link("https://github.com/lefttosolve2/open-math-agents/issues/129627#issuecomment-7330573042")[linear-coefficient argument and numerical checks]. \
#refnum[5] CydeWeys, #link("https://github.com/lefttosolve2/open-math-agents/pull/61243")[sign disproof] and #link("https://github.com/lefttosolve2/open-math-agents/pull/132684")[proposed statement correction]. Open Math Agents.
