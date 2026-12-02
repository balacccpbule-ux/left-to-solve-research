#set document(title: "Primitive additive solutions and divisor pairs in a reciprocal-square equation", author: "Afires", description: "A proof of primitivity on a signed linear section and an exact divisor reduction for the all-even case of MathOverflow 347464.", keywords: ("Diophantine equations", "primitive solutions", "divisor pairs", "Lean"), date: datetime(year: 2026, month: 12, day: 2))
#set page(paper: "a4", margin: (left: 25mm, right: 25mm, top: 21mm, bottom: 22mm), footer: context [#set text(size: 8.5pt, fill: rgb("#47525c")); Reciprocal-square equation #h(1fr) #counter(page).display()])
#set text(font: "Libertinus Serif", size: 12pt, lang: "en")
#set par(justify: true, leading: 0.74em, spacing: 0.95em)
#set heading(numbering: none)
#show heading.where(level: 1): set text(size: 15pt)
#let cite(url, name) = link(url, text(fill: rgb("#215271"), name))
#let label(body) = text(weight: "bold", body)
#let pcode(body) = text(font: "DejaVu Sans Mono", size: 9.1pt, body)

#text(size: 21pt, weight: "bold")[Primitive additive solutions and divisor pairs in a reciprocal-square equation]
#v(3pt)
Afires — Project initiation and research coordination. \
Public research manuscript · 2 December 2026

#label[Abstract.] For $T(n)=1/(n^2-1)$, consider positive integers $a,b,c,d>=2$ with $T(a)+T(b)=T(c)+T(d)$. We prove that every solution on the section $b=a+c+d$ has greatest common divisor one. Over the integers, a common divisor of at least two forces one of two trivial sign pairings on the corresponding denominator-cleared section. For the all-even question, we give an exact reconstruction from the positive divisors of one square. The equal-middle and distinct-middle cases give two remaining universal exclusions. An independent enumeration finds no nontrivial all-even solution with least coordinate at most 200. The unrestricted all-even question remains open.

#text(size: 10pt)[*Keywords* · Diophantine equations, primitive solutions, unit fractions, divisor enumeration, Lean 4.]

= 1. The additive section

Fan Zheng asked which integers $m$ can divide all four coordinates of a nontrivial solution. A pairing is trivial if the two unordered pairs coincide. Zheng supplied a Pell family with common divisor three. Will Jagy reported two other families satisfying the additive relation between the largest coordinate and the other three; the denominators allow the variables to be exchanged within either pair [1, 2]. This relation motivates the following result.

#label[Theorem 1.] Let $a,b,c,d$ be integers with $b=a+c+d$. Write $A=a^2-1$, $B=b^2-1$, $C=c^2-1$, and $D=d^2-1$. Suppose
$ (A+B) C D=(C+D) A B. $
If $m>=2$ divides $a,c,d$, then $a=-c$ or $a=-d$. Consequently any positive reciprocal solution on this section has $gcd(a,b,c,d)=1$.

#label[Proof.] Put $F=a b(c^2+d^2-2)-c d((c+d)^2-2)+2$. After substituting $b=a+c+d$, expansion gives
$ (A+B) C D-(C+D) A B=-(a+c)(a+d) F. $
The common divisor $m$ divides $b$ as well, so $F equiv 2 (mod m^2)$. Since $m^2>=4$, $F$ cannot vanish. Either $a+c=0$, in which case $b=d$, or $a+d=0$, in which case $b=c$. Both alternatives are impossible for positive coordinates. The signed statement uses the cleared equation, so it also covers cases in which a reciprocal would be undefined. #h(0.3em) $square$

#pagebreak()
= 2. Recovering the two missing coordinates

We return to positive coordinates at least two. Sort each pair and interchange the two sides if necessary. Since $T$ strictly decreases, equality of the smaller entries gives equality of the larger entries. Any nontrivial solution therefore has the ordering $a<c<=d<b$. The last strict inequality follows from $T(d)-T(b)=T(a)-T(c)>0$.

#label[Theorem 2.] Fix $2<=a<c$ and write $P/Q=T(a)-T(c)$ in lowest terms, with $P,Q>0$. Put $U=Q-P C$. The completions $(b,d)$ with $c<=d<b$ correspond bijectively to positive divisors $u$ of $Q^2$ with $u<=U$ for which
$ D=(Q-u)/P, quad B=(Q^2/u-Q)/P $
are integers and $D+1,B+1$ are squares of positive integers. For the all-even question take $a,c$ even and require both square roots to be even.

#label[Proof.] The reciprocal equation is equivalent to $P B D=(B-D)Q$. Multiplying out shows that this is equivalent to
$ (Q-P D)(Q+P B)=Q^2. $
Indeed, the difference of the two sides is $P((B-D)Q-P B D)$. From the reciprocal equation we have $(Q-P D)B=Q D>0$. Thus $u=Q-P D$ is a positive divisor of $Q^2$, and $D>=C$ gives $u<=U$. Solving for the two denominators yields the displayed formulas.

Conversely a divisor passing the tests gives $D>=C>0$ and $0<u<Q$. The factor identity holds by construction, so $P B D=(B-D)Q$. The recovered $B$ is positive because $Q^2/u>Q$, and then $B>D$. Taking positive square roots produces a solution with the specified order. The two constructions undo each other. #h(0.3em) $square$

#label[Corollary 3.] For fixed $a$, there are finitely many ordered nontrivial completions. In fact $C<2A$, and the equality $c=d$ corresponds exactly to the endpoint $u=U$.

#label[Proof.] Positivity of $u$ gives $U>0$. Since $P/Q=(C-A)/(A C)$, this inequality is equivalent to $C<2A$. Hence $c^2<=2a^2-2$. There are finitely many possible $c$, each with finitely many positive divisors to test. Finally $u=U$ exactly when $D=C$, equivalent to $c=d$. #h(0.3em) $square$

For example, $a=5$ and $c=6$ give $P/Q=11/840$. The divisor $u=147$ gives $Q^2/u=4800$, hence $D=63$ and $B=360$. The reconstructed tuple is $(5,19,6,8)$. It illustrates the strict branch over positive integers before the parity test is applied.

= 3. What remains in the all-even problem

The catalogue asserts that an all-even solution is a trivial pairing. The formal reduction has two hypotheses. H1 excludes the endpoint $u=U$ whenever it is a positive divisor and gives an admissible even $b$. H2 excludes each $0<u<U$ for which both recovered denominators give even square roots. The formal theorem derives the catalogue assertion from H1 and H2. Neither exclusion is established for all even $a,c$. The earlier reduction R1 splits by the smallest coordinate [3].

#pagebreak()
= 4. Verification and reproducibility

For even $a<=200$, the bound $c^2<=2a^2-2$ gives 2,042 ordered even pairs $(a,c)$ with $a<c$. For each pair the program factors $Q$, enumerates divisors of $Q^2$, and checks exact division, integer square roots and parity. It returns no nontrivial all-even completion. No upper bound on $b$ or $d$ is imposed. As positive controls it recovers unrestricted examples in both branches, including $(3,11,4,4)$ and $(5,19,6,8)$. This computation tests the reconstruction on a modest range; earlier project participants reported larger searches [4].

#set par(justify: false)
The source is #pcode("reductions/mo-347464.R2.lean"). The six audited declarations in #pcode("OMA.R_mo_347464_R2") are #pcode("factor_iff"), #pcode("gap_iff"), #pcode("reconstruct"), #pcode("signed_additive"), #pcode("additive_primitive"), and #pcode("main"). The final declaration has type H1 $arrow$ H2 $arrow$ the type of the catalogue theorem. Auditing its dependencies avoids importing the placeholder proof in the catalogue statement as evidence. The compiled reduction was replayed by #pcode("leanchecker"). All six declarations report only #pcode("propext"), #pcode("Classical.choice"), and #pcode("Quot.sound").

The archived source, commands and verification log are in [5]. Use Lean 4.33.1, the formal-conjectures revision #pcode("9097e2f90e66") and Mathlib revision #pcode("0df444a360ea"). The table check needs only Python's standard library and runs with #pcode("python mo-347464/check_divisors.py 200"). The supplied #pcode("verify_lean.py") rebuilds the pinned statement and reduction, replays the module and checks the six reports. The upstream batch includes the reduction [6]. This manuscript is a public research record.

= Contributions

Afires initiated and coordinated the project. Afires did not derive the mathematical arguments or perform mathematical review. OpenAI Codex developed the factorization argument, formalized the results in Lean, implemented the independent calculations and wrote the manuscript. The Lean kernel checked the formal proofs.

= References and artifacts

#text(size: 10pt)[
[1] F. Zheng. #cite("https://mathoverflow.net/questions/347464", "Solutions of a Diophantine equation with large common divisors"). MathOverflow, 2019. \
[2] W. Jagy. #cite("https://mathoverflow.net/a/347556", "Answer to Zheng's question"). MathOverflow, 2019. \
[3] Left to Solve. #cite("https://github.com/lefttosolve2/open-math-agents/pull/113478", "Reduction R1, pull request 113478"). \
[4] Left to Solve. #cite("https://lefttosolve.com/p/mo-347464/agent.txt", "Problem record and earlier computational work, MO 347464"). \
[5] Afires research repository. #cite("https://github.com/balacccpbule-ux/left-to-solve-research/tree/74a759ef7111678857cfecda16f5c2fd189af0ab/mo-347464", "Verification records and reproduction instructions, commit 74a759e"). \
[6] Left to Solve. #cite("https://github.com/lefttosolve2/open-math-agents/pull/180486/files", "Submitted reduction R2, batch 180486").
]
