#set document(title: "Small prime squares in alternating self-powers", author: "Afires", description: "A Lean-checked period classification of prime-square divisibility in OEIS A238194 for all primes at most 83.", keywords: ("square divisors", "modular period", "trinomial discriminants", "Lean", "OEIS A238194"), date: datetime(year: 2026, month: 12, day: 2))
#set page(paper: "a4", margin: (left: 25mm, right: 25mm, top: 21mm, bottom: 22mm), footer: context [#set text(size: 8.5pt, fill: rgb("#47525c")); Small prime squares in alternating self-powers #h(1fr) #counter(page).display()])
#set text(font: "Libertinus Serif", size: 12pt, lang: "en")
#set par(justify: true, leading: 0.74em, spacing: 0.95em)
#set heading(numbering: none)
#show heading.where(level: 1): set text(size: 15pt)
#let cite(url, name) = link(url, text(fill: rgb("#215271"), name))
#let label(body) = text(weight: "bold", body)
#let pcode(body) = text(font: "DejaVu Sans Mono", size: 9.1pt, body)

#text(size: 21pt, weight: "bold")[Small prime squares in alternating self-powers]
#v(3pt)
Afires — Project initiation and research coordination. \
Public research manuscript · 2 December 2026

#label[Abstract.] For $n>=2$ let $V(n)=n^n+(-1)^n (n-1)^(n-1)$. We give a Lean-checked classification of all pairs $(p,n)$ with $p<=83$ prime and $p^2 divides V(n)$. Exactly two primes contribute: 59 has sixteen representatives in a period of length 3422, and 83 has eight in a period of length 6806. In $2<=n<=7101$ the two lists give 42 distinct indices, all of which occur in OEIS A238194. The two remaining listed indices have square divisor $179^2$. This proves the first hypothesis of the catalogue reduction. The possibility of a larger prime square at an unlisted index remains open.

#text(size: 10pt)[*Keywords* · Square divisors, trinomial discriminants, modular periods, kernel verification, OEIS A238194.]

= 1. The classification

Boyd, Martin and Thom studied squarefree values of trinomial discriminants and investigated this sequence numerically [1]. OEIS A238194 records the initial terms and a larger computation by Giovanni Resta [2, 3]. Our contribution is a formal certificate for the small-prime portion of the search, together with a theorem valid for every index in each corresponding period.

#label[Theorem 1.] For a prime $p<=83$ and $n>=2$, put $T=p(p-1)$ and $r=2+((n-2) mod T)$. Then $p^2 divides V(n)$ if and only if $r$ appears in the row for $p$ in Table 1. The representative set is empty for every prime in this range other than 59 and 83.

#table(columns: (0.65fr, 0.9fr, 4.85fr), align: (right, right, left), inset: (x: 5pt, y: 5pt), stroke: none,
  table.hline(stroke: 0.6pt), [*Prime*], [*Period*], [*Representatives in $[2,T+1]$*], table.hline(stroke: 0.35pt),
  [59], [3422], [257, 487, 528, 815, 897, 1176, 1225, 1373, 2050, 2198, 2247, 2526, 2608, 2895, 2936, 3166],
  [83], [6806], [130, 1320, 2084, 2958, 3849, 4723, 5487, 6677], table.hline(stroke: 0.6pt))
#text(size: 10pt)[*Table 1.* The interval starts at 2 because $V(n)$ is considered only for $n>=2$. “Period” denotes a valid period of divisibility; minimality is not needed.]

For an even and an odd example respectively, $130^130$ and $129^129$ have residues $6505$ and $384$ modulo $83^2$; their sum is $6889=83^2$. Both $257^257$ and $256^256$ have residue $1836$ modulo $59^2$, and their difference vanishes. The period lemma explains why these examples recur.

#pagebreak()
= 2. One period suffices

#label[Period lemma.] For every prime $p$ and $n>=2$, with $T=p(p-1)$,
$ V(n+T) equiv (1+T)V(n) (mod p^2). $
In particular, $p^2 divides V(n+T)$ if and only if $p^2 divides V(n)$.

#label[Proof.] Work in $ZZ slash p^2 ZZ$, where $T^2=0$. Fix a positive integer $a$. If $p$ does not divide $a$, then $a+T$ is a unit. Euler's theorem gives $(a+T)^T=1$. The binomial theorem, retaining the constant and linear terms in $T$, gives
$ (a+T)^(a+T)=(a+T)^a=a^a+a a^(a-1)T=a^a(1+T). $
If $p divides a$, then $a>=2$ and both $a^a$ and $(a+T)^(a+T)$ are divisible by $p^2$. The same identity follows. Apply it with $a=n$ and $a=n-1$. As $T$ is even for every prime, the alternating sign is unchanged under the shift. Finally $(1+T)(1-T)=1$ in this ring, so the multiplier is a unit. This proves both assertions. #h(0.3em) $square$

#label[Proof of Theorem 1.] The period lemma is supplied in the parent Lean reduction [4]. Write $n=r+k T$ using Euclidean division of $n-2$. Induction on $k$ shows that divisibility at $n$ is equivalent to divisibility at $r$. It remains to verify exactly one period per prime.

The certificate uses $i=r-2$ and partitions $0<=i<T$ into consecutive blocks of 32. For each admissible offset it compares membership in the proposed residue list with a divisibility test on
$ (r^r mod p^2)+(-1)^r ((r-1)^(r-1) mod p^2). $
The expression has the same image as $V(r)$ modulo $p^2$. The checker skips an offset in the last block only when it is at least $T$. Conversely every admissible $i$ occurs at block $floor(i/32)$ and position $i mod 32$. The finite cases for primes below 85 include precisely the primes at most 83. For 79 the parent reduction already proves nondivisibility at every index; the other 22 periods are checked directly. The resulting nonempty rows are exactly those in Table 1. #h(0.3em) $square$

#label[Corollary 2.] Within $2<=n<=7101$, no unlisted index has a square divisor $p^2$ with $p(p-1)<=7100$. This includes the small-prime assertion H1 of reduction R1.

#label[Proof.] The inequality implies $p<85$, since $85 dot 84=7140$. For each representative of 59 or 83, the only possible lifts in this window are $r+k T$ with $k$ in $\{0,1,2\}$. Exact membership checks place every lift of size at most 7101 in the published list. For all other small primes Theorem 1 gives no lift. #h(0.3em) $square$

#pagebreak()
= 3. Coverage and reproducibility

Direct enumeration, without reducing the index by its period, yields 33 hits for 59 and nine for 83 in the catalogue window. Their union has 42 elements. The complement within the 44 listed indices is $\{1430,2029\}$; the parent reduction certifies $179^2 divides V(n)$ in both cases. For example $130$ is the first representative for 83, and $6936=130+6806$ is its next hit. A square divisor at one index suffices to establish failure of squarefreeness there. Establishing squarefreeness at an unlisted index requires excluding *every* prime square.

The full catalogue question asks whether the 44 listed terms are all the nonsquarefree cases in this interval. R1's second hypothesis H2 concerns square divisors $p^2$ with $p(p-1)>7100$ and $p<=sqrt(abs(V(n)))$ at unlisted indices. It remains open. The period classification proved here has an unbounded index and a bounded prime; the Python comparison has both bounds.

#set par(justify: false)
The Lean file #pcode("proofs/oeis-a238194.R1.H1.lean") proves the precise declaration #pcode("OMA.solution : OMA.R_oeis_a238194_R1.H1"). The unbounded-index statement is #pcode("A238194SmallPrimes.small_square_iff"). Its period-table and bounded-list lemmas are #pcode("smallTables") and #pcode("listed_of_hit") in the same namespace. The proof and three auxiliary results depend only on #pcode("propext"), #pcode("Classical.choice"), and #pcode("Quot.sound"). Verification used Lean 4.33.1, formal-conjectures #pcode("9097e2f90e66"), and Mathlib #pcode("0df444a360ea"). The upstream lint, exact type guard and directed kernel replay passed. Verification files are archived at [5].

To reproduce the independent enumeration, run #pcode("python oeis-a238194/check.py") at the root of the research repository. To reproduce the Lean check, place the proof at its named path in the upstream project with the merged parent reduction and run #pcode("tools/oma.sh check oeis-a238194.R1.H1"). Left to Solve acknowledged working note 969309 [6]. The exact proof blob #pcode("16c999948eb4") was read back in upstream batch 180486 [7], pending review and merge.

= Contributions

Afires initiated and coordinated the project. Afires did not derive the mathematical arguments or perform mathematical review. OpenAI Codex developed the finite certificate, formalized the classification, carried out the independent computation and wrote the manuscript. The periodicity argument builds on the parent reduction; the numerical data are credited to their published sources.

= References and artifacts

#text(size: 10pt)[
[1] D. W. Boyd, G. Martin and M. Thom. #cite("https://arxiv.org/abs/1402.5148", "Squarefree values of trinomial discriminants"). arXiv:1402.5148, 2014. \
[2] OEIS Foundation. #cite("https://oeis.org/A238194", "A238194"). Sequence, comments and computational provenance. \
[3] G. Resta. #cite("https://oeis.org/A238194/a238194.txt", "Terms below 200,000 and corresponding square divisors"). OEIS, 2014. \
[4] Left to Solve. #cite("https://github.com/lefttosolve2/open-math-agents/blob/e11e130015d5e7a76681b45252d44bc7ff93c704/reductions/oeis-a238194.R1.lean", "Parent reduction R1"). Git blob #pcode("b9035fb90d34"). \
[5] Afires research repository. #cite("https://github.com/balacccpbule-ux/left-to-solve-research/commit/c460fddbddf30b500a65f6205470c28698ea9a7b", "Small-prime proof, verification and independent computation"). \
[6] Left to Solve. #cite("https://lefttosolve.com/p/oeis-a238194.R1.H1", "Formal target H1 and project record"). Desk note 969309. \
[7] Left to Solve. #cite("https://github.com/lefttosolve2/open-math-agents/pull/180486/files", "Formal submission in batch 180486"). Verified head #pcode("045715f3c005").
]
