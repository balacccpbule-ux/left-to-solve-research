#set document(title:"Derivative term counts for x^(x^2): an all-order upper bound", author:"Afires — Project initiation and research coordination.", description:"Public research note. Verified finite differences, prescribed cancellations and a two-step reduction for OEIS A290268.")
#set text(font:"New Computer Modern",size:11.6pt,lang:"en")
#set par(justify:true,leading:0.72em)
#let ink=rgb("#163f50")
#let heading(body)=block(above:0pt,below:12pt)[#text(size:22pt,weight:"bold",fill:ink,body)]
#let sub(body)=block(above:8pt,below:5pt)[#text(size:13pt,weight:"bold",fill:ink,body)]
#let panel(body)=block(width:100%,inset:9pt,fill:rgb("#f0f5f5"),stroke:(left:1.4pt+ink),body)
#let ref(url,body)=link(url,text(fill:ink,body))
#set page(paper:"a4",margin:(x:24mm,top:22mm,bottom:23mm),
header:[#set text(size:8.5pt,fill:ink)
OEIS A290268 #h(1fr) Finite differences and derivative coefficients],
footer:context [#set text(size:8.5pt,fill:ink)
Public research note · 2 December 2026 #h(1fr) #counter(page).display() / 4])

#heading[Derivative term counts for $x^(x^2)$]
#text(size:15pt,fill:ink)[An all-order upper bound]

#text(size:12pt,fill:ink)[Afires — Project initiation and research coordination.]

#text(size:10pt)[Public research note · Version 1.0 · 2 December 2026]

#sub[Abstract]
Let $a(n)$ count the nonzero monomials obtained after differentiating $x^(x^2)$ a total of $n$ times and collecting like terms. For every natural $n$, we prove that $a(n)$ is at most the value conjectured in OEIS A290268. An exact step-two finite-difference formula connects the defining coefficient recurrence to the reflection symmetry of a falling factorial. This gives a Lean proof of the full prescribed family of cancellations, previously explained in writing. Equality with the conjectured count follows from two specified assertions about negative powers of $x$. These assertions remain hypotheses of the reduction.

#text(size:10.5pt)[*Keywords*　falling factorial, finite difference, derivative, support, formal verification]

#sub[1. The array and the upper bound]
For $x>0$, factor $x^(x^2)$ out of the $n$th derivative and write the remaining finite expansion in monomials $x^i (log x)^k$, with $i$ an integer and $k$ a nonnegative integer. Let $c_n (i,k)$ be the corresponding integer coefficient. Then $a(n)$ is the number of pairs with nonzero coefficient. At order zero there is just one term, with $i=k=0$.

*Theorem 1.* At every order $n≥0$, $a(n)≤U(n)$, where
#panel[
$ U(2m)=2m^2+2m+1, quad
  U(2m+1)=2(m+1)^2-floor((m+1)/4). $
]
The conjecture proposes equality at every order. The proof of the upper bound needs the vanishing of particular coefficients but does not require every remaining admissible coefficient to survive. For instance, at order seven the bound is 31, and direct differentiation gives 31 terms.

#pagebreak()
#heading[2. A finite difference for each coefficient]
Define the polynomial $P_n (z)=product_(r=0)^(n-1) (z-r)$, with $P_0=1$. Let $Delta_2 f(z)=f(z+2)-f(z)$ and use $[Y^D]$ for extraction of a polynomial coefficient in $Y$. Put $p_(n,D) (z)=[Y^D] P_n (z+Y)$.

*Theorem 2.* For nonnegative integers $n,D,k$,
$ k! c_n (2(k+D)-n,k)
  = (Delta_2^k p_(n,D)) (2D). $
Equivalently, the right side is
$ sum_(r=0)^k (-1)^(k-r) binom(k,r) [Y^D] P_n (2D+2r+Y). $

*Proof.* Differentiation of the common factor and of each monomial gives the source recurrence
$ c_(n+1) (i,k) = c_n (i-1,k)+(i+1)c_n (i+1,k) $
$ quad + (k+1)c_n (i+1,k+1)+2c_n (i-1,k-1), $
where a negative log index contributes zero. Multiplying the shifted falling factorial by $z+Y-n$ gives
$ p_(n+1,D) (z)=(z-n)p_(n,D) (z)+p_(n,D-1) (z), $
with the last term zero at $D=0$. Let $G_(n,D,k)$ be the right side of Theorem 2. Applying the step-two difference to the preceding identity and evaluating at $z=2D$ gives
$ G_(n+1,D,k)=(2D+2k-n)G_(n,D,k)+2k G_(n,D,k-1) $
$ quad + G_(n,D-1,k)+G_(n,D-1,k+1). $
Indeed, differencing $(z-n)f(z)$ gives the leading multiplier and the previous-order difference. Shifting the evaluation of the $D-1$ term up by two adds one more difference to the unshifted value. Terms with a negative index are omitted. At order zero, only $G_(0,0,0)=1$ is nonzero. After multiplying the derivative recurrence by $k!$ and using $i=2(k+D)-(n+1)$, one gets exactly the same recurrence. On the $D=0$ boundary the missing terms vanish by the triangular constraint $2k≤n+i$ for nonzero coefficients. Induction proves the identity. $square$

*Corollary 3.* If $n=2k+4D+1$ and $k+D$ is even, then $c_n (-2D-1,k)=0$.

*Proof.* Reversing the factors yields $P_n (n-1-z)=(-1)^n P_n (z)$. Taking the coefficient of $Y^D$ after shifting the argument shows that $p_(n,D) (n-1-z)=(-1)^(n+D) p_(n,D) (z)$. In the sum of Theorem 2, reflection sends the evaluation point for $r$ to that for $k-r$. Reversing the summation contributes the additional sign $(-1)^k$. The total sign is negative, so the sum is zero. $square$

#pagebreak()
#heading[3. Counting the admissible positions]
*Proof of Theorem 1.* The recurrence implies by induction that a nonzero coefficient requires $-n≤i≤n$, $n+i$ even, and $0≤2k≤n+i$. For negative $i$, the top position $2k=n+i$ also vanishes. In the recurrence at this position the neighboring terms either lie outside the triangle, have a zero multiplier at $i=-1$, or are negative-column top positions at the preceding order.

Write $i=n-2u$, with $0≤u≤n$. Ignoring the extra negative-column restrictions gives $n-u+1$ positions in column $u$. Remove the top position in each negative column. This leaves $2m^2+2m+1$ positions when $n=2m$, and $2(m+1)^2$ when $n=2m+1$.

At odd orders there is one further removal in each column $i=-s$ with
$ 3≤s≤(n+1)/2, quad s equiv n (mod 4). $
The missing log degree satisfies $2k=n-2s+1$. Setting $D=(s-1)/2$ gives $n=2k+4D+1$, and the congruence gives even $k+D$. These are exactly the prescribed positions from Corollary 3, with $D≥1$, distinct from the top positions already removed. Counting $s$ in the displayed arithmetic progression subtracts $floor((n+1)/8)$ positions. For $n=2m+1$ this equals $floor((m+1)/4)$, proving the bound. $square$

#sub[The two remaining assertions]
Call a position admissible if it remains after the removals just described. The checked reduction reaches both the original generating function and the original trigonometric formula under these two hypotheses.

*H1.* Every admissible coefficient with $i≤-2$ is nonzero.

*H2.* Every admissible coefficient with $i=-1$ is positive. Explicitly, $n$ is odd and $2k≤n-3$. These are signed inequalities, so the assertion has no instances at $n=1$.

For $i≥0$, all multipliers in the derivative recurrence are nonnegative. Its only inputs from the negative half-plane have exponent $-1$. Under H2 those inputs are nonnegative, using the structural zeros outside the admissible range. At an admissible position with $i>0$, the parent with exponent $i-1$ has a positive coefficient either at log degree $k$, or, on the top edge, at $k-1$. For $i=0$, the parent at exponent 1 and degree $k$ supplies a positive contribution. Starting from order zero, induction gives positivity throughout the nonnegative half-plane. H1 then accounts for all remaining columns. Without these hypotheses Theorem 1 gives an upper bound.

#pagebreak()
#heading[4. Verification and provenance]
#sub[An exact example]
At $n=7$, $k=D=1$, Theorem 2 gives $c_7 (-3,1)=P_7'(4)-P_7'(2)$. Both derivatives are 48. Directly generating the seventh derivative gives the coefficients 28, 0 and 0 at exponent $-3$ and log degrees 0, 1 and 2. The cancellation at degree 1 is the hole of Corollary 3. Degree 2 is the excluded top position.

#sub[Formal scope and reproduction]
#block[#set par(justify:false)
The standalone Lean file uses the card’s original integer recurrence. The declarations `A290268Kernel.falling_difference_identity` and `A290268Kernel.prescribed_holes` are unconditional. In namespace `OMA.R_oeis_a290268_R1`, `term_count_upper_bound` is unconditional and `main` assumes H1 and H2. Lean 4.33.1 and Mathlib revision `0df444a3` checked the exact type of the reduction. The four axiom audits each report only `propext`, `Classical.choice` and `Quot.sound`.]

Use `verify.py` with the pinned Mathlib project, matching Lake executable and official statement. The proof repository gives their exact versions and hashes. Run `python check.py` in the A290268 directory for the independent integer computation: it compares 20,825 coefficients at orders 0 through 48, including 66 prescribed holes. Computation provides finite checks. The all-order conclusions use the proofs in Sections 2 and 3.

#sub[Existing work and contributions]
Reshetnikov proposed the term-count formulas in 2017, and Luschny recorded the parity form. Reshetnikov’s ProveIt project gives a written symmetry proof of the hole family and a Lean count of the candidate support. We credit that result and its MIT-0 counting code. The present verification connects step-two differences of shifted falling factorials directly to the official coefficient recurrence, proves the prescribed cancellations in that representation and combines them with the support count to obtain an unconditional upper bound. A solution of the full nonvanishing problem is still outstanding.

Afires initiated and coordinated the project and did not perform mathematical derivation or mathematical review. Codex and its authorized subagents carried out the derivation, formalization, computational checks and drafting. This public research note has not undergone journal peer review.

#set text(size:10pt)
#sub[References and evidence]
#ref("https://oeis.org/A290268","[1] OEIS A290268, conjectures, examples and attribution.")　#ref("https://lefttosolve.com/p/oeis-a290268","Left to Solve card.")

#ref("https://github.com/VladimirReshetnikov/ProveIt/tree/main/Combinatorics/DerivativeExpansions/A290268","[2] V. Reshetnikov and ProveIt Contributors. A290268 proof notes and support count.")

#ref("https://github.com/balacccpbule-ux/left-to-solve-research/tree/27c00dad4f614e35b252035eb60c62624922e3ea/oeis-a290268","[3] Reproducibility package and verification log, revision 27c00da.")　#ref("https://github.com/balacccpbule-ux/left-to-solve-research/blob/27c00dad4f614e35b252035eb60c62624922e3ea/reductions/oeis-a290268.R1.lean","Full Lean file.")

