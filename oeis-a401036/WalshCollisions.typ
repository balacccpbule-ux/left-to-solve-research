#set document(title: "A Walsh collision bound for almost bent power maps", author: "Afires", description: "A direct second-moment proof and Lean formalization of coprimality of almost bent power exponents over binary fields of odd degree.",
  keywords: ("finite fields", "Walsh transform", "almost bent functions", "power maps", "Lean 4"), date: datetime(year: 2026, month: 12, day: 2))
#set page(paper: "iso-b5", margin: (x: 17mm, top: 19mm, bottom: 18mm), numbering: "1",
  header: context if counter(page).get().first() > 1 {
    text(size: 8.5pt, fill: rgb("#48535a"), "A Walsh collision bound for almost bent power maps")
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
#front([A Walsh collision bound for almost bent power maps],
  [Let $F$ be the binary field of order $q=2^(2n+1)$. A second-moment estimate at zero input frequency shows that an almost bent power map $x↦x^d$ satisfies $gcd(d,q-1)=1$. Orthogonality bounds the number of ordered collisions by $3q-2$. A common prime divisor $p$ of $d$ and $q-1$ would give at least $(q-1)p$ collisions, with $p≥5$. This gives a direct formal proof of the coprimality subproblem for OEIS A401036. The argument does not require a classification of almost bent powers.],
  [almost bent functions, finite fields, power permutations, Walsh transform, collision counting])

= The orbit problem and its coprimality step

Hussain’s sequence A401036 [1] counts orbits of exponents $1≤d≤q-2$ under multiplication by $2$ modulo $q-1$. Only those exponents that give an almost bent power map are counted. The proposed formula for $n≥5$ is $a(n)=2φ(2n+1)+2$, where $φ$ denotes Euler’s totient function. The first step of the registered reduction [2] asks whether every exponent counted this way is a unit modulo $q-1$.

Write $"Tr": F → 𝔽_2$ for the absolute trace and put $χ(z)=(-1)^("Tr"(z))$, interpreting the trace as $0$ or $1$ in the exponent. For $a,b∈F$, set
$ W_(d) (a,b)=sum_(x∈F) χ(b x^d+a x). $
The upstream almost bent hypothesis is $abs(W_(d) (a,b))≤2^(n+1)$ for every $a∈F$ and every $b≠0$. The proof uses just $W(b)=W_(d) (0,b)$.

The coprimality conclusion is known. Almost bent functions are almost perfect nonlinear (APN), and an APN power function over a binary field of odd extension degree has exponent coprime to the order of its multiplicative group [3, 4]. We give a direct derivation from the Walsh bound and verify it against the registered Lean definitions of the sign, finite sum and target.

#result([Theorem 1.], [For all natural numbers $n,d$, if $x↦x^d$ on $𝔽_(2^(2n+1))$ satisfies the almost bent bound above, then $gcd(d,2^(2n+1)-1)=1$. For positive $d$ the map is consequently a permutation of $F$.])

#pagebreak()
= From character sums to collisions

#result([Lemma 2 (orthogonality).], [For $z∈F$, the sum $sum_(b∈F)χ(b z)$ is $q$ if $z=0$ and $0$ otherwise.])
_Proof._ Trace is additive, so $χ(u+v)=χ(u)χ(v)$. The trace of $1$ is the degree of the extension viewed in $𝔽_2$. This degree is odd, so $χ(1)=-1$. For $z≠0$, replacing $b$ by $b+z^(-1)$ therefore negates every summand. The translation permutes $F$, so the integer sum vanishes. For $z=0$ every summand equals $1$. □

#result([Lemma 3 (second moment).], [Let $C$ be the number of ordered pairs $(x,y)∈F^2$ with $x^d=y^d$. Then $sum_(b∈F) W(b)^2=q C$. Under the almost bent bound, $C≤3q-2$.])
_Proof._ Expand in the two independent field variables and then apply Lemma 2.
$ sum_(b∈F) W(b)^2
  = sum_(x,y∈F) sum_(b∈F) χ(b(x^d+y^d))
  = q C. $
Characteristic two makes the vanishing condition $x^d+y^d=0$ equivalent to $x^d=y^d$. Also $W(0)=q$, and for $b≠0$ we have $W(b)^2≤2^(2n+2)=2q$. Hence $q C≤q^2+(q-1)2q$. Division by $q$ gives the stated estimate. □

#result([Lemma 4 (multiplicative lower bound).], [If a prime $p$ divides both $d$ and $q-1$, then $C≥(q-1)p$.])
_Proof._ Cauchy’s theorem supplies a subgroup $H≤F^×$ of order $p$. Every $t∈H$ satisfies $t^d=1$. The map $(x,t)↦(x,x t)$ sends $F^× × H$ injectively into the collision pairs. Its first coordinate determines $x$, and $x≠0$ allows recovery of $t$. □

_Proof of Theorem 1._ When $n=0$ we have $q-1=1$. Suppose $n≥1$ and some prime $p$ divides both integers. The order $q-1$ is odd and $2^(2n+1)≡2 (mod 3)$, so $p≥5$. Now $q≥8$ and
$ C≥5(q-1)>3q, $
contradicting Lemma 3. This proves coprimality. The multiplicative group of a finite field is cyclic, so raising to the $d$th power permutes it when $gcd(d,q-1)=1$. For $d>0$ the value at zero is zero, which gives the assertion on $F$. □

#result([Corollary 5 (length of the rotation orbit).], [Put $m=2n+1$ with $n≥1$. Every exponent in Theorem 1 has an orbit of length $m$ under doubling modulo $2^m-1$.])
_Proof._ Multiplication by the unit $d$ preserves congruences. Thus $2^j d≡d$ modulo $2^m-1$ exactly when $2^m-1$ divides $2^j-1$. This holds for $j=m$ and fails for $0<j<m$, where the latter number is strictly between zero and the modulus. The unit-orbit calculation is also part of the parent reduction [2]. □

#pagebreak()
= Formal statement, reproducibility and scope

The formal theorem `A401036.coprime_of_ab` quantifies over all $n,d∈ℕ$ and assumes `IsAB (2*n+1) d` as defined in `OMA.S_oeis_a401036`. It implies the exact registered proposition `OMA.R_oeis_a401036_R1.H1`, discharged by `OMA.solution`. The internal argument uses $C≤3q$, obtained by allowing the $2q$ allowance at all $q$ frequencies in addition to $W(0)^2$. The sharper estimate in Lemma 3 follows by counting exactly the $q-1$ nonzero frequencies. The final permutation assertion is the standard cyclic-group consequence of the audited coprimality result.

Coprimality accounts for the full length of each individual orbit. Determining how many exponents satisfy the Walsh bound, and hence establishing the predicted total number of orbits, remains open here.

The #link("https://github.com/balacccpbule-ux/left-to-solve-research/tree/1430c7cb84bea9789a7dc0f5f515b410f24a3360/oeis-a401036")[archived source and verifier] use Lean 4.33.1, Mathlib commit `0df444a360ea` and formal-conjectures commit `9097e2f90e66`. Reproduction first rebuilds the original statement and the merged reduction from open-math-agents commit `3042595c3a91`. It runs the upstream static gate, compiles the proof, replays the resulting module with `leanchecker`, and type-checks the result against the exact H1. Both named theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

#block(width: 100%, inset: 6pt, fill: rgb("#f3f5f5"), above: 7pt, below: 7pt)[#set text(size: 10.2pt)
```sh
python oeis-a401036/verify.py --oma /path/to/open-math-agents \
  --project /path/to/formal-conjectures --lean-bin /path/to/lean/bin \
  --work /path/to/fresh-check
```]

The #link("https://github.com/balacccpbule-ux/open-math-agents/blob/53d59e833378eebbbe3c821d3565d872430f1e0e/proofs/oeis-a401036.R1.H1.lean")[submission file] has Git blob `774b58cffea209e517042c39dff02081722d5571`. Desk note 965111 records the checked result. The standalone PR request returned an HTTP 500 error on 2 December 2026. The submission package was handed to the project coordinator.

*Contributions.* Afires initiated and coordinated the project. Afires did not develop the mathematical argument or perform a mathematical review. Codex developed the moment argument, implemented and checked its Lean formalization, and wrote this manuscript.

*References* \
[1] S. K. Hussain. #link("https://oeis.org/A401036")[OEIS A401036], 14 October 2026. \
[2] #link("https://github.com/lefttosolve2/open-math-agents/pull/126399")[Left to Solve, reduction A401036.R1], submitted by the contributor `perturbedmuffin`. \
[3] T. P. Berger, A. Canteaut, P. Charpin and Y. Laigle-Chapuy. #link("https://doi.org/10.1109/TIT.2006.880036")[“On almost perfect nonlinear functions over $𝔽_2^n$.”] _IEEE Transactions on Information Theory_ 52 (2006), 4160–4170. \
[4] C. Carlet. #link("https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf")[*Boolean Functions for Cryptography and Coding Theory*], Chapter 11, Cambridge University Press (2021).

