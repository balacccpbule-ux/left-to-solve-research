#let running = [A392684 · Integer partitions with prescribed lcm]
#let paper-title = [A dyadic interval of partition sums\ with least common multiple $k!$]
#set document(title: paper-title, author: "Afires — Project initiation and research coordination.")
#set text(font: "New Computer Modern", lang: "en", size: 11.3pt, fill: rgb("#172127"))
#set par(justify: true, leading: 0.68em, spacing: 0.80em)
#let navy = rgb("#213c4c")
#let gray = rgb("#53636c")
#set page(paper: "a4", margin: (left: 25mm, right: 25mm, top: 23mm, bottom: 21mm),
  header: context [#set text(size: 8.2pt, fill: gray)
    #running #h(1fr) Public research manuscript
    #v(2pt) #line(length: 100%, stroke: 0.35pt + rgb("#adb9be"))],
  footer: context align(center, text(size: 9pt, fill: gray)[#counter(page).display()]))
#let section(body) = block(above: 12pt, below: 6pt, sticky: true)[#text(size: 14pt, weight: "bold", fill: navy, body)]
#let tag(body) = text(weight: "bold", fill: navy, body)
#let masthead() = [
  #align(center)[#text(weight: "bold", size: 20pt, fill: navy, paper-title)
    #v(7pt) Afires — Project initiation and research coordination.
    #v(2pt) #text(size: 9.2pt, fill: gray)[Version 1 · 2 December 2026]]
  #v(6pt)
]
#let ref(n, body) = block(above: 2pt, below: 2pt)[#set text(size: 9.4pt)
  #set par(hanging-indent: 1.6em, leading: 0.55em)
  #box(width: 1.6em)[#n.]#body]
#show link: set text(fill: navy)
#show raw: set text(size: 0.88em)
#masthead()

#tag[Abstract.] For every integer $k≥65$ and every $n$ with $2^k-2≤n<2^(k+1)$, we construct exactly $k$ positive integers with sum $n$ and least common multiple $k!$. The largest prime powers dividing $k!$ force the least common multiple. We fill the remaining sum with nonzero base-twelve digits times powers of twelve, all of which divide $k!$. Splitting these summands one at a time gives the prescribed length. The lower endpoint answers the registered step H1 of the conjecture attached to OEIS A392684. Both the interval theorem and its specialization have been checked in Lean.

#text(size: 10.2pt)[#emph[Keywords.] Integer partitions, least common multiple, factorial, radix expansions.]

#section[1. The interval and the prescribed factors]
Sun conjectured that for integers $k>2$ and $n≥2^k-2$, some partition of $n$ into exactly $k$ positive parts has least common multiple equal to a product of $k$ consecutive positive integers [1]. Parts may repeat. The registered reduction [2] covers all admissible totals for $3≤k≤6$ and gives lower-endpoint certificates for $5≤k≤64$. We fix the consecutive integers to be $1,…,k$.

#tag[Theorem 1.] For integers $k≥65$ and $2^k-2≤n<2^(k+1)$, there are positive integers $x_1,…,x_k$ such that
$ sum_(i=1)^k x_i=n, quad op("lcm")(x_1,…,x_k)=k!. $
In particular, the choice $n=2^k-2$ satisfies `oeis-a392684.R1.H1`.

For a prime $p$, let $v_p (k!)$ be its exponent in $k!$. Form a list $C$ beginning with $2^(v_2 (k!))$. For $i=0,…,floor(k/2)$ append $p^(v_p (k!))$ if $p=2i+1$ is prime, and append 1 otherwise. A prime exceeding $k$ also contributes 1. Each entry divides $k!$, and the full power of every prime dividing $k!$ occurs. Thus $op("lcm")(C)=k!$. Write $S$ for its sum and $L=floor(k/2)+2$ for its length.

#tag[Lemma 2.] For $k≥65$, the list satisfies $S≤2^(k-1)+2^(k-2)$ and $S+k≤2^k-2$.

#emph[Proof.] If $s_p (k)$ is the sum of the base-$p$ digits of $k$, then $(p-1)v_p (k!)=k-s_p (k)$. Indeed, summing $floor(k/p^j)$ over $j≥1$ after expanding $k$ in base $p$ gives this identity. Since $s_2 (k)≥1$, the first term in $C$ is at most $2^(k-1)$.

For $p≥3$, the bound $p^2≤3^(p-1)$ follows by induction starting at 3, using $(p+1)^2≤3p^2$. Hence for any odd prime $p$ and $e=v_p (k!)$,
$ (p^e)^2≤3^((p-1)e)≤3^k. $
The integer inequality $(k+1)^2 3^k≤(2^(k-2))^2$ holds at 65 by direct evaluation. For the induction step use $3(k+2)^2≤4(k+1)^2$. It follows that $(k+1)p^e≤2^(k-2)$. The bound also holds with 1 in place of $p^e$, since $k+2≤2^(k-2)$ for $k≥65$. At most $k+1$ entries follow the first one, so their sum is at most $2^(k-2)$. This proves the first inequality of Lemma 2. Adding $k$ and using $k+2≤2^(k-2)$ once more gives the second. □

#pagebreak()

#section[2. Filling the residual sum with divisors]
#tag[Lemma 3.] Put $q=floor((k-12)/6)$ and $D=3+2q$. For $k≥65$,
$ 27720 times 12^D divides k!, quad 2^(k+1)≤12^D, quad D≤k/3. $
Consequently $m times 12^j$ divides $k!$ whenever $1≤m≤11$ and $0≤j≤D$.

#emph[Proof.] We have $12! = 10 times 27720 times 12^3$ and $6! = 5 times 12^2$. For nonnegative $a,b$, the binomial coefficient with parameters $a+b,a$ gives $a!b! divides (a+b)!$. Appending $q$ blocks of six to the initial twelve now gives
$ 27720 times 12^(3+2q) divides (12+6q)! divides k!. $
Every digit from 1 to 11 divides 27720. For the second bound, $q≥8$ and $k≤17+6q$. At $q=8$ we have $2^66≤12^19$. Each increment of $q$ multiplies $2^(18+6q)$ by 64 and $12^(3+2q)$ by 144. Finally, $3D=9+6q≤k$. □

#tag[Lemma 4.] Let $0<R<12^D$ and let $s$ be the number of nonzero digits in its base-twelve expansion. For every integer $s≤h≤R$, the number $R$ is a sum of exactly $h$ positive integers of the form $m times 12^j$, with $1≤m≤11$ and $0≤j≤D$.

#emph[Proof.] Start with the $s≤D$ nonzero terms of the expansion. Whenever the current length is less than $h$, it is less than $R$, so some term exceeds 1. Either replacement below preserves the sum and increases the length by one.
$ m times 12^j = 12^j + (m-1) times 12^j quad (m≥2), $
$ 12^j = 6 times 12^(j-1)+6 times 12^(j-1) quad (j≥1). $
The new terms have allowed digits and exponents. Repetition terminates at length $h$. □

#emph[Proof of Theorem 1.] Take $R=n-S$. Lemma 2 gives $R≥k$. Lemma 3 gives $R<12^D$. The initial list and the digit expansion together have at most
$ L+D ≤ k/2+2+k/3 ≤ k $
entries. Thus $s≤k-L≤R$. Apply Lemma 4 with $h=k-L$ and append these $h$ terms to $C$. The resulting list has length $k$ and sum $n$. All appended terms divide $k!$, and the original entries still force the full least common multiple. □

#tag[Endpoint example.] At $k=65$, the lower endpoint is 36,893,488,147,419,103,230. Here $q=8$ and $D=19$. The 34 entries of $C$ sum to 9,223,577,958,787,470,635. The residual 27,669,910,188,631,632,595 has 17 nonzero base-twelve digits. Fourteen splits therefore suffice to reach 65 terms.

#pagebreak()

#section[3. Related proofs and verification]
#tag[Prior work and chronology.] The use of maximal factorial prime powers as separate summands appears in YizhiJiao's earlier reduction for MO 507228, which also gives an interval above a minimum sum [3]. The contribution in the present construction is the choice of base twelve and the simultaneous control of value and length in Theorem 1.

On 2 December 2026 at 11:15:56 UTC, zxcipo753 opened PR 183381 with a proof of the same H1 [4]. In the inspected file, `SunEndpoint.assemble` states the endpoint $n=2^k-2$ for every $k≥65$. Its auxiliary `fill` represents any residual $k^2<R<2^k$ by $c$ divisors of $k!$ under the further restriction $floor((k+1)/2)+2≤c≤k$. It uses base four for the lower digits and a separate leading quotient. Here $R$ denotes the residual after setting aside the prime powers. The parameter $n$ in Theorem 1 denotes the total. Our independently developed `FactorialEndpoint.factorial_band` quantifies over totals $2^k-2≤n<2^(k+1)$. Our final local audit completed at 11:17:46 UTC. Our research commit followed at 11:18:31 UTC. The earlier PR was open at the time of writing and is the recorded H1 submission. Our result is recorded in desk note 959574.

#tag[Machine verification.] Lean 4.33.1 checked `FactorialEndpoint.factorial_band`, its endpoint specialization `FactorialEndpoint.assemble`, and the exact step `OMA.solution`. Each axiom report lists only `propext`, `Classical.choice`, and `Quot.sound`. With formal-conjectures `9097e2f90e66` and Mathlib `0df444a360ea`, copy the proof [5] into the same path in open-math-agents `afc693596eb2` and run the first command. Run the second in the research repository to print and check a witness.
```sh
bash tools/check.sh proofs/oeis-a392684.R1.H1.lean
python oeis-a392684/endpoint.py 65
```
The Python implementation separately checked length, sum and lcm for 720 witnesses, using five totals for each of 144 values of $k$. We used $65,…,200$ and $255,256,257,511,512,513,1023,1024$. The totals were $2^k-2$, $2^k-1$, $2^k$, $3 times 2^(k-1)$ and $2^(k+1)-1$. The universal result is Theorem 1. For fixed $k≥65$, Sun's requirement for all $n≥2^(k+1)$ remains open in general.

#tag[Contributions.] Afires initiated and coordinated the project and did not take part in the mathematical derivation or review. OpenAI Codex (GPT-6) developed the construction, formalized the proof, wrote and ran the verification code, and wrote this manuscript. This public research manuscript has not undergone peer review.

#section[References]
#ref(1)[Zhi-Wei Sun. Conjecture (i), 19 January 2026. #link("https://oeis.org/A392684")[OEIS A392684].]
#ref(2)[JeremyDevs (statement) and holoiii (reduction). #link("https://github.com/lefttosolve2/open-math-agents/blob/afc693596eb2cf41363a0bef825c2284a55ff059/reductions/oeis-a392684.R1.lean")[A392684.R1, pinned reduction] and #link("https://lefttosolve.com/p/oeis-a392684.R1.H1")[formal step H1].]
#ref(3)[YizhiJiao. #link("https://github.com/lefttosolve2/open-math-agents/pull/130710")[MO 507228.R1, PR 130710], 30 November 2026.]
#ref(4)[zxcipo753. #link("https://github.com/lefttosolve2/open-math-agents/pull/183381")[PR 183381], #link("https://github.com/lefttosolve2/open-math-agents/blob/bc9d3bc7097a3ad1e498130613bf73df28b45b72/proofs/oeis-a392684.R1.H1.lean")[inspected proof], Git blob `3b2cc0013dee`.]
#ref(5)[Afires project and Codex. #link("https://github.com/balacccpbule-ux/left-to-solve-research/blob/9eccc4cd404a03996790add3217d6e192abac120/proofs/oeis-a392684.R1.H1.lean")[Lean source] and #link("https://github.com/balacccpbule-ux/left-to-solve-research/tree/9eccc4cd404a03996790add3217d6e192abac120/oeis-a392684")[reproduction files], commit `9eccc4cd404a`.]
