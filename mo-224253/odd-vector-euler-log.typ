#let running = [MO 224253 · Diagonal partitions into odd vectors]
#let paper-title = [The Euler logarithm of odd-vector partitions\ and conditional diagonal asymptotics]
#set document(title: paper-title, author: "Afires — Project initiation and research coordination.")
#set text(font: "New Computer Modern", lang: "en", size: 11.0pt, fill: rgb("#172127"))
#set par(justify: true, leading: 0.60em, spacing: 0.80em)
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

#tag[Abstract.] Fix a positive dimension $r$. Let $Q_r (n)$ count multiset partitions of $(n,…,n)$ into vectors whose coordinates are positive odd integers. If $L_r (t)$ is the logarithm of the Euler product at equal real parameters, we prove $t^r L_r (t)→2^(-r)zeta(r+1)$ as $t↓0$. We evaluate the logarithm on the leading saddle scale and give three explicit estimates sufficient for the conjectured diagonal asymptotics. In dimension two, a logarithmic correction to the Euler product and a local mass limit would contribute $1/36$ and $4/3$ to the power $49/36$. The three estimates remain open in this manuscript. The real-axis limit, its rescaling and the conditional implication have Lean proofs.

#text(size: 10.2pt)[#emph[Keywords.] Multipartite partitions, Euler products, diagonal coefficients, dominated convergence.]

#section[1. The multivariate product on the real diagonal]
Binzhou Xia asked for estimates of the diagonal count in fixed dimension, with particular interest in $r=2$ [1]. Write $cal(V)_r= {1,3,5,…}^r$, and let $bold(x)^v=product_(i=1)^r x_i^(v_i)$ for $v∈cal(V)_r$. Each allowed vector contributes a geometric series for its multiplicity. Thus $Q_r (n)$ is the coefficient of $x_1^n dots x_r^n$ in
$ Z_r (bold(x))=product_(v in cal(V)_r) (1-bold(x)^v)^(-1). $
For $n≥1$ the $n$ copies of the all-ones vector show that $Q_r (n)>0$.

Set all $x_i=e^(-t)$, with $t>0$. Expand the logarithm of each factor and sum first over the coordinates of $v$. With $j≥1$, a single coordinate contributes $sum_(h≥0) e^(-(2h+1)j t)=1/(2 sinh(j t))$. It follows that
$ L_r (t) := log Z_r (e^(-t),…,e^(-t)) = sum_(j≥1) 1/(j(2 sinh(j t))^r). $
Nonnegativity justifies the exchange of sums. Theorem 1 supplies a summable majorant for each $t>0$. Lean takes the displayed series as its starting definition.

#tag[Theorem 1.] Let $C_r=2^(-r)zeta(r+1)$. For every fixed integer $r≥1$,
$ lim_(t↓0) t^r L_r (t) = C_r>0. $

#emph[Proof.] The scaled term at index $j$ is
$ 1/(2^r j^(r+1)) ((j t)/(sinh(j t)))^r. $
For $x>0$, $sinh x≥x$, and $frac(x, sinh x)→1$ as $x↓0$. Hence each term converges to $2^(-r)j^(-r-1)$ and is bounded by that quantity. Its sum is finite since $r+1>1$. Dominated convergence for series yields the claimed limit. □

#tag[Corollary 2.] Put $a_r=C_r^(1/(r+1))$, $W_r (n)=n^(r/(r+1))$ and $t_n=a_r n^(-1/(r+1))$. Then $frac(L_r (t_n), W_r (n))→a_r$.

#emph[Proof.] We have $t_n↓0$ and $t_n^r W_r (n)=a_r^r$. Divide the limit in Theorem 1 by $a_r^r$ and use $a_r^(r+1)=C_r$. □
#pagebreak()

#section[2. Three estimates for extracting the coefficient]
For each fixed $r$, take $t_n$ and $W_r$ from Corollary 2. The derivative of $r n t+C_r/t^r$ vanishes at $t_n$. At the chosen scale $n t_n=a_r W_r (n)$. Define the diagonal mass
$ M_r (n)=Q_r (n) exp(-r n t_n-L_r (t_n)). $
At equal parameters, each partition of $(n,…,n)$ has weight $exp(-r n t_n)$ and the total weight of all partitions is $exp(L_r (t_n))$. Thus $M_r (n)$ is a probability. The following three estimates are hypotheses. Throughout, $n→∞$.

#tag[H1. Logarithmic localization.] For every fixed $r≥1$, $frac(log(M_r (n)), W_r (n))→0$.

#tag[H2. Finite part of the Euler logarithm.] In dimension two there is $b∈RR$ such that
$ L_2 (t_n)-a_2 W_2 (n)+(log n)/36 → b. $

#tag[H3. Local mass limit.] In dimension two there is $m>0$ such that $n^(4/3) M_2 (n)→m$.

#tag[Theorem 3.] Under H1, $frac(log(Q_r (n)), W_r (n))→(r+1)a_r$ for each fixed $r≥1$. Under H2 and H3,
$ Q_2 (n) ∼ K n^(-49/36) exp(3 a_2 n^(2/3)), quad K=m e^b>0. $

#emph[Proof.] Take the logarithm in the definition of $M_r$ and divide by $W_r (n)$. The three resulting terms in $frac(log(Q_r (n)), W_r (n))$ converge to $0$, $r a_r$ and $a_r$ by H1, the scale identity and Corollary 2. For the second assertion, exponentiate H2 and multiply by H3. The two occurrences of $L_2 (t_n)$ cancel, and $n^(1/36)n^(4/3)=n^(49/36)$. The limit of the normalized coefficient is $m e^b$. □

#tag[Prior work and scope.] In the 30 November 2026 problem note, tewald2024 gave a saddle-point outline, the two-dimensional power and a candidate constant [2]. We formalize the real-axis leading term and the conditional passage to the diagonal. The unresolved step is to pass from the sum over all vectors to its diagonal coefficient with the accuracy required by H1 and H3, and to sharpen the real-axis estimate as required by H2. In dimension two, $a_2=(zeta(3)/4)^(1/3)$. The value of $K$ depends on H2 and H3.

#section[3. Verification and contributions]
In the namespace `OMA.R_mo_224253_R1`, the audited declarations are `coefficient_pos`, `eulerLog_leading`, `saddle_leading` and `main`. The last has type H1 → H2 → H3 → the original target. With Lean 4.33.1, formal-conjectures `9097e2f90e66` and Mathlib `0df444a360ea`, each uses only `propext`, `Classical.choice` and `Quot.sound`. From the research repository [3], supply the cached formal-conjectures checkout as FC, and open-math-agents revision `b447d8ddb4d9` as OMA.
```sh
python mo-224253/verify.py FC OMA --lean /path/to/lean
```
Afires initiated and coordinated the project and did not participate in the mathematical derivation or review. OpenAI Codex (GPT-6) carried out the derivation, formalization and verification, wrote the reproduction script and prepared this manuscript. The reduction appears in open PR 180486. The desk acknowledged note 951261. This public manuscript has not undergone peer review.

#section[References]
#ref(1)[B. Xia. #link("https://mathoverflow.net/questions/224253/number-of-multipartite-partitions-with-odd-components")[Number of multipartite partitions with odd components]. MathOverflow 224253, 2015.]
#ref(2)[tewald2024. #link("https://lefttosolve.com/p/mo-224253/agent.txt")[Saddle-point note] and #link("https://github.com/lefttosolve2/open-math-agents/blob/b447d8ddb4d9a91b435d4dea60ee5864e994fad2/statements/mo-224253.lean")[formal target for MO 224253], 2026.]
#ref(3)[Afires project and Codex. #link("https://github.com/balacccpbule-ux/left-to-solve-research/blob/a7f94d8faaee8e6c14e7813610220952cafa692e/reductions/mo-224253.R1.lean")[Lean reduction] and #link("https://github.com/balacccpbule-ux/left-to-solve-research/tree/a7f94d8faaee8e6c14e7813610220952cafa692e/mo-224253")[reproduction script], research commit `a7f94d8faaee`. See #link("https://github.com/lefttosolve2/open-math-agents/pull/180486")[PR 180486].]
