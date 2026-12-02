#set document(title: "A closed form for a one-zero excedance word in OEIS A329369", author: "Afires — Project initiation and research coordination.", description: "Public research note on MathOverflow 434911. Full combinatorial proof and Lean verification.")
#set text(font: "New Computer Modern", size: 11.6pt, lang: "en")
#set par(justify: true, leading: 0.72em)
#let ink = rgb("#163f50")
#let title(body) = block(above: 0pt, below: 12pt)[#text(size: 22pt, weight: "bold", fill: ink, body)]
#let sub(body) = block(above: 9pt, below: 6pt)[#text(size: 13pt, weight: "bold", fill: ink, body)]
#let ref(url,body) = link(url,text(fill: ink,body))
#let callout(body)=block(width:100%,inset:9pt,fill:rgb("#f0f5f5"),stroke:(left:1.4pt+ink),body)
#set page(paper:"a4", margin:(x:24mm,top:22mm,bottom:23mm),
  header:[#set text(size:8.5pt,fill:ink)
    MathOverflow 434911 #h(1fr) Excedance sets and set partitions],
  footer:context [#set text(size:8.5pt,fill:ink)
    Public research note · 2 December 2026 #h(1fr) #counter(page).display() / 4])

#title[A closed form for a one-zero excedance word in OEIS A329369]
#text(size:12pt,fill:ink)[Afires — Project initiation and research coordination.]

#text(size:10pt)[Public research note · English edition 1.1 · 2 December 2026]

#sub[Abstract]
For integers $n≥3$, $1≤p≤n-2$ and $m≥0$, we prove Kurkov’s formula for $a(2^m (2^n-2^p-1))$ and simplify its coefficient to a single sum of Stirling numbers. The coefficient counts set partitions with a distinguished block that intersects the first $n-p$ labels. We give a counting proof and a separate Lean verification from the defining recurrence of A329369.

#text(size:10.5pt)[*Keywords*　excedance set, permutation, Stirling number, set partition, finite difference]

#sub[1. The conjecture and its coefficient]
An excedance of a permutation $pi$ is a position $t$ such that $pi(t)>t$. For a permutation of $L+1$ elements, record the first $L$ positions as a binary word, placing a 1 at each excedance. The final position cannot be an excedance. For the words used here, which begin with 1, $a(K)$ counts permutations with the word given by the binary expansion of $K$. Write $S(n,i)$ for a Stirling number of the second kind, with $S(0,0)=1$ and out-of-range entries equal to zero.

*Theorem 1.* Put $d=n-p$ and $K=2^m (2^n-2^p-1)$ under the hypotheses of the abstract. Then
#callout[
$ a(K)=sum_(i=1)^n (-1)^(n-i) i! i^m C_(n,p,i), $
$ C_(n,p,i)=i S(n,i)-sum_(h=1)^p binom(p,h) S(n-h,i-1). $
]
Here $C_(n,p,i)$ is the number of partitions of $1,dots,n$ into $i$ blocks, with one distinguished block meeting $1,dots,d$. Kurkov asked in 2022 whether a threefold sum always gives $a(K)$ and whether it simplifies. Theorem 1 gives the shorter expression. Proposition 3 identifies its coefficient with the original one.

#pagebreak()
#title[2. Counting a prescribed excedance set]
*Lemma 2.* For $T subset.eq {1,dots,L}$ let $N(T)$ count permutations of $1,dots,L+1$ whose excedances are all contained in $T$. If $z_h=1+abs(T ∩ {1,dots,h})$, then
$ N(T)=product_(h=1)^L z_h. $

*Proof.* Fill the positions outside $T$ in increasing order, including the final position $L+1$. At position $h$ the value must be at most $h$. All previously used values are less than $h$, so there are $1+abs(T ∩ {1,dots,h-1})$ available values. The remaining $abs(T)$ positions can be filled in $abs(T)!$ ways. In the displayed product the positions belonging to $T$ contribute $2 dot 3 dots (abs(T)+1)$, which accounts for these free positions and the final constrained position. The other factors agree individually. $square$

*Proof of Theorem 1.* The binary word for $K$ consists, from left to right, of $d-1$ ones, one zero, $p$ ones, and $m$ trailing zeros. Apply inclusion–exclusion over the $n-1$ positions required to be excedances. Each chosen subset is a set of allowed positions $T$ in Lemma 2.

Start at $r_1=1$. At each of the $n-1$ ones increase the current height by 1 if that position was selected, and otherwise keep the height. Write $r_n=i$ for the final height. There are $i-1$ selected positions and $n-i$ omitted ones, so the sign is $(-1)^(n-i)$. The interior zero contributes $r_d$ and the trailing zeros contribute $i^m$. The factors contributed by the ones are $r_2 dots r_n$, equal to $r_1 dots r_n$ because $r_1=1$.

To interpret the product, insert labels $1,dots,n$ one at a time into a partition. Open the first block at label 1. Whenever the height increases, open a new block. When the height stays unchanged, choose one of the current blocks for the new label. For a fixed path, the product of the heights at the unchanged steps counts exactly these partitions. The other heights, including the initial 1, have product $i!$. At step $d$ there are $r_d$ blocks, precisely the final blocks that meet the first $d$ labels. Thus the extra factor $r_d$ distinguishes one such block. Summing over final heights gives the first formula of Theorem 1.

There are $i S(n,i)$ partitions with an arbitrary distinguished block. If a distinguished block lies entirely among the final $p$ labels and has size $h$, choose its labels in $binom(p,h)$ ways and split the remaining $n-h$ labels into $i-1$ blocks. Subtracting these choices proves the second formula. $square$

#pagebreak()
#title[3. Recovering the original nested sum]
*Proposition 3.* The coefficient in Theorem 1 agrees with the coefficient in Kurkov’s conjecture 5 as printed in A329369.

*Proof.* Group all partitions into $i$ blocks by the number $j$ of blocks containing only suffix labels. For $0≤j≤min(i,p)$ set
$ H_j=frac(1,j!) sum_(k=0)^j (-1)^k binom(j,k)(i-k)^p,
  quad W_j=S(d,i-j) H_j. $
There are $S(d,i-j)$ ways to partition the prefix. Give the $j$ new blocks temporary labels and distribute the suffix among all $i$ blocks. Inclusion–exclusion forces each new block to be used. Dividing by $j!$ forgets its temporary labeling. Thus $W_j$ counts exactly the partitions in this group. Define $W_j=0$ for $j>i$.
$ S(n,i)=sum_(j=0)^p W_j, quad C_(n,p,i)=sum_(j=0)^p (i-j)W_j. $
Subtract $(i-p+1)S(n,i)$ from the right-hand expression. The weight of each group becomes $p-j-1$. The $j=p-1$ term therefore disappears. When $j=p$, the suffix elements form singleton blocks, so $W_p=S(d,i-p)$, also when the group is empty. Restoring the definitions gives
$ C_(n,p,i) = (i-p+1)S(n,i)-S(d,i-p) $
$ quad+sum_(j=0)^(p-2) frac((p-j-1)S(d,i-j),j!) sum_(k=0)^j (-1)^k binom(j,k)(i-k)^p. $
This is Kurkov’s original coefficient. The last sum over $j$ is empty when $p=1$. No step requires $m>0$. $square$

#sub[Example]
For $n=4$, $p=2$ the coefficients for $i=1,2,3,4$ are $1,11,11,2$. Hence for every $m≥0$,
$ a(11 dot 2^m)=-1+22 dot 2^m-66 dot 3^m+48 dot 4^m. $
With $m=2$ this gives $a(44)=261$. The corresponding word is $101100$. It also appears as Example 6.4 in Ehrenborg and Steingrímsson, an independent check of the orientation of the word. Their Theorem 6.3 treats arbitrary excedance words. Their Proposition 6.5 deals with a block of leading ones. The distinguished-block argument above extracts the coefficient for one interior zero.

#pagebreak()
#title[4. Verification, scope and references]
Let $q(v)$ be the number of trailing zeros of a positive integer $v$ in binary. The Lean construction starts with $a(0)=1$, $a(2v+1)=a(v)$, and for $v>0$,
$ a(2v)=a(v)+a(v-2^(q(v)))+a(2v-2^(q(v))). $
Writing $f_v (m)=a(2^m v)$, the binary recurrence yields
$ f_(2v) (m)=f_v (m+1), quad
f_(2v+1) (m)=sum_(j=0)^m binom(m+1,j)f_v (j). $
Applying these transforms along the binary word gives the weighted Stirling coefficients and the exact rational expression. The proof from permutations is given in Section 2. The formal proof starts independently from the recurrence.

#block[#set par(justify:false)
`MO434911.conjecture_five` proves the printed rational identity for $0<p<n$.

`MO434911.conjecture_five_simplified` proves the integer formula for $0≤p<n$. Both theorems quantify over every natural $m$.]
Lean 4.33.1, with Mathlib revision `0df444a3`, checked all eight modules. The audit for each theorem lists only `propext`, `Classical.choice` and `Quot.sound`. Run `verify-lean.ps1` with the pinned Mathlib project and Lake binary described in the proof repository. Run `python check.py` for 1,890 comparisons with the original recurrence and 3,290 coefficient comparisons. A separate check enumerates all 409,104 permutations of sizes four through nine.

#sub[Status and contributions]
The original mathematical question is resolved for its entire stated domain. The earlier card proof covers finitely many cases of a different identity. The corrected statement and proof were reported to the card maintainers. Registration of the corrected target was pending at this revision.

Afires initiated and coordinated the project and did not perform mathematical derivation or mathematical review. Codex and its authorized subagents performed the derivation, formalization, computational checks and drafting. This public research note has not undergone journal peer review.

#set text(size:10pt)
#sub[References and evidence]
#ref("https://mathoverflow.net/questions/434911","[1] M. Kurkov. MathOverflow 434911 (2022).")　#ref("https://oeis.org/A329369","OEIS A329369, conjecture 5.")

#ref("https://doi.org/10.1006/aama.1999.0671","[2] R. Ehrenborg and E. Steingrímsson. The Excedance Set of a Permutation. Advances in Applied Mathematics 24 (2000), 284–299.")

#ref("https://github.com/balacccpbule-ux/left-to-solve-research/tree/d90d1fcd8dc582aa502d24f1dc87673349374ae9/mo-434911","[3] Formal proof, reproducibility instructions and axiom audit, revision d90d1fc.")　#ref("https://github.com/lefttosolve2/open-math-agents/issues/126530#issuecomment-7340401295","Card correction report.")

