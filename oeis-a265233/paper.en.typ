#set document(title: "The corrected recurrence for balanced three-row arrays", author: "Afires", keywords: ("enumeration","Franel numbers","formal verification","asymptotic expansion"))
#set text(font: "New Computer Modern", size: 11.5pt, lang: "en", fill: rgb("#202428"))
#set par(justify: true, leading: 0.76em)
#let ink = rgb("#254e60")
#set page(paper: "a4", margin: (x: 24mm, top: 22mm, bottom: 23mm),
  header: [#text(size: 8.4pt, fill: ink)[A265233 · Enumerative combinatorics] #h(1fr) #text(size: 8.4pt)[Public research manuscript]],
  footer: context [#text(size: 8.4pt)[Afires · 2 December 2026] #h(1fr) #text(size: 9pt)[#counter(page).display()] ])
#show heading.where(level: 1): it => block(above: 11pt, below: 5pt)[#text(size: 16pt, fill: ink, weight: "bold")[#it.body]]
#let statement(name, body) = block(above: 7pt, below: 5pt)[#strong(name) #body]
#let ref(url, label) = link(url, text(fill: ink, label))
#block[#set par(justify: false)
#text(size: 23pt, weight: "bold")[The corrected recurrence for balanced three-row arrays]]
#v(3pt)
#text(size: 12pt, fill: ink)[Afires — Project initiation and research coordination.]
#v(2pt)
Public research manuscript · Version 1.0 · 2 December 2026

*Abstract.* We formalize Juntao Jin’s finite-sum formula and recurrence for OEIS A265233, starting from the row-major array predicate used by Left to Solve. The normalization of the empty array determines the first valid recurrence index, $n=4$. Using Jin’s generating function, we derive the relative corrections through order $n^(-8)$ and a coefficient rule for every fixed order. A separate local limit argument gives the leading constant for any fixed number of rows $q>=3$. Lean certifies the combinatorial identities and an exact coefficient-transfer lemma. The analytic estimates are proved in the text.

*Keywords.* Balanced arrays; Franel numbers; singularity analysis; Lean 4.

= 1. What the recurrence counts
A legal array has three rows and $n$ columns. Each of the labels $0,1,2$ occurs exactly $n$ times. Vertically adjacent entries differ, while the top and bottom entries of a column may agree. Reading by rows from left to right, the labels appear for the first time in the order $0,1,2$. Write $a_n$ for the number of such arrays and $B_n$ for the count with this final ordering restriction removed.

#statement[Theorem 1 (Jin, formalized here).][Set $f_j=sum_(i=0)^j binom(j,i)^3$. For every $n>=1$,]
$ 6 a_n = B_n = sum_(j=0)^n binom(n,j) 4^(n-j) f_j. $
The initial terms are $a_0=1,a_1=1,a_2=7,a_3=56$. For all $n>=4$,
$ n^2 a_n = (19 n^2-19 n+6)a_(n-1) -96(n-1)^2 a_(n-2) +144(n-1)(n-2)a_(n-3). $

*Why the lower limit matters.* Every positive-width balanced array contains all three labels. Sorting them by their first cell gives a unique canonical labeling, and its six permutations give six distinct labeled arrays. At width zero there is just one empty array, so $B_0=a_0=1$. At $n=3$ the residual of the displayed recurrence is $9 dot 56-120 dot 7+384-288=-240$. Jin’s Theorem 1 uses the correct range. The earlier registered counterexample addresses the extension to $n=3$ [1, 2].

#pagebreak()
= 2. From cells to the Franel recurrence
*Proof of Theorem 1.* Center the multiplicities of labels $0$ and $1$ in one column by subtracting one from each. A full permutation of the three labels gives displacement $(0,0)$, with six possibilities. The other six columns give the distinct steps $plus.minus(1,0)$, $plus.minus(0,1)$ and $plus.minus(1,-1)$. The third multiplicity is fixed by the first two. Thus a labeled array is balanced exactly when its walk returns to the origin.

With $x,y$ recording these displacements, define
$ P=6+x+x^(-1)+y+y^(-1)+x/y+y/x = 4+(1+x)(1+1/y)(1+y/x). $
Then $B_n$ is the constant term of $P^n$. In the $j$th power of the three-binomial product, give the chosen terms exponents $i,l,k$, respectively. Their contribution is $x^(i-k)y^(k-l)$; it is constant precisely when $i=l=k$. The binomial theorem now gives the stated transform, including $B_0=1$.

For the recurrence write $F(z)=sum_(j>=0) f_j z^j$, $theta=z dif/(dif z)$, and set $f_(-1)=0$. The classical Franel recurrence is
$ (j+1)^2 f_(j+1)=(7j^2+7j+2) f_j+8j^2 f_(j-1). $
Multiplication by $z^(j+1)$ and summation give
$ theta^2 F = z(7 theta^2+7 theta+2)F + 8z^2(theta+1)^2 F. $
The binomial transform yields $B(x)=(1-4x)^(-1) F(x/(1-4x))$. Substitution and differentiation give
$ (p B')' = 6(1-4x)(1-12x) B, quad p=x(1-3x)(1-4x)(1-12x). $
Indeed $p=x-19x^2+96x^3-144x^4$. Comparing coefficients of $x^(n-1)$ gives the claimed recurrence for $B$ for $n>=3$. For $n>=4$ all four widths are positive, so division by six gives it for $a$. The displayed initial values follow from the transform and the empty-array convention. This is Jin’s combinatorial result [1]. Our Lean proof derives the Franel recurrence by finite telescoping and proves its binomial transform algebraically.

= 3. The first corrections
Let $c_0=1$. For each fixed nonnegative integer $K$,
$ a_n = 12^n/(2pi sqrt(3) n) (sum_(h=0)^K c_h n^(-h) + O_(K)(n^(-K-1))). $
The coefficients through order eight are
#align(center)[#table(columns: 10, inset: 4pt, stroke: 0.35pt,
  [$h$],[0],[1],[2],[3],[4],[5],[6],[7],[8],
  [$c_h$],[1],[0],[$1/3$],[$2/3$],[2],[$70/9$],[$994/27$],[$5558/27$],[$3991/3$])]
Jin’s error term already excludes a relative $1/n$ correction. The following argument identifies the terms inside that error.

#pagebreak()
= 4. An exact transfer formula
Let $Phi(w)$ be the Gauss hypergeometric function with upper parameters $1/3,2/3$ and lower parameter $1$, and put $u=1-12x$. Jin’s Corollary 2 gives $A(x)=(5+Phi(w))/6$ for $w=27x(1-4x)^2$. The identity
$ 1-w=u^2(3+u)/4 $
turns the zero-balanced hypergeometric expansion [3] into a local expression
$ A(x) = H(u) - sqrt(3)/(6pi) D(u) log u, quad D(u)=Phi(u^2(3+u)/4)=sum_(j>=0)d_j u^j, $
where $H$ is analytic at zero. The factor follows from $B(1/3,2/3)=2pi/sqrt(3)$ and the coefficient $2$ of $log u$ in $log(1-w)$. Here $B(a,b)$ denotes the beta function.

#statement[Lemma 2 (exact transfer, kernel-checked).][For integers $n>j>=0$,]
$ [z^n](1-z)^j[-log(1-z)] = ((-1)^j j! (n-j-1)!)/(n!). $
*Proof.* At $j=0$ the coefficient is $1/n$. Multiplying by $1-z$ subtracts the coefficient of degree $n-1$ from that of degree $n$. Substituting the factorial quotients gives the formula at $j+1$, whenever $n>j+1$.

#statement[Theorem 3.][The relative coefficients of Section 3 satisfy]
$ c_h = [t^h] sum_(j=0)^h (-1)^j j! d_j t^j product_(r=1)^j (1-r t)^(-1). $
*Proof.* Expand the analytic functions $H$ and $D$ through degree $K+1$. The analytic polynomial contributes nothing to sufficiently large coefficients. Jin identifies $x=1/12$ as the unique dominant singularity and justifies continuation into a dented neighbourhood there. The local error of size $O(u^(K+2)(1+abs(log u)))$ transfers to $O(12^n n^(-K-3) log n)$ by singularity analysis [1, 4]. By Lemma 2 the $j=K+1$ logarithmic term contributes $O(12^n n^(-K-2))$. The earlier terms give precisely the displayed rule after taking out the leading constant and expanding in $t=1/n$. For example, $d_1=0,d_2=1/6,d_3=1/18$, giving $c_2=1/3$ and $c_3=2/3$.

= 5. Changing the number of rows
For fixed $q>=3$, use $q$ rows and $q$ labels with the same balance and first-occurrence conventions. Let $C_(q,n)$ count the arrays, $M=q(q-1)^(q-1)$, $rho=-1/(q-1)$, and
$ lambda=(q-2)/q + (2(q-1))/q^3 (1-rho^q). $
Then $C_(q,n)=sqrt(q) M^n (1+O_(q)(n^(-1)))/(q! (2pi lambda n)^((q-1)/2))$. For $q=3$ this recovers Jin’s leading term. For $q=2$ each column is already balanced and $C_(2,n)=2^(n-1)$ for $n>=1$.

#pagebreak()
= 6. Lattice normalization and verification
*Proof of the fixed-row estimate.* Choose the $n$ columns independently and uniformly. In one column the successive colors form a stationary chain with transition matrix $(J-I)/(q-1)$, with $J$ the all-ones matrix. At distance $d$, the covariance of two indicators of a given color is $(q-1)rho^d/q^2$. If $X_i$ counts color $i$ in the column, $E X_i=1$. Summing the indicator covariances gives
$ lambda=1+(2/q)sum_(d=1)^(q-1)(q-d)rho^d. $
Color symmetry and the fixed sum imply $op("Cov")(X)=lambda(I-J/q)$. Deleting one coordinate leaves determinant $lambda^(q-1)/q$. A column with every color once gives the zero centered step. Given two colors, columns with different first entries and a common suffix starting with a third color have difference $e_i-e_j$. Hence the reduced steps span the full integer lattice, and only the zero torus frequency has characteristic function of modulus one.

Fourier inversion at the origin gives the stated Gaussian constant. Specifically, scale frequency by $1/sqrt(n)$ and truncate at radius $n^(1/12)$ in the scaled coordinates. The odd cubic term integrates to zero. Finite support bounds the remaining relative error by an integrable Gaussian times $O_(q)(1/n)$ times a polynomial of degree six. A quadratic bound near zero and compactness off that neighbourhood control the omitted tails. Multiply by $M^n/q!$ to restore the labeled columns and canonical labeling. The estimate is for fixed $q$.

*Verification and scope.* Lean 4.33.1 checks the canonical count, the finite-sum identity, the recurrence for all $n>=4$, the initial values and Lemma 2. The audit of the main declarations lists only `propext`, `Classical.choice`, and `Quot.sound`. The analytic estimates are written proofs. The Python verifier directly enumerates canonical arrays through width four, checks both exact sums through width 36, and substitutes the expansion into the recurrence through degree 17. Run `python oeis-a265233/verify.py`; for the Lean build use `check_lean.py` and the versions recorded in [5].

*Contributions and status.* Afires initiated and coordinated the project. Codex performed the derivations, formalization, computations and manuscript preparation. Afires did not perform mathematical derivation or mathematical review. This is a public research manuscript. The upstream literature report is open as of 2 December 2026 [2].

#block(above: 6pt, below: 3pt)[#text(size: 11.5pt, weight: "bold", fill: ink)[References and artifacts]]
#set text(size: 9.3pt)
[1] J. Jin, “An Explicit Formula and a Recurrence for OEIS A265233,” #emph[Journal of Integer Sequences] 29 (2026), Article 26.5.3. #ref("https://cs.uwaterloo.ca/journals/JIS/VOL29/Jin/jin48.pdf","Article PDF").

[2] #ref("https://oeis.org/A265233","OEIS A265233"); #ref("https://github.com/lefttosolve2/open-math-agents/pull/47006","original endpoint counterexample"); #ref("https://github.com/lefttosolve2/open-math-agents/issues/183189","literature report 183189").

[3] NIST, #emph[Digital Library of Mathematical Functions], #ref("https://dlmf.nist.gov/15.8.E10","Eq. 15.8.10").

[4] P. Flajolet and A. Odlyzko, “Singularity analysis of generating functions,” #emph[SIAM J. Discrete Math.] 3 (1990), 216–240. #ref("https://doi.org/10.1137/0403019","DOI").

[5] Afires research repository, #ref("https://github.com/balacccpbule-ux/left-to-solve-research/tree/4f8a5e4c0a20de791e9640e7672d89ea61e3abe2/oeis-a265233","source, pinned dependencies and audit"). Lean declarations: `A265233.canonical_franel`, `A265233.mathar_corrected`, `A265233.Transfer.log_transfer`.
