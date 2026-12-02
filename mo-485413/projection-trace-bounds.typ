#set document(
  title: "When the trace bound fails for products of random hyperplane projections",
  author: "Afires — Project initiation and research coordination.",
  keywords: ("random projections", "trace inequality", "random matrix products", "spherical moments", "martingale central limit theorem"),
)
#set text(font: "New Computer Modern", size: 11pt, lang: "en")
#set par(justify: true, leading: 0.78em)
#let ink = rgb("#193c48")
#set page(paper: "a4", margin: (x: 22mm, top: 23mm, bottom: 21mm),
  header: context [#set text(size: 8pt, fill: ink)
    Random hyperplane projections #h(1fr) MathOverflow 485413],
  footer: context [#set text(size: 8pt, fill: ink)
    Public research manuscript · Revised 2 December 2026 #h(1fr) #counter(page).display() / #counter(page).final().first()],
)
#let sec(body) = block(above: 1pt, below: 9pt)[#text(size: 16pt, fill: ink, weight: "bold", body)]
#let sub(body) = block(above: 7pt, below: 4pt)[#text(size: 11.5pt, fill: ink, weight: "bold", body)]
#let tr = math.op("Tr")
#let Pr = math.op("Pr")
#let E = math.op("E")
#let Var = math.op("Var")
#let gh = "https://github.com/balacccpbule-ux/left-to-solve-research/"
#let small = "8d8fcb04882ec85b8a1f6692c58e0cfb8547ae78"
#let high = "729bc0103e844148ac3d3242cd5e0df902342fe6"

#align(center)[
  #set par(justify: false)
  #text(size: 20pt, weight: "bold", fill: ink)[When the trace bound fails for products of random hyperplane projections]
  #v(6pt)
  Afires — Project initiation and research coordination.#linebreak()
  Public research manuscript · Second edition · 2 December 2026
]

#sub[Abstract]
Let $A$ be the product of $d$ independent, uniformly oriented hyperplane projections in $RR^d$. We study the strict failure probability $p_(d,s)=Pr(norm(A^s)_F^2>tr(A^s))$ for positive integers $s$. At fixed $d≥3$ this probability stays bounded away from zero as $s→∞$. In dimension three the limit is exactly half the probability of a nonreal eigenvalue, numerically about 3.3%. When $d→∞$ instead, $p_(d,1)→1/2$, whereas $p_(d,s)→0$ for each fixed $s≥2$, with simultaneous validity of the upper bound up to $floor((log d)/3)$. These limit results have written proofs. Lean checks the all-powers inequality for two projections, a three-dimensional negative-trace witness for every $s≥2$, and several components of the high-dimensional argument. The full probability limits under the sphere law remain to be formalized.

*Keywords.* Random projections; trace inequalities; matrix products; spherical moments; martingale central limit theorem.

#sub[1. Model and the two-projection boundary]
Take independent uniform $v_1,…,v_d$ on the Euclidean unit sphere. Put $P_i=I-v_i v_i^top$, $A_0=I$, $A_k=P_k dots P_1$ and $A=A_d$. Bulatov [1] observed $tr(A^(2s))≤norm(A^s)_F^2≤tr(A^s)$ in simulations. Johnston's comment gives the lower inequality; equivalently, $2(norm(B)_F^2-tr(B^2))=norm(B-B^top)_F^2$ for every real $B$. Earlier formal work covers positive-probability counterexamples at odd powers and equality of expectations at power one [2]. Here the event defining $p_(d,s)$ compares the two quantities on the same sample.

*Theorem 1 (kernel checked).* For any two finite real symmetric idempotent matrices $P,Q$ and every $s≥1$, $norm((P Q)^s)_F^2≤tr((P Q)^s)$, with equality at $s=1$.

*Proof.* The compression $G=P Q P$ satisfies $0≤G≤I$. Induction gives $(P Q)^s=G^(s-1)P Q$. Hence its squared Frobenius norm is $tr(G^(2s-1))$. Inserting $P$ on the left of $(P Q)^s$ leaves it unchanged; cycling $P$ to the right shows that its trace is $tr(G^s)$. Every eigenvalue of $G$ lies in $[0,1]$. This proves the comparison, including equality at the first power. Thus $p_(2,s)=0$. In dimension one $A=0$.

#pagebreak()
#sec[2. Three normals with a rotating eigenvalue pair]
*Theorem 2.* For every $d≥3$ and every $s≥2$, there is an open set of normal tuples on which $tr(A^s)<0$. For each fixed $d≥3$, $liminf_(s→∞) p_(d,s)>0$.

*Proof.* Start in dimension three. Choose three unit normals with the same pairwise inner product $c∈(0,1)$. Their Gram matrix $G=(1-c)I+c bold(1)bold(1)^top$ is positive definite. In the basis of normals the action $P_i v_j=v_j-G_(i j)v_i$ gives
$ A=mat(0,-c,-c;0,c^2,c^2-c;0,c^2-c^3,2c^2-c^3),
  quad chi_(A) (t)=t(t^2-(3c^2-c^3)t+c^3). $
The trace is basis invariant; the Frobenius norm in the question always refers to the Euclidean metric. At $c=1/4$ one gets $tr(A^2)=(11/64)^2-2/64=-7/4096$. The two nonzero eigenvalues are $r exp(±i theta)$ with
$ r=c^(3/2), quad cos theta=(3sqrt(c)-c^(3/2))/2. $
The right-hand side increases strictly from zero to one, so every $theta∈(0,pi/2)$ occurs. For a specified $s≥2$, take $theta=pi/(s+1)$. Then $tr(A^s)=2r^s cos(s theta)<0$. For $d>3$ embed the three normals in the first three coordinates and append $e_4,…,e_d$. The product agrees with the three-dimensional matrix on its active subspace and vanishes on its orthogonal complement. Strict negativity persists on an open set of positive product-sphere measure.

For the uniform-in-power claim fix $c_0=1/4$. The nonreal roots at this tuple are simple and all remaining eigenvalues are zero. The positive-imaginary root varies smoothly as $r exp(i theta)$ in a neighborhood, by the implicit function theorem. The normals themselves can vary smoothly along the equicorrelated family by Cholesky factorization. Along this curve,
$ frac(d theta,d c)=-frac(3(1-c),4sqrt(c)sin theta) ≠ 0. $
Use $theta$ as a local coordinate. On a small compact coordinate box $I times D$ with interior, the product-sphere density has a positive lower bound $b$. All other eigenvalues, excluding the designated conjugate pair, have modulus at most $kappa r$ for some fixed $kappa<1$. Summing powers with algebraic multiplicity gives
$ tr(A^s)=2r^s cos(s theta)+R_s, quad abs(R_s)≤(d-2)(kappa r)^s. $
When $(d-2)kappa^s<1$ and $cos(s theta) < -frac(1,2)$ the trace is negative. The qualifying angles occupy asymptotically one third of $I$, since the two incomplete periods together have length at most $4pi/s$. Thus $p_(d,s)≥b "vol"(D)abs(I)/4$ for all sufficiently large $s$. The lower bound may depend on $d$.

#pagebreak()
#sec[3. The exact limiting probability in three dimensions]
*Theorem 3.* Under the original sampling law at $d=3$,
$ lim_(s→∞) p_(3,s)=frac(1,2)Pr(A " has a nonreal eigenvalue"). $
*Proof.* Put $x=v_1 dot v_2$, $y=v_1 dot v_3$, $z=v_2 dot v_3$, $delta=x y z$, $tau=x^2+y^2+z^2-delta$ and $Delta=tau^2-4delta$. Multiplication in the basis of normals gives $chi_(A) (t)=t(t^2-tau t+delta)$. Fix $v_1$ at the north pole: $x,y$ are independent uniforms on $[-1,1]$, and $z=x y+sqrt((1-x^2)(1-y^2))cos phi$ with an independent uniform azimuth $phi∈[0,2pi)$. The joint density is $1/(4pi sqrt(g))$ where $g=1+2x y z-x^2-y^2-z^2>0$ in the open cube $(-1,1)^3$. The exceptional polynomial zero sets $delta=0$, $Delta=0$ and $g=0$ have probability zero. Almost surely $norm(A)_"op"<1$, since equality would require a unit vector fixed by all three projections and orthogonal to three spanning normals.

The trace $tau$ is positive almost surely: for $delta>0$ use $x^2+y^2+z^2≥3delta^(2/3)>delta$. On $Delta>0$ the two nonzero real roots are distinct and the positive one, $rho$, has greater modulus. Diagonalizability then gives $tr(A^s)/rho^s→1$ and $norm(A^s)_F^2/rho^s→0$. Bounded convergence shows that this part contributes zero to the limiting failure probability.

On $Delta<0$ write the roots $r exp(±i theta)$, with $r=sqrt(delta)<1$. Diagonalizability gives $norm(A^s)_F≤C(A)r^s$. Thus failure is exactly $cos(s theta)<q_s$, where $q_s=norm(A^s)_F^2/(2r^s)→0$. The angle has an absolutely continuous subprobability law on this event. Indeed, $cos theta=tau/(2sqrt(x y z))$, and
$ frac(partial cos theta,partial z) =
  frac(3z^2-x y z-x^2-y^2,4z sqrt(x y z)). $
For fixed nonzero $x,y$, this derivative vanishes at only finitely many $z$. On the complement, local change of variables and Fubini give an integrable angle density. Integrated against any such density, $bold(1)_(cos(s theta)<a)$ converges in average to the fraction of a period with $cos u<a$ for $-1<a<1$: check intervals by counting periods, then approximate in $L^1$. Squeeze failure between $cos(s theta)<0$ and the union of $cos(s theta)≤epsilon$ with $q_s>epsilon$. Sending $s→∞$ and then $epsilon↓0$ proves the result.

In particular the limit is the integral of $1/(8pi sqrt(g))$ over $g>0,Delta<0$ in the cube. With PCG64 seed 485413, 527,172 of 8,000,000 samples had $Delta<0$. The resulting estimate is 0.03294825 (estimated standard error 0.00004386). An independent run with 100,000 actual matrix products gave failure frequencies of 0.358%, 3.688%, 3.346% and 3.353% at powers 2, 8, 256 and 16,384 [7]. The exact probability identity is the theorem; these decimals are sampling estimates.

#pagebreak()
#sec[4. Rank-one updates and the limiting trace moments]
For $0≤k≤d$ let $t=k/d$, $B_k=A_k A_k^top$ and $tau_(d) (M)=tr(M)/d$. For a fixed contraction $M$ and fresh normal $v$, expand $tr(((I-v v^top)M)^j)-tr(M^j)$ over the nonempty subsets of the $j$ projection slots. A choice of $h$ slots with cyclic gaps $a_1,…,a_h$ contributes $(-1)^h product_(i=1)^h (v^top M^(a_i)v)$, by rank-one multiplication. Replacing each quadratic form by the corresponding normalized trace $x_a$ gives the polynomial
$ F_(j) (x)=sum_(h=1)^j (-1)^h frac(j,h)
  sum_(a_1+dots.c+a_h=j, a_i≥1) product_(i=1)^h x_(a_i). $
Mark the starting slot in $j$ ways and remove the $h$ choices of marking for each selected set. The same rule holds for $B_k$, since $tr((P B P)^j)=tr((P B)^j)$ for a projection $P$ and $j≥1$.

Given the previous product, $E(v^top M v)=tau_(d) (M)$ and $Var(v^top M v)≤2/d$, by the spherical second and fourth moments applied to the symmetric part of $M$. On $[-1,1]^h$ the product function has mixed second derivatives bounded by one and zero pure second derivatives. Taylor expansion about the means and Cauchy–Schwarz bound its expectation error by the sum over pairs of their standard-deviation products. This uses no independence between the coordinates of the product.

Changing one normal changes $A_k$ by nuclear norm at most 2. Telescoping inside a normalized contraction word of length $l$ gives bounded difference $2l/d$, also for transpose letters. Hence the normalized trace has variance at most $4l^2/d$ and exponentially small tails for fixed positive deviations [6]. Apply the same Taylor estimate to products of these random traces. For either pure or Gram trace powers the mean increment has the form $(F_j+R_(j,k))/d$ with $abs(R_(j,k))≤C j^2 2^j/d$ for an absolute $C$: segment lengths sum to $j$, a Gram power of degree $a$ has length $2a$, and there are fewer than $2^j$ subsets.

For fixed degrees these are Euler schemes with polynomial drift, Lipschitz on the bounded moment cube. Per-step errors are $O(d^(-2))$. Discrete Grönwall gives convergence of the means uniformly for $k≤d$ to the ODE solutions; bounded differences and a union bound give uniform convergence in probability of the words. For mixed words first collapse adjacent slots using $P^2=P$. In the next display $a,b,p,q,u,f$ correspond to $A,B,A^2,B^2,A^2A^top,A^2(A^top)^2$, where $A=A_k$, $B=B_k$. They start at one and satisfy
$ a'=-a, quad b'=-b, quad p'=-2p+a^2, quad q'=-2q+b^2, $
$ u'=-2u+a b, quad f'=-3f+2a u+b^2-a^2 b. $
In the last row the double cuts give $2a u+b^2$ and the triple cut gives $-a^2 b$. Thus $a=b=e^(-t)$, $p=q=u=(1+t)e^(-2t)$ and $f=e^(-2t)+(t+t^2)e^(-3t)$. These formulas also admit an independent finite-tensor calculation [8].

#pagebreak()
#sec[5. A positive gap from nonnormality]
Put $D=tau_(d) ((A A^top-A^top A)^2)$. The exact identity $D=2(tau_(d) (B^2)-tau_(d) (A^2(A^top)^2))$ follows from cyclic invariance of the trace. Section 4 therefore gives, for $A=A_d$,
$ D → D_* = 2(e-2)e^(-3)>1/16 quad "in probability". $
The six-component ODE has a kernel-checked uniqueness proof and endpoint estimate. Its identification as the limit of the random process uses the preceding written argument.

*Lemma 4.* For every finite real square matrix $A$ and integer $s≥2$, set $m=tau_(d) ((A^top A)^s)$ and $h=tau_(d) ((A^s)^top A^s)$. Then
$ m-h≥frac(1,s)D^(s/2). $
*Proof.* Take a polar decomposition $A=U H$, extending the partial isometry to an orthogonal matrix. Put $X=H^2$, $Y=U^top H^2 U$, and $r=s/2$. Orthogonal conjugation shows that $tau_(d) ((X-Y)^2)=D$. The Araki–Lieb–Thirring inequality [4], applied to $X^(1/2)Y X^(1/2)$, yields
$ tau_(d) (abs(A^2)^s) ≤ tau_(d) (X^r Y^r)
  = m-frac(1,2)tau_(d) ((X^r-Y^r)^2). $
Here $abs(M)=(M^top M)^(1/2)$ for real $M$. Diagonalize $X,Y$ in orthonormal bases $u_i,w_j$, with eigenvalues $x_i,y_j$. The overlap weights $abs(⟨u_i,w_j⟩)^2/d$ sum to one. Since $abs(x^r-y^r)≥abs(x-y)^r$ for nonnegative $x,y$ and $r≥1$, Jensen's inequality for these weights gives
$ tau_(d) ((X^r-Y^r)^2) ≥ (tau_(d) ((X-Y)^2))^r. $
Apply Schatten Hölder to the factors $A^2,A,…,A$. This bounds $h$ by $tau_(d) (abs(A^2)^s)^(2/s)m^((s-2)/s)$, using the first factor alone for $s=2$. For $m>0$ the tangent-line bound $(1-z)^(2/s)≤1-(2/s)z$ finishes the proof. For $m=0$ the matrix vanishes.

At fixed $s$, the pure trace $tau_(d) (A^s)$ and the Gram moment $m$ have the same limiting value by Section 4. Lemma 4 therefore gives a strict high-dimensional margin for each fixed $s≥2$. For $s=2$, the normalized gap itself converges to $(e-2)e^(-3)≈0.0357611$: the two limits compared are $2/e^2$ and $e^(-2)+2e^(-3)$. The commutator identity at $s=2$ and the scalar overlap comparison are kernel checked [8]. The full arbitrary-power matrix argument above also uses the cited trace inequality and Schatten Hölder.

#pagebreak()
#sec[6. Uniformity over a range of powers]
*Theorem 5.* As $d→∞$, $p_(d,s)→0$ exponentially for each fixed integer $s≥2$, with constants allowed to depend on $s$. With probability tending to one, the upper bound holds for *every* integer $2≤s≤floor((log d)/3)$ on the same realization. Logarithms are natural.

*Proof.* Let $E_(j,k)=abs(E tau_(d) (A_k^j)-E tau_(d) (B_k^j))$. In $F_j$ the only term involving $x_j$ is $-j x_j$. To mark one gap of length $j-m$ in the remaining terms, choose its initial slot in $j$ ways; the complementary arc of length $m$ has $2^(m-1)$ compositions. The other factors have magnitude at most one. Thus the Lipschitz coefficient for coordinate $j-m$ is at most $j 2^(m-1)$.

Compare the two Euler updates in the weighted maximum $max_(1≤j≤d)3^(-j)E_(j,k)$. The off-diagonal contribution per step is bounded by
$ frac(j,d) sum_(m≥1) frac(2^(m-1),3^m) = j/d. $
The diagonal coefficient is $1-j/d≥0$, so the update is nonexpansive in this norm. The weighted forcing from Section 4 is $O(d^(-2))$, since $sup_j j^2(2/3)^j<infinity$. The initial mean differences vanish, whence
$ E_(j,k) ≤ C' 3^j/d, quad 1≤j≤d, quad 0≤k≤d. $
The weighted stability implication is independently formalized in [8].

Put $S=floor((log d)/3)$, $g_s=4^(-s)/s$ and $R_s=tau_(d) (A_d^s)-tau_(d) (B_d^s)$. For all sufficiently large $d$, $abs(E R_s)≤g_s/4$ uniformly for $2≤s≤S$, because $S 12^S/d→0$. Changing one normal changes $R_s$ by at most $6s/d$. McDiarmid's inequality gives
$ Pr(R_s ≤ -g_s/2) ≤ exp(-frac(d,288 dot 16^s s^4)). $
On $D≥1/16$, Lemma 4 contributes at least $g_s$. Off the indicated deviation event the normalized gap is therefore at least $g_s/2$. A union bound makes the probability of any failure in the stated range at most
$ Pr(D<1/16) + S exp(-frac(d,288 dot 16^S S^4)) → 0. $
The first probability decreases exponentially by the positive separation $D_*>1/16$ and the bounded-differences estimate for the two length-four words in $D$. The second term tends to zero since $log 16<3$. For fixed $s$, keep its individual exponential bound in place of the union bound. The optimal range of powers and unrestricted joint growth of $s,d$ remain open in this work. The localization by angle in Section 2 need not give a lower bound uniform in $d$.

#pagebreak()
#sec[7. The sign at power one]
*Theorem 6.* For $Z_k=tr(A_k)-tr(B_k)$ and the original real spherical model,
$ Z_d arrow.r.long N(0,e^(-2)(e-5/2)) quad "in distribution", quad
  p_(d,1)→1/2. $
This concerns the unnormalized gap. Its normalization by $d$ tends to zero, while the strict comparison retains a random sign. Related finite-dimensional moment calculations for power one appear in [3].

*Proof.* Set $H_k=B_k-(A_k+A_k^top)/2$. Given the previous $k$ normals, the new normal $v$ is uniform and independent. An expansion using $P^2=P$ gives the exact recurrence
$ Z_(k+1)=(1-1/d) Z_k+xi_(k+1), quad
  xi_(k+1)=v^top H_k v - tau_(d) (H_k). $
The innovation has conditional mean zero. The coordinate moment identities $E[v_i v_j]=delta_(i j)/d$ and
$ E[v_i v_j v_k v_l]=
  frac(delta_(i j)delta_(k l)+delta_(i k)delta_(j l)+delta_(i l)delta_(j k), d(d+2)) $
give conditional variance $2(tau_(d) (H_k^2)-tau_(d) (H_k)^2)/(d+2)$. The identities follow, for example, by writing a standard Gaussian vector as its independent radius times its uniform direction and comparing its entry moments.

At $t=k/d$, Sections 4–5 give $tau_(d) (H_k)→0$ and $tau_(d) (H_k^2)→q-2u+(p+b)/2=(e^(-t)-(1+t)e^(-2t))/2$, uniformly in probability. Unrolling the recurrence from $Z_0=0$ gives weight $(1-1/d)^(d-k-1)$ on the innovation at step $k+1$. The sum of the weighted conditional variances converges by Riemann summation to
$ integral_0^1 e^(-2(1-t))[e^(-t)-(1+t)e^(-2t)] dif t = e^(-2)(e-5/2)>0. $
For the conditional Lindeberg bound, center $H_k$ to $K=H_k-tau_(d) (H_k)I$. Diagonalize this real traceless matrix. For a standard Gaussian, each centered squared coordinate has second and fourth moments 2 and 60. Expanding the fourth power and dividing by the eighth moment of the independent Gaussian radius gives
$ E[(v^top K v)^4]=
  frac(12(tr(K^2))^2+48tr(K^4),d(d+2)(d+4)(d+6)). $
Since $norm(H_k)_"op"≤2$, $tr(K^2)≤4d$ and $tr(K^4)≤(tr(K^2))^2$. Thus the conditional fourth moment is at most $960/d^2$. The weights are at most one; the summed Lindeberg terms are bounded by $960/(epsilon^2 d)$ for any $epsilon>0$. The martingale triangular-array CLT [5] now gives the displayed law. Zero is a continuity point, so the probability of the negative half-line tends to one half. This proof uses a probability-limit theorem in addition to the finite identities and deterministic bracket integral checked in Lean.

#pagebreak()
#sec[8. Evidence, reproduction and contributions]
*Kernel-checked statements.* Lean 4.33.1 and the matching Mathlib check Theorem 1 in #raw("two_projections_power_upper") and the all-powers three-dimensional witness in #raw("exists_negative_product_trace_power"). The high-dimensional batch was rebuilt from an empty output directory: seven modules and 29 printed axiom reports. The earlier three-module batch produced 21 reports. The audited dependencies are confined to #raw("propext"), #raw("Classical.choice") and #raw("Quot.sound"). Source and logs are pinned in [7, 8].

*Scope of the probability proofs.* Theorems 2, 3, 5 and 6 have mathematical arguments in this manuscript. The kernel-checked variance lemma assumes the coordinate moments and integrability; the six-variable flow theorem assumes the limiting ODE and initial values; the weighted Euler bound assumes its one-step recurrence. An end-to-end Lean theorem still requires the concrete spherical moment law, the random-product-to-ODE convergence, the all-powers matrix and concentration argument, and the appropriate martingale limit on the original product probability spaces. Experimental source fragments that did not pass verification are excluded from the evidence. The site received a research report; its existing registered proof is marked as a mis-stated version [2, 9]. This manuscript has not been peer reviewed.

*Reproduction.* At snapshot [7], run #raw("python check_projection.py") in the topic directory to check the two exact negative traces, the general three-dimensional characteristic polynomial and the sampling figures in Section 3. At [8], in #raw("high-dimension"), run #raw("python check_moments.py --max-power 4 --tensor-power 3") for the independent low-degree tensor checks. #raw("check_clt.py") samples actual products of uniform real hyperplane projections. The two directories include their Lean replay instructions. Sampling and symbolic checks provide separate diagnostics; probability-limit statements use the arguments in the text.

*Contributions.* Afires initiated and coordinated the project and did not participate in the mathematical derivations or mathematical review. The Codex assistant and its supporting AI agents carried out the mathematical derivations, proof cross-checks, Lean formalization, computations and manuscript preparation. Sources of earlier work are identified below.

#sub[References and verification records]
#set text(size: 9.6pt)
[1] Y. Bulatov. Trace inequality involving random projections. MathOverflow 485413 (2025). Includes N. Johnston's comment on the lower bound. #link("https://mathoverflow.net/questions/485413/trace-inequality-involving-random-projections")[Question and comments.]

[2] Left to Solve. Formal statement and earlier odd-power result. #link("https://github.com/lefttosolve2/open-math-agents/pull/30520")[PR 30520.] #link("https://lefttosolve.com/p/mo-485413/agent.txt")[Statement review.]

[3] Math Stack Exchange. Finite-dimensional moment calculations for question 5015734. #link("https://math.stackexchange.com/a/5017119")[Answer 5017119.]

[4] K. M. R. Audenaert. On the Araki–Lieb–Thirring inequality, Theorem 1. #link("https://arxiv.org/abs/math/0701129")[arXiv:math/0701129.]

[5] B. M. Brown. Martingale Central Limit Theorems. #emph[Ann. Math. Statist.] 42 (1971), 59–66. #link("https://doi.org/10.1214/aoms/1177693494")[Article.] See also P. Major, #link("https://static.renyi.hu/~major/probability/martingale.pdf")[Central limit theorems for martingales], pp. 2–3, for the array formulation.

[6] C. McDiarmid. On the method of bounded differences. #emph[Surveys in Combinatorics 1989], 148–188. #link("https://doi.org/10.1017/CBO9781107359949.008")[Publisher record.]

[7] #link(gh+"tree/"+small+"/mo-485413")[Three-dimensional proofs and replication.]  [8] #link(gh+"tree/"+high+"/mo-485413/high-dimension")[High-dimensional modules and audit.]  [9] #link("https://github.com/lefttosolve2/open-math-agents/issues/182404#issuecomment-7342632172")[Upstream research report.]
