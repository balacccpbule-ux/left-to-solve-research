# When the trace bound fails for products of random projections

[English research manuscript, second edition](projection-trace-bounds.pdf) · [Editable Typst source](projection-trace-bounds.typ)

The [high-dimensional verification batch](high-dimension/README.md) gives additional Lean results, including a complete all-powers theorem for two projections, and records the proof status of the large-dimension limits.

Let $v_1,\ldots,v_d$ be independent uniform unit vectors in $\mathbb R^d$ and let $A=(I-v_dv_d^T)\cdots(I-v_1v_1^T)$. For integer $s\ge1$, write $p_{d,s}=\Pr(\|A^s\|_F^2>\operatorname{tr}(A^s))$. Yaroslav Bulatov asked why simulations suggested that the reverse inequality becomes typical at large dimension or large power. This note treats large power at fixed dimension. [Original question](https://mathoverflow.net/questions/485413/trace-inequality-involving-random-projections) · [Left to Solve card](https://lefttosolve.com/p/mo-485413)

* For every fixed $d\ge3$, $\liminf_{s\to\infty}p_{d,s}>0$. Each individual $s\ge2$, including even powers, also admits an open set of failures.
* In dimension three, $\lim_{s\to\infty}p_{3,s}=\tfrac12\Pr(A\text{ has a nonreal eigenvalue})$. Monte Carlo estimation of the right-hand side gives about **3.3%**. The probability identity is exact.
* For $d\le2$ the upper bound always holds. In two dimensions, write $A=bwu^T$ for unit line directions $u,w$ with $b=u^Tw$. The two sides of the upper bound are $|b|^{4s-2}$ and $|b|^{2s}$.

The original lower bound follows from $2(\|B\|_F^2-\operatorname{tr}(B^2))=\|B-B^T\|_F^2$ with $B=A^s$. Nathaniel Johnston gave the Cauchy–Schwarz argument in the original comments. The project's earlier proof covers positive-probability failure at odd powers and an expectation identity at power one. [Earlier proof and attribution](https://github.com/lefttosolve2/open-math-agents/pull/30520)

## A rotating pair of eigenvalues

Take three unit normals with common pairwise inner product $c\in(0,1)$. Their positive definite Gram matrix is $(1-c)I+c\mathbf1\mathbf1^T$. In the basis of normals the product has characteristic polynomial

$$t\left(t^2-(3c^2-c^3)t+c^3\right).$$

Its nonzero eigenvalues are $r e^{\pm i\theta}$, where $r=c^{3/2}$ and $\cos\theta=(3\sqrt c-c^{3/2})/2$. Every angle between $0$ and $\pi/2$ occurs. Given $s\ge2$, take $\theta=\pi/(s+1)$. Then $\operatorname{tr}(A^s)=2r^s\cos(s\theta)<0$. At $c=1/4$, for instance, $\operatorname{tr}(A^2)=-7/4096$.

For $d>3$ append normals $e_4,\ldots,e_d$ on the orthogonal complement. This preserves the nonzero pair and adds zero eigenvalues. Negative trace persists on an open set of normal tuples, which has positive product-sphere measure.

For the uniform-in-power assertion, fix $c_0=1/4$. The simple eigenvalue in the upper half-plane varies smoothly near this tuple. The angle has nonzero derivative along the smooth equicorrelated family, since $\theta'(c)=-3(1-c)/(4\sqrt c\sin\theta)$. Thus the angle is a local coordinate. On a small compact coordinate box $I\times D$ of positive volume, the sampling density is bounded below and all other eigenvalues have modulus at most $\kappa r$ for some fixed $\kappa<1$, excluding the designated pair. The difference between the trace and $2r^s\cos(s\theta)$ has magnitude at most $(d-2)(\kappa r)^s$. The angles with $\cos(s\theta)<-1/2$ occupy asymptotically one third of $I$. Hence there is a constant $\eta_d>0$ with $p_{d,s}\ge\eta_d$ for every sufficiently large $s$. The power threshold and $\eta_d$ can depend on $d$.

## The exact limit in three dimensions

Set $x=v_1^Tv_2$, $y=v_1^Tv_3$, $z=v_2^Tv_3$, $\delta=xyz$ and $\tau=x^2+y^2+z^2-\delta$. Direct multiplication gives characteristic polynomial $t(t^2-\tau t+\delta)$. Write $\Delta=\tau^2-4\delta$. The variables $x,y$ are independent uniform coordinates on $[-1,1]$ and

$$z=xy+\sqrt{(1-x^2)(1-y^2)}\cos\phi,$$

with an independent uniform azimuth $\phi\in[0,2\pi)$. This gives a joint Lebesgue density. The exceptional sets $\delta=0$, $\Delta=0$, and singular Gram matrices have probability zero. Almost surely $\tau>0$ and $\|A\|_2<1$. The latter follows because a vector preserving its length through every projection would be orthogonal to all three spanning normals.

On $\Delta>0$ the dominant eigenvalue $\rho$ is positive and simple, by the positive trace. Diagonalizability gives $\|A^s\|_F^2/\rho^s\to0$, while $\operatorname{tr}(A^s)/\rho^s\to1$. This part contributes zero to the limiting failure probability by bounded convergence.

On $\Delta<0$ put $r=\sqrt\delta$ and $\theta=\arccos(\tau/(2r))$. Diagonalizability gives $q_s=\|A^s\|_F^2/(2r^s)\to0$ for each such sample. Failure is equivalent to $\cos(s\theta)<q_s$. The angle has an absolutely continuous subprobability distribution on this event. For fixed nonzero $x,y$ the derivative of $\cos\theta$ in $z$ is $(3z^2-xyz-x^2-y^2)/(4z\sqrt{xyz})$, with finitely many zeros. Local change of variables and Fubini give the assertion.

For any integrable angle density, the measure of $\cos(s\theta)<a$ tends to its total mass times the fraction of one period on which $\cos u<a$ for $-1<a<1$. One proves this first for intervals and then by approximation in $L^1$. Squeeze the failure event between $\{\cos(s\theta)<0\}$ and $\{\cos(s\theta)\le\epsilon\}\cup\{q_s>\epsilon\}$ on $\Delta<0$. Letting $s\to\infty$ and then $\epsilon\downarrow0$ gives $\lim p_{3,s}=\Pr(\Delta<0)/2$.

## Evidence and reproduction

The English manuscript gives the written probability proofs, the exact three-dimensional integral, and the scope of the formal verification in Section 8.

Lean 4.33.1 checks the [general characteristic polynomial and rational witnesses](lean/ProjectionWitness.lean), the [angle construction](lean/Angle.lean), and the [negative-trace theorem for every integer power at least two](lean/TracePowers.lean). The [axiom audit](lean/verification.txt) lists the dependencies. The probability-limit proofs above are written arguments. To recheck the Lean files on Windows with Mathlib v4.33.1 installed, run the following command from this directory with your local paths.

```powershell
.\verify-lean.ps1 -MathlibProject 'C:\path\to\mathlib-project' -Lake 'C:\path\to\lake.exe'
```

Running `python check_projection.py` with NumPy and SymPy checks the characteristic polynomial symbolically, reproduces two exact negative traces, and estimates the limit. With PCG64 seed 485413, 527,172 of 8,000,000 samples have $\Delta<0$, giving an estimated limiting failure probability of 0.03294825 with Monte Carlo standard error 0.00004386. [Reproduction script](check_projection.py)
