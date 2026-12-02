# High-dimensional verification for MO 485413

Afires（项目发起与研究协调）. AI assistants carried out the mathematical derivations, implementation and checks. Afires did not take part in the mathematical derivation or review.

The model uses exactly $d$ independent uniform normals on the real unit sphere in $\mathbb R^d$. Set $P_i=I-v_iv_i^T$, $A_k=P_k\cdots P_1$, $B_k=A_kA_k^T$, and $\tau=\operatorname{Tr}/d$. At $k=d$ let $p_{d,s}$ denote the probability of the strict event $\|A_d^s\|_F^2>\operatorname{Tr}(A_d^s)$, for integer $s\ge1$. The test concerns the sign of the gap. Normalizing a gap by $d$ can erase its sign in the limit. [Original question](https://mathoverflow.net/questions/485413/trace-inequality-involving-random-projections) · [Earlier fixed-dimension results](../README.md)

## Status

| Claim about the original random model | Verification |
|---|---|
| The **unnormalized** gap at $s=1$ converges in distribution to a centered normal with variance $e^{-2}(e-5/2)$. Consequently $p_{d,1}\to1/2$. | Mathematical derivation with independent algebra checks. Lean checks the one-step algebra, the conditional-on-coordinate-moments variance identity, and the deterministic flow and variance integral. |
| Every fixed $s\ge2$ has $p_{d,s}\to0$ exponentially fast in $d$, with constants allowed to depend on $s$. At $s=2$ the gap divided by $d$ converges to $(e-2)e^{-3}$. | Mathematical derivation below, independently checked finite moment calculations for $s=2,3$, and the Lean lemmas listed below. |
| With probability tending to one, the upper inequality holds **simultaneously** for all integers $2\le s\le\lfloor(\log d)/3\rfloor$, with natural logarithm. | Mathematical weighted-error and concentration argument. Lean checks the stability lemma under its stated recurrence hypothesis. Powers growing arbitrarily fast relative to $d$ remain outside this bound. |

The full probability limits for the original sphere law still require a Lean proof. The files below are standalone theorems with the stated assumptions. The upstream GitHub ticket records communication with the project.

## Kernel-checked components

* [RankOnePowers.lean](lean/RankOnePowers.lean) gives the exact scalar recursion for the trace of $((I-vv^T)M)^s$ at every degree, and proves the corresponding Gram-matrix update for unit $v$. The recursion works over a commutative ring.
* [TraceIncrement.lean](lean/TraceIncrement.lean) proves the one-step trace-defect identity for arbitrary finite real matrices and the four-word expansion of $\operatorname{Tr}(H^2)$.
* [SphericalVariance.lean](lean/SphericalVariance.lean) proves the variance of $v^THv$ on a probability space from explicit second and fourth coordinate moment identities and integrability. Those identities for the actual uniform sphere distribution are inputs to this file.
* [MomentFlow.lean](lean/MomentFlow.lean) proves uniqueness and solves the specified six-component differential system on $[0,1]$. It proves the endpoint inequality and evaluates the variance integral. Derivation of that differential system from the random matrix process is a separate step.
* [Commutator.lean](lean/Commutator.lean) proves the exact squared-Frobenius commutator identity, its equality condition, and the weighted scalar spectral comparison for every real exponent $r\ge1$.
* [TwoProjections.lean](lean/TwoProjections.lean) completely proves the upper bound at every integer power for a product of any two finite real symmetric idempotent matrices, with equality at power one. This covers the original two-dimensional model for every sample.
* [MomentStability.lean](lean/MomentStability.lean) proves the geometric weight estimate and the uniform deterministic Euler error bound, assuming the indicated triangular one-step recurrence.

## Statements used in the numerical checks

For $k/d=t$ the computed limiting normalized second trace is $(1+t)e^{-2t}$ and the limiting normalized squared Frobenius norm of $A_k^2$ is $e^{-2t}+(t+t^2)e^{-3t}$. The two degree-four tensor calculations give an endpoint commutator trace of $2(e-2)e^{-3}$. The martingale variance calculation gives $e^{-2}(e-5/2)$ for the unnormalized gap at power one. The fixed-degree product expansion and the uniform weighted stability recurrence have separate kernel checks. The passage from the sphere process to the ODE, the concentration bounds, the Araki–Lieb–Thirring and Schatten inequalities in the general-power application, and the final martingale CLT have not been connected in Lean. [ALT, Theorem 1](https://arxiv.org/abs/math/0701129) · [Martingale array CLT, pp. 2–3](https://static.renyi.hu/~major/probability/martingale.pdf) · [Related finite-dimensional calculations](https://math.stackexchange.com/a/5017119)

## Reproduction

The Lean files use Lean 4.33.1 and the corresponding Mathlib. See the [verification log](verification.txt) for the kernel audit. From this directory, pass local Lake and Mathlib project paths to the verifier.

```powershell
python verify_lean.py --lake /path/to/lake --mathlib /path/to/mathlib-project
python check_moments.py --max-power 4 --tensor-power 3
python check_clt.py --dimensions 24 48 96 160 --samples 2000 --seed 485413
```

The moment checker independently uses exact tensor contractions and symbolic recurrences. The CLT check simulates actual products of the original projections. Its sample frequencies are diagnostics, with no role in the probability proofs above.
