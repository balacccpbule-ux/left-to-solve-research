import Mathlib

/-! Exact all-degree trace update for left multiplication by I - vvᵀ.
The two scalar recursions work over any commutative ring. The last corollary
specializes to orthogonal projections and compares the sample-wise update laws
for ordinary trace powers and powers of the Gram matrix. -/

namespace MO485413.RankOnePowers

open Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

def quad (v : ι → R) (M : Matrix ι ι R) : R := v ⬝ᵥ (M *ᵥ v)

omit [DecidableEq ι] in
private theorem quad_sub (v : ι → R) (A B : Matrix ι ι R) :
    quad v (A - B) = quad v A - quad v B := by
  simp [quad, sub_mulVec, dotProduct_sub]

omit [DecidableEq ι] in
private theorem quad_cut (v : ι → R) (L M : Matrix ι ι R) :
    quad v (L * vecMulVec v v * M) = quad v L * quad v M := by
  simp only [quad, ← mulVec_mulVec, vecMulVec_mulVec, mulVec_smul, dotProduct_smul]
  rfl

omit [DecidableEq ι] in
private theorem trace_cut (v : ι → R) (L M : Matrix ι ι R) :
    (L * vecMulVec v v * M).trace = quad v (M * L) := by
  rw [trace_mul_comm, ← mul_assoc, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  rfl

/-- Computes vᵀ Bʲ Cⁱ Bᵏ v from x(k)=vᵀBᵏv alone, for C=(I-vvᵀ)B. -/
def mixed (x : ℕ → R) : ℕ → ℕ → ℕ → R
  | 0, j, k => x (j+k)
  | i+1, j, k => mixed x i (j+1) k - x j * mixed x i 1 k

/-- Computes Tr(Bʲ Cⁱ) from the two one-variable moment sequences of B. -/
def traced (base x : ℕ → R) : ℕ → ℕ → R
  | 0, j => base j
  | i+1, j => traced base x i (j+1) - mixed x i 1 j

private theorem split (B : Matrix ι ι R) (v : ι → R) (i j k : ℕ) :
    let Q := vecMulVec v v
    let C := (1 - Q) * B
    B^j * C^(i+1) * B^k =
      B^(j+1) * C^i * B^k - B^j * Q * (B * C^i * B^k) := by
  dsimp only
  rw [pow_succ' ((1 - vecMulVec v v) * B), pow_succ B]
  noncomm_ring

theorem mixed_eq (B : Matrix ι ι R) (v : ι → R) (i j k : ℕ) :
    mixed (fun n => quad v (B^n)) i j k =
      quad v (B^j * ((1 - vecMulVec v v) * B)^i * B^k) := by
  induction i generalizing j k with
  | zero => simp [mixed, pow_add]
  | succ i ih =>
    rw [mixed, ih, ih, split, quad_sub, quad_cut]
    simp

theorem traced_eq (B : Matrix ι ι R) (v : ι → R) (i j : ℕ) :
    traced (fun n => (B^n).trace) (fun n => quad v (B^n)) i j =
      (B^j * ((1 - vecMulVec v v) * B)^i).trace := by
  induction i generalizing j with
  | zero => simp [traced]
  | succ i ih =>
    have h := split B v i j 0
    simp only [pow_zero, mul_one] at h
    rw [traced, ih, mixed_eq, h, trace_sub, trace_cut]
    simp [mul_assoc]

theorem trace_power_update (B : Matrix ι ι R) (v : ι → R) (s : ℕ) :
    (((1 - vecMulVec v v) * B)^s).trace =
      traced (fun n => (B^n).trace) (fun n => quad v (B^n)) s 0 := by
  simpa using (traced_eq B v s 0).symm

private theorem compressed_power (P B : Matrix ι ι R) (hp : P * P = P) (n : ℕ) :
    (P * B * P)^(n+1) = (P * B)^(n+1) * P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (P * B * P) (n+1), ih, pow_succ (P * B) (n+1)]
    calc
      _ = (P * B)^(n+1) * ((P * P) * B) * P := by noncomm_ring
      _ = _ := by rw [hp]

theorem trace_compressed_power (P B : Matrix ι ι R) (hp : P * P = P) (s : ℕ) :
    ((P * B * P)^s).trace = ((P * B)^s).trace := by
  cases s with
  | zero => simp
  | succ n =>
    rw [compressed_power P B hp, trace_mul_comm, pow_succ' (P * B) n]
    congr 1
    calc
      _ = ((P * P) * B) * (P * B)^n := by noncomm_ring
      _ = _ := by rw [hp]

/-- The same scalar recursion updates every degree of the positive Gram word.
The sampling law of v is unrestricted here; only its unit length enters. -/
theorem gram_power_update (A : Matrix ι ι R) (v : ι → R) (hv : v ⬝ᵥ v = 1) (s : ℕ) :
    let P := 1 - vecMulVec v v
    let B := A * Aᵀ
    (((P * A) * (P * A)ᵀ)^s).trace =
      traced (fun n => (B^n).trace) (fun n => quad v (B^n)) s 0 := by
  let Q := vecMulVec v v
  let P : Matrix ι ι R := 1 - Q
  have hQ : Q * Q = Q := by simp [Q, vecMulVec_mul_vecMulVec, hv]
  have hP : P * P = P := by
    dsimp [P]
    rw [sub_mul, one_mul, mul_sub, mul_one, hQ, sub_self, sub_zero]
  have hsym : Pᵀ = P := by simp [P, Q, transpose_vecMulVec]
  change (((P*A)*(P*A)ᵀ)^s).trace = _
  rw [transpose_mul, hsym, ← mul_assoc, mul_assoc P A Aᵀ,
    trace_compressed_power P (A*Aᵀ) hP, trace_power_update]

#print axioms mixed_eq
#print axioms trace_power_update
#print axioms gram_power_update

end MO485413.RankOnePowers
