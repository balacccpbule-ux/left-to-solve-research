import Angle
import ProjectionWitness

/-!
All powers at least two of the three-projection product admit a negative trace.
This combines the parameter construction with an exact matrix recurrence.
-/

noncomputable section

namespace MO485413

open Matrix Real
open scoped ComplexConjugate

variable {R : Type*} [CommRing R]

/-- Cayley--Hamilton identity with the known zero eigenvalue factored out. -/
theorem product_cubic (c : R) :
    product c ^ 3 = (3 * c ^ 2 - c ^ 3) • product c ^ 2 - c ^ 3 • product c := by
  rw [product_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem product_trace_recurrence (c : R) (n : ℕ) :
    (product c ^ (n + 3)).trace =
      (3 * c ^ 2 - c ^ 3) * (product c ^ (n + 2)).trace -
        c ^ 3 * (product c ^ (n + 1)).trace := by
  have hm : product c ^ (n + 3) =
      (3 * c ^ 2 - c ^ 3) • product c ^ (n + 2) -
        c ^ 3 • product c ^ (n + 1) := by
    calc
      product c ^ (n + 3) = product c ^ n * product c ^ 3 := by rw [pow_add]
      _ = product c ^ n *
          ((3 * c ^ 2 - c ^ 3) • product c ^ 2 - c ^ 3 • product c) := by
        rw [product_cubic]
      _ = (3 * c ^ 2 - c ^ 3) • product c ^ (n + 2) -
          c ^ 3 • product c ^ (n + 1) := by
        rw [mul_sub, mul_smul_comm, mul_smul_comm, ← pow_add, ← pow_succ]
  have ht := congrArg Matrix.trace hm
  simpa only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] using ht

/-- A purely algebraic identity for powers of two roots. -/
theorem root_power_recurrence (z w : R) (n : ℕ) :
    z ^ (n + 3) + w ^ (n + 3) =
      (z + w) * (z ^ (n + 2) + w ^ (n + 2)) -
        z * w * (z ^ (n + 1) + w ^ (n + 1)) := by
  simp only [pow_succ]
  ring

/-- Trace of every positive power equals the power sum of the two nonzero roots. -/
theorem product_trace_power_roots (c z w : R)
    (htrace : z + w = 3 * c ^ 2 - c ^ 3) (hdet : z * w = c ^ 3) (n : ℕ) :
    (product c ^ (n + 1)).trace = z ^ (n + 1) + w ^ (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa only [zero_add, pow_one, product_trace] using htrace.symm
  | one =>
    norm_num only [one_add_one_eq_two]
    rw [product_square_trace, ← htrace, ← hdet]
    ring
  | more n hn hn1 =>
    rw [show n + 2 + 1 = n + 3 by omega, product_trace_recurrence, hn1, hn,
      ← htrace, ← hdet]
    exact (root_power_recurrence z w n).symm

theorem product_map_complex (c : ℝ) :
    (product c).map Complex.ofReal = product (c : ℂ) := by
  rw [product_eq, product_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- An angle satisfying the cubic parameter relation gives an exact trace formula. -/
theorem product_trace_power_angle (c θ : ℝ) (hc : 0 ≤ c)
    (hθ : 2 * cos θ = 3 * sqrt c - sqrt c ^ 3) (n : ℕ) :
    (product c ^ (n + 1)).trace =
      2 * (c * sqrt c) ^ (n + 1) * cos (((n + 1 : ℕ) : ℝ) * θ) := by
  let z : ℂ := (c * sqrt c : ℝ) * Complex.exp (θ * Complex.I)
  have hsq : (c * sqrt c) ^ 2 = c ^ 3 := by rw [mul_pow, sq_sqrt hc]; ring
  have htr : 2 * (c * sqrt c) * cos θ = 3 * c ^ 2 - c ^ 3 := by
    calc
      2 * (c * sqrt c) * cos θ = c * sqrt c * (2 * cos θ) := by ring
      _ = c * sqrt c * (3 * sqrt c - sqrt c ^ 3) := by rw [hθ]
      _ = c * (sqrt c ^ 2) * (3 - sqrt c ^ 2) := by ring
      _ = 3 * c ^ 2 - c ^ 3 := by rw [sq_sqrt hc]; ring
  have hsum : z + star z = 3 * (c : ℂ) ^ 2 - (c : ℂ) ^ 3 := by
    have h := scaled_conjugate_sum (c * sqrt c) θ
    rw [htr] at h
    simpa only [z, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat] using h
  have hprod : z * star z = (c : ℂ) ^ 3 := by
    simpa only [z, hsq, Complex.ofReal_pow] using scaled_conjugate_product (c * sqrt c) θ
  have hroot := product_trace_power_roots (c : ℂ) z (star z) hsum hprod n
  rw [conjugate_power_sum_eq] at hroot
  have hmap : ((product c ^ (n + 1)).trace : ℂ) =
      (product (c : ℂ) ^ (n + 1)).trace := by
    calc
      ((product c ^ (n + 1)).trace : ℂ) =
          ((product c ^ (n + 1)).map Complex.ofRealHom).trace :=
        AddMonoidHom.map_trace Complex.ofRealHom _
      _ = ((product c).map Complex.ofRealHom ^ (n + 1)).trace := by
        rw [Matrix.map_pow]
      _ = (product (c : ℂ) ^ (n + 1)).trace := by
        rw [show (product c).map Complex.ofRealHom = product (c : ℂ) from product_map_complex c]
  exact Complex.ofReal_injective (hmap.trans hroot)

/-- The unified parameterized witness: every integer power at least two
has a member of the three-projection family with strictly negative trace. -/
theorem exists_negative_product_trace_power (s : ℕ) (hs : 2 ≤ s) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ (product c ^ s).trace < 0 := by
  obtain ⟨c, θ, hc0, hc1, hθ0, hθ1, heq, hcos⟩ :=
    exists_negative_cosine_parameter s hs
  refine ⟨c, hc0, hc1, ?_⟩
  have hpos : 0 < c * sqrt c := mul_pos hc0 (sqrt_pos.2 hc0)
  have hs' : s = (s - 1) + 1 := by omega
  have ht := product_trace_power_angle c θ hc0.le heq (s - 1)
  rw [← hs'] at ht
  rw [ht]
  exact mul_neg_of_pos_of_neg (by positivity) hcos

#print axioms product_cubic
#print axioms product_trace_recurrence
#print axioms product_trace_power_roots
#print axioms product_trace_power_angle
#print axioms exists_negative_product_trace_power

end MO485413
