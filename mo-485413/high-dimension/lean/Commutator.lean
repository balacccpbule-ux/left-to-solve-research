import Mathlib

/-!
Universal finite-dimensional real-matrix identity underlying the s=2 gap.
The Frobenius norm scope is explicitly selected; there is no ambiguity with
the operator norm or entrywise supremum norm.
-/

noncomputable section

namespace MO485413.HighDimension

open Matrix
open scoped BigOperators Matrix.Norms.Frobenius

variable {ι : Type*} [Fintype ι]

/-- The entrywise sum of squares, independent of norm-instance selection. -/
def frobeniusSq (A : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

theorem frobeniusSq_eq_trace (A : Matrix ι ι ℝ) :
    frobeniusSq A = (Aᵀ * A).trace := by
  simp only [frobeniusSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, pow_two]
  rw [Finset.sum_comm]

theorem frobeniusSq_eq_norm_sq (A : Matrix ι ι ℝ) :
    frobeniusSq A = ‖A‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · rfl
  · positivity

theorem trace_four_cycle (A B C D : Matrix ι ι ℝ) :
    ((A * B) * (C * D)).trace = ((B * C) * (D * A)).trace := by
  simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm A (B * C * D)

variable [DecidableEq ι]

/-- Twice the s=2 Hölder gap is exactly the squared commutator energy. -/
theorem commutator_gap_twice (A : Matrix ι ι ℝ) :
    2 * (((A * Aᵀ) ^ 2).trace - frobeniusSq (A ^ 2)) =
      frobeniusSq (A * Aᵀ - Aᵀ * A) := by
  have hYY : ((Aᵀ * A) * (Aᵀ * A)).trace =
      ((A * Aᵀ) * (A * Aᵀ)).trace := trace_four_cycle Aᵀ A Aᵀ A
  have hXY : ((A * Aᵀ) * (Aᵀ * A)).trace = frobeniusSq (A ^ 2) := by
    rw [frobeniusSq_eq_trace, pow_two, Matrix.transpose_mul]
    exact (trace_four_cycle A Aᵀ Aᵀ A).trans
      (by rw [Matrix.trace_mul_comm])
  have hYX : ((Aᵀ * A) * (A * Aᵀ)).trace = frobeniusSq (A ^ 2) := by
    rw [Matrix.trace_mul_comm]
    exact hXY
  conv_rhs => rw [frobeniusSq_eq_trace]
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
    sub_mul, mul_sub, Matrix.trace_sub, hYY, hXY, hYX, pow_two]
  ring

/-- The universal identity in the usual Frobenius norm. -/
theorem commutator_gap_identity (A : Matrix ι ι ℝ) :
    ((A * Aᵀ) ^ 2).trace - ‖A ^ 2‖ ^ 2 =
      (1 / 2 : ℝ) * ‖A * Aᵀ - Aᵀ * A‖ ^ 2 := by
  have h := commutator_gap_twice A
  rw [frobeniusSq_eq_norm_sq, frobeniusSq_eq_norm_sq] at h
  linarith

theorem commutator_gap_nonnegative (A : Matrix ι ι ℝ) :
    ‖A ^ 2‖ ^ 2 ≤ ((A * Aᵀ) ^ 2).trace := by
  have h := commutator_gap_identity A
  nlinarith [sq_nonneg ‖A * Aᵀ - Aᵀ * A‖]

theorem commutator_gap_zero_iff (A : Matrix ι ι ℝ) :
    ((A * Aᵀ) ^ 2).trace = ‖A ^ 2‖ ^ 2 ↔ A * Aᵀ = Aᵀ * A := by
  rw [← sub_eq_zero, commutator_gap_identity]
  simp [sub_eq_zero]

/-- Scalar superadditivity, used before the finite weighted Jensen step. -/
theorem nonnegative_power_superadd (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    a ^ (n + 1) + b ^ (n + 1) ≤ (a + b) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      a ^ (n + 1 + 1) + b ^ (n + 1 + 1) ≤
          (a ^ (n + 1) + b ^ (n + 1)) * (a + b) := by
        rw [pow_succ a (n + 1), pow_succ b (n + 1)]
        nlinarith [mul_nonneg (pow_nonneg ha (n + 1)) hb,
          mul_nonneg (pow_nonneg hb (n + 1)) ha]
      _ ≤ (a + b) ^ (n + 1) * (a + b) :=
        mul_le_mul_of_nonneg_right ih (add_nonneg ha hb)
      _ = (a + b) ^ (n + 1 + 1) := (pow_succ (a + b) (n + 1)).symm

theorem power_difference_sq_lower_of_le (a b : ℝ) (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hba : b ≤ a) (n : ℕ) :
    ((a - b) ^ 2) ^ (n + 1) ≤ (a ^ (n + 1) - b ^ (n + 1)) ^ 2 := by
  have hsuper := nonnegative_power_superadd b (a - b) hb (sub_nonneg.2 hba) n
  rw [add_sub_cancel] at hsuper
  have hle : (a - b) ^ (n + 1) ≤ a ^ (n + 1) - b ^ (n + 1) := by linarith
  have hsquare := pow_le_pow_left₀ (pow_nonneg (sub_nonneg.2 hba) (n + 1)) hle 2
  have hpow : ((a - b) ^ 2) ^ (n + 1) = ((a - b) ^ (n + 1)) ^ 2 := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 (n + 1)]
  rw [hpow]
  exact hsquare

/-- Pointwise scalar comparison for every positive integer exponent. -/
theorem power_difference_sq_lower (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (r : ℕ) (hr : 1 ≤ r) :
    ((a - b) ^ 2) ^ r ≤ (a ^ r - b ^ r) ^ 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rcases le_total b a with hba | hab
  · exact power_difference_sq_lower_of_le a b ha hb hba n
  · have h := power_difference_sq_lower_of_le b a hb ha hab n
    have hleft : (b - a) ^ 2 = (a - b) ^ 2 := by ring
    have hright : (b ^ (n + 1) - a ^ (n + 1)) ^ 2 =
        (a ^ (n + 1) - b ^ (n + 1)) ^ 2 := by ring
    simpa only [hleft, hright] using h

/-- The scalar spectral-overlap Jensen estimate, for positive integer `r`.
The index type can in particular be a product of two finite spectral indices. -/
theorem overlap_power_jensen {κ : Type*} [Fintype κ]
    (w x y : κ → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (r : ℕ) (hr : 1 ≤ r) :
    (∑ i, w i * (x i - y i) ^ 2) ^ r ≤
      ∑ i, w i * (x i ^ r - y i ^ r) ^ 2 := by
  have hj := (convexOn_pow (𝕜 := ℝ) r).map_sum_le
    (t := Finset.univ) (w := w) (p := fun i => (x i - y i) ^ 2)
    (fun i _ => hw i) hsum (fun i _ => sq_nonneg (x i - y i))
  calc
    (∑ i, w i * (x i - y i) ^ 2) ^ r ≤
        ∑ i, w i * ((x i - y i) ^ 2) ^ r := by
      simpa only [smul_eq_mul] using hj
    _ ≤ ∑ i, w i * (x i ^ r - y i ^ r) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left
        (power_difference_sq_lower (x i) (y i) (hx i) (hy i) r hr) (hw i)

theorem rpow_difference_sq_lower_of_le (a b : ℝ) (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hba : b ≤ a) (r : ℝ) (hr : 1 ≤ r) :
    ((a - b) ^ 2) ^ r ≤ (a ^ r - b ^ r) ^ 2 := by
  have hsuper := Real.add_rpow_le_rpow_add hb (sub_nonneg.2 hba) hr
  rw [add_sub_cancel] at hsuper
  have hle : (a - b) ^ r ≤ a ^ r - b ^ r := by linarith
  rw [← Real.rpow_pow_comm (sub_nonneg.2 hba) r 2]
  exact pow_le_pow_left₀ (Real.rpow_nonneg (sub_nonneg.2 hba) r) hle 2

/-- The pointwise comparison also holds for every real exponent at least one. -/
theorem rpow_difference_sq_lower (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (r : ℝ) (hr : 1 ≤ r) :
    ((a - b) ^ 2) ^ r ≤ (a ^ r - b ^ r) ^ 2 := by
  rcases le_total b a with hba | hab
  · exact rpow_difference_sq_lower_of_le a b ha hb hba r hr
  · have h := rpow_difference_sq_lower_of_le b a hb ha hab r hr
    have hleft : (b - a) ^ 2 = (a - b) ^ 2 := by ring
    have hright : (b ^ r - a ^ r) ^ 2 = (a ^ r - b ^ r) ^ 2 := by ring
    simpa only [hleft, hright] using h

/-- Full scalar spectral-overlap estimate, including half-integer exponents
`r=s/2` for odd integers `s`. The weights are any finite probability vector. -/
theorem overlap_rpow_jensen {κ : Type*} [Fintype κ]
    (w x y : κ → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (r : ℝ) (hr : 1 ≤ r) :
    (∑ i, w i * (x i - y i) ^ 2) ^ r ≤
      ∑ i, w i * (x i ^ r - y i ^ r) ^ 2 := by
  have hj := (convexOn_rpow hr).map_sum_le
    (t := Finset.univ) (w := w) (p := fun i => (x i - y i) ^ 2)
    (fun i _ => hw i) hsum (fun i _ => sq_nonneg (x i - y i))
  calc
    (∑ i, w i * (x i - y i) ^ 2) ^ r ≤
        ∑ i, w i * ((x i - y i) ^ 2) ^ r := by
      simpa only [smul_eq_mul] using hj
    _ ≤ ∑ i, w i * (x i ^ r - y i ^ r) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left
        (rpow_difference_sq_lower (x i) (y i) (hx i) (hy i) r hr) (hw i)

#print axioms commutator_gap_twice
#print axioms commutator_gap_identity
#print axioms commutator_gap_nonnegative
#print axioms commutator_gap_zero_iff
#print axioms power_difference_sq_lower
#print axioms overlap_power_jensen
#print axioms rpow_difference_sq_lower
#print axioms overlap_rpow_jensen

end MO485413.HighDimension
