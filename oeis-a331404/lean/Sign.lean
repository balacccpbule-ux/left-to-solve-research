import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
Coefficient positivity forced by the rational Cayley-transform ODE.
No coefficient sign is included among the hypotheses.
-/

noncomputable section

namespace A331404.Sign

open PowerSeries

def NonnegativeThrough (A : PowerSeries ℚ) (n : ℕ) : Prop :=
  ∀ i : ℕ, i ≤ n → 0 ≤ coeff i A

lemma coeff_mul_nonnegative_through (A B : PowerSeries ℚ) (n : ℕ)
    (hA : NonnegativeThrough A n) (hB : NonnegativeThrough B n) :
    0 ≤ coeff n (A * B) := by
  rw [coeff_mul]
  apply Finset.sum_nonneg
  intro p hp
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  exact mul_nonneg (hA p.1 (by omega)) (hB p.2 (by omega))

lemma pow_nonnegative_through (A : PowerSeries ℚ) (n k : ℕ)
    (hA : NonnegativeThrough A n) : NonnegativeThrough (A ^ k) n := by
  induction k with
  | zero =>
    intro i hi
    simp only [pow_zero, coeff_one]
    split_ifs <;> norm_num
  | succ k ih =>
    intro i hi
    rw [pow_succ]
    exact coeff_mul_nonnegative_through _ _ i
      (fun j hj => ih j (by omega)) (fun j hj => hA j (by omega))

lemma coeff_mul_derivative_nonnegative (A r : PowerSeries ℚ) (n : ℕ)
    (hzero : coeff 0 A = 0)
    (hA : NonnegativeThrough A n) (hr : NonnegativeThrough r n) :
    0 ≤ coeff n (A * derivative ℚ r) := by
  rw [coeff_mul]
  apply Finset.sum_nonneg
  intro p hp
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  by_cases hfirst : p.1 = 0
  · simp [hfirst, hzero]
  · rw [coeff_derivative]
    exact mul_nonneg (hA p.1 (by omega))
      (mul_nonneg (hr (p.2 + 1) (by omega)) (by positivity))

def CayleyODE (r : PowerSeries ℚ) : Prop :=
  2 * derivative ℚ r = 1 + 2 * r ^ 2 + r ^ 4 + 6 * (r ^ 2 * derivative ℚ r)

lemma cayley_ode_of_polynomial_equation (r : PowerSeries ℚ)
    (h : 2 * (1 - 3 * r ^ 2) * derivative ℚ r = (1 + r ^ 2) ^ 2) : CayleyODE r := by
  unfold CayleyODE
  linear_combination h

lemma cayley_ode_coefficients (r : PowerSeries ℚ) (hode : CayleyODE r) (n : ℕ) :
    2 * (coeff (n + 1) r * (n + 1 : ℚ)) =
      (if n = 0 then 1 else 0) + 2 * coeff n (r ^ 2) + coeff n (r ^ 4) +
        6 * coeff n (r ^ 2 * derivative ℚ r) := by
  have h := congrArg (coeff n) hode
  change coeff n (C 2 * derivative ℚ r) =
    coeff n (1 + C 2 * r ^ 2 + r ^ 4 + C 6 * (r ^ 2 * derivative ℚ r)) at h
  simpa only [coeff_C_mul, map_add, coeff_one, coeff_derivative] using h

/-- The zero-initial-value ODE forces every coefficient to be nonnegative. -/
theorem cayley_coeff_nonnegative (r : PowerSeries ℚ) (hzero : coeff 0 r = 0)
    (hode : CayleyODE r) (n : ℕ) : 0 ≤ coeff n r := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact le_of_eq hzero.symm
    | succ n =>
      have hprev : NonnegativeThrough r n := fun i hi => ih i (by omega)
      have hsquare := pow_nonnegative_through r n 2 hprev
      have hfourth := pow_nonnegative_through r n 4 hprev
      have hzsquare : coeff 0 (r ^ 2) = 0 := by
        have hcc : constantCoeff r = 0 := by
          simpa only [coeff_zero_eq_constantCoeff_apply] using hzero
        simp [coeff_zero_eq_constantCoeff_apply, map_pow, hcc]
      have hproduct := coeff_mul_derivative_nonnegative (r ^ 2) r n hzsquare hsquare hprev
      have h := cayley_ode_coefficients r hode n
      have hconst : (0 : ℚ) ≤ if n = 0 then 1 else 0 := by split_ifs <;> norm_num
      have hn : (0 : ℚ) < n + 1 := by positivity
      have hsq := hsquare n le_rfl
      have hfour := hfourth n le_rfl
      nlinarith

lemma coeff_mul_positive_of (A B : PowerSeries ℚ)
    (hA : ∀ n, 0 ≤ coeff n A) (hB : ∀ n, 0 ≤ coeff n B)
    (i j : ℕ) (hi : 0 < coeff i A) (hj : 0 < coeff j B) :
    0 < coeff (i + j) (A * B) := by
  rw [coeff_mul]
  have hmem : (i, j) ∈ Finset.HasAntidiagonal.antidiagonal (i + j) := by
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  have hsum := Finset.single_le_sum
    (fun p _ => mul_nonneg (hA p.1) (hB p.2)) hmem
  exact lt_of_lt_of_le (mul_pos hi hj) hsum

theorem cayley_first_coefficient_positive (r : PowerSeries ℚ)
    (hzero : coeff 0 r = 0) (hode : CayleyODE r) : 0 < coeff 1 r := by
  have hcc : constantCoeff r = 0 := by
    simpa only [coeff_zero_eq_constantCoeff_apply] using hzero
  have h := cayley_ode_coefficients r hode 0
  simp [coeff_zero_eq_constantCoeff_apply, map_pow, map_mul, hcc] at h
  linarith

/-- Every odd coefficient is strictly positive for the actual zero-initial-value ODE. -/
theorem cayley_odd_coefficient_positive (r : PowerSeries ℚ)
    (hzero : coeff 0 r = 0) (hode : CayleyODE r) (m : ℕ) :
    0 < coeff (2 * m + 1) r := by
  have hnonneg := cayley_coeff_nonnegative r hzero hode
  have hfirst := cayley_first_coefficient_positive r hzero hode
  induction m with
  | zero => simpa using hfirst
  | succ m ih =>
    have hsquare : 0 < coeff (2 * m + 2) (r ^ 2) := by
      have h := coeff_mul_positive_of r r hnonneg hnonneg 1 (2 * m + 1) hfirst ih
      have hindex : 1 + (2 * m + 1) = 2 * m + 2 := by omega
      simpa only [pow_two, hindex] using h
    have hprev : NonnegativeThrough r (2 * m + 2) := fun i _ => hnonneg i
    have hsquares := pow_nonnegative_through r (2 * m + 2) 2 hprev
    have hfour := (pow_nonnegative_through r (2 * m + 2) 4 hprev) _ le_rfl
    have hzsquare : coeff 0 (r ^ 2) = 0 := by
      have hcc : constantCoeff r = 0 := by
        simpa only [coeff_zero_eq_constantCoeff_apply] using hzero
      simp [coeff_zero_eq_constantCoeff_apply, map_pow, hcc]
    have hproduct := coeff_mul_derivative_nonnegative (r ^ 2) r (2 * m + 2)
      hzsquare hsquares hprev
    have h := cayley_ode_coefficients r hode (2 * m + 2)
    rw [if_neg (by omega)] at h
    have hn : (0 : ℚ) < (2 * m + 2 : ℕ) + 1 := by positivity
    have htarget : 0 < coeff ((2 * m + 2) + 1) r := by nlinarith
    have hindex : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
    simpa only [hindex] using htarget

lemma coeff_mul_nonnegative_from_previous (A B : PowerSeries ℚ) (n : ℕ)
    (hzero : coeff 0 A = 0) (hA : NonnegativeThrough A n)
    (hB : ∀ i : ℕ, i < n → 0 ≤ coeff i B) : 0 ≤ coeff n (A * B) := by
  rw [coeff_mul]
  apply Finset.sum_nonneg
  intro p hp
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  by_cases hfirst : p.1 = 0
  · simp [hfirst, hzero]
  · exact mul_nonneg (hA p.1 (by omega)) (hB p.2 (by omega))

def denominatorInverse (r : PowerSeries ℚ) : PowerSeries ℚ := (1 - 3 * r ^ 2)⁻¹

def evenModel (r : PowerSeries ℚ) : PowerSeries ℚ := (1 - r ^ 2) * denominatorInverse r

def oddModel (r : PowerSeries ℚ) : PowerSeries ℚ := C 2 * (r * denominatorInverse r)

lemma denominator_equation (r : PowerSeries ℚ) (hzero : coeff 0 r = 0) :
    denominatorInverse r = 1 + 3 * (r ^ 2 * denominatorInverse r) := by
  have hcc : constantCoeff r = 0 := by
    simpa only [coeff_zero_eq_constantCoeff_apply] using hzero
  have hunit : constantCoeff (1 - 3 * r ^ 2) ≠ 0 := by
    simp [map_sub, map_mul, map_pow, hcc]
  have hinv := PowerSeries.mul_inv_cancel (1 - 3 * r ^ 2) hunit
  unfold denominatorInverse
  linear_combination hinv

lemma denominator_zero (r : PowerSeries ℚ) (hzero : coeff 0 r = 0) :
    coeff 0 (denominatorInverse r) = 1 := by
  have hcc : constantCoeff r = 0 := by
    simpa only [coeff_zero_eq_constantCoeff_apply] using hzero
  simp [denominatorInverse, coeff_zero_eq_constantCoeff_apply, constantCoeff_inv,
    map_sub, map_mul, map_pow, hcc]

theorem denominator_coefficient_nonnegative (r : PowerSeries ℚ)
    (hzero : coeff 0 r = 0) (hode : CayleyODE r) (n : ℕ) :
    0 ≤ coeff n (denominatorInverse r) := by
  have hr := cayley_coeff_nonnegative r hzero hode
  have hzsquare : coeff 0 (r ^ 2) = 0 := by
    have hcc : constantCoeff r = 0 := by
      simpa only [coeff_zero_eq_constantCoeff_apply] using hzero
    simp [coeff_zero_eq_constantCoeff_apply, map_pow, hcc]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hsquare := pow_nonnegative_through r n 2 (fun i _ => hr i)
    have hprod := coeff_mul_nonnegative_from_previous (r ^ 2) (denominatorInverse r)
      n hzsquare hsquare ih
    have h := congrArg (coeff n) (denominator_equation r hzero)
    change coeff n (denominatorInverse r) = coeff n (1 + C 3 * (r ^ 2 * denominatorInverse r)) at h
    simp only [map_add, coeff_one, coeff_C_mul] at h
    have hconst : (0 : ℚ) ≤ if n = 0 then 1 else 0 := by split_ifs <;> norm_num
    linarith

lemma evenModel_eq (r : PowerSeries ℚ) (hzero : coeff 0 r = 0) :
    evenModel r = 1 + 2 * (r ^ 2 * denominatorInverse r) := by
  have h := denominator_equation r hzero
  unfold evenModel
  linear_combination h

lemma square_even_coefficient_positive (r : PowerSeries ℚ)
    (hzero : coeff 0 r = 0) (hode : CayleyODE r) (m : ℕ) :
    0 < coeff (2 * m + 2) (r ^ 2) := by
  have hr := cayley_coeff_nonnegative r hzero hode
  have h := coeff_mul_positive_of r r hr hr 1 (2 * m + 1)
    (cayley_first_coefficient_positive r hzero hode)
    (cayley_odd_coefficient_positive r hzero hode m)
  have hindex : 1 + (2 * m + 1) = 2 * m + 2 := by omega
  simpa only [pow_two, hindex] using h

/-- The even part of the Cayley model is positive at every even index. -/
theorem evenModel_even_coefficient_positive (r : PowerSeries ℚ)
    (hzero : coeff 0 r = 0) (hode : CayleyODE r) (m : ℕ) :
    0 < coeff (2 * m) (evenModel r) := by
  have hd := denominator_coefficient_nonnegative r hzero hode
  have hr := cayley_coeff_nonnegative r hzero hode
  have hs : ∀ n, 0 ≤ coeff n (r ^ 2) := fun n =>
    (pow_nonnegative_through r n 2 (fun i _ => hr i)) n le_rfl
  cases m with
  | zero =>
    have hcc : constantCoeff r = 0 := by
      simpa only [coeff_zero_eq_constantCoeff_apply] using hzero
    simp [evenModel, map_mul, map_sub, map_pow,
      hcc, ← coeff_zero_eq_constantCoeff_apply, denominator_zero r hzero]
  | succ m =>
    have hpos := coeff_mul_positive_of (r ^ 2) (denominatorInverse r) hs hd
      (2 * m + 2) 0 (square_even_coefficient_positive r hzero hode m)
      (by rw [denominator_zero r hzero]; norm_num)
    simp only [Nat.add_zero] at hpos
    have h := congrArg (coeff (2 * m + 2)) (evenModel_eq r hzero)
    change coeff (2 * m + 2) (evenModel r) =
      coeff (2 * m + 2) (1 + C 2 * (r ^ 2 * denominatorInverse r)) at h
    simp only [map_add, coeff_one, coeff_C_mul] at h
    rw [if_neg (by omega)] at h
    have htarget : 0 < coeff (2 * m + 2) (evenModel r) := by linarith
    have hindex : 2 * (m + 1) = 2 * m + 2 := by omega
    simpa only [hindex] using htarget

/-- The odd part of the Cayley model is positive at every odd index. -/
theorem oddModel_odd_coefficient_positive (r : PowerSeries ℚ)
    (hzero : coeff 0 r = 0) (hode : CayleyODE r) (m : ℕ) :
    0 < coeff (2 * m + 1) (oddModel r) := by
  have hr := cayley_coeff_nonnegative r hzero hode
  have hd := denominator_coefficient_nonnegative r hzero hode
  have hpos := coeff_mul_positive_of r (denominatorInverse r) hr hd (2 * m + 1) 0
    (cayley_odd_coefficient_positive r hzero hode m)
    (by rw [denominator_zero r hzero]; norm_num)
  simp only [Nat.add_zero] at hpos
  unfold oddModel
  rw [coeff_C_mul]
  linarith

end A331404.Sign

#print axioms A331404.Sign.cayley_coeff_nonnegative
#print axioms A331404.Sign.cayley_odd_coefficient_positive
#print axioms A331404.Sign.evenModel_even_coefficient_positive
#print axioms A331404.Sign.oddModel_odd_coefficient_positive
