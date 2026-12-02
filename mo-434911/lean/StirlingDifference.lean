import Mathlib

/-! Integer finite differences for the inner sum in MathOverflow question 434911.
All identities here are independent of the conjectural recurrence for A329369. -/

namespace MO434911

open scoped fwdDiff
open Finset

/-- Generalized Stirling numbers at an integer base point. -/
def generalizedStirling (x : ℤ) : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | p + 1, 0 => x ^ (p + 1)
  | p + 1, j + 1 =>
    (x + (j : ℤ) + 1) * generalizedStirling x p (j + 1) + generalizedStirling x p j

lemma fwdDiff_iter_mul_linear (f : ℤ → ℤ) (j : ℕ) (x : ℤ) :
    (fwdDiff (1 : ℤ))^[j + 1] (fun t ↦ t * f t) x =
      (x + (j : ℤ) + 1) * (fwdDiff (1 : ℤ))^[j + 1] f x +
        ((j : ℤ) + 1) * (fwdDiff (1 : ℤ))^[j] f x := by
  induction j generalizing x with
  | zero => simp [fwdDiff]; ring
  | succ j ih =>
    rw [Function.iterate_succ_apply', fwdDiff]
    rw [ih, ih]
    simp only [Nat.cast_add, Nat.cast_one]
    simp only [Function.iterate_succ_apply', fwdDiff]
    ring

/-- The factorial clears all denominators in the divided finite difference. -/
theorem fwdDiff_pow_eq_factorial_mul (p j : ℕ) (x : ℤ) :
    (fwdDiff (1 : ℤ))^[j] (fun t : ℤ ↦ t ^ p) x =
      (j.factorial : ℤ) * generalizedStirling x p j := by
  induction p generalizing j x with
  | zero =>
    cases j with
    | zero => simp [generalizedStirling]
    | succ j =>
      rw [fwdDiff_iter_pow_eq_zero_of_lt (by omega : 0 < j + 1)]
      simp [generalizedStirling]
  | succ p ih =>
    cases j with
    | zero => simp [generalizedStirling]
    | succ j =>
      have hpow : (fun t : ℤ ↦ t ^ (p + 1)) = (fun t : ℤ ↦ t * t ^ p) := by
        funext t
        ring
      rw [hpow, fwdDiff_iter_mul_linear, ih, ih]
      simp only [generalizedStirling, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]
      ring

/-- At base point zero these are the ordinary Stirling numbers of the second kind. -/
theorem generalizedStirling_zero (p j : ℕ) :
    generalizedStirling 0 p j = (Nat.stirlingSecond p j : ℤ) := by
  induction p generalizing j with
  | zero => cases j <;> simp [generalizedStirling, Nat.stirlingSecond]
  | succ p ih =>
    cases j with
    | zero => simp [generalizedStirling, Nat.stirlingSecond]
    | succ j =>
      simp [generalizedStirling, Nat.stirlingSecond, ih, Nat.cast_add, Nat.cast_mul]

/-- The exact binomial sum occurring in MO-434911 is an iterated forward difference. -/
theorem binomial_power_sum_eq_fwdDiff (p j : ℕ) (i : ℤ) :
    (∑ k ∈ range (j + 1), (-1 : ℤ) ^ k * (j.choose k : ℤ) * (i - k) ^ p) =
      (fwdDiff (1 : ℤ))^[j] (fun t : ℤ ↦ t ^ p) (i - j) := by
  rw [fwdDiff_iter_eq_sum_shift]
  rw [← sum_range_reflect (fun k ↦
    (-1 : ℤ) ^ k * (j.choose k : ℤ) * (i - k) ^ p) (j + 1)]
  apply sum_congr rfl
  intro k hk
  have hkj : k ≤ j := by have := mem_range.mp hk; omega
  simp only [Nat.add_sub_cancel, Nat.choose_symm hkj, zsmul_eq_mul,
    nsmul_eq_mul, mul_one]
  rw [Nat.cast_sub hkj]
  congr 2
  ring

/-- Factorial-free form of the inner sum in the full original MO-434911 formula.
It also proves that the inner sum is divisible by `j!` over the integers. -/
theorem binomial_power_sum_eq_factorial_mul (p j : ℕ) (i : ℤ) :
    (∑ k ∈ range (j + 1), (-1 : ℤ) ^ k * (j.choose k : ℤ) * (i - k) ^ p) =
      (j.factorial : ℤ) * generalizedStirling (i - j) p j := by
  rw [binomial_power_sum_eq_fwdDiff, fwdDiff_pow_eq_factorial_mul]

theorem factorial_dvd_binomial_power_sum (p j : ℕ) (i : ℤ) :
    (j.factorial : ℤ) ∣
      ∑ k ∈ range (j + 1), (-1 : ℤ) ^ k * (j.choose k : ℤ) * (i - k) ^ p := by
  rw [binomial_power_sum_eq_factorial_mul]
  exact dvd_mul_right _ _

/-- The divided difference in the original rational formula is an integer. -/
theorem divided_binomial_power_sum_eq_generalizedStirling (p j : ℕ) (i : ℤ) :
    (∑ k ∈ range (j + 1), (-1 : ℚ) ^ k * (j.choose k : ℚ) * ((i : ℚ) - k) ^ p) /
        (j.factorial : ℚ) =
      (generalizedStirling (i - j) p j : ℚ) := by
  have h := congrArg (fun z : ℤ ↦ (z : ℚ))
    (binomial_power_sum_eq_factorial_mul p j i)
  push_cast at h
  rw [h]
  field_simp

theorem generalizedStirling_eq_zero_of_lt {p j : ℕ} (h : p < j) (x : ℤ) :
    generalizedStirling x p j = 0 := by
  have hd := congr_fun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℤ) h) x
  rw [fwdDiff_pow_eq_factorial_mul] at hd
  have hfac : (j.factorial : ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  exact (mul_eq_zero.mp hd).resolve_left hfac

end MO434911
