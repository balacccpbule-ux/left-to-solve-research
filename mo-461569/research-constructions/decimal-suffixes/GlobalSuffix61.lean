import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic

namespace DecimalSquareSuffixes

private theorem ten_pow_mod_eleven (exponent : ℕ) :
    10 ^ exponent % 11 = 1 ∨ 10 ^ exponent % 11 = 10 := by
  induction exponent with
  | zero => norm_num
  | succ exponent ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> norm_num [h]

private theorem square_mod_eleven (n : ℕ) :
    n ^ 2 % 11 ≠ 6 ∧ n ^ 2 % 11 ≠ 8 := by
  have table : ∀ r : Fin 11, (r.val ^ 2 % 11 ≠ 6 ∧ r.val ^ 2 % 11 ≠ 8) := by decide
  have h := table ⟨n % 11, Nat.mod_lt _ (by decide)⟩
  change (n % 11) ^ 2 % 11 ≠ 6 ∧ (n % 11) ^ 2 % 11 ≠ 8 at h
  constructor
  · rw [Nat.pow_mod]
    exact h.1
  · rw [Nat.pow_mod]
    exact h.2

private theorem square_mod_eight (n : ℕ) : n ^ 2 % 8 ≠ 5 := by
  have table : ∀ r : Fin 8, r.val ^ 2 % 8 ≠ 5 := by decide
  have h := table ⟨n % 8, Nat.mod_lt _ (by decide)⟩
  change (n % 8) ^ 2 % 8 ≠ 5 at h
  rw [Nat.pow_mod]
  exact h

/-- This is the exact sparse equation for a square of decimal digit sum nine
whose final two digits are 61. It has no solution, with no root digit bound. -/
theorem no_suffix_sixty_one (n a b : ℕ)
    (hsq : n ^ 2 = 100 * (10 ^ a + 10 ^ b) + 61) : False := by
  have pa := ten_pow_mod_eleven a
  have pb := ten_pow_mod_eleven b
  have not_squares := square_mod_eleven n
  have hm : n ^ 2 % 11 = (10 ^ a % 11 + 10 ^ b % 11 + 6) % 11 := by
    rw [hsq]
    norm_num [Nat.add_mod, Nat.mul_mod]
  have ha : 10 ^ a % 11 = 10 := by omega
  have hb : 10 ^ b % 11 = 10 := by omega
  cases a with
  | zero => norm_num at ha
  | succ a =>
    cases b with
    | zero => norm_num at hb
    | succ b =>
      have da : 8 ∣ 100 * 10 ^ (a + 1) := by
        refine ⟨125 * 10 ^ a, ?_⟩
        rw [pow_succ]
        ring
      have db : 8 ∣ 100 * 10 ^ (b + 1) := by
        refine ⟨125 * 10 ^ b, ?_⟩
        rw [pow_succ]
        ring
      have ds : 8 ∣ 100 * (10 ^ (a + 1) + 10 ^ (b + 1)) := by
        rw [Nat.mul_add]
        exact dvd_add da db
      have hm8 : n ^ 2 % 8 = 5 := by
        rw [hsq, Nat.add_mod, Nat.mod_eq_zero_of_dvd ds]
      exact square_mod_eight n hm8

abbrev decimalWeight (n : ℕ) : ℕ := (Nat.digits 10 n).sum

private theorem weight_split (n : ℕ) :
    decimalWeight n = n % 10 + decimalWeight (n / 10) := by
  by_cases hn : n = 0
  · subst n
    simp
  · change (Nat.digits 10 n).sum = n % 10 + (Nat.digits 10 (n / 10)).sum
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn, List.sum_cons]

theorem weight_zero (n : ℕ) : decimalWeight n = 0 → n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hs
    by_cases hn : n = 0
    · exact hn
    have hlt : n / 10 < n := Nat.div_lt_self (by omega) (by decide)
    have split := weight_split n
    have hq : decimalWeight (n / 10) = 0 := by omega
    have hzero := ih (n / 10) hlt hq
    have equation := Nat.mod_add_div n 10
    omega

theorem weight_one (n : ℕ) : decimalWeight n = 1 → ∃ a : ℕ, n = 10 ^ a := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hs
    by_cases hn : n = 0
    · subst n
      simp [decimalWeight] at hs
    have hlt : n / 10 < n := Nat.div_lt_self (by omega) (by decide)
    have split := weight_split n
    have equation := Nat.mod_add_div n 10
    have cases : n % 10 = 0 ∨ n % 10 = 1 := by omega
    rcases cases with hrem | hrem
    · have hq : decimalWeight (n / 10) = 1 := by omega
      obtain ⟨a, ha⟩ := ih (n / 10) hlt hq
      refine ⟨a + 1, ?_⟩
      calc
        n = 10 * (n / 10) := by omega
        _ = 10 * 10 ^ a := by rw [ha]
        _ = 10 ^ (a + 1) := by rw [pow_succ]; ring
    · have hq : decimalWeight (n / 10) = 0 := by omega
      have hzero := weight_zero (n / 10) hq
      refine ⟨0, ?_⟩
      norm_num
      omega

theorem weight_two (n : ℕ) : decimalWeight n = 2 →
    ∃ a b : ℕ, n = 10 ^ a + 10 ^ b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hs
    by_cases hn : n = 0
    · subst n
      simp [decimalWeight] at hs
    have hlt : n / 10 < n := Nat.div_lt_self (by omega) (by decide)
    have split := weight_split n
    have equation := Nat.mod_add_div n 10
    have cases : n % 10 = 0 ∨ n % 10 = 1 ∨ n % 10 = 2 := by omega
    rcases cases with hrem | hrem | hrem
    · have hq : decimalWeight (n / 10) = 2 := by omega
      obtain ⟨a, b, hab⟩ := ih (n / 10) hlt hq
      refine ⟨a + 1, b + 1, ?_⟩
      calc
        n = 10 * (n / 10) := by omega
        _ = 10 ^ (a + 1) + 10 ^ (b + 1) := by rw [hab, pow_succ, pow_succ]; ring
    · have hq : decimalWeight (n / 10) = 1 := by omega
      obtain ⟨a, ha⟩ := weight_one (n / 10) hq
      refine ⟨0, a + 1, ?_⟩
      calc
        n = 10 * (n / 10) + 1 := by omega
        _ = 10 ^ 0 + 10 ^ (a + 1) := by rw [ha, pow_succ]; ring
    · have hq : decimalWeight (n / 10) = 0 := by omega
      have hzero := weight_zero (n / 10) hq
      refine ⟨0, 0, ?_⟩
      norm_num
      omega

/-- Complete exclusion stated in terms of the actual decimal digits of n². -/
theorem digit_sum_nine_excludes_suffix_sixty_one (n : ℕ)
    (hsum : decimalWeight (n ^ 2) = 9) (hsuffix : n ^ 2 % 100 = 61) : False := by
  have split0 := weight_split (n ^ 2)
  have split1 := weight_split (n ^ 2 / 10)
  have hlow : n ^ 2 % 10 = 1 := by omega
  have hnext : n ^ 2 / 10 % 10 = 6 := by omega
  have hdiv : n ^ 2 / 10 / 10 = n ^ 2 / 100 := by omega
  have hupper : decimalWeight (n ^ 2 / 100) = 2 := by
    rw [hlow] at split0
    rw [hnext, hdiv] at split1
    omega
  obtain ⟨a, b, hab⟩ := weight_two (n ^ 2 / 100) hupper
  have equation := Nat.mod_add_div (n ^ 2) 100
  have hs : n ^ 2 = 100 * (10 ^ a + 10 ^ b) + 61 := by omega
  exact no_suffix_sixty_one n a b hs

end DecimalSquareSuffixes
