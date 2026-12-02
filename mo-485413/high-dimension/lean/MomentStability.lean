import Mathlib

/-!
Weighted stability for the triangular moment Euler recurrence. The weight 3^j
makes the off-diagonal convolution substochastic. Bounds are upper bounds;
nonnegativity of the error array itself is not needed.
-/

namespace MO485413.HighDimension

open scoped BigOperators
open Finset

theorem full_geometric_convolution_bound (j : ℕ) :
    (∑ m ∈ range j, (2 : ℝ) ^ m * 3 ^ (j - 1 - m)) ≤ 3 ^ j := by
  rw [geom₂_sum (by norm_num : (2 : ℝ) ≠ 3) j]
  norm_num
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j]

/-- The off-diagonal row mass is at most the selected weight. -/
theorem triangular_weight_sum (j : ℕ) :
    (∑ m ∈ Ico 1 j, (2 : ℝ) ^ (m - 1) * 3 ^ (j - m)) ≤ 3 ^ j := by
  calc
    (∑ m ∈ Ico 1 j, (2 : ℝ) ^ (m - 1) * 3 ^ (j - m)) =
        ∑ m ∈ range (j - 1), (2 : ℝ) ^ m * 3 ^ (j - 1 - m) := by
      rw [sum_Ico_eq_sum_range]
      apply sum_congr rfl
      intro m _
      congr 2 <;> omega
    _ ≤ ∑ m ∈ range j, (2 : ℝ) ^ m * 3 ^ (j - 1 - m) := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le j 1))
      intro m _ _
      positivity
    _ ≤ 3 ^ j := full_geometric_convolution_bound j

/-- Initial error `C*3^j` and one-step error `epsilon*3^j` accumulate at most
linearly in the number of Euler steps. All rows `j <= d` are covered, including 0. -/
theorem triangular_euler_stability (d : ℕ) (hd : 0 < d)
    (epsilon C : ℝ) (hepsilon : 0 ≤ epsilon) (hC : 0 ≤ C)
    (E : ℕ → ℕ → ℝ)
    (hinitial : ∀ j ≤ d, E 0 j ≤ C * 3 ^ j)
    (hstep : ∀ k j, j ≤ d →
      E (k + 1) j ≤ (1 - (j : ℝ) / d) * E k j +
        ((j : ℝ) / d) * (∑ m ∈ Ico 1 j, (2 : ℝ) ^ (m - 1) * E k (j - m)) +
        epsilon * 3 ^ j) :
    ∀ k j, j ≤ d → E k j ≤ (C + (k : ℝ) * epsilon) * 3 ^ j := by
  intro k
  induction k with
  | zero => simpa using hinitial
  | succ k ih =>
    intro j hj
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have hjR : (j : ℝ) ≤ d := by exact_mod_cast hj
    have ha0 : (0 : ℝ) ≤ (j : ℝ) / d := div_nonneg (Nat.cast_nonneg j) hdR.le
    have ha1 : (j : ℝ) / d ≤ 1 := (div_le_one hdR).2 hjR
    have hconstant : 0 ≤ C + (k : ℝ) * epsilon := by positivity
    have hsum : (∑ m ∈ Ico 1 j, (2 : ℝ) ^ (m - 1) * E k (j - m)) ≤
        (C + (k : ℝ) * epsilon) * 3 ^ j := by
      calc
        (∑ m ∈ Ico 1 j, (2 : ℝ) ^ (m - 1) * E k (j - m)) ≤
            ∑ m ∈ Ico 1 j, (2 : ℝ) ^ (m - 1) *
              ((C + (k : ℝ) * epsilon) * 3 ^ (j - m)) := by
          apply sum_le_sum
          intro m _
          exact mul_le_mul_of_nonneg_left (ih (j - m) ((Nat.sub_le j m).trans hj))
            (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (m - 1))
        _ = (C + (k : ℝ) * epsilon) *
            (∑ m ∈ Ico 1 j, (2 : ℝ) ^ (m - 1) * 3 ^ (j - m)) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro m _
          ring
        _ ≤ (C + (k : ℝ) * epsilon) * 3 ^ j :=
          mul_le_mul_of_nonneg_left (triangular_weight_sum j) hconstant
    calc
      E (k + 1) j ≤ (1 - (j : ℝ) / d) * E k j +
          ((j : ℝ) / d) * (∑ m ∈ Ico 1 j, (2 : ℝ) ^ (m - 1) * E k (j - m)) +
          epsilon * 3 ^ j := hstep k j hj
      _ ≤ (1 - (j : ℝ) / d) * ((C + (k : ℝ) * epsilon) * 3 ^ j) +
          ((j : ℝ) / d) * ((C + (k : ℝ) * epsilon) * 3 ^ j) + epsilon * 3 ^ j :=
        add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left (ih j hj) (sub_nonneg.2 ha1))
          (mul_le_mul_of_nonneg_left hsum ha0)) (le_refl _)
      _ = (C + ((k + 1 : ℕ) : ℝ) * epsilon) * 3 ^ j := by
        push_cast
        ring

/-- Zero initial errors give precisely `k * epsilon * 3^j`. -/
theorem triangular_euler_zero_initial (d : ℕ) (hd : 0 < d)
    (epsilon : ℝ) (hepsilon : 0 ≤ epsilon) (E : ℕ → ℕ → ℝ)
    (hinitial : ∀ j ≤ d, E 0 j = 0)
    (hstep : ∀ k j, j ≤ d →
      E (k + 1) j ≤ (1 - (j : ℝ) / d) * E k j +
        ((j : ℝ) / d) * (∑ m ∈ Ico 1 j, (2 : ℝ) ^ (m - 1) * E k (j - m)) +
        epsilon * 3 ^ j) :
    ∀ k j, j ≤ d → E k j ≤ (k : ℝ) * epsilon * 3 ^ j := by
  have h := triangular_euler_stability d hd epsilon 0 hepsilon (by norm_num) E
    (by intro j hj; simp [hinitial j hj]) hstep
  simpa only [zero_add] using h

/-- In particular the accumulated error is uniform over at most `d` Euler steps. -/
theorem triangular_euler_uniform (d : ℕ) (hd : 0 < d)
    (epsilon : ℝ) (hepsilon : 0 ≤ epsilon) (E : ℕ → ℕ → ℝ)
    (hinitial : ∀ j ≤ d, E 0 j = 0)
    (hstep : ∀ k j, j ≤ d →
      E (k + 1) j ≤ (1 - (j : ℝ) / d) * E k j +
        ((j : ℝ) / d) * (∑ m ∈ Ico 1 j, (2 : ℝ) ^ (m - 1) * E k (j - m)) +
        epsilon * 3 ^ j) :
    ∀ k ≤ d, ∀ j ≤ d, E k j ≤ (d : ℝ) * epsilon * 3 ^ j := by
  intro k hk j hj
  calc
    E k j ≤ (k : ℝ) * epsilon * 3 ^ j :=
      triangular_euler_zero_initial d hd epsilon hepsilon E hinitial hstep k j hj
    _ ≤ (d : ℝ) * epsilon * 3 ^ j := by
      gcongr

#print axioms triangular_weight_sum
#print axioms triangular_euler_stability
#print axioms triangular_euler_zero_initial
#print axioms triangular_euler_uniform

end MO485413.HighDimension
