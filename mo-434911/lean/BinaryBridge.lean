import Mathlib

/-! An all-natural-index bridge from the defining binary recurrence of A329369
to the binomial transform used in the MathOverflow 434911 identity.
No value of A329369, nor the conjectured closed form, is assumed. -/

namespace MO434911

open Finset

variable {R : Type*} [CommSemiring R]

/-- The number of trailing zeroes of `2^m * (2*v+1)` is `m`, using only
the two defining recurrence equations for the trailing-zero function. -/
theorem trailingZero_pow_mul_odd
    (q : ℕ → ℕ)
    (q_odd : ∀ v, q (2 * v + 1) = 0)
    (q_even : ∀ v, 0 < v → q (2 * v) = q v + 1)
    (v m : ℕ) : q (2 ^ m * (2 * v + 1)) = m := by
  induction m with
  | zero => simpa using q_odd v
  | succ m ih =>
      have hp : 0 < 2 ^ m * (2 * v + 1) := by positivity
      have he : 2 ^ (m + 1) * (2 * v + 1) =
          2 * (2 ^ m * (2 * v + 1)) := by
        rw [pow_succ]
        ring
      rw [he, q_even _ hp, ih]

/-- The useful rectangular form of the defining even-index recurrence. -/
theorem binary_split_of_original
    (a : ℕ → R) (q : ℕ → ℕ)
    (q_odd : ∀ v, q (2 * v + 1) = 0)
    (q_even : ∀ v, 0 < v → q (2 * v) = q v + 1)
    (a_even : ∀ v, 0 < v →
      a (2 * v) = a v + a (v - 2 ^ q v) + a (2 * v - 2 ^ q v))
    (v m : ℕ) :
    a (2 ^ (m + 1) * (2 * v + 1)) =
      a (2 ^ m * (2 * v + 1)) + a (2 ^ (m + 1) * v) +
        a (2 ^ m * (4 * v + 1)) := by
  have hp : 0 < 2 ^ m * (2 * v + 1) := by positivity
  have hq := trailingZero_pow_mul_odd q q_odd q_even v m
  have hmul : 2 ^ (m + 1) * (2 * v + 1) =
      2 * (2 ^ m * (2 * v + 1)) := by rw [pow_succ]; ring
  have hsub₁ : 2 ^ m * (2 * v + 1) - 2 ^ m = 2 ^ (m + 1) * v := by
    have h : 2 ^ m * (2 * v + 1) = 2 ^ (m + 1) * v + 2 ^ m := by
      rw [pow_succ]
      ring
    rw [h, Nat.add_sub_cancel]
  have hsub₂ : 2 * (2 ^ m * (2 * v + 1)) - 2 ^ m =
      2 ^ m * (4 * v + 1) := by
    have h : 2 * (2 ^ m * (2 * v + 1)) =
        2 ^ m * (4 * v + 1) + 2 ^ m := by ring
    rw [h, Nat.add_sub_cancel]
  rw [hmul, a_even _ hp, hq, hsub₁, hsub₂]

private theorem truncated_pascal (f : ℕ → R) (m : ℕ) :
    (∑ k ∈ range (m + 2), ((m + 2).choose k : R) * f k) =
      (∑ k ∈ range (m + 1), ((m + 1).choose k : R) * f k) +
      f (m + 1) +
      (∑ k ∈ range (m + 1), ((m + 1).choose k : R) * f (k + 1)) := by
  rw [sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
  have hpas (k : ℕ) : ((m + 2).choose (k + 1) : R) =
      ((m + 1).choose k : R) + ((m + 1).choose (k + 1) : R) := by
    rw [Nat.choose_succ_succ, Nat.cast_add]
  simp_rw [hpas, add_mul]
  rw [sum_add_distrib]
  have hshift :
      (∑ k ∈ range (m + 1), ((m + 1).choose (k + 1) : R) * f (k + 1)) + f 0 =
      (∑ k ∈ range (m + 1), ((m + 1).choose k : R) * f k) + f (m + 1) := by
    have h := sum_range_succ' (fun k ↦ ((m + 1).choose k : R) * f k) (m + 1)
    rw [sum_range_succ] at h
    simpa using h.symm
  calc
    _ = ((∑ k ∈ range (m + 1),
        ((m + 1).choose (k + 1) : R) * f (k + 1)) + f 0) +
        (∑ k ∈ range (m + 1), ((m + 1).choose k : R) * f (k + 1)) := by ac_rfl
    _ = _ := by rw [hshift]

/-- Every sequence satisfying the genuine binary split and odd-index equations
satisfies the full binomial transform, at every natural index. -/
theorem binary_binomial_bridge
    (a : ℕ → R)
    (a_odd : ∀ v, a (2 * v + 1) = a v)
    (a_split : ∀ v m,
      a (2 ^ (m + 1) * (2 * v + 1)) =
        a (2 ^ m * (2 * v + 1)) + a (2 ^ (m + 1) * v) +
          a (2 ^ m * (4 * v + 1)))
    (m v : ℕ) :
    a (2 ^ m * (2 * v + 1)) =
      ∑ k ∈ range (m + 1), ((m + 1).choose k : R) * a (2 ^ k * v) := by
  induction m generalizing v with
  | zero => simpa using a_odd v
  | succ m ih =>
      rw [a_split, ih]
      have h : a (2 ^ m * (4 * v + 1)) =
          ∑ k ∈ range (m + 1), ((m + 1).choose k : R) * a (2 ^ (k + 1) * v) := by
        have hv : 4 * v + 1 = 2 * (2 * v) + 1 := by ring
        rw [hv, ih]
        apply sum_congr rfl
        intro k hk
        congr 2
        rw [pow_succ]
        ring
      rw [h]
      exact (truncated_pascal (fun k ↦ a (2 ^ k * v)) m).symm

/-- The preceding bridge with exactly the trailing-zero and binary recurrences
stated in the original MathOverflow question. -/
theorem original_recurrence_binomial_bridge
    (a : ℕ → R) (q : ℕ → ℕ)
    (q_odd : ∀ v, q (2 * v + 1) = 0)
    (q_even : ∀ v, 0 < v → q (2 * v) = q v + 1)
    (a_odd : ∀ v, a (2 * v + 1) = a v)
    (a_even : ∀ v, 0 < v →
      a (2 * v) = a v + a (v - 2 ^ q v) + a (2 * v - 2 ^ q v))
    (m v : ℕ) :
    a (2 ^ m * (2 * v + 1)) =
      ∑ k ∈ range (m + 1), ((m + 1).choose k : R) * a (2 ^ k * v) :=
  binary_binomial_bridge a a_odd
    (binary_split_of_original a q q_odd q_even a_even) m v

section Spectral

variable {S : Type*} [CommRing S]

/-- The omitted top term of the binomial theorem is exactly the subtraction
that turns the binary odd-index transform into an exponential difference. -/
theorem truncated_binomial_power (x : S) (m : ℕ) :
    (∑ k ∈ range (m + 1), ((m + 1).choose k : S) * x ^ k) =
      (x + 1) ^ (m + 1) - x ^ (m + 1) := by
  apply (eq_sub_iff_add_eq).2
  have h := add_pow x (1 : S) (m + 1)
  simp only [one_pow, mul_one] at h
  rw [sum_range_succ] at h
  simpa only [Nat.choose_self, Nat.cast_one, mul_one, one_mul, mul_comm] using h.symm

/-- A finite exponential representation propagates through a binary `1`.
In particular, when `x i = i`, the new spectral coefficients are obtained
by shifting the first power and subtracting the unshifted one. -/
theorem binary_binomial_spectral
    (a : ℕ → S)
    (a_odd : ∀ v, a (2 * v + 1) = a v)
    (a_split : ∀ v m,
      a (2 ^ (m + 1) * (2 * v + 1)) =
        a (2 ^ m * (2 * v + 1)) + a (2 ^ (m + 1) * v) +
          a (2 ^ m * (4 * v + 1)))
    (v N : ℕ) (c x : ℕ → S)
    (hv : ∀ k, a (2 ^ k * v) = ∑ i ∈ range N, c i * x i ^ k)
    (m : ℕ) :
    a (2 ^ m * (2 * v + 1)) =
      ∑ i ∈ range N, c i * ((x i + 1) ^ (m + 1) - x i ^ (m + 1)) := by
  rw [binary_binomial_bridge a a_odd a_split]
  simp_rw [hv, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  calc
    _ = c i * ∑ k ∈ range (m + 1), ((m + 1).choose k : S) * x i ^ k := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      ring
    _ = _ := by rw [truncated_binomial_power]

end Spectral

end MO434911
