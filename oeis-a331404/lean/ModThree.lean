import SeriesBridge

/-!
An exact congruence for the literal integer recurrence of OEIS A331404.

The comparison sequence is 1, 1, -1, -1, repeated.  Two elementary
binomial sums show that it satisfies the recurrence in ZMod 3.
No analytic generating-function assumptions enter the argument.
-/

namespace A331404.ModThree

open A331404.Series

/-- The four-periodic comparison sequence. -/
def pattern (n : ℕ) : ZMod 3 := (-1) ^ (n / 2)

lemma neg_one_pow_mod_two (n : ℕ) :
    (-1 : ZMod 3) ^ n = (-1 : ZMod 3) ^ (n % 2) := by
  calc
    (-1 : ZMod 3) ^ n = (-1 : ZMod 3) ^ (n % 2 + 2 * (n / 2)) := by
      congr 1
      omega
    _ = (-1 : ZMod 3) ^ (n % 2) := by
      rw [pow_add, pow_mul]
      norm_num

lemma pattern_succ_even (n : ℕ) (hn : n % 2 = 0) :
    pattern (n + 1) = pattern n := by
  unfold pattern
  congr 1
  omega

lemma pattern_succ_odd (n : ℕ) (hn : n % 2 = 1) :
    pattern (n + 1) = -pattern n := by
  unfold pattern
  have hdiv : (n + 1) / 2 = n / 2 + 1 := by omega
  rw [hdiv, pow_succ]
  ring

/-- For an even total, the recurrence's sign cancels the odd-odd product. -/
lemma weighted_product_even (n k : ℕ) (hn : n % 2 = 0) (hk : k ≤ n) :
    (-1 : ZMod 3) ^ (n - k) * pattern k * pattern (n - k) = pattern n := by
  unfold pattern
  calc
    _ = (-1 : ZMod 3) ^ ((n - k) + k / 2 + (n - k) / 2) := by
      rw [pow_add, pow_add]
    _ = (-1 : ZMod 3) ^ (((n - k) + k / 2 + (n - k) / 2) % 2) :=
      neg_one_pow_mod_two _
    _ = (-1 : ZMod 3) ^ ((n / 2) % 2) := by
      congr 1
      omega
    _ = (-1 : ZMod 3) ^ (n / 2) := (neg_one_pow_mod_two _).symm

/-- For an odd total, exactly one of the two indices is odd. -/
lemma product_odd (n k : ℕ) (hn : n % 2 = 1) (hk : k ≤ n) :
    pattern k * pattern (n - k) = pattern n := by
  unfold pattern
  rw [← pow_add]
  congr 1
  omega

lemma shifted_choose_sum (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), ((n + 1).choose (k + 1) : ZMod 3)) =
      (2 : ZMod 3) ^ (n + 1) - 1 := by
  have hsum :
      (∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ZMod 3)) =
        (2 : ZMod 3) ^ (n + 1) := by
    have hnat :
        (∑ k ∈ Finset.range (n + 2), (n + 1).choose k) = 2 ^ (n + 1) := by
      simpa only [Nat.add_assoc] using Nat.sum_range_choose (n + 1)
    simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (fun j : ℕ => (j : ZMod 3)) hnat
  rw [Finset.sum_range_succ'] at hsum
  simp only [Nat.choose_zero_right, Nat.cast_one] at hsum
  linear_combination hsum

lemma shifted_alternating_choose_sum (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      ((n + 1).choose (k + 1) : ZMod 3) * (-1 : ZMod 3) ^ (n - k)) =
      -(-1 : ZMod 3) ^ (n + 1) := by
  have hsum :
      (∑ k ∈ Finset.range (n + 2),
        ((n + 1).choose k : ZMod 3) * (-1 : ZMod 3) ^ ((n + 1) - k)) = 0 := by
    have hbinomial := add_pow (1 : ZMod 3) (-1) (n + 1)
    simpa [mul_comm, mul_left_comm, mul_assoc] using hbinomial.symm
  rw [Finset.sum_range_succ'] at hsum
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
    Nat.add_sub_add_right] at hsum
  linear_combination hsum

/-- The comparison sequence satisfies the actual recurrence modulo three. -/
theorem pattern_recurrence (n : ℕ) :
    pattern (n + 1) = ∑ k ∈ Finset.range (n + 1),
      (-1 : ZMod 3) ^ (n - k) * ((n + 1).choose (k + 1) : ZMod 3) *
        pattern k * pattern (n - k) := by
  symm
  by_cases heven : n % 2 = 0
  · have hpower : (2 : ZMod 3) ^ (n + 1) = -1 := by
      rw [show (2 : ZMod 3) = -1 by decide, neg_one_pow_mod_two]
      have hodd : (n + 1) % 2 = 1 := by omega
      rw [hodd]
      norm_num
    calc
      _ = pattern n *
          (∑ k ∈ Finset.range (n + 1), ((n + 1).choose (k + 1) : ZMod 3)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        have hk' : k ≤ n := by have := Finset.mem_range.mp hk; omega
        calc
          _ = ((n + 1).choose (k + 1) : ZMod 3) *
              ((-1 : ZMod 3) ^ (n - k) * pattern k * pattern (n - k)) := by ring
          _ = _ := by rw [weighted_product_even n k heven hk']; ring
      _ = pattern n * ((2 : ZMod 3) ^ (n + 1) - 1) := by rw [shifted_choose_sum]
      _ = pattern (n + 1) := by
        rw [hpower, pattern_succ_even n heven]
        have hthree : (-1 : ZMod 3) - 1 = 1 := by decide
        rw [hthree, mul_one]
  · have hodd : n % 2 = 1 := by omega
    have hpower : (-1 : ZMod 3) ^ (n + 1) = 1 := by
      rw [neg_one_pow_mod_two]
      have heven' : (n + 1) % 2 = 0 := by omega
      rw [heven']
      norm_num
    calc
      _ = pattern n * (∑ k ∈ Finset.range (n + 1),
          ((n + 1).choose (k + 1) : ZMod 3) * (-1 : ZMod 3) ^ (n - k)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        have hk' : k ≤ n := by have := Finset.mem_range.mp hk; omega
        calc
          _ = (((n + 1).choose (k + 1) : ZMod 3) * (-1 : ZMod 3) ^ (n - k)) *
              (pattern k * pattern (n - k)) := by ring
          _ = _ := by rw [product_odd n k hodd hk']; ring
      _ = pattern n * (-(-1 : ZMod 3) ^ (n + 1)) := by
        rw [shifted_alternating_choose_sum]
      _ = pattern (n + 1) := by
        rw [hpower, pattern_succ_odd n hodd]
        ring

/-- Exact congruence for the literal recursively defined OEIS integers. -/
theorem integerTerm_mod_three (n : ℕ) :
    (integerTerm n : ZMod 3) = pattern n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => norm_num [integerTerm, pattern]
    | succ n =>
      rw [integerTerm_succ, Int.cast_sum]
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
      calc
        _ = ∑ k ∈ Finset.range (n + 1),
            (-1 : ZMod 3) ^ (n - k) * ((n + 1).choose (k + 1) : ZMod 3) *
              pattern k * pattern (n - k) := by
          apply Finset.sum_congr rfl
          intro k hk
          have hk' : k < n + 1 := Finset.mem_range.mp hk
          rw [ih k hk', ih (n - k) (by omega)]
        _ = pattern (n + 1) := (pattern_recurrence n).symm

/-- The four residues are exactly 1, 1, -1, -1. -/
theorem integerTerm_mod_three_residues (n : ℕ) :
    (integerTerm n : ZMod 3) = if n % 4 < 2 then 1 else -1 := by
  rw [integerTerm_mod_three]
  unfold pattern
  rw [neg_one_pow_mod_two]
  have hmod : n / 2 % 2 = (n % 4) / 2 := by omega
  rw [hmod]
  have hcases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hcases with h | h | h | h <;> simp [h]

theorem integerTerm_mod_three_period_four (n : ℕ) :
    (integerTerm (n + 4) : ZMod 3) = (integerTerm n : ZMod 3) := by
  rw [integerTerm_mod_three_residues, integerTerm_mod_three_residues]
  have hmod : (n + 4) % 4 = n % 4 := by omega
  rw [hmod]

end A331404.ModThree

#print axioms A331404.ModThree.integerTerm_mod_three
#print axioms A331404.ModThree.integerTerm_mod_three_residues


