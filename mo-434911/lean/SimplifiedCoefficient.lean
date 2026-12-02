import MarkedPartitions

/-! A one-sum closed form for the marked-block coefficient in MO 434911. -/

namespace MO434911

open Finset

private theorem full_pascal (f : ℕ → ℤ) (p : ℕ) :
    (∑ k ∈ range (p + 2), ((p + 1).choose k : ℤ) * f k) =
      (∑ k ∈ range (p + 1), (p.choose k : ℤ) * f k) +
      (∑ k ∈ range (p + 1), (p.choose k : ℤ) * f (k + 1)) := by
  rw [sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
  have hpas (k : ℕ) : ((p + 1).choose (k + 1) : ℤ) =
      (p.choose k : ℤ) + (p.choose (k + 1) : ℤ) := by
    rw [Nat.choose_succ_succ, Nat.cast_add]
  simp_rw [hpas, add_mul]
  rw [sum_add_distrib]
  have hshift :
      (∑ k ∈ range (p + 1), (p.choose (k + 1) : ℤ) * f (k + 1)) + f 0 =
      (∑ k ∈ range (p + 1), (p.choose k : ℤ) * f k) := by
    have h := sum_range_succ' (fun k ↦ (p.choose k : ℤ) * f k) (p + 1)
    rw [sum_range_succ] at h
    simpa using h.symm
  calc
    _ = ((∑ k ∈ range (p + 1),
        (p.choose (k + 1) : ℤ) * f (k + 1)) + f 0) +
        (∑ k ∈ range (p + 1), (p.choose k : ℤ) * f (k + 1)) := by ac_rfl
    _ = _ := by rw [hshift]

/-- A binomial transform of an ordinary Stirling row. -/
def binomialStirlingRow (d p i : ℕ) : ℤ :=
  ∑ k ∈ range (p + 1), (p.choose k : ℤ) * (Nat.stirlingSecond (d + k) i : ℤ)

theorem binomialStirlingRow_zero (d i : ℕ) :
    binomialStirlingRow d 0 i = (Nat.stirlingSecond d i : ℤ) := by
  simp [binomialStirlingRow]

theorem binomialStirlingRow_succ (d p i : ℕ) :
    binomialStirlingRow d (p + 1) (i + 1) =
      ((i : ℤ) + 2) * binomialStirlingRow d p (i + 1) +
        binomialStirlingRow d p i := by
  unfold binomialStirlingRow
  rw [full_pascal]
  simp only [show ∀ k, d + (k + 1) = (d + k) + 1 by omega,
    Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  rw [mul_sum]
  conv_lhs => rw [← sum_add_distrib]
  conv_rhs => rw [← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  ring

theorem binomialStirlingRow_index_zero (d p : ℕ) (hd : 0 < d) :
    binomialStirlingRow d p 0 = 0 := by
  unfold binomialStirlingRow
  apply sum_eq_zero
  intro k hk
  have hd' : d + k = (d + k - 1) + 1 := by omega
  rw [hd', Nat.stirlingSecond_succ_zero]
  simp

theorem markedPartitionRow_index_zero (d p : ℕ) : markedPartitionRow d p 0 = 0 := by
  cases p with
  | zero => simp [markedPartitionRow]
  | succ p => simp [markedPartitionRow, Function.iterate_succ_apply', stirlingTransition]

/-- Marking a block present before the last `p` insertions excludes the blocks
that consist entirely of the last `p` elements. -/
theorem markedPartitionRow_eq_stirling_sub_binomial (d p i : ℕ) (hd : 0 < d) :
    markedPartitionRow d p (i + 1) =
      (Nat.stirlingSecond (d + p + 1) (i + 1) : ℤ) - binomialStirlingRow d p i := by
  induction p generalizing i with
  | zero =>
      rw [markedPartitionRow_zero, binomialStirlingRow_zero]
      simp only [Nat.add_zero, Nat.stirlingSecond_succ_succ, Nat.cast_add,
        Nat.cast_mul, Nat.cast_one]
      ring
  | succ p ih =>
      rw [markedPartitionRow_succ]
      cases i with
      | zero =>
          rw [markedPartitionRow_index_zero, ih,
            binomialStirlingRow_index_zero _ _ hd,
            binomialStirlingRow_index_zero _ _ hd]
          simp [Nat.stirlingSecond_one_right]
      | succ i =>
          rw [ih, ih, binomialStirlingRow_succ]
          have hs : (Nat.stirlingSecond (d + (p + 1) + 1) (i + 1 + 1) : ℤ) =
              ((i : ℤ) + 2) * (Nat.stirlingSecond (d + p + 1) (i + 1 + 1) : ℤ) +
                (Nat.stirlingSecond (d + p + 1) (i + 1) : ℤ) := by
            have he : d + (p + 1) + 1 = (d + p + 1) + 1 := by omega
            rw [he, Nat.stirlingSecond_succ_succ]
            push_cast
            ring
          rw [hs]
          push_cast
          ring

/-- The requested simplification, with the omitted-element count replaced by
its complementary included-element count.  Set `n=d+p` and `h=p-k` to obtain
`i*S(n,i) - Sum_(h=1)^p binomial(p,h)*S(n-h,i-1)`. -/
theorem markedPartitionRow_simplified (d p i : ℕ) (hd : 0 < d) :
    markedPartitionRow d p (i + 1) =
      ((i : ℤ) + 1) * (Nat.stirlingSecond (d + p) (i + 1) : ℤ) -
        ∑ k ∈ range p, (p.choose k : ℤ) * (Nat.stirlingSecond (d + k) i : ℤ) := by
  rw [markedPartitionRow_eq_stirling_sub_binomial d p i hd]
  unfold binomialStirlingRow
  rw [sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul,
    Nat.stirlingSecond_succ_succ]
  push_cast
  ring

/-- The same simplification in the original omitted-element indexing
`h=1,...,p`, with the natural index `h` written as `h+1`. -/
theorem markedPartitionRow_simplified_reverse (d p i : ℕ) (hd : 0 < d) :
    markedPartitionRow d p (i + 1) =
      ((i : ℤ) + 1) * (Nat.stirlingSecond (d + p) (i + 1) : ℤ) -
        ∑ h ∈ range p, (p.choose (h + 1) : ℤ) *
          (Nat.stirlingSecond (d + p - (h + 1)) i : ℤ) := by
  rw [markedPartitionRow_simplified d p i hd]
  congr 1
  rw [← sum_range_reflect (fun k ↦
    (p.choose k : ℤ) * (Nat.stirlingSecond (d + k) i : ℤ)) p]
  apply sum_congr rfl
  intro h hh
  have hh' : h < p := mem_range.mp hh
  have he : p - 1 - h = p - (h + 1) := by omega
  rw [he, Nat.choose_symm (by omega : h + 1 ≤ p)]
  rw [show d + (p - (h + 1)) = d + p - (h + 1) by omega]

end MO434911
