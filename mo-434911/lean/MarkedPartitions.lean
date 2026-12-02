import StirlingDifference

/-! Stirling transition kernels for the full one-zero-word formula in MO 434911. -/

namespace MO434911

open Finset

/-- Adding one labeled element to a set partition: choose a present block or start one. -/
def stirlingTransition (v : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i + 1 => ((i : ℤ) + 1) * v (i + 1) + v i

/-- The kernel groups transition paths by their starting state and number of new blocks. -/
def stirlingKernel (v : ℕ → ℤ) (p i : ℕ) : ℤ :=
  ∑ sj ∈ antidiagonal i, generalizedStirling (sj.1 : ℤ) p sj.2 * v sj.1

lemma generalizedStirling_index_zero (x : ℤ) (p : ℕ) :
    generalizedStirling x p 0 = x ^ p := by
  cases p <;> simp [generalizedStirling]

theorem stirlingKernel_zero (v : ℕ → ℤ) (i : ℕ) :
    stirlingKernel v 0 i = v i := by
  cases i with
  | zero => simp [stirlingKernel, generalizedStirling]
  | succ i =>
      unfold stirlingKernel
      rw [Finset.Nat.sum_antidiagonal_succ']
      simp [generalizedStirling]

theorem stirlingKernel_succ (v : ℕ → ℤ) (p : ℕ) :
    stirlingKernel v (p + 1) = stirlingTransition (stirlingKernel v p) := by
  funext i
  cases i with
  | zero => simp [stirlingKernel, stirlingTransition, generalizedStirling]
  | succ i =>
      simp only [stirlingTransition, stirlingKernel]
      rw [Finset.Nat.sum_antidiagonal_succ', Finset.Nat.sum_antidiagonal_succ']
      simp only [generalizedStirling_index_zero, generalizedStirling,
        Nat.cast_add, Nat.cast_one]
      rw [mul_add, Finset.mul_sum]
      conv_rhs => rw [add_assoc, ← Finset.sum_add_distrib]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro sj hsj
        have hs : (sj.1 : ℤ) + (sj.2 : ℤ) = i := by
          exact_mod_cast (Finset.HasAntidiagonal.mem_antidiagonal.mp hsj)
        ring_nf
        rw [← hs]
        ring

/-- An arbitrary initial row propagates by the generalized Stirling convolution. -/
theorem stirlingTransition_iterate (v : ℕ → ℤ) (p i : ℕ) :
    (stirlingTransition^[p] v) i = stirlingKernel v p i := by
  induction p generalizing i with
  | zero => simpa using (stirlingKernel_zero v i).symm
  | succ p ih =>
      rw [Function.iterate_succ_apply']
      have hf : stirlingTransition^[p] v = stirlingKernel v p := by
        funext j
        exact ih j
      rw [hf, ← stirlingKernel_succ]

/-- The same finite convolution indexed by the number of new blocks. -/
theorem stirlingKernel_eq_sum (v : ℕ → ℤ) (p i : ℕ) :
    stirlingKernel v p i =
      ∑ j ∈ range (i + 1), generalizedStirling ((i - j : ℕ) : ℤ) p j * v (i - j) := by
  unfold stirlingKernel
  rw [← Finset.Nat.sum_antidiagonal_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

def stirlingRow (d : ℕ) (i : ℕ) : ℤ := Nat.stirlingSecond d i

lemma stirlingTransition_row (d : ℕ) :
    stirlingTransition (stirlingRow d) = stirlingRow (d + 1) := by
  funext i
  cases i <;> simp [stirlingTransition, stirlingRow, Nat.stirlingSecond]

lemma stirlingTransition_iterate_row (d p : ℕ) :
    stirlingTransition^[p] (stirlingRow d) = stirlingRow (d + p) := by
  induction p with
  | zero => simp
  | succ p ih =>
      rw [Function.iterate_succ_apply', ih, stirlingTransition_row]
      simp [Nat.add_assoc]

/-- Extend a partition of `d` elements by `p` elements, grouped by the new blocks. -/
theorem stirlingSecond_extension (d p i : ℕ) :
    (Nat.stirlingSecond (d + p) i : ℤ) =
      ∑ j ∈ range (i + 1), generalizedStirling ((i - j : ℕ) : ℤ) p j *
        (Nat.stirlingSecond d (i - j) : ℤ) := by
  have h := stirlingTransition_iterate (stirlingRow d) p i
  rw [stirlingTransition_iterate_row, stirlingKernel_eq_sum] at h
  exact h

/-- Initially distinguish one existing block, and then extend the partition. -/
def markedPartitionRow (d p : ℕ) : ℕ → ℤ :=
  stirlingTransition^[p] (fun i ↦ (i : ℤ) * (Nat.stirlingSecond d i : ℤ))

theorem markedPartitionRow_extension (d p i : ℕ) :
    markedPartitionRow d p i =
      ∑ j ∈ range (i + 1), generalizedStirling ((i - j : ℕ) : ℤ) p j *
        ((i - j : ℕ) : ℤ) * (Nat.stirlingSecond d (i - j) : ℤ) := by
  unfold markedPartitionRow
  rw [stirlingTransition_iterate, stirlingKernel_eq_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem markedPartitionRow_zero (d i : ℕ) :
    markedPartitionRow d 0 i = (i : ℤ) * (Nat.stirlingSecond d i : ℤ) := rfl

theorem markedPartitionRow_succ (d p i : ℕ) :
    markedPartitionRow d (p + 1) (i + 1) =
      ((i : ℤ) + 1) * markedPartitionRow d p (i + 1) + markedPartitionRow d p i := by
  simp only [markedPartitionRow, Function.iterate_succ_apply', stirlingTransition]

/-- A finite sum can be cut off at either bound once all later terms vanish. -/
lemma sum_range_eq_of_zero_outside (f : ℕ → ℤ) (a b : ℕ)
    (ha : ∀ j, a ≤ j → f j = 0) (hb : ∀ j, b ≤ j → f j = 0) :
    (∑ j ∈ range a, f j) = ∑ j ∈ range b, f j := by
  rcases le_total a b with hab | hba
  · apply Finset.sum_subset (Finset.range_mono hab)
    intro j hj hjnot
    exact ha j (by simpa only [Finset.mem_range, not_lt] using hjnot)
  · symm
    apply Finset.sum_subset (Finset.range_mono hba)
    intro j hj hjnot
    exact hb j (by simpa only [Finset.mem_range, not_lt] using hjnot)

/-- A signed base avoids natural subtraction at the divided-difference input. -/
theorem stirlingKernel_eq_signed_sum (v : ℕ → ℤ) (hv : v 0 = 0) (p i : ℕ) :
    stirlingKernel v p i =
      ∑ j ∈ range (p + 1), generalizedStirling ((i : ℤ) - j) p j * v (i - j) := by
  rw [stirlingKernel_eq_sum]
  calc
    (∑ j ∈ range (i + 1), generalizedStirling ((i - j : ℕ) : ℤ) p j * v (i - j)) =
        ∑ j ∈ range (i + 1), generalizedStirling ((i : ℤ) - j) p j * v (i - j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hj; omega)]
    _ = _ := by
      apply sum_range_eq_of_zero_outside
      · intro j hj
        rw [Nat.sub_eq_zero_of_le (by omega), hv, mul_zero]
      · intro j hj
        rw [generalizedStirling_eq_zero_of_lt (by omega), zero_mul]

lemma stirlingSecond_zero_of_pos {d : ℕ} (hd : 0 < d) :
    Nat.stirlingSecond d 0 = 0 := by
  cases d with
  | zero => omega
  | succ d => exact Nat.stirlingSecond_succ_zero d

/-- Ordinary extension with the `p+1` cutoff used in the printed closed form. -/
theorem stirlingSecond_extension_signed (d p i : ℕ) (hd : 0 < d) :
    (Nat.stirlingSecond (d + p) i : ℤ) =
      ∑ j ∈ range (p + 1), (Nat.stirlingSecond d (i - j) : ℤ) *
        generalizedStirling ((i : ℤ) - j) p j := by
  have h := stirlingTransition_iterate (stirlingRow d) p i
  rw [stirlingTransition_iterate_row,
    stirlingKernel_eq_signed_sum _ (by simp [stirlingRow, stirlingSecond_zero_of_pos hd])] at h
  simpa only [stirlingRow, mul_comm] using h

/-- Marked extension with signed weights and the same `p+1` cutoff. -/
theorem markedPartitionRow_extension_signed (d p i : ℕ) (hd : 0 < d) :
    markedPartitionRow d p i =
      ∑ j ∈ range (p + 1), ((i : ℤ) - j) * (Nat.stirlingSecond d (i - j) : ℤ) *
        generalizedStirling ((i : ℤ) - j) p j := by
  unfold markedPartitionRow
  rw [stirlingTransition_iterate, stirlingKernel_eq_signed_sum _ (by simp)]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hji : j ≤ i
  · rw [Nat.cast_sub hji]
    ring
  · have hij : i ≤ j := by omega
    rw [Nat.sub_eq_zero_of_le hij, stirlingSecond_zero_of_pos hd]
    simp

/-- The highest divided difference of a monic degree-`p` power is `p!`. -/
theorem generalizedStirling_self (x : ℤ) (p : ℕ) :
    generalizedStirling x p p = 1 := by
  induction p with
  | zero => simp [generalizedStirling]
  | succ p ih =>
      rw [generalizedStirling, generalizedStirling_eq_zero_of_lt (by omega), ih]
      simp

end MO434911
