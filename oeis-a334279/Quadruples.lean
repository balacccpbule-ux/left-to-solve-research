import OMAStatements.S_oeis_a334279

/-! The odd-index formula for the quadruple count in the A334279 statement. -/
namespace CrossPolytope

open Finset
open OMA.S_oeis_a334279 (a212689)

private def pairSum (m : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ x : Fin m, ∑ y : Fin m, f (Nat.dist x.val y.val)

private theorem pairSum_succ (m : ℕ) (f : ℕ → ℕ) :
    pairSum (m+1) f = pairSum m f + f 0 + 2 * ∑ i ∈ range m, f (i+1) := by
  unfold pairSum
  rw [Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ (n := m)]
  simp only [Fin.val_zero, Fin.val_succ, Nat.dist_zero_left, Nat.dist_zero_right,
    Nat.dist_succ_succ, sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i+1))]
  omega

/-- Group ordered pairs by their distance, separating the diagonal. -/
private theorem distance_histogram (m : ℕ) (f : ℕ → ℕ) :
    pairSum (m+1) f = (m+1) * f 0 + 2 * ∑ i ∈ range m, (m-i) * f (i+1) := by
  induction m with
  | zero => simp [pairSum]
  | succ m ih =>
    rw [pairSum_succ, ih]
    have h : ∑ i ∈ range m, (m+1-i) * f (i+1) =
        (∑ i ∈ range m, (m-i) * f (i+1)) + ∑ i ∈ range m, f (i+1) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      have hle := mem_range.mp hi
      rw [show m+1-i = m-i+1 by omega, Nat.add_mul, one_mul]
    simp only [sum_range_succ, show m+1-m = 1 by omega, one_mul]
    rw [h]
    ring

private theorem tail_ones (m D : ℕ) :
    (∑ i ∈ range m, if D ≤ i then 1 else 0) = m-D := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; split <;> omega

private theorem distance_tail (m D : ℕ) :
    pairSum m (fun d => if D+1 ≤ d then 1 else 0) = (m-(D+1)) * (m-(D+1)+1) := by
  induction m with
  | zero => simp [pairSum]
  | succ m ih =>
    rw [pairSum_succ, ih]
    simp only [if_neg (show ¬ D+1 ≤ 0 by omega), Nat.add_zero, Nat.add_le_add_iff_right,
      tail_ones]
    by_cases h : D < m
    · have ha : m+1-(D+1) = m-D := by omega
      have hb : m-D = (m-(D+1))+1 := by omega
      rw [ha, hb]
      ring
    · simp [Nat.sub_eq_zero_of_le (by omega : m ≤ D),
        Nat.sub_eq_zero_of_le (by omega : m ≤ D+1),
        Nat.sub_eq_zero_of_le (by omega : m+1 ≤ D+1)]

private theorem swap_pairs {α : Type*} [Fintype α] (f : α → α → α → α → ℕ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc
    _ = ∑ p : α × α, ∑ q : α × α, f p.1 p.2 q.1 q.2 := by simp [Fintype.sum_prod_type]
    _ = ∑ q : α × α, ∑ p : α × α, f p.1 p.2 q.1 q.2 := sum_comm
    _ = _ := by simp [Fintype.sum_prod_type]

private theorem count_by_distance (b : ℕ) :
    a212689 (2*b+1) = pairSum (2*b+1) (fun e =>
      (b-(e+1)/2) * (b-(e+1)/2+1)) := by
  classical
  unfold a212689
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  simp_rw [Fintype.sum_prod_type]
  rw [swap_pairs]
  unfold pairSum
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  let e := Nat.dist y.val z.val
  change (∑ w : Fin (2*b+1), ∑ x : Fin (2*b+1),
    if 2*b+1+e < 2*Nat.dist w.val x.val then 1 else 0) = _
  have threshold (d : ℕ) : 2*b+1+e < 2*d ↔ b+(e+1)/2+1 ≤ d := by omega
  simp_rw [threshold]
  change pairSum (2*b+1) (fun d => if b+(e+1)/2+1 ≤ d then 1 else 0) = _
  rw [distance_tail, show 2*b+1-(b+(e+1)/2+1) = b-(e+1)/2 by omega]

private theorem sum_pairs (b : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (2*b), f i = ∑ r ∈ range b, (f (2*r) + f (2*r+1)) := by
  induction b with
  | zero => simp
  | succ b ih => simp only [Nat.mul_succ, sum_range_succ, ih]; omega

private def band (j : ℕ) : ℕ := 2 * (4*j+3) * j * (j+1)

private theorem count_by_bands (b : ℕ) :
    a212689 (2*b+1) = (2*b+1)*b*(b+1) + ∑ j ∈ range b, band j := by
  rw [count_by_distance, distance_histogram, Finset.mul_sum, sum_pairs]
  simp only [show (0+1)/2 = 0 by decide, Nat.sub_zero, ← Nat.mul_assoc]
  congr 1
  rw [← sum_range_reflect band b]
  apply sum_congr rfl
  intro r hr
  have h := mem_range.mp hr
  let j := b-1-r
  have he : (2*r+1+1)/2 = r+1 := by omega
  have ho : (2*r+1+1+1)/2 = r+1 := by omega
  have hw₀ : 2*b-2*r = 2*j+2 := by dsimp [j]; omega
  have hw₁ : 2*b-(2*r+1) = 2*j+1 := by dsimp [j]; omega
  have ht : b-(r+1) = j := by dsimp [j]; omega
  rw [he, ho, hw₀, hw₁, ht]
  change _ = band j
  unfold band
  ring

private theorem two_choose (n : ℕ) : 2 * n.choose 2 = n * (n-1) := by
  simpa [mul_comm] using Nat.choose_succ_right_eq n 1

private theorem six_choose (n : ℕ) : 6 * n.choose 3 = n*(n-1)*(n-2) := by
  calc
    _ = 2 * (n.choose 3 * 3) := by ring
    _ = 2 * (n.choose 2 * (n-2)) := by rw [Nat.choose_succ_right_eq n 2]
    _ = _ := by rw [← Nat.mul_assoc, two_choose]

private theorem diagonal_choose (b : ℕ) : (2*b+1)*b*(b+1) =
    6 * (b+1).choose 2 + 12 * (b+1).choose 3 := by
  conv_rhs =>
    rw [show 6 * (b+1).choose 2 + 12 * (b+1).choose 3 =
      3 * (2 * (b+1).choose 2) + 2 * (6 * (b+1).choose 3) by ring,
      two_choose, six_choose]
  cases b <;> simp
  ring

private theorem band_choose (j : ℕ) :
    band j = 28 * (j+1).choose 2 + 48 * (j+1).choose 3 := by
  conv_rhs =>
    rw [show 28 * (j+1).choose 2 + 48 * (j+1).choose 3 =
      14 * (2 * (j+1).choose 2) + 8 * (6 * (j+1).choose 3) by ring,
      two_choose, six_choose]
  cases j <;> simp [band]
  ring

private theorem sum_shift_choose (b k : ℕ) (hk : 0 < k) :
    (∑ j ∈ range b, (j+1).choose k) = (b+1).choose (k+1) := by
  induction b with
  | zero => simp [Nat.choose_eq_zero_of_lt (show 1 < k+1 by omega)]
  | succ b ih => rw [sum_range_succ, ih, Nat.choose_succ_succ (b+1) k, add_comm]

/-- Every positive dimension, with the four coordinates and strict inequality from the card. -/
theorem odd_quadruples (n : ℕ) (hn : 1 ≤ n) :
    a212689 (2*n-1) = 6*n.choose 2 + 40*n.choose 3 + 48*n.choose 4 := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [show 2*(b+1)-1 = 2*b+1 by omega, count_by_bands, diagonal_choose]
  simp_rw [band_choose, sum_add_distrib, ← mul_sum]
  rw [sum_shift_choose b 2 (by decide), sum_shift_choose b 3 (by decide)]
  ring

end CrossPolytope
