import ColoringExpansion
import Quadruples

/-! Coefficients of the polynomial characterized by the card's graph colorings.
`ColoringExpansion` is the unchanged module from Dugongue's PR 53438. -/
namespace CrossPolytope

open Polynomial Finset OMA.S_oeis_a334279

private theorem fall_top (k : ℕ) : (descPochhammer ℤ k).coeff k = 1 := by
  simpa using (monic_descPochhammer ℤ k).coeff_natDegree

private theorem fall_second (k : ℕ) :
    2 * (descPochhammer ℤ (k+1)).coeff k = -(k : ℤ) * (k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right ℤ (k+1), ← C_eq_natCast, coeff_mul_X_sub_C, fall_top]
    push_cast
    nlinarith

private theorem fall_third (k : ℕ) : 24 * (descPochhammer ℤ (k+2)).coeff k =
    ((k : ℤ)+2)*(k+1)*k*(3*k+5) := by
  induction k with
  | zero => norm_num [descPochhammer_succ_right, coeff_zero_eq_eval_zero]
  | succ k ih =>
    rw [show k+1+2 = (k+2)+1 by omega, descPochhammer_succ_right ℤ (k+2),
      ← C_eq_natCast, coeff_mul_X_sub_C]
    have h := fall_second (k+1)
    push_cast at h ⊢
    linear_combination ih - 12*((k : ℤ)+2)*h

private theorem coeff_by_support (n : ℕ) (hn : 1 ≤ n) :
    (crossPolynomial n).coeff (2*n-2) =
      (descPochhammer ℤ (2*n)).coeff (2*n-2) +
      (n : ℤ) * (descPochhammer ℤ (2*n-1)).coeff (2*n-2) + n.choose 2 := by
  classical
  let m := 2*n-2
  let d := (descPochhammer ℤ (2*n)).coeff m
  let e := (descPochhammer ℤ (2*n-1)).coeff m
  have term (s : Finset (Fin n)) : (descPochhammer ℤ (2*n-s.card)).coeff m =
      (if s = ∅ then d else 0) + (if s.card = 1 then e else 0) +
      (if s.card = 2 then 1 else 0) := by
    by_cases h0 : s = ∅
    · simp [h0, d]
    by_cases h1 : s.card = 1
    · simp [h0, h1, e]
    by_cases h2 : s.card = 2
    · simpa [h0, h1, h2, m] using fall_top (2*n-2)
    have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
    have hcard : s.card ≤ n := by simpa using s.card_le_univ
    have hlt : 2*n-s.card < m := by dsimp [m]; omega
    have hz : (descPochhammer ℤ (2*n-s.card)).coeff m = 0 :=
      coeff_eq_zero_of_natDegree_lt (by simpa using hlt)
    simp [hz, h0, h1, h2]
  have slices (k : ℕ) (v : ℤ) :
      (∑ s : Finset (Fin n), if s.card = k then v else 0) = n.choose k * v := by
    rw [← Finset.sum_filter]
    simp [Finset.univ_filter_card_eq, Finset.card_powersetCard]
  change (crossPolynomial n).coeff m = d + n * e + n.choose 2
  rw [crossPolynomial, finsetSum_coeff]
  simp_rw [term, Finset.sum_add_distrib, slices]
  simp

private theorem choose_products (n : ℕ) (k : ℕ) :
    (n.choose (k+1) : ℤ) * (k+1) = (n.choose k : ℤ) * ((n : ℤ)-k) := by
  by_cases h : k ≤ n
  · exact_mod_cast (show (n.choose (k+1) : ℤ) * ((k+1 : ℕ) : ℤ) =
        (n.choose k : ℤ) * ((n : ℤ)-k) by
      rw [← Nat.cast_sub h, ← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_succ_right_eq])
  · have h1 : n < k := by omega
    simp [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt (by omega : n < k+1)]

/-- The second conjecture on the card, with its chromatic and OEIS definitions intact. -/
theorem third_highest {n : ℕ} (hn : 1 ≤ n) {P : Polynomial ℤ} (hp : IsChromatic n P) :
    P.coeff (2*n-2) = (a212689 (2*n-1) : ℤ) := by
  rw [chromatic_unique hp, coeff_by_support n hn, odd_quadruples n hn]
  let k := 2*n-2
  have h2 := fall_second k
  have h3 := fall_third k
  have hk : (k : ℤ) = 2*(n : ℤ)-2 := by
    dsimp [k]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [show k+1 = 2*n-1 by dsimp [k]; omega, hk] at h2
  rw [show k+2 = 2*n by dsimp [k]; omega, hk] at h3
  have c2 := choose_products n 1
  have c3 := choose_products n 2
  have c4 := choose_products n 3
  norm_num at c2 c3 c4
  push_cast
  dsimp [k] at h2 h3
  apply mul_left_cancel₀ (show (24 : ℤ) ≠ 0 by decide)
  linear_combination h3 + 12*(n : ℤ)*h2 -
    (48*(n : ℤ)^2-80*n+28)*c2 - (96*(n : ℤ)+32)*c3 - 288*c4

end CrossPolytope
