/- The initial graph-coloring expansion, uniqueness lemma and signed
next-to-leading coefficient are from Dugongue's PR 53438 (Apache-2.0),
https://github.com/lefttosolve2/open-math-agents/pull/53438.
The remaining proofs are from the A334279 project directory. -/


import OMAStatements.S_oeis_a334279

/-! A chromatic-polynomial calculation for the coefficient claims
recorded by Peter Kagey in OEIS A334279. -/

namespace CrossPolytope

open OMA.S_oeis_a334279 Polynomial

private noncomputable def sharedParts {n q : ℕ} (C : (crossGraph n).Coloring (Fin q)) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => C (i,false) = C (i,true)

private theorem mem_sharedParts {n q : ℕ} (C : (crossGraph n).Coloring (Fin q)) (i : Fin n) :
    i ∈ sharedParts C ↔ C (i,false) = C (i,true) := by
  classical
  simp [sharedParts]

private abbrev Tokens {n : ℕ} (s : Finset (Fin n)) := Fin n ⊕ {i : Fin n // i ∉ s}

private def representative {n : ℕ} {s : Finset (Fin n)} : Tokens s → Fin n × Bool
  | .inl i => (i, false)
  | .inr i => (i.val, true)

private def token {n : ℕ} (s : Finset (Fin n)) (v : Fin n × Bool) : Tokens s :=
  if v.2 = false then .inl v.1 else
    if h : v.1 ∈ s then .inl v.1 else .inr ⟨v.1,h⟩

private theorem token_repr {n : ℕ} (s : Finset (Fin n)) (t : Tokens s) :
    token s (representative t) = t := by
  rcases t with i | ⟨i,hi⟩
  · rfl
  · simp [token, representative, hi]

private theorem token_part {n : ℕ} (s : Finset (Fin n)) (v : Fin n × Bool) :
    (representative (token s v)).1 = v.1 := by
  unfold token
  split
  · rfl
  split <;> rfl

private def toTokens {n q : ℕ} (s : Finset (Fin n))
    (c : {C : (crossGraph n).Coloring (Fin q) // sharedParts C = s}) : Tokens s ↪ Fin q where
  toFun t := c.val (representative t)
  inj' := by
    intro x y he
    have hp : (representative x).1 = (representative y).1 := by
      by_contra hne
      exact c.val.valid hne he
    rcases x with i | ⟨i,hi⟩ <;> rcases y with j | ⟨j,hj⟩
    · change i = j at hp
      exact congrArg Sum.inl hp
    · change i = j at hp
      subst j
      have hs := (mem_sharedParts c.val i).mpr he
      rw [c.property] at hs
      exact False.elim (hj hs)
    · change i = j at hp
      subst j
      have hs := (mem_sharedParts c.val i).mpr he.symm
      rw [c.property] at hs
      exact False.elim (hi hs)
    · change i = j at hp
      exact congrArg Sum.inr (Subtype.ext hp)

private def fromTokens {n q : ℕ} (s : Finset (Fin n)) (e : Tokens s ↪ Fin q) :
    (crossGraph n).Coloring (Fin q) :=
  SimpleGraph.Coloring.mk (fun v => e (token s v)) (by
    intro u v h he
    have ht := congrArg (fun t : Tokens s => (representative t).1) (e.injective he)
    have h' : u.1 = v.1 := by simpa only [token_part] using ht
    exact h h')

private theorem fromTokens_sharedParts {n q : ℕ} (s : Finset (Fin n)) (e : Tokens s ↪ Fin q) :
    sharedParts (fromTokens s e) = s := by
  ext i
  rw [mem_sharedParts]
  change (e (token s (i,false)) = e (token s (i,true))) ↔ i ∈ s
  rw [e.injective.eq_iff]
  by_cases hi : i ∈ s
  · simp [token, hi]
  · simp [token, hi]

private def tokenFiberEquiv {n q : ℕ} (s : Finset (Fin n)) :
    {C : (crossGraph n).Coloring (Fin q) // sharedParts C = s} ≃ (Tokens s ↪ Fin q) where
  toFun := toTokens s
  invFun e := ⟨fromTokens s e, fromTokens_sharedParts s e⟩
  left_inv := by
    intro c
    apply Subtype.ext
    apply RelHom.ext
    rintro ⟨i,t⟩
    cases t
    · rfl
    · change c.val (representative (token s (i,true))) = c.val (i,true)
      by_cases hi : i ∈ s
      · have hs : i ∈ sharedParts c.val := by rwa [c.property]
        simpa [token, hi, representative] using (mem_sharedParts c.val i).mp hs
      · simp [token, hi, representative]
  right_inv := by
    intro e
    apply Function.Embedding.ext
    intro t
    change e (token s (representative t)) = e t
    rw [token_repr]

private theorem tokenCard {n : ℕ} (s : Finset (Fin n)) :
    Fintype.card (Tokens s) = 2*n-s.card := by
  classical
  rw [Fintype.card_sum, Fintype.card_subtype_compl (fun i => i ∈ s), Fintype.card_coe,
    Fintype.card_fin]
  have h : s.card ≤ n := by simpa using s.card_le_univ
  omega

noncomputable def crossPolynomial (n : ℕ) : Polynomial ℤ :=
  ∑ s : Finset (Fin n), descPochhammer ℤ (2*n-s.card)

theorem isChromatic_crossPolynomial (n : ℕ) : IsChromatic n (crossPolynomial n) := by
  intro q
  classical
  let e : (crossGraph n).Coloring (Fin q) ≃
      (Σ s : Finset (Fin n), Tokens s ↪ Fin q) :=
    (Equiv.sigmaFiberEquiv sharedParts).symm.trans (Equiv.sigmaCongrRight tokenFiberEquiv)
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_sigma, Nat.cast_sum]
  unfold crossPolynomial
  simp only [Polynomial.eval_finsetSum, descPochhammer_eval_eq_descFactorial, Fintype.card_embedding_eq,
    Fintype.card_fin]
  exact Finset.sum_congr rfl fun s _ => by rw [tokenCard]

end CrossPolytope

namespace CrossPolytope

open Polynomial OMA.S_oeis_a334279

private theorem poch_top (n : ℕ) : (descPochhammer ℤ n).coeff n = 1 := by
  simpa using (monic_descPochhammer ℤ n).coeff_natDegree

private theorem poch_above (m n : ℕ) (h : m < n) :
    (descPochhammer ℤ m).coeff n = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  simpa using h

private theorem twice_poch_second (m : ℕ) :
    2 * (descPochhammer ℤ (m+1)).coeff m = -(m : ℤ) * ((m : ℤ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right ℤ (m+1), ← C_eq_natCast,
      coeff_mul_X_sub_C, poch_top]
    push_cast
    nlinarith

theorem nextToLeading (n : ℕ) (hn : 1 ≤ n) :
    (crossPolynomial n).coeff (2*n-1) = -(a046092 (n-1) : ℤ) := by
  classical
  set m := 2*n-1 with hmdef
  have hm : m + 1 = 2*n := by omega
  let d : ℤ := (descPochhammer ℤ (2*n)).coeff m
  have hterm (s : Finset (Fin n)) :
      (descPochhammer ℤ (2*n-s.card)).coeff m =
        (if s = ∅ then d else 0) + (if s.card = 1 then 1 else 0) := by
    by_cases h0 : s = ∅
    · simp [h0, d]
    by_cases h1 : s.card = 1
    · have h : 2*n-s.card = m := by omega
      rw [h]
      simp [h0, h1, poch_top]
    · have hpos : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
      have hlt : 2*n-s.card < m := by omega
      simp [h0, h1, poch_above _ _ hlt]
  rw [crossPolynomial, finsetSum_coeff]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  have h0 : (∑ s : Finset (Fin n), if s = ∅ then d else 0) = d := by simp
  have h1 : (∑ s : Finset (Fin n), if s.card = 1 then (1 : ℤ) else 0) = n := by
    rw [← Finset.sum_filter]
    simp [Finset.univ_filter_card_eq, Finset.card_powersetCard]
  rw [h0,h1]
  have hd : 2 * d = -(m : ℤ) * ((m : ℤ) + 1) := by
    simpa only [hm, d] using twice_poch_second m
  have hmZ : (m : ℤ) = 2 * (n : ℤ) - 1 := by
    rw [hmdef, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hA : (a046092 (n-1) : ℤ) = 2 * ((n : ℤ)-1) * (n : ℤ) := by
    unfold a046092
    push_cast [Nat.cast_sub hn]
    ring
  rw [hmZ] at hd
  rw [hA]
  nlinarith

theorem crossPolynomial_choose (n : ℕ) : crossPolynomial n =
    ∑ j ∈ Finset.range (n+1), (n.choose j) • descPochhammer ℤ (2*n-j) := by
  unfold crossPolynomial
  simpa using (Finset.sum_powerset_apply_card
    (fun j => descPochhammer ℤ (2*n-j)) (x := (Finset.univ : Finset (Fin n))))


theorem chromatic_unique {n : ℕ} {P : Polynomial ℤ} (h : IsChromatic n P) :
    P = crossPolynomial n := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hcast : Set.Infinite (Set.range fun k : ℕ => (k : ℤ)) :=
    Set.infinite_range_of_injective Int.ofNat_injective
  refine hcast.mono ?_
  rintro x ⟨q,rfl⟩
  exact (h q).trans ((isChromatic_crossPolynomial n) q).symm

theorem every_chromatic_nextToLeading {n : ℕ} (hn : 1 ≤ n) {P : Polynomial ℤ}
    (hp : IsChromatic n P) : P.coeff (2*n-1) = -(a046092 (n-1) : ℤ) := by
  rw [chromatic_unique hp, nextToLeading n hn]

end CrossPolytope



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


/-! The three coefficient identities with the sign correction proposed in PR 132684. -/
namespace CrossPolytope

open Finset Polynomial OMA.S_oeis_a334279

private noncomputable def fixedAt {m : ℕ} (i : Fin m) : Finset (Equiv.Perm (Fin m)) := by
  classical
  exact univ.filter fun σ => σ i = i

/-- A permutation fixing every point of t is the extension of a permutation of its complement. -/
private theorem card_fixing {m : ℕ} (t : Finset (Fin m)) :
    (t.inf fixedAt).card = (m-t.card).factorial := by
  classical
  let embed : Equiv.Perm {i : Fin m // i ∉ t} ↪ Equiv.Perm (Fin m) :=
    ⟨Equiv.Perm.ofSubtype, Equiv.Perm.ofSubtype_injective⟩
  have eq : t.inf fixedAt = univ.map embed := by
    ext σ
    simp only [mem_inf, fixedAt, mem_filter, mem_univ, true_and, mem_map]
    change (∀ i ∈ t, σ i = i) ↔ σ ∈ (Equiv.Perm.ofSubtype
      (p := fun i : Fin m => i ∉ t)).range
    rw [Equiv.Perm.mem_range_ofSubtype_iff]
    change (∀ i ∈ t, σ i = i) ↔ ∀ ⦃i⦄, i ∈ σ.support → i ∉ t
    simp only [Equiv.Perm.mem_support]
    exact ⟨fun h i hne ht => hne (h i ht),
      fun h i ht => by by_contra hne; exact h hne ht⟩
  rw [eq, card_map, card_univ, Fintype.card_perm, Fintype.card_subtype_compl,
    Fintype.card_fin, Fintype.card_coe]

private theorem count_permutations (n : ℕ) (hn : 1 ≤ n) :
    (a161131 (2*n-1) : ℤ) = ∑ j ∈ range (n+1),
      n.choose j • ((-1 : ℤ)^j * ((2*n-1-j).factorial : ℤ)) := by
  classical
  let m := 2*n-1
  let s := (univ : Finset (Fin m)).filter (fun i => Even i.val)
  have mem_s (i : Fin m) : i ∈ s ↔ Even i.val := by simp [s]
  let evens : Fin n ≃ ↥s := {
    toFun i := ⟨⟨2*i.val, by dsimp [m]; omega⟩, (mem_s _).mpr ⟨i.val, by simp [two_mul]⟩⟩
    invFun i := ⟨i.val.val / 2, by have h := i.val.isLt; dsimp [m] at h; omega⟩
    left_inv i := by ext; dsimp; omega
    right_inv i := by
      apply Subtype.ext
      apply Fin.ext
      have he := Nat.even_iff.mp ((mem_s _).mp i.property)
      dsimp
      omega }
  have hs : s.card = n := by simpa using (Fintype.card_congr evens).symm
  have hset : (univ.filter (fun σ : Equiv.Perm (Fin m) =>
      ∀ i : Fin m, Even i.val → σ i ≠ i)) = s.inf (fun i => (fixedAt i)ᶜ) := by
    ext σ
    rw [mem_inf]
    simp [mem_s, fixedAt]
  change (a161131 m : ℤ) = _
  rw [a161131, Nat.card_eq_fintype_card, Fintype.card_subtype, hset,
    inclusion_exclusion_card_inf_compl]
  simp_rw [card_fixing]
  simpa only [hs, m] using (sum_powerset_apply_card
    (fun j => (-1 : ℤ)^j * ((m-j).factorial : ℤ)) (x := s))

private theorem fall_linear (k : ℕ) :
    (descPochhammer ℤ (k+1)).coeff 1 = (-1 : ℤ)^k * k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right ℤ (k+1), ← C_eq_natCast,
      show (1 : ℕ) = 0+1 by rfl, coeff_mul_X_sub_C, coeff_zero_eq_eval_zero,
      descPochhammer_ne_zero_eval_zero ℤ (by omega), ih, pow_succ, Nat.factorial_succ]
    push_cast
    ring

theorem linear_coefficient {n : ℕ} (hn : 1 ≤ n) {P : Polynomial ℤ} (hp : IsChromatic n P) :
    P.coeff 1 = -(a161131 (2*n-1) : ℤ) := by
  rw [chromatic_unique hp, crossPolynomial_choose, finsetSum_coeff,
    count_permutations n hn, ← sum_neg_distrib]
  apply sum_congr rfl
  intro j hj
  have hle := mem_range.mp hj
  let k := 2*n-1-j
  have hlen : 2*n-j = k+1 := by dsimp [k]; omega
  have hsign : (-1 : ℤ)^k = -(-1 : ℤ)^j := by
    by_cases hjEven : Even j
    · have hkOdd : Odd k := by rw [Nat.odd_iff, Nat.even_iff] at *; dsimp [k]; omega
      rw [hjEven.neg_one_pow, hkOdd.neg_one_pow]
    · have hjOdd := Nat.not_even_iff_odd.mp hjEven
      have hkEven : Even k := by rw [Nat.even_iff]; rw [Nat.odd_iff] at hjOdd; dsimp [k]; omega
      rw [hkEven.neg_one_pow, hjOdd.neg_one_pow, neg_neg]
  rw [hlen, coeff_smul, fall_linear, hsign]
  simp [k]

/-- Exact corrected three-conjunct statement, including both original counting functions. -/
theorem corrected (n : ℕ) (hn : 1 ≤ n) (P : Polynomial ℤ) (hp : IsChromatic n P) :
    P.coeff 1 = -(a161131 (2*n-1) : ℤ) ∧
    P.coeff (2*n-2) = (a212689 (2*n-1) : ℤ) ∧
    P.coeff (2*n-1) = -(a046092 (n-1) : ℤ) :=
  ⟨linear_coefficient hn hp, third_highest hn hp, every_chromatic_nextToLeading hn hp⟩

end CrossPolytope

theorem OMA.solution : type_of% @OMA.S_oeis_a334279.main := CrossPolytope.corrected
