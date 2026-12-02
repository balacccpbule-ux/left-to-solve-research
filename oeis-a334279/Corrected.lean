import Chromatic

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
