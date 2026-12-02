import OMAStatements.S_mo_180976

namespace WeightedCofactor

open OMA.S_mo_180976 Matrix Finset

/-- Changing one root-incident edge adds a multiple of a single unit row. -/
private theorem affine_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (p : Fin n) (x : ℤ) :
    (withEdge M p x).det = M.det + ((withEdge M p 1).det - M.det) * x := by
  let r : Fin n → ℤ := fun j => if j = p then 1 else 0
  have update (y : ℤ) : withEdge M p y = M.updateRow p (M p + y • r) := by
    ext i j
    by_cases hi : i = p
    · subst i
      by_cases hj : j = p <;> simp [withEdge, r, hj, Pi.add_apply, Pi.smul_apply]
    · simp [withEdge, hi]
  have affine (y : ℤ) : (withEdge M p y).det = M.det + y * (M.updateRow p r).det := by
    rw [update, det_updateRow_add, updateRow_eq_self, det_updateRow_smul]
  rw [affine x, affine 1]
  ring

private theorem count_hits (N : ℕ) (a s t : ℤ) :
    (∑ j : Fin N, if a+s*((j.val : ℤ)+1) = t then (1 : ℕ) else 0) = hits N a s t := by
  classical
  by_cases hs : s = 0
  · subst s
    by_cases ht : a = t <;> simp [hits, ht, eq_comm]
  have point (j : Fin N) :
      a+s*((j.val : ℤ)+1) = t ↔ s ∣ t-a ∧ (t-a)/s = (j.val : ℤ)+1 := by
    constructor
    · intro h
      have he : t-a = s*((j.val : ℤ)+1) := by linarith
      exact ⟨⟨_, he⟩, by rw [he, Int.mul_ediv_cancel_left _ hs]⟩
    · rintro ⟨hd, hj⟩
      have hm := Int.mul_ediv_cancel_of_dvd hd
      rw [hj] at hm
      linarith
  unfold hits
  rw [if_neg hs]
  split_ifs with h
  · obtain ⟨hd, hlo, hhi⟩ := h
    let j₀ : Fin N := ⟨((t-a)/s).toNat-1, by omega⟩
    have identify (j : Fin N) : a+s*((j.val : ℤ)+1) = t ↔ j = j₀ := by
      rw [point, and_iff_right hd, Fin.ext_iff]
      dsimp [j₀]
      omega
    simp_rw [identify]
    simp
  · apply sum_eq_zero
    intro j _
    apply if_neg
    intro he
    obtain ⟨hd, hq⟩ := (point j).mp he
    exact h ⟨hd, by omega, by have := j.isLt; omega⟩

private theorem frequency_eq {n N : ℕ} (G : SimpleGraph (Fin (n+1))) (p : Fin n) (t : ℤ) :
    Nat.card {w : Assignment G p N // cofactor G p w = t} = frequency N G p t := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    Fintype.sum_prod_type]
  unfold frequency
  apply sum_congr rfl
  intro z _
  rw [← count_hits]
  apply sum_congr rfl
  intro j _
  unfold cofactor
  rw [affine_det (base G p z) p ((j.val : ℤ)+1)]

end WeightedCofactor

open OMA.S_mo_180976 Finset

theorem OMA.solution : type_of% @OMA.S_mo_180976.main := by
  classical
  intro n N G _ p _ _ _ _ _
  have hc := WeightedCofactor.frequency_eq (N := N) G p
  refine ⟨hc, ?_, ?_⟩
  · intro t
    rw [← hc, Nat.card_eq_fintype_card, Fintype.card_pos_iff]
    exact ⟨fun ⟨w, h⟩ => ⟨⟨w, h⟩⟩, fun ⟨w⟩ => ⟨w.val, w.property⟩⟩
  · have fiber (t : ℤ) : frequency N G p t =
        ((univ : Finset (Assignment G p N)).filter (fun w => cofactor G p w = t)).card := by
      rw [← hc, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp_rw [fiber]
    rw [← card_eq_sum_card_image, card_univ]
    simp [Assignment, Nat.card_eq_fintype_card, pow_succ]
