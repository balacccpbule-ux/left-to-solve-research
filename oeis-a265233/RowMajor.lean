import Mathlib
import RawArray

open Finset
namespace A265233.RowMajor

variable {D : Type*} [Fintype D]

def Sequential (rank : D → ℕ) (f : D → Fin 3) : Prop :=
  ∀ p, (f p : ℕ) ≤ (univ.filter (fun q => rank q < rank p)).sup (fun q => (f q : ℕ)+1)

def colorPositions (rank : D → ℕ) (f : D → Fin 3) (v : Fin 3) : Finset ℕ :=
  (univ.filter (fun p => f p = v)).image rank

lemma colorPositions_nonempty (rank : D → ℕ) (f : D → Fin 3)
    (hf : Function.Surjective f) (v : Fin 3) : (colorPositions rank f v).Nonempty := by
  obtain ⟨p, hp⟩ := hf v
  exact ⟨rank p, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨mem_univ p, hp⟩, rfl⟩⟩

noncomputable def firstPos (rank : D → ℕ) (f : D → Fin 3)
    (hf : Function.Surjective f) (v : Fin 3) : ℕ :=
  (colorPositions rank f v).min' (colorPositions_nonempty rank f hf v)

lemma firstPos_witness (rank : D → ℕ) (f : D → Fin 3)
    (hf : Function.Surjective f) (v : Fin 3) :
    ∃ p, f p = v ∧ rank p = firstPos rank f hf v := by
  have h := Finset.min'_mem (colorPositions rank f v) (colorPositions_nonempty rank f hf v)
  obtain ⟨p, hp, he⟩ := Finset.mem_image.mp h
  exact ⟨p, (Finset.mem_filter.mp hp).2, he⟩

lemma firstPos_le (rank : D → ℕ) (f : D → Fin 3)
    (hf : Function.Surjective f) (p : D) : firstPos rank f hf (f p) ≤ rank p := by
  exact Finset.min'_le (colorPositions rank f (f p)) (rank p)
    (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨mem_univ p, rfl⟩, rfl⟩)

lemma firstPos_injective (rank : D → ℕ) (hr : Function.Injective rank) (f : D → Fin 3)
    (hf : Function.Surjective f) : Function.Injective (firstPos rank f hf) := by
  intro v w h
  obtain ⟨p, hp, hrp⟩ := firstPos_witness rank f hf v
  obtain ⟨q, hq, hrq⟩ := firstPos_witness rank f hf w
  have hpq : p = q := hr (hrp.trans (h.trans hrq.symm))
  exact hp.symm.trans ((congrArg f hpq).trans hq)

lemma strictMono_three {f : Fin 3 → ℕ} (h01 : f 0 < f 1) (h12 : f 1 < f 2) :
    StrictMono f := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all
  omega

theorem sequential_iff_firstPos (rank : D → ℕ) (f : D → Fin 3)
    (hf : Function.Surjective f) : Sequential rank f ↔ StrictMono (firstPos rank f hf) := by
  constructor
  · intro hs
    obtain ⟨p2, hp2, hr2⟩ := firstPos_witness rank f hf 2
    have hs2 := hs p2
    rw [hp2] at hs2
    obtain ⟨q, hq, hvq⟩ := (Finset.le_sup_iff (by decide : (0:ℕ) < 2)).mp hs2
    have hqrank := (Finset.mem_filter.mp hq).2
    have hq2 : f q ≠ 2 := by
      intro h
      have hl := firstPos_le rank f hf q
      rw [h] at hl
      omega
    have hq1 : f q = 1 := by
      apply Fin.ext
      have hlt := (f q).isLt
      have hn2 : (f q : ℕ) ≠ 2 := by exact fun h => hq2 (Fin.ext h)
      change 2 ≤ (f q : ℕ)+1 at hvq
      omega
    have h12 : firstPos rank f hf 1 < firstPos rank f hf 2 := by
      have hl := firstPos_le rank f hf q
      rw [hq1] at hl
      omega
    obtain ⟨p1, hp1, hr1⟩ := firstPos_witness rank f hf 1
    have hs1 := hs p1
    rw [hp1] at hs1
    obtain ⟨q0, hq0, _⟩ := (Finset.le_sup_iff (by decide : (0:ℕ) < 1)).mp hs1
    have hq0rank := (Finset.mem_filter.mp hq0).2
    have hq00 : f q0 = 0 := by
      by_contra hn0
      have hn0v : (f q0 : ℕ) ≠ 0 := fun h => hn0 (Fin.ext h)
      have hl := firstPos_le rank f hf q0
      have hlt := (f q0).isLt
      have hcases : f q0 = 1 ∨ f q0 = 2 := by
        have hvals : (f q0 : ℕ) = 1 ∨ (f q0 : ℕ) = 2 := by omega
        exact hvals.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
      rcases hcases with h | h <;> rw [h] at hl <;> omega
    apply strictMono_three
    · have hl := firstPos_le rank f hf q0
      rw [hq00] at hl
      omega
    · exact h12
  · intro hm p
    have hp := firstPos_le rank f hf p
    have hv := (f p).isLt
    have hcases : (f p : ℕ) = 0 ∨ (f p : ℕ) = 1 ∨ (f p : ℕ) = 2 := by omega
    rcases hcases with h | h | h
    · simp [h]
    · have he : f p = 1 := Fin.ext h
      rw [he] at hp
      obtain ⟨q, hq, hrq⟩ := firstPos_witness rank f hf 0
      have hbefore : rank q < rank p := by have := hm (by decide : (0:Fin 3) < 1); omega
      rw [h]
      apply (Finset.le_sup_iff (by decide : (0:ℕ) < 1)).mpr
      exact ⟨q, by simp [hbefore], by simp [hq]⟩
    · have he : f p = 2 := Fin.ext h
      rw [he] at hp
      obtain ⟨q, hq, hrq⟩ := firstPos_witness rank f hf 1
      have hbefore : rank q < rank p := by have := hm (by decide : (1:Fin 3) < 2); omega
      rw [h]
      apply (Finset.le_sup_iff (by decide : (0:ℕ) < 2)).mpr
      exact ⟨q, by simp [hbefore], by simp [hq]⟩

lemma firstPos_relabel (rank : D → ℕ) (f : D → Fin 3) (hf : Function.Surjective f)
    (σ : Equiv.Perm (Fin 3)) (v : Fin 3) :
    firstPos rank (σ ∘ f) (σ.surjective.comp hf) v = firstPos rank f hf (σ.symm v) := by
  apply le_antisymm
  · obtain ⟨p, hp, hrp⟩ := firstPos_witness rank f hf (σ.symm v)
    have hl := firstPos_le rank (σ ∘ f) (σ.surjective.comp hf) p
    have he : (σ ∘ f) p = v := by simp [hp]
    rw [he] at hl
    omega
  · obtain ⟨p, hp, hrp⟩ := firstPos_witness rank (σ ∘ f) (σ.surjective.comp hf) v
    have he : f p = σ.symm v := by simpa using congrArg σ.symm hp
    have hl := firstPos_le rank f hf p
    rw [he] at hl
    omega

private structure OrderedLabel where
  val : Fin 3
deriving Fintype, DecidableEq

private def orderedLabelEquiv : OrderedLabel ≃ Fin 3 where
  toFun := OrderedLabel.val
  invFun := OrderedLabel.mk
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

set_option linter.style.haveILetI false in
theorem exists_normalizing_perm (rank : D → ℕ) (hr : Function.Injective rank)
    (f : D → Fin 3) (hf : Function.Surjective f) :
    ∃ σ : Equiv.Perm (Fin 3), Sequential rank (σ ∘ f) := by
  classical
  let F : OrderedLabel → ℕ := fun v => firstPos rank f hf v.val
  have hF : Function.Injective F := by
    intro i j h
    cases i
    cases j
    congr 1
    exact firstPos_injective rank hr f hf h
  letI : LinearOrder OrderedLabel := LinearOrder.lift' F hF
  let e : Fin 3 ≃o OrderedLabel := Fintype.orderIsoFinOfCardEq _ (k:=3)
    ((Fintype.card_congr orderedLabelEquiv).trans (Fintype.card_fin 3))
  let σ : Equiv.Perm (Fin 3) := e.toEquiv.trans orderedLabelEquiv
  have hm : StrictMono (fun v : Fin 3 => firstPos rank f hf (σ v)) := by
    intro i j hij
    exact e.strictMono hij
  refine ⟨σ.symm, (sequential_iff_firstPos rank (σ.symm ∘ f) (σ.symm.surjective.comp hf)).mpr ?_⟩
  intro i j hij
  rw [firstPos_relabel rank f hf σ.symm i, firstPos_relabel rank f hf σ.symm j]
  simpa only [Equiv.symm_symm] using hm hij

theorem sequential_relabel_eq_refl (rank : D → ℕ) (f : D → Fin 3)
    (hf : Function.Surjective f) (hs : Sequential rank f) (σ : Equiv.Perm (Fin 3))
    (hσ : Sequential rank (σ ∘ f)) : σ = Equiv.refl (Fin 3) := by
  have hm := (sequential_iff_firstPos rank f hf).mp hs
  have hmσ := (sequential_iff_firstPos rank (σ ∘ f) (σ.surjective.comp hf)).mp hσ
  have hp : StrictMono σ := by
    intro i j hij
    apply hmσ.lt_iff_lt.mp
    rw [firstPos_relabel rank f hf σ (σ i), firstPos_relabel rank f hf σ (σ j)]
    simpa only [Equiv.symm_apply_apply] using hm hij
  apply Equiv.ext
  intro i
  exact congrFun hp.eq_id i

theorem cardinal_factor (rank : D → ℕ) (hr : Function.Injective rank)
    (P : (D → Fin 3) → Prop)
    (hP : ∀ (σ : Equiv.Perm (Fin 3)) f, P f → P (σ ∘ f))
    (hSurj : ∀ f, P f → Function.Surjective f) :
    Nat.card {f : D → Fin 3 // P f} =
      6 * Nat.card {f : D → Fin 3 // P f ∧ Sequential rank f} := by
  classical
  let L := {f : D → Fin 3 // P f}
  let C := {f : D → Fin 3 // P f ∧ Sequential rank f}
  let F : C × Equiv.Perm (Fin 3) → L :=
    fun x => ⟨x.2 ∘ x.1.1, hP x.2 x.1.1 x.1.2.1⟩
  have hinj : Function.Injective F := by
    rintro ⟨c, σ⟩ ⟨d, τ⟩ h
    have hfun : σ ∘ c.1 = τ ∘ d.1 := congrArg Subtype.val h
    let ρ : Equiv.Perm (Fin 3) := σ.trans τ.symm
    have heq : ρ ∘ c.1 = d.1 := by
      funext p
      apply τ.injective
      simpa [ρ] using congrFun hfun p
    have hρ : ρ = Equiv.refl (Fin 3) := sequential_relabel_eq_refl rank c.1
      (hSurj c.1 c.2.1) c.2.2 ρ (by rw [heq]; exact d.2.2)
    have hcd : c = d := by
      apply Subtype.ext
      simpa [hρ] using heq
    have hστ : σ = τ := by
      apply Equiv.ext
      intro v
      obtain ⟨p, hp⟩ := hSurj c.1 c.2.1 v
      have hv := congrFun hfun p
      simpa [← hcd, hp] using hv
    exact Prod.ext hcd hστ
  have hsurj : Function.Surjective F := by
    intro f
    obtain ⟨σ, hs⟩ := exists_normalizing_perm rank hr f.1 (hSurj f.1 f.2)
    refine ⟨(⟨σ ∘ f.1, hP σ f.1 f.2, hs⟩, σ.symm), ?_⟩
    apply Subtype.ext
    funext p
    simp [F]
  have hc := Fintype.card_congr (Equiv.ofBijective F ⟨hinj, hsurj⟩)
  simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin] at hc
  norm_num at hc
  simpa [L, C, Nat.card_eq_fintype_card, Nat.mul_comm] using hc.symm

end A265233.RowMajor
namespace OMA.S_oeis_a265233

/-- The conditions on a 3 X n array: n copies of each value, no equal vertical neighbors, and
new values introduced sequentially from 0 in reading order. -/
def Valid (n : ℕ) (A : Fin 3 → Fin n → Fin 3) : Prop :=
  (∀ v : Fin 3, (Finset.univ.filter fun p : Fin 3 × Fin n => A p.1 p.2 = v).card = n) ∧
  (∀ (r : Fin 2) (j : Fin n), A r.castSucc j ≠ A r.succ j) ∧
  (∀ (r : Fin 3) (j : Fin n), (A r j : ℕ) ≤
    (Finset.univ.filter fun p : Fin 3 × Fin n =>
      (p.1 : ℕ) * n + p.2 < (r : ℕ) * n + j).sup fun p => (A p.1 p.2 : ℕ) + 1)

instance (n : ℕ) : DecidablePred (Valid n) := fun A =>
  inferInstanceAs (Decidable
    ((∀ v : Fin 3, (Finset.univ.filter fun p : Fin 3 × Fin n => A p.1 p.2 = v).card = n) ∧
    (∀ (r : Fin 2) (j : Fin n), A r.castSucc j ≠ A r.succ j) ∧
    (∀ (r : Fin 3) (j : Fin n), (A r j : ℕ) ≤
      (Finset.univ.filter fun p : Fin 3 × Fin n =>
        (p.1 : ℕ) * n + p.2 < (r : ℕ) * n + j).sup fun p => (A p.1 p.2 : ℕ) + 1)))

/-- A265233(n): the number of such 3 X n arrays. -/
def a (n : ℕ) : ℕ := Fintype.card {A : Fin 3 → Fin n → Fin 3 // Valid n A}

end OMA.S_oeis_a265233


namespace A265233.RowMajor

def rowRank (n : ℕ) (p : Fin 3 × Fin n) : ℕ := (p.1:ℕ)*n+p.2

lemma rowRank_injective (n : ℕ) : Function.Injective (rowRank n) := by
  intro p q h
  apply (finProdFinEquiv : Fin 3 × Fin n ≃ Fin (3*n)).injective
  apply Fin.ext
  change (p.2:ℕ)+n*p.1 = (q.2:ℕ)+n*q.1
  simpa [rowRank, Nat.add_comm, Nat.mul_comm] using h

def rawPredicate (n : ℕ) (f : Fin 3 × Fin n → Fin 3) : Prop :=
  (∀ v : Fin 3, (univ.filter (fun p => f p = v)).card = n) ∧
    ∀ (r : Fin 2) (j : Fin n), f (r.castSucc,j) ≠ f (r.succ,j)

lemma rawPredicate_relabel (n : ℕ) (σ : Equiv.Perm (Fin 3))
    (f : Fin 3 × Fin n → Fin 3) (hf : rawPredicate n f) :
    rawPredicate n (σ ∘ f) := by
  constructor
  · intro v
    have he : (univ.filter (fun p => (σ ∘ f) p = v)) =
        univ.filter (fun p => f p = σ.symm v) := by
      ext p
      simp only [mem_filter, mem_univ, true_and, Function.comp_apply,
        ← σ.eq_symm_apply]
    rw [he]
    exact hf.1 (σ.symm v)
  · intro r j h
    exact hf.2 r j (σ.injective h)

lemma rawPredicate_surjective (n : ℕ) (hn : 0 < n)
    (f : Fin 3 × Fin n → Fin 3) (hf : rawPredicate n f) : Function.Surjective f := by
  intro v
  have hc : 0 < (univ.filter (fun p => f p = v)).card := by rw [hf.1 v]; exact hn
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hc
  exact ⟨p, (Finset.mem_filter.mp hp).2⟩

def labelledUncurryEquiv (n : ℕ) :
    A265233.RawArray.RawLabelled n ≃
      {f : Fin 3 × Fin n → Fin 3 // rawPredicate n f} :=
  (Equiv.curry (Fin 3) (Fin n) (Fin 3)).symm.subtypeEquiv (fun _ => Iff.rfl)

def canonicalUncurryEquiv (n : ℕ) :
    {A : Fin 3 → Fin n → Fin 3 // OMA.S_oeis_a265233.Valid n A} ≃
      {f : Fin 3 × Fin n → Fin 3 // rawPredicate n f ∧ Sequential (rowRank n) f} :=
  (Equiv.curry (Fin 3) (Fin n) (Fin 3)).symm.subtypeEquiv (by
    intro A
    constructor
    · rintro ⟨hb, hv, hs⟩
      exact ⟨⟨hb,hv⟩, fun p => hs p.1 p.2⟩
    · rintro ⟨⟨hb,hv⟩,hs⟩
      exact ⟨hb,hv,fun r j => hs (r,j)⟩)

theorem rawLabelled_card_eq_six_mul_a (n : ℕ) (hn : 0 < n) :
    Fintype.card (A265233.RawArray.RawLabelled n) = 6 * OMA.S_oeis_a265233.a n := by
  have hfactor := cardinal_factor (rowRank n) (rowRank_injective n) (rawPredicate n)
    (rawPredicate_relabel n) (rawPredicate_surjective n hn)
  have hL := Nat.card_congr (labelledUncurryEquiv n)
  have hC := Nat.card_congr (canonicalUncurryEquiv n)
  rw [← hL, ← hC] at hfactor
  simpa only [Nat.card_eq_fintype_card, OMA.S_oeis_a265233.a] using hfactor

theorem arrayCount_eq_six_mul_a (n : ℕ) (hn : 0 < n) :
    A265233.ColumnCount.arrayCount n = 6 * OMA.S_oeis_a265233.a n := by
  rw [← A265233.RawArray.labelled_card_eq]
  exact rawLabelled_card_eq_six_mul_a n hn

theorem a_zero : OMA.S_oeis_a265233.a 0 = 1 := by decide

end A265233.RowMajor

#print axioms A265233.RowMajor.rawLabelled_card_eq_six_mul_a
#print axioms A265233.RowMajor.a_zero

