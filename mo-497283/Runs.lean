import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Tactic

/-! Geometry of nonattacking rooks on any finite set of unit cells. A hole
blocks sight along its line. The label of a run records its line and the
set of earlier holes, so equality of labels exactly expresses visibility. -/
namespace GridRooks

abbrev Cell := ℕ × ℕ
abbrev Run := ℕ × Finset ℕ
abbrev Edge := Run × Run

def blockers (P : ℕ → Prop) [DecidablePred P] (x : ℕ) : Finset ℕ :=
  (Finset.range x).filter fun k => ¬ P k

def clearBetween (P : ℕ → Prop) (a b : ℕ) : Prop :=
  ∀ k, min a b ≤ k → k ≤ max a b → P k

private theorem blockers_eq_of_le (P : ℕ → Prop) [DecidablePred P]
    {a b : ℕ} (hab : a ≤ b) :
    blockers P a = blockers P b ↔ ∀ k, a ≤ k → k < b → P k := by
  constructor
  · intro he k ha hb
    by_contra hn
    have hm : k ∈ blockers P b := by simp [blockers, hb, hn]
    rw [← he] at hm
    have hl := (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
    omega
  · intro h
    ext k
    simp only [blockers, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hk, hn⟩
      exact ⟨lt_of_lt_of_le hk hab, hn⟩
    · rintro ⟨hk, hn⟩
      exact ⟨by by_contra hc; exact hn (h k (by omega) hk), hn⟩

theorem blockers_eq_iff_clear (P : ℕ → Prop) [DecidablePred P]
    {a b : ℕ} (ha : P a) (hb : P b) :
    blockers P a = blockers P b ↔ clearBetween P a b := by
  have aux {i j : ℕ} (hij : i ≤ j) (hj : P j) :
      blockers P i = blockers P j ↔ clearBetween P i j := by
    rw [blockers_eq_of_le P hij]
    simp only [clearBetween, min_eq_left hij, max_eq_right hij]
    constructor
    · intro h k h₁ h₂
      rcases eq_or_lt_of_le h₂ with rfl | hlt
      · exact hj
      · exact h k h₁ hlt
    · intro h k h₁ h₂
      exact h k h₁ h₂.le
  rcases le_total a b with h | h
  · exact aux h hb
  · rw [eq_comm]
    simpa only [clearBetween, min_comm b a, max_comm b a] using aux h ha

def runEdge (B : Finset Cell) (p : Cell) : Edge :=
  ((p.1, blockers (fun j => (p.1, j) ∈ B) p.2),
   (p.2, blockers (fun i => (i, p.2) ∈ B) p.1))

def cellOf (e : Edge) : Cell := (e.1.1, e.2.1)

@[simp] lemma cellOf_runEdge (B : Finset Cell) (p : Cell) : cellOf (runEdge B p) = p := rfl

theorem runEdge_injective (B : Finset Cell) : Function.Injective (runEdge B) :=
  fun _ _ h => congrArg cellOf h

def attacks (B : Finset Cell) (p q : Cell) : Prop :=
  (p.1 = q.1 ∧ clearBetween (fun j => (p.1, j) ∈ B) p.2 q.2) ∨
  (p.2 = q.2 ∧ clearBetween (fun i => (i, p.2) ∈ B) p.1 q.1)

theorem attacks_iff_run (B : Finset Cell) {p q : Cell} (hp : p ∈ B) (hq : q ∈ B) :
    attacks B p q ↔ (runEdge B p).1 = (runEdge B q).1 ∨
                     (runEdge B p).2 = (runEdge B q).2 := by
  rcases p with ⟨r,c⟩
  rcases q with ⟨s,d⟩
  apply or_congr
  · change (r=s ∧ _) ↔ (r, _) = (s, _)
    rw [Prod.mk.injEq]
    by_cases h : r=s
    · subst s
      simpa using (blockers_eq_iff_clear (fun j => (r,j) ∈ B) hp hq).symm
    · simp [h]
  · change (c=d ∧ _) ↔ (c, _) = (d, _)
    rw [Prod.mk.injEq]
    by_cases h : c=d
    · subst d
      simpa using (blockers_eq_iff_clear (fun i => (i,c) ∈ B) hp hq).symm
    · simp [h]

def separated {R C : Type*} (e f : R × C) : Prop := e.1 ≠ f.1 ∧ e.2 ≠ f.2

def Safe (B S : Finset Cell) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ attacks B p q

def Matching {R C : Type*} (M : Finset (R × C)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → separated e f

theorem safe_iff_matching {B S : Finset Cell} (hS : S ⊆ B) :
    Safe B S ↔ Matching (S.image (runEdge B)) := by
  constructor
  · rintro hs _ he _ hf hne
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hf
    have hn := hs p hp q hq (fun h => hne (congrArg _ h))
    exact not_or.mp (fun h => hn ((attacks_iff_run B (hS hp) (hS hq)).mpr h))
  · intro hm p hp q hq hne ha
    have hs := hm _ (Finset.mem_image_of_mem _ hp) _ (Finset.mem_image_of_mem _ hq)
      (fun h => hne (runEdge_injective B h))
    exact (not_or.mpr hs) ((attacks_iff_run B (hS hp) (hS hq)).mp ha)

abbrev Placements (B : Finset Cell) (k : ℕ) :=
  {S : Finset Cell // S ⊆ B ∧ S.card = k ∧ Safe B S}

abbrev EdgeMatchings (B : Finset Cell) (k : ℕ) :=
  {M : Finset Edge // M ⊆ B.image (runEdge B) ∧ M.card = k ∧ Matching M}

private theorem recover {B : Finset Cell} {M : Finset Edge}
    (hm : M ⊆ B.image (runEdge B)) : (M.image cellOf).image (runEdge B) = M := by
  rw [Finset.image_image]
  apply Finset.image_congr (g := id) (s := M) ?_ |>.trans Finset.image_id
  intro e he
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp (hm he)
  rfl

/-- Each edge joins a horizontal run and a vertical run that intersect in a
unique cell. Cardinality and all pairwise nonattacking constraints are preserved. -/
noncomputable def placementEquiv (B : Finset Cell) (k : ℕ) :
    Placements B k ≃ EdgeMatchings B k where
  toFun S := ⟨S.val.image (runEdge B), Finset.image_subset_image S.property.1,
    (Finset.card_image_of_injective _ (runEdge_injective B)).trans S.property.2.1,
    (safe_iff_matching S.property.1).mp S.property.2.2⟩
  invFun M := by
    let S := M.val.image cellOf
    have hS : S ⊆ B := by
      intro p hp
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (M.property.1 he)
      exact hx
    have hE : S.image (runEdge B) = M.val := recover M.property.1
    exact ⟨S, hS, (Finset.card_image_of_injective S (runEdge_injective B)).symm.trans
      ((congrArg Finset.card hE).trans M.property.2.1),
      (safe_iff_matching hS).mpr (hE.symm ▸ M.property.2.2)⟩
  left_inv S := by apply Subtype.ext; simp [Finset.image_image, Function.comp_def]
  right_inv M := Subtype.ext (recover M.property.1)

#print axioms placementEquiv
end GridRooks
