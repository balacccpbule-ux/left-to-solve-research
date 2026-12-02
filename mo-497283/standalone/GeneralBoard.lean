import Mathlib

/-! MO 497283: physical rook placements on finite boards.
Afires: project initiation and research coordination.
Mathematical derivation, formalization and checks: Codex. -/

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

end GridRooks

/-!
A subset dynamic program for matchings in an arbitrary finite bipartite graph.

Context: https://mathoverflow.net/questions/497283
Afires: project initiation and research coordination.
Mathematical derivation and Lean formalization: Codex (AI).
Afires did not participate in mathematical derivation or review.

This file proves a general counting identity. Identifying runs of a geometric
board with the vertices of its bipartite graph is a separate obligation.
Rows may be skipped. Every occupied row chooses one allowed column, and distinct
occupied rows choose distinct columns. `S` records exactly the occupied columns.
-/
namespace RunDP

variable {C : Type*} [DecidableEq C] [Fintype C]

/-- A literal partial row-to-column assignment, not a recursively defined DP object. -/
def Good {n : ℕ} (A : Fin n → Finset C) (S : Finset C)
    (f : Fin n → Option C) : Prop :=
  (∀ i c, f i = some c → c ∈ A i) ∧
  (∀ i j c, f i = some c → f j = some c → i = j) ∧
  (∀ c, c ∈ S ↔ ∃ i, f i = some c)

abbrev Matching {n : ℕ} (A : Fin n → Finset C) (S : Finset C) :=
  {f : Fin n → Option C // Good A S f}

noncomputable instance {n : ℕ} (A : Fin n → Finset C) (S : Finset C) :
    Fintype (Matching A S) := Fintype.ofFinite _

noncomputable def count {n : ℕ} (A : Fin n → Finset C) (S : Finset C) : ℕ :=
  Fintype.card (Matching A S)

/-- Standard subset DP, processing one row at a time. -/
def subsetDP : (n : ℕ) → (Fin n → Finset C) → Finset C → ℕ
  | 0, _, S => if S = ∅ then 1 else 0
  | n + 1, A, S =>
      subsetDP n (fun i => A i.succ) S +
        ∑ c ∈ A 0 ∩ S, subsetDP n (fun i => A i.succ) (S.erase c)

omit [DecidableEq C] [Fintype C] in
private theorem tail_none {n : ℕ} {A : Fin (n+1) → Finset C} {S : Finset C}
    (f : Matching A S) (h : f.val 0 = none) :
    Good (fun i => A i.succ) S (fun i => f.val i.succ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i c hc
    exact f.property.1 i.succ c hc
  · intro i j c hi hj
    exact Fin.succ_injective _ (f.property.2.1 i.succ j.succ c hi hj)
  · intro c
    constructor
    · intro hc
      obtain ⟨i, hi⟩ := (f.property.2.2 c).1 hc
      cases i using Fin.cases with
      | zero => simp [h] at hi
      | succ i => exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      exact (f.property.2.2 c).2 ⟨i.succ, hi⟩

omit [Fintype C] in
private theorem tail_some {n : ℕ} {A : Fin (n+1) → Finset C} {S : Finset C}
    (f : Matching A S) {c : C} (h : f.val 0 = some c) :
    Good (fun i => A i.succ) (S.erase c) (fun i => f.val i.succ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i d hd
    exact f.property.1 i.succ d hd
  · intro i j d hi hj
    exact Fin.succ_injective _ (f.property.2.1 i.succ j.succ d hi hj)
  · intro d
    constructor
    · intro hd
      obtain ⟨hdc, hdS⟩ := Finset.mem_erase.mp hd
      obtain ⟨i, hi⟩ := (f.property.2.2 d).1 hdS
      cases i using Fin.cases with
      | zero => exact False.elim (hdc (Option.some.inj (h.symm.trans hi)).symm)
      | succ i => exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      refine Finset.mem_erase.mpr ⟨?_, (f.property.2.2 d).2 ⟨i.succ, hi⟩⟩
      intro hdc
      subst d
      have he := f.property.2.1 i.succ 0 c hi h
      exact Fin.succ_ne_zero i he

omit [DecidableEq C] [Fintype C] in
private theorem cons_none {n : ℕ} {A : Fin (n+1) → Finset C} {S : Finset C}
    (f : Matching (fun i => A i.succ) S) :
    Good A S (Fin.cons none f.val) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i c hi
    cases i using Fin.cases with
    | zero => simp at hi
    | succ i => exact f.property.1 i c hi
  · intro i j c hi hj
    cases i using Fin.cases with
    | zero => simp at hi
    | succ i =>
      cases j using Fin.cases with
      | zero => simp at hj
      | succ j => exact congrArg Fin.succ (f.property.2.1 i j c hi hj)
  · intro c
    constructor
    · intro hc
      obtain ⟨i, hi⟩ := (f.property.2.2 c).1 hc
      exact ⟨i.succ, hi⟩
    · rintro ⟨i, hi⟩
      cases i using Fin.cases with
      | zero => simp at hi
      | succ i => exact (f.property.2.2 c).2 ⟨i, hi⟩

omit [Fintype C] in
private theorem cons_some {n : ℕ} {A : Fin (n+1) → Finset C} {S : Finset C}
    (c : {c // c ∈ A 0 ∩ S})
    (f : Matching (fun i => A i.succ) (S.erase c.val)) :
    Good A S (Fin.cons (some c.val) f.val) := by
  have hcA := (Finset.mem_inter.mp c.property).1
  have hcS := (Finset.mem_inter.mp c.property).2
  have hnot (i : Fin n) : f.val i ≠ some c.val := by
    intro hi
    have hc := (f.property.2.2 c.val).2 ⟨i, hi⟩
    exact Finset.notMem_erase c.val S hc
  refine ⟨?_, ?_, ?_⟩
  · intro i d hi
    cases i using Fin.cases with
    | zero =>
      have hd : c.val = d := Option.some.inj hi
      simpa [← hd] using hcA
    | succ i => exact f.property.1 i d hi
  · intro i j d hi hj
    cases i using Fin.cases with
    | zero =>
      have hd : c.val = d := Option.some.inj hi
      subst d
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact False.elim (hnot j hj)
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        have hd : c.val = d := Option.some.inj hj
        subst d
        exact False.elim (hnot i hi)
      | succ j => exact congrArg Fin.succ (f.property.2.1 i j d hi hj)
  · intro d
    constructor
    · intro hdS
      by_cases hd : d = c.val
      · subst d
        exact ⟨0, rfl⟩
      · obtain ⟨i, hi⟩ := (f.property.2.2 d).1 (Finset.mem_erase.mpr ⟨hd, hdS⟩)
        exact ⟨i.succ, hi⟩
    · rintro ⟨i, hi⟩
      cases i using Fin.cases with
      | zero =>
        have hd : c.val = d := Option.some.inj hi
        simpa [← hd] using hcS
      | succ i => exact Finset.mem_of_mem_erase ((f.property.2.2 d).2 ⟨i, hi⟩)

private abbrev Split {n : ℕ} (A : Fin (n+1) → Finset C) (S : Finset C) :=
  Matching (fun i => A i.succ) S ⊕
    ((c : {c // c ∈ A 0 ∩ S}) × Matching (fun i => A i.succ) (S.erase c.val))

private noncomputable def merge {n : ℕ} {A : Fin (n+1) → Finset C} {S : Finset C} :
    Split A S → Matching A S
  | Sum.inl f => ⟨Fin.cons none f.val, cons_none f⟩
  | Sum.inr ⟨c, f⟩ => ⟨Fin.cons (some c.val) f.val, cons_some c f⟩

/-- Removing the first row is a bijection, split by whether it is occupied. -/
noncomputable def splitEquiv {n : ℕ} (A : Fin (n+1) → Finset C) (S : Finset C) :
    Matching A S ≃ Split A S := by
  classical
  refine (Equiv.ofBijective (merge (A := A) (S := S)) ⟨?_, ?_⟩).symm
  ·
    intro x y h
    cases x with
    | inl f =>
      cases y with
      | inl g =>
        have hfg : f = g := by
          apply Subtype.ext
          funext i
          exact congrArg (fun z : Matching A S => z.val i.succ) h
        exact congrArg Sum.inl hfg
      | inr y =>
        rcases y with ⟨c, g⟩
        have h0 := congrArg (fun z : Matching A S => z.val 0) h
        simp [merge] at h0
    | inr x =>
      cases y with
      | inl g =>
        rcases x with ⟨c, f⟩
        have h0 := congrArg (fun z : Matching A S => z.val 0) h
        simp [merge] at h0
      | inr y =>
        rcases x with ⟨⟨c, hc⟩, f⟩
        rcases y with ⟨⟨d, hd⟩, g⟩
        have hcd : c = d := Option.some.inj
          (congrArg (fun z : Matching A S => z.val 0) h)
        subst d
        have hfg : f = g := by
          apply Subtype.ext
          funext i
          exact congrArg (fun z : Matching A S => z.val i.succ) h
        subst g
        rfl
  ·
    intro f
    cases h0 : f.val 0 with
    | none =>
      refine ⟨Sum.inl ⟨_, tail_none f h0⟩, ?_⟩
      apply Subtype.ext
      funext i
      cases i using Fin.cases <;> simp [merge, h0]
    | some c =>
      have hc : c ∈ A 0 ∩ S := Finset.mem_inter.mpr
        ⟨f.property.1 0 c h0, (f.property.2.2 c).2 ⟨0, h0⟩⟩
      refine ⟨Sum.inr ⟨⟨c, hc⟩, ⟨_, tail_some f h0⟩⟩, ?_⟩
      apply Subtype.ext
      funext i
      cases i using Fin.cases <;> simp [merge, h0]

/-- The cardinality of genuine matchings satisfies the subset recurrence. -/
theorem count_succ {n : ℕ} (A : Fin (n+1) → Finset C) (S : Finset C) :
    count A S = count (fun i => A i.succ) S +
      ∑ c ∈ A 0 ∩ S, count (fun i => A i.succ) (S.erase c) := by
  classical
  unfold count
  rw [Fintype.card_congr (splitEquiv A S), Fintype.card_sum, Fintype.card_sigma]
  congr 1
  exact Finset.sum_coe_sort (A 0 ∩ S)
    (fun c => Fintype.card (Matching (fun i => A i.succ) (S.erase c)))

/-- With no rows, the empty matching is the only matching. -/
theorem count_zero (A : Fin 0 → Finset C) (S : Finset C) :
    count A S = if S = ∅ then 1 else 0 := by
  classical
  by_cases h : S = ∅
  · subst S
    let e : Matching A (∅ : Finset C) ≃ Unit :=
      { toFun := fun _ => Unit.unit
        invFun := fun _ => ⟨Fin.elim0, by simp [Good]⟩
        left_inv := fun f => Subtype.ext (funext fun i => Fin.elim0 i)
        right_inv := fun x => by cases x; rfl }
    simpa [count] using Fintype.card_congr e
  · have : IsEmpty (Matching A S) := ⟨fun f => by
      apply h
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro c hc
      obtain ⟨i, _⟩ := (f.property.2.2 c).1 hc
      exact Fin.elim0 i⟩
    simp [count, h]

/-- Subset DP counts actual partial transversals for every finite board and state. -/
theorem subsetDP_eq_count (n : ℕ) (A : Fin n → Finset C) (S : Finset C) :
    subsetDP n A S = count A S := by
  induction n generalizing S with
  | zero => exact (count_zero A S).symm
  | succ n ih =>
    rw [subsetDP, count_succ, ih]
    congr 1
    apply Finset.sum_congr rfl
    intro c hc
    exact ih _ _

/-- The set of columns occupied by an actual row assignment. -/
def used {n : ℕ} (f : Fin n → Option C) : Finset C :=
  Finset.univ.biUnion (fun i => (f i).toFinset)

omit [Fintype C] in
@[simp] theorem mem_used {n : ℕ} (f : Fin n → Option C) (c : C) :
    c ∈ used f ↔ ∃ i, f i = some c := by
  simp [used, Option.mem_toFinset]

omit [Fintype C] in
/-- Exact column sets are uniquely determined by the assignment. -/
theorem used_eq {n : ℕ} {A : Fin n → Finset C} {S : Finset C}
    {f : Fin n → Option C} (h : Good A S f) : used f = S := by
  ext c
  exact (mem_used f c).trans (h.2.2 c).symm

/-- Genuine matchings with exactly `k` occupied columns (equivalently, `k` edges). -/
abbrev KMatching {n : ℕ} (A : Fin n → Finset C) (k : ℕ) :=
  {f : Fin n → Option C // Good A (used f) f ∧ (used f).card = k}

noncomputable instance {n : ℕ} (A : Fin n → Finset C) (k : ℕ) :
    Fintype (KMatching A k) := Fintype.ofFinite _

/-- Partition actual size-`k` matchings by their uniquely determined used columns. -/
noncomputable def sizeEquiv {n : ℕ} (A : Fin n → Finset C) (k : ℕ) :
    KMatching A k ≃ ((S : {S : Finset C // S.card = k}) × Matching A S.val) where
  toFun f := ⟨⟨used f.val, f.property.2⟩, ⟨f.val, f.property.1⟩⟩
  invFun x := ⟨x.2.val, by
    have h := used_eq x.2.property
    exact ⟨by simpa [h] using x.2.property, by simpa [h] using x.1.property⟩⟩
  left_inv f := rfl
  right_inv x := by
    rcases x with ⟨⟨S, hS⟩, ⟨f, hf⟩⟩
    have h : used f = S := used_eq hf
    subst S
    rfl

/-- Sum the DP states of cardinality `k` to count literal size-`k` matchings. -/
theorem card_KMatching_eq_subsetDP {n : ℕ} (A : Fin n → Finset C) (k : ℕ) :
    Fintype.card (KMatching A k) =
      ∑ S ∈ (Finset.univ : Finset (Finset C)).filter (fun S => S.card = k),
        subsetDP n A S := by
  classical
  rw [Fintype.card_congr (sizeEquiv A k), Fintype.card_sigma]
  trans ∑ S ∈ (Finset.univ : Finset (Finset C)).filter (fun S => S.card = k), count A S
  · exact (Finset.sum_subtype (p := fun S : Finset C => S.card = k)
      ((Finset.univ : Finset (Finset C)).filter (fun S => S.card = k))
      (fun S => by simp) (fun S => count A S)).symm
  · apply Finset.sum_congr rfl
    intro S hS
    exact (subsetDP_eq_count n A S).symm

end RunDP

/-!
# Finite rook placements and partial row assignments

`E` is an arbitrary finite run-incidence board.  A literal placement is a
finite subset of `E` on which both coordinate projections are injective.
`matchingEquiv` identifies placements with occupied-column image `S` with
the row-choice objects counted by `RunDP`.  No geometric property of `E`
is assumed; the passage from original cells to run-incidence edges is separate.
-/

namespace RookPlacements

open Finset

variable {C : Type*} [DecidableEq C] [Fintype C] {n : ℕ}

def rowBoard (E : Finset (Fin n × C)) (i : Fin n) : Finset C :=
  Finset.univ.filter fun c => (i, c) ∈ E

@[simp] theorem mem_rowBoard (E : Finset (Fin n × C)) (i : Fin n) (c : C) :
    c ∈ rowBoard E i ↔ (i, c) ∈ E := by
  simp [rowBoard]

def Nonattacking (T : Finset (Fin n × C)) : Prop :=
  Set.InjOn Prod.fst (T : Set (Fin n × C)) ∧
    Set.InjOn Prod.snd (T : Set (Fin n × C))

abbrev Placement (E : Finset (Fin n × C)) :=
  {T : Finset (Fin n × C) // T ⊆ E ∧ Nonattacking T}

abbrev PlacementWithColumns (E : Finset (Fin n × C)) (S : Finset C) :=
  {T : Finset (Fin n × C) // T ⊆ E ∧ Nonattacking T ∧ T.image Prod.snd = S}

noncomputable instance (E : Finset (Fin n × C)) : Fintype (Placement E) :=
  Fintype.ofFinite _

noncomputable instance (E : Finset (Fin n × C)) (S : Finset C) :
    Fintype (PlacementWithColumns E S) := Fintype.ofFinite _

/-- The literal set of cells selected by an optional choice in each row. -/
def cells (f : Fin n → Option C) : Finset (Fin n × C) :=
  Finset.univ.biUnion fun i => (f i).toFinset.image fun c => (i, c)

omit [Fintype C] in
@[simp] theorem mem_cells (f : Fin n → Option C) (i : Fin n) (c : C) :
    (i, c) ∈ cells f ↔ f i = some c := by
  simp [cells, Prod.mk.injEq]

noncomputable def choiceOfCells (T : Finset (Fin n × C)) (i : Fin n) : Option C := by
  classical
  exact if h : ∃ c, (i, c) ∈ T then some (Classical.choose h) else none

theorem choiceOfCells_eq_some_iff (T : Finset (Fin n × C))
    (hrow : Set.InjOn Prod.fst (T : Set (Fin n × C))) (i : Fin n) (c : C) :
    choiceOfCells T i = some c ↔ (i, c) ∈ T := by
  classical
  unfold choiceOfCells
  split_ifs with h
  · constructor
    · intro he
      have hc : Classical.choose h = c := Option.some.inj he
      exact hc ▸ Classical.choose_spec h
    · intro hm
      have hp : (i, Classical.choose h) = (i, c) :=
        hrow (Classical.choose_spec h) hm rfl
      exact congrArg Option.some (congrArg Prod.snd hp)
  · constructor
    · intro he
      cases he
    · intro hm
      exact False.elim (h ⟨c, hm⟩)

omit [Fintype C] in
theorem cells_nonattacking (f : Fin n → Option C)
    (hinj : ∀ i j c, f i = some c → f j = some c → i = j) :
    Nonattacking (cells f) := by
  constructor
  · intro p hp q hq hr
    have hpf : f p.1 = some p.2 := (mem_cells f p.1 p.2).1 hp
    have hqf : f q.1 = some q.2 := (mem_cells f q.1 q.2).1 hq
    have hc : p.2 = q.2 := Option.some.inj
      (hpf.symm.trans ((congrArg f hr).trans hqf))
    exact Prod.ext hr hc
  · intro p hp q hq hc
    have hpf : f p.1 = some p.2 := (mem_cells f p.1 p.2).1 hp
    have hqf : f q.1 = some q.2 := (mem_cells f q.1 q.2).1 hq
    have hqf' : f q.1 = some p.2 := hqf.trans (congrArg Option.some hc.symm)
    exact Prod.ext (hinj p.1 q.1 p.2 hpf hqf') hc

theorem cells_choiceOfCells (T : Finset (Fin n × C))
    (hrow : Set.InjOn Prod.fst (T : Set (Fin n × C))) :
    cells (choiceOfCells T) = T := by
  ext p
  exact (mem_cells (choiceOfCells T) p.1 p.2).trans
    (choiceOfCells_eq_some_iff T hrow p.1 p.2)

theorem choiceOfCells_cells (f : Fin n → Option C)
    (hinj : ∀ i j c, f i = some c → f j = some c → i = j) :
    choiceOfCells (cells f) = f := by
  funext i
  have hr := (cells_nonattacking f hinj).1
  cases hi : f i with
  | none =>
    cases hj : choiceOfCells (cells f) i with
    | none => rfl
    | some c =>
      have hc := (choiceOfCells_eq_some_iff (cells f) hr i c).1 hj
      have hf := (mem_cells f i c).1 hc
      simp [hi] at hf
  | some c =>
    exact (choiceOfCells_eq_some_iff (cells f) hr i c).2 ((mem_cells f i c).2 hi)

theorem choice_good {E : Finset (Fin n × C)} {S : Finset C}
    (T : PlacementWithColumns E S) :
    RunDP.Good (rowBoard E) S (choiceOfCells T.1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i c hc
    apply (mem_rowBoard E i c).2
    exact T.2.1 ((choiceOfCells_eq_some_iff T.1 T.2.2.1.1 i c).1 hc)
  · intro i j c hi hj
    have hp : (i, c) = (j, c) := T.2.2.1.2
      ((choiceOfCells_eq_some_iff T.1 T.2.2.1.1 i c).1 hi)
      ((choiceOfCells_eq_some_iff T.1 T.2.2.1.1 j c).1 hj) rfl
    exact congrArg Prod.fst hp
  · intro c
    constructor
    · intro hc
      have hc' : c ∈ T.1.image Prod.snd := by
        simpa only [T.2.2.2] using hc
      obtain ⟨⟨i, d⟩, hp, he⟩ := Finset.mem_image.mp hc'
      dsimp at he
      subst d
      exact ⟨i, (choiceOfCells_eq_some_iff T.1 T.2.2.1.1 i c).2 hp⟩
    · rintro ⟨i, hi⟩
      have hc' : c ∈ T.1.image Prod.snd := Finset.mem_image.mpr ⟨(i, c),
        (choiceOfCells_eq_some_iff T.1 T.2.2.1.1 i c).1 hi, rfl⟩
      simpa only [T.2.2.2] using hc'

theorem matching_cells_valid {E : Finset (Fin n × C)} {S : Finset C}
    (f : RunDP.Matching (rowBoard E) S) :
    cells f.1 ⊆ E ∧ Nonattacking (cells f.1) ∧ (cells f.1).image Prod.snd = S := by
  refine ⟨?_, cells_nonattacking f.1 f.2.2.1, ?_⟩
  · intro p hp
    exact (mem_rowBoard E p.1 p.2).1
      (f.2.1 p.1 p.2 ((mem_cells f.1 p.1 p.2).1 hp))
  · ext c
    constructor
    · intro hc
      obtain ⟨⟨i, d⟩, hp, he⟩ := Finset.mem_image.mp hc
      dsimp at he
      subst d
      apply (f.2.2.2 c).2
      exact ⟨i, (mem_cells f.1 i c).1 hp⟩
    · intro hc
      obtain ⟨i, hi⟩ := (f.2.2.2 c).1 hc
      exact Finset.mem_image.mpr ⟨(i, c), (mem_cells f.1 i c).2 hi, rfl⟩

/-- Actual finite nonattacking cell sets are exactly the DP's partial row choices. -/
noncomputable def matchingEquiv (E : Finset (Fin n × C)) (S : Finset C) :
    PlacementWithColumns E S ≃ RunDP.Matching (rowBoard E) S where
  toFun T := ⟨choiceOfCells T.1, choice_good T⟩
  invFun f := ⟨cells f.1, matching_cells_valid f⟩
  left_inv T := by
    apply Subtype.ext
    exact cells_choiceOfCells T.1 T.2.2.1.1
  right_inv f := by
    apply Subtype.ext
    exact choiceOfCells_cells f.1 f.2.2.1

omit [Fintype C] in
theorem occupied_columns_card (T : Finset (Fin n × C)) (h : Nonattacking T) :
    (T.image Prod.snd).card = T.card :=
  Finset.card_image_of_injOn h.2

omit [Fintype C] in
theorem placement_card_eq (E : Finset (Fin n × C)) (S : Finset C)
    (T : PlacementWithColumns E S) : T.1.card = S.card := by
  rw [← occupied_columns_card T.1 T.2.2.1, T.2.2.2]

noncomputable def countWithColumns (E : Finset (Fin n × C)) (S : Finset C) : ℕ :=
  Fintype.card (PlacementWithColumns E S)

theorem countWithColumns_eq_count (E : Finset (Fin n × C)) (S : Finset C) :
    countWithColumns E S = RunDP.count (rowBoard E) S := by
  exact Fintype.card_congr (matchingEquiv E S)

theorem countWithColumns_eq_subsetDP (E : Finset (Fin n × C)) (S : Finset C) :
    countWithColumns E S = RunDP.subsetDP n (rowBoard E) S := by
  rw [RunDP.subsetDP_eq_count, countWithColumns_eq_count]

/-- Literal finite sets of exactly `k` nonattacking cells of the board. -/
abbrev PlacementOfSize (E : Finset (Fin n × C)) (k : ℕ) :=
  {T : Finset (Fin n × C) // T ⊆ E ∧ Nonattacking T ∧ T.card = k}

noncomputable instance (E : Finset (Fin n × C)) (k : ℕ) :
    Fintype (PlacementOfSize E k) := Fintype.ofFinite _

noncomputable def placementToKMatching (E : Finset (Fin n × C)) (k : ℕ)
    (T : PlacementOfSize E k) : RunDP.KMatching (rowBoard E) k := by
  have hg := choice_good
    (⟨T.1, T.2.1, T.2.2.1, rfl⟩ : PlacementWithColumns E (T.1.image Prod.snd))
  have hu := RunDP.used_eq hg
  refine ⟨choiceOfCells T.1, ?_, ?_⟩
  · simpa only [hu] using hg
  · rw [hu, occupied_columns_card T.1 T.2.2.1, T.2.2.2]

noncomputable def kMatchingToPlacement (E : Finset (Fin n × C)) (k : ℕ)
    (f : RunDP.KMatching (rowBoard E) k) : PlacementOfSize E k := by
  have hv := matching_cells_valid
    (⟨f.1, f.2.1⟩ : RunDP.Matching (rowBoard E) (RunDP.used f.1))
  refine ⟨cells f.1, hv.1, hv.2.1, ?_⟩
  rw [← occupied_columns_card (cells f.1) hv.2.1, hv.2.2, f.2.2]

/-- Exact-size literal placements and exact-size DP row assignments are equivalent. -/
noncomputable def matchingSizeEquiv (E : Finset (Fin n × C)) (k : ℕ) :
    PlacementOfSize E k ≃ RunDP.KMatching (rowBoard E) k where
  toFun T := placementToKMatching E k T
  invFun f := kMatchingToPlacement E k f
  left_inv T := by
    apply Subtype.ext
    exact cells_choiceOfCells T.1 T.2.2.1.1
  right_inv f := by
    apply Subtype.ext
    exact choiceOfCells_cells f.1 f.2.1.2.1

noncomputable def countSize (E : Finset (Fin n × C)) (k : ℕ) : ℕ :=
  Fintype.card (PlacementOfSize E k)

theorem countSize_eq_card_KMatching (E : Finset (Fin n × C)) (k : ℕ) :
    countSize E k = Fintype.card (RunDP.KMatching (rowBoard E) k) :=
  Fintype.card_congr (matchingSizeEquiv E k)

/-- Sum the exact-size occupied-column masks to count actual finite rook sets. -/
theorem countSize_eq_subsetDP (E : Finset (Fin n × C)) (k : ℕ) :
    countSize E k =
      ∑ S ∈ (Finset.univ : Finset (Finset C)).filter (fun S => S.card = k),
        RunDP.subsetDP n (rowBoard E) S := by
  rw [countSize_eq_card_KMatching, RunDP.card_KMatching_eq_subsetDP]

end RookPlacements

/-! Passage from actual visible intervals on a finite board to the row-state DP.
The numbering of horizontal runs is immaterial to the coefficient obtained. -/
namespace GridRooks

open Finset

def rowIDs (B : Finset Cell) : Finset Run := B.image fun p => (runEdge B p).1
def colIDs (B : Finset Cell) : Finset Run := B.image fun p => (runEdge B p).2

noncomputable def rowNumber (B : Finset Cell) := Fintype.equivFin ↥(rowIDs B)
abbrev RowIndex (B : Finset Cell) := Fin (Fintype.card ↥(rowIDs B))
abbrev ColIndex (B : Finset Cell) := ↥(colIDs B)

noncomputable def decode (B : Finset Cell) (e : RowIndex B × ColIndex B) : Edge :=
  (((rowNumber B).symm e.1).val, e.2.val)

noncomputable def codedBoard (B : Finset Cell) : Finset (RowIndex B × ColIndex B) :=
  univ.filter fun e => decode B e ∈ B.image (runEdge B)

private theorem dec_inj (B : Finset Cell) : Function.Injective (decode B) := by
  intro a b h
  apply Prod.ext
  · exact (rowNumber B).symm.injective (Subtype.ext (congrArg Prod.fst h))
  · exact Subtype.ext (congrArg Prod.snd h)

private theorem decoded_board (B : Finset Cell) :
    (codedBoard B).image (decode B) = B.image (runEdge B) := by
  ext e
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hx).2
  · intro he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    let r : ↥(rowIDs B) := ⟨(runEdge B p).1, mem_image_of_mem _ hp⟩
    let c : ColIndex B := ⟨(runEdge B p).2, mem_image_of_mem _ hp⟩
    let x : RowIndex B × ColIndex B := (rowNumber B r,c)
    have hx : decode B x = runEdge B p := by simp [decode,x,r,c]
    exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx.symm ▸ mem_image_of_mem _ hp⟩, hx⟩

private theorem match_decoded (B : Finset Cell) (S : Finset (RowIndex B × ColIndex B)) :
    Matching (S.image (decode B)) ↔ RookPlacements.Nonattacking S := by
  constructor
  · intro hm
    constructor
    · intro x hx y hy hh
      by_contra hxy
      have h := hm _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
        (fun h => hxy (dec_inj B h))
      exact h.1 (congrArg (fun i : RowIndex B => ((rowNumber B).symm i).val) hh)
    · intro x hx y hy hh
      by_contra hxy
      have h := hm _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
        (fun h => hxy (dec_inj B h))
      exact h.2 (congrArg Subtype.val hh)
  · rintro ⟨hr,hc⟩ _ h₁ _ h₂ ne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h₁
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h₂
    constructor
    · intro h
      exact ne (congrArg _ (hr hx hy ((rowNumber B).symm.injective (Subtype.ext h))))
    · intro h
      exact ne (congrArg _ (hc hx hy (Subtype.ext h)))

private def pull {α β : Type*} [DecidableEq β] (E : Finset α) (f : α → β)
    (M : Finset β) : Finset α := E.filter fun x => f x ∈ M

private theorem pull_image {α β : Type*} [DecidableEq β] {E S : Finset α} {f : α → β}
    (hi : Function.Injective f) (hs : S ⊆ E) : pull E f (S.image f) = S := by
  ext x
  simp only [pull,mem_filter,mem_image]
  constructor
  · rintro ⟨_,y,hy,h⟩
    exact hi h ▸ hy
  · intro hx
    exact ⟨hs hx,x,hx,rfl⟩

private theorem image_pull {α β : Type*} [DecidableEq β] {E : Finset α} {M : Finset β}
    {f : α → β} (hs : M ⊆ E.image f) : (pull E f M).image f = M := by
  ext y
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hx).2
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hs h)
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩,rfl⟩

noncomputable def reindexEquiv (B : Finset Cell) (k : ℕ) :
    RookPlacements.PlacementOfSize (codedBoard B) k ≃ EdgeMatchings B k where
  toFun S := by
    refine ⟨S.1.image (decode B), ?_, ?_, ?_⟩
    · rw [← decoded_board B]
      exact image_subset_image S.2.1
    · exact (card_image_of_injective S.1 (dec_inj B)).trans S.2.2.2
    · exact (match_decoded B _).mpr S.2.2.1
  invFun M := by
    let S := pull (codedBoard B) (decode B) M.1
    have hE : S.image (decode B) = M.1 := image_pull ((decoded_board B).symm ▸ M.2.1)
    exact ⟨S, filter_subset _ _, (match_decoded B _).mp (hE.symm ▸ M.2.2.2),
      (card_image_of_injective S (dec_inj B)).symm.trans ((congrArg card hE).trans M.2.2.1)⟩
  left_inv S := Subtype.ext (pull_image (dec_inj B) S.2.1)
  right_inv M := by
    apply Subtype.ext
    change (pull (codedBoard B) (decode B) M.val).image (decode B) = M.val
    apply image_pull
    rw [decoded_board B]
    exact M.property.1

noncomputable def physicalEquiv (B : Finset Cell) (k : ℕ) :
    Placements B k ≃ RookPlacements.PlacementOfSize (codedBoard B) k :=
  (placementEquiv B k).trans (reindexEquiv B k).symm

/-- The number of k-rook placements under physical line of sight equals the
sum of row-DP states with k occupied vertical runs, for every finite board. -/
theorem rook_coefficient (B : Finset Cell) (k : ℕ) :
    Nat.card (Placements B k) =
      ∑ S ∈ (Finset.univ : Finset (Finset (ColIndex B))).filter (fun S => S.card = k),
        RunDP.subsetDP (Fintype.card ↥(rowIDs B)) (RookPlacements.rowBoard (codedBoard B)) S := by
  calc
    Nat.card (Placements B k) = Nat.card (RookPlacements.PlacementOfSize (codedBoard B) k) :=
      Nat.card_congr (physicalEquiv B k)
    _ = RookPlacements.countSize (codedBoard B) k := Nat.card_eq_fintype_card
    _ = _ := RookPlacements.countSize_eq_subsetDP (codedBoard B) k

end GridRooks
