import Mathlib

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

#print axioms RunDP.subsetDP_eq_count
#print axioms RunDP.card_KMatching_eq_subsetDP
