import RunDP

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
