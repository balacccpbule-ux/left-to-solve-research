import Runs
import Placements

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

#print axioms rook_coefficient
end GridRooks
