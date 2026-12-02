import SeparatorLaminar

/-! The raw core obtained by simultaneously replacing maximal triangular
regions. No enumerative input is used. -/
namespace A341920.DiskCount.Separator
open Finset
variable {n : ℕ} (P : LabeledDisk 5 n false)

private theorem outer_is_rim {t : Finset (Vertex 5 n)} (h : t ∈ outermost P) :
    isRim P t := by
  classical exact (mem_filter.mp (mem_filter.mp h).1).2.1

/-- Each rim edge is incident to an enclosed face. -/
private theorem inside_at_rim {s : Finset (Vertex 5 n)} (hs : isRim P s)
    (e : Edge P) (onRim : e.val ⊆ s) :
    ∃ f ∈ interiorFaces P s, e.val ⊆ f.val := by
  classical
  have one := congrFun (interior_boundary P hs) e
  change (∑ f : Face P, (if e.val ⊆ f.val then (1 : ZMod 2) else 0) *
    (if f ∈ interiorFaces P s then 1 else 0)) = (if e.val ⊆ s then 1 else 0) at one
  rw [if_pos onRim] at one
  by_contra empty
  have zero : (∑ f : Face P, (if e.val ⊆ f.val then (1 : ZMod 2) else 0) *
    (if f ∈ interiorFaces P s then 1 else 0)) = 0 := by
    apply sum_eq_zero
    intro f _
    by_cases m : f ∈ interiorFaces P s
    · exact (by simp [show ¬e.val ⊆ f.val from fun h => empty ⟨f,m,h⟩])
    · simp [m]
  exact zero_ne_one (zero.symm.trans one)

/-- An edge strictly inside a removed region occurs in no raw-core face. -/
private theorem buried_edge {t : Finset (Vertex 5 n)} (tmax : t ∈ outermost P)
    (e : Edge P) (off : ¬ e.val ⊆ t) {f : Face P}
    (inside : f ∈ interiorFaces P t) (ef : e.val ⊆ f.val) :
    ∀ a ∈ rawCore P, ¬e.val ⊆ a := by
  classical
  have same (g : Face P) (eg : e.val ⊆ g.val) : g ∈ interiorFaces P t := by
    rw [mem_interiorFaces] at inside ⊢
    exact fun h => inside (.trans _ _ _ h (.rel _ _ ⟨e,off,eg,ef⟩))
  intro a ha ea
  rcases mem_union.mp ha with kept | replacement
  · obtain ⟨inP,out⟩ := mem_sdiff.mp kept
    exact out (mem_biUnion.mpr ⟨t,tmax,mem_image.mpr ⟨⟨a,inP⟩,same _ ea,rfl⟩⟩)
  · have ne : t≠a := fun h => off (h ▸ ea)
    obtain ⟨g,ga,eg⟩ := inside_at_rim P (outer_is_rim P replacement) e ea
    exact (Finset.disjoint_left.mp (outermost_disjoint P tmax replacement ne)) (same _ eg) ga

theorem raw_edge_original {x y : Vertex 5 n} (e : edge (rawCore P) x y) :
    edge P.val x y := by
  classical
  obtain ⟨xy,f,hf,xf,yf⟩ := e
  rcases mem_union.mp hf with old | new
  · exact ⟨xy,f,(mem_sdiff.mp old).1,xf,yf⟩
  · exact (outer_is_rim P new).2 _ xf _ yf xy

/-- The simultaneous collapse preserves the outer-boundary chord restriction. -/
theorem rawCore_strong : strong (rawCore P) := by
  intro x y hx hy e
  exact P.property.2.2.2.2.2.2.2.2.2.1 x y hx hy (raw_edge_original P e)

private theorem surviving_rim {r t : Finset (Vertex 5 n)} (hr : isRim P r)
    (survives : ∀ x ∈ r, ∀ y ∈ r, x ≠ y → edge (rawCore P) x y)
    (ht : t ∈ outermost P) (inside : interiorFaces P r ⊆ interiorFaces P t) : r=t := by
  classical
  apply Finset.eq_of_subset_of_card_le _ (by rw [(outer_is_rim P ht).1,hr.1])
  intro v hv
  obtain ⟨x,y,z,xy,_,_,bounds⟩ := card_eq_three.mp hr.1
  obtain ⟨w,hw,vw⟩ : ∃ w ∈ r, v ≠ w := by
    by_cases vx : v=x
    · exact ⟨y,by simp [bounds],vx ▸ xy⟩
    · exact ⟨x,by simp [bounds],vx⟩
  let e : Edge P := ⟨{v,w},edge_as_pair (hr.2 _ hv _ hw vw)⟩
  have er : e.val ⊆ r := by simpa only [e,insert_subset_iff,singleton_subset_iff] using And.intro hv hw
  obtain ⟨f,hf,ef⟩ := inside_at_rim P hr e er
  obtain ⟨_,a,ha,va,wa⟩ := survives _ hv _ hw vw
  by_contra out
  exact buried_edge P ht e (fun h => out (h (by simp [e]))) (inside hf) ef
    a ha (by simpa only [e,insert_subset_iff,singleton_subset_iff] using And.intro va wa)

/-- After collapsing all maximal nonfacial triangular regions, every graph
triangle in the resulting face family is itself a face. -/
theorem rawCore_simple : noSeparatingTriangles (rawCore P) := by
  classical
  intro x y z xy yz zx
  left
  let r : Finset (Vertex 5 n) := {x,y,z}
  have sides : ∀ u ∈ r, ∀ v ∈ r, u ≠ v → edge (rawCore P) u v := by
    have rev {u v : Vertex 5 n} (h : edge (rawCore P) u v) : edge (rawCore P) v u := by
      obtain ⟨ne,f,hf,hu,hv⟩ := h
      exact ⟨ne.symm,f,hf,hv,hu⟩
    intro u hu v hv ne
    simp only [r,mem_insert,mem_singleton] at hu hv
    rcases hu with h|h|h <;> rcases hv with h'|h'|h' <;> rw [h,h'] at ne ⊢ <;>
      first | exact False.elim (ne rfl) | exact xy | exact yz | exact zx |
        exact rev xy | exact rev yz | exact rev zx
  have hr : isRim P r := ⟨by simp [r,xy.1,yz.1,zx.1.symm], fun u hu v hv ne =>
    raw_edge_original P (sides u hu v hv ne)⟩
  change r ∈ rawCore P
  by_cases original : r ∈ P.val
  · let f : Face P := ⟨r,original⟩
    by_cases buried : ∃ t ∈ outermost P, f ∈ interiorFaces P t
    · obtain ⟨t,ht,hf⟩ := buried
      have inner : interiorFaces P r ⊆ interiorFaces P t := by
        rw [show r=f.val from rfl,interior_of_face]; exact singleton_subset_iff.mpr hf
      exact mem_union.mpr (Or.inr ((surviving_rim P hr sides ht inner).symm ▸ ht))
    · apply mem_union.mpr
      left
      apply mem_sdiff.mpr
      refine ⟨original,?_⟩
      intro mem
      obtain ⟨t,ht,m⟩ := mem_biUnion.mp mem
      obtain ⟨g,hg,eqn⟩ := mem_image.mp m
      have same : g=f := Subtype.ext eqn
      exact buried ⟨t,ht,same ▸ hg⟩
  · have cand : r ∈ candidates P := mem_filter.mpr ⟨mem_univ _,hr,original⟩
    obtain ⟨t,ht,inner⟩ := contained_in_outermost P cand
    exact mem_union.mpr (Or.inr ((surviving_rim P hr sides ht inner).symm ▸ ht))

end A341920.DiskCount.Separator
