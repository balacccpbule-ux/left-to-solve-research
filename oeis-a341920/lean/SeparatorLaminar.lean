import TriangleCut

/-! Canonical interiors of graph triangles, rooted at the exterior node. -/
namespace A341920.DiskCount.Separator
open Finset
variable {b n : ℕ} {simple : Bool} (D : LabeledDisk b n simple)

def isRim (t : Finset (Vertex b n)) : Prop :=
  t.card = 3 ∧ ∀ x ∈ t, ∀ y ∈ t, x ≠ y → edge D.val x y

/-- The actual faces cut off from the exterior on deleting the rim edges. -/
noncomputable def interiorFaces (t : Finset (Vertex b n)) : Finset (Face D) := by
  classical exact univ.filter fun f => ¬ joined D t none (some f)

@[simp] theorem mem_interiorFaces (t : Finset (Vertex b n)) (f : Face D) :
    f ∈ interiorFaces D t ↔ ¬joined D t none (some f) := by
  classical simp [interiorFaces]

private theorem rim_colors {t : Finset (Vertex b n)} (ht : isRim D t) :
    ∃ c : Face D → ZMod 2, (faceMatrix D).mulVec c = rim D t ∧
      ∀ p q : Option (Face D), joined D t p q ↔ label D c p = label D c q := by
  obtain ⟨sz,clique⟩ := ht
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp sz
  obtain ⟨c,bd,_,paths⟩ := triangle_cut D x y z (clique _ (by simp) _ (by simp) xy)
    (clique _ (by simp) _ (by simp) yz) (clique _ (by simp) _ (by simp) xz.symm)
  exact ⟨c,bd,paths⟩

private theorem same_side {t : Finset (Vertex b n)} (ht : isRim D t)
    (p q : Option (Face D)) :
    joined D t p q ↔ (joined D t none p ↔ joined D t none q) := by
  obtain ⟨c,_,paths⟩ := rim_colors D ht
  rw [paths,paths,paths]
  change label D c p = label D c q ↔ (0 = label D c p ↔ 0 = label D c q)
  exact (show ∀ a b : ZMod 2, a=b ↔ (0=a ↔ 0=b) by decide) _ _

private theorem around_vertex {t : Finset (Vertex b n)} {v : Vertex b n} (out : v ∉ t)
    (f g : Face D) (hf : v ∈ f.val) (hg : v ∈ g.val) :
    joined D t (some f) (some g) := by
  apply star_induction D v (fun a => joined D t (some f) (some a)) _ f hf (.refl _) g hg
  intro a c w diff va wa vc wc path
  have he : edge D.val v w := ⟨diff,a.val,a.property,va,wa⟩
  let e : Edge D := ⟨{v,w},edge_as_pair he⟩
  have off : ¬ e.val ⊆ t := fun h => out (h (by simp [e]))
  have ta : touches D e (some a) := by simpa [touches,e,insert_subset_iff,singleton_subset_iff] using And.intro va wa
  have tc : touches D e (some c) := by simpa [touches,e,insert_subset_iff,singleton_subset_iff] using And.intro vc wc
  exact .trans _ _ _ path (.rel _ _ ⟨e,off,ta,tc⟩)

/-- All sides of a second rim which are not also sides of the first
are incident only on one side of the first cut. -/
private theorem one_side_for_edges {t s : Finset (Vertex b n)} (hs : isRim D s) (diff : ¬ s ⊆ t) :
    ∃ anchor : Option (Face D), ∀ (e : Edge D), e.val ⊆ s → ¬e.val ⊆ t →
      ∀ p, touches D e p → joined D t p anchor := by
  obtain ⟨w,ws,wt⟩ := Finset.not_subset.mp diff
  obtain ⟨f,mem,wf⟩ := D.property.2.2.1 w
  let base : Face D := ⟨f,mem⟩
  refine ⟨some base,?_⟩
  intro e es et p tp
  obtain ⟨v,ve,vt⟩ := Finset.not_subset.mp et
  obtain ⟨a,ha,sub⟩ := (Finset.mem_filter.mp e.property).2
  let g : Face D := ⟨a,ha⟩
  have tg : touches D e (some g) := sub
  have toG : joined D t p (some g) := .rel _ _ ⟨e,et,tp,tg⟩
  apply Relation.EqvGen.trans _ _ _ toG
  by_cases vw : v=w
  · exact around_vertex D wt g base (vw ▸ sub ve) wf
  · obtain ⟨_,u,hu,vu,wu⟩ := hs.2 v (es ve) w ws vw
    exact .trans _ _ _ (around_vertex D vt g ⟨u,hu⟩ (sub ve) vu)
      (around_vertex D wt ⟨u,hu⟩ base wu wf)

private theorem transfer_path {t s : Finset (Vertex b n)} {a : Option (Face D)}
    (side : ∀ e : Edge D, e.val ⊆ s → ¬e.val ⊆ t → ∀ p, touches D e p → joined D t p a)
    {p q : Option (Face D)} (path : joined D t p q) :
    (¬ joined D t p a) → joined D s p q := by
  induction path with
  | rel x y h =>
    intro out
    obtain ⟨e,et,xm,ym⟩ := h
    exact .rel _ _ ⟨e,fun es => out (side e es et x xm),xm,ym⟩
  | refl => exact fun _ => .refl _
  | symm x y h ih =>
    intro out
    exact .symm _ _ (ih fun hx => out (.trans _ _ _ (.symm _ _ h) hx))
  | trans x y z h _ ih₁ ih₂ =>
    intro out
    exact .trans _ _ _ (ih₁ out) (ih₂ fun hy => out (.trans _ _ _ h hy))

/-- Interiors are laminar for all actual graph triangles of the labelled
disk, including pairs sharing a vertex or an edge. -/
theorem interiors_laminar {t s : Finset (Vertex b n)} (ht : isRim D t) (hs : isRim D s) :
    interiorFaces D t ⊆ interiorFaces D s ∨ interiorFaces D s ⊆ interiorFaces D t ∨
      Disjoint (interiorFaces D t) (interiorFaces D s) := by
  classical
  by_cases sub : s ⊆ t
  · have eqn : s=t := eq_of_subset_of_card_le sub (by rw [ht.1,hs.1])
    exact Or.inl (eqn ▸ Subset.rfl)
  obtain ⟨anchor,side⟩ := one_side_for_edges D hs sub
  by_cases outside : joined D t none anchor
  · by_cases disj : Disjoint (interiorFaces D t) (interiorFaces D s)
    · exact Or.inr (Or.inr disj)
    obtain ⟨f,ft,fs⟩ := Finset.not_disjoint_iff.mp disj
    left
    intro g gt
    rw [mem_interiorFaces] at ft fs gt ⊢
    have together := (same_side D ht (some f) (some g)).mpr (by simp [ft,gt])
    have away : ¬joined D t (some f) anchor :=
      fun h => ft (.trans _ _ _ outside (.symm _ _ h))
    have transferred := transfer_path D side together away
    exact fun h => fs (.trans _ _ _ h (.symm _ _ transferred))
  · right; left
    intro f hf
    rw [mem_interiorFaces] at hf ⊢
    exact fun path => hf (transfer_path D side path outside)

/-- Indicator chain of the actual faces cut off from the exterior. -/
def patch (S : Finset (Face D)) : Face D → ZMod 2 := fun f => if f ∈ S then 1 else 0

theorem interior_boundary {t : Finset (Vertex b n)} (ht : isRim D t) :
    (faceMatrix D).mulVec (patch D (interiorFaces D t)) = rim D t := by
  classical
  obtain ⟨c,hc,paths⟩ := rim_colors D ht
  suffices same : patch D (interiorFaces D t) = c by rwa [same]
  funext f
  have p := paths none (some f)
  change joined D t none (some f) ↔ 0=c f at p
  simp only [patch,mem_interiorFaces,p]
  exact (show ∀ u : ZMod 2, (if ¬0=u then 1 else 0) = u by decide) _

theorem face_is_rim (f : Face D) : isRim D f.val :=
  ⟨D.property.2.1 f.val f.property,fun _ hu _ hv ne => ⟨ne,f.val,f.property,hu,hv⟩⟩

/-- A facial triangle cuts off just its own face. -/
theorem interior_of_face (f : Face D) : interiorFaces D f.val = {f} := by
  classical
  have h := interior_boundary D (face_is_rim D f)
  have col : (faceMatrix D).mulVec (Pi.single f 1) = rim D f.val := by
    rw [Matrix.mulVec_single_one]; rfl
  have same := face_boundary_injective D (h.trans col.symm)
  ext g
  by_cases gf : g=f
  · subst g
    have val := congrFun same f
    simpa [patch,Pi.single_apply] using val
  · have val := congrFun same g
    by_contra ne
    have mem : g ∈ interiorFaces D f.val := by simpa [gf] using ne
    simp [patch,mem,gf] at val

private theorem rim_subset_of_eq {t s : Finset (Vertex b n)} (ht : isRim D t)
    (eqn : rim D t = rim D s) : t ⊆ s := by
  intro v hv
  obtain ⟨x,y,z,xy,_,_,verts⟩ := card_eq_three.mp ht.1
  have xv : x ∈ t := by simp [verts]
  have yv : y ∈ t := by simp [verts]
  obtain ⟨w,hw,ne⟩ : ∃ w ∈ t, v≠w := by
    by_cases h : v=x
    · exact ⟨y,yv,h ▸ xy⟩
    · exact ⟨x,xv,h⟩
  let e : Edge D := ⟨{v,w},edge_as_pair (ht.2 _ hv _ hw ne)⟩
  have sub : e.val ⊆ t := by simpa [e,insert_subset_iff,singleton_subset_iff] using And.intro hv hw
  have val := congrFun eqn e
  by_contra out
  have missing : ¬ e.val ⊆ s := fun h => out (h (by simp [e]))
  simp [rim,sub,missing] at val

/-- Distinct rims have distinct enclosed face sets. -/
theorem rim_eq_of_interior_eq {t s : Finset (Vertex b n)} (ht : isRim D t) (hs : isRim D s)
    (h : interiorFaces D t = interiorFaces D s) : t=s := by
  have eqn : rim D t = rim D s := by rw [← interior_boundary D ht, ← interior_boundary D hs, h]
  exact Finset.Subset.antisymm (rim_subset_of_eq D ht eqn) (rim_subset_of_eq D hs eqn.symm)

/-- Excluding the boundary triangle of a triangle disk is only needed when
forming the candidate family. This result applies to any choice of rims. -/
theorem maximal_rims_disjoint (rims : Finset (Finset (Vertex b n)))
    (validRims : ∀ t ∈ rims, isRim D t) {t s : Finset (Vertex b n)}
    (ht : t ∈ rims) (hs : s ∈ rims) (ne : t ≠ s)
    (mt : ∀ u ∈ rims, interiorFaces D t ⊆ interiorFaces D u → interiorFaces D u ⊆ interiorFaces D t)
    (ms : ∀ u ∈ rims, interiorFaces D s ⊆ interiorFaces D u → interiorFaces D u ⊆ interiorFaces D s) :
    Disjoint (interiorFaces D t) (interiorFaces D s) := by
  have tvalid := validRims t ht
  have svalid := validRims s hs
  rcases interiors_laminar D tvalid svalid with h | h | h
  · exact (ne (rim_eq_of_interior_eq D tvalid svalid (Finset.Subset.antisymm h (mt s hs h)))).elim
  · exact (ne (rim_eq_of_interior_eq D tvalid svalid (Finset.Subset.antisymm (ms t ht h) h))).elim
  · exact h

/-- Pentagon candidates are precisely the nonfacial graph triangles. -/
noncomputable def candidates {n : ℕ} (P : LabeledDisk 5 n false) : Finset (Finset (Vertex 5 n)) := by
  classical exact univ.filter fun t => isRim P t ∧ t ∉ P.val

/-- Select candidates with inclusion-maximal interiors. -/
noncomputable def outermost {n : ℕ} (P : LabeledDisk 5 n false) : Finset (Finset (Vertex 5 n)) := by
  classical exact (candidates P).filter fun t => ∀ s ∈ candidates P,
    interiorFaces P t ⊆ interiorFaces P s → interiorFaces P s ⊆ interiorFaces P t

theorem contained_in_outermost {n : ℕ} (P : LabeledDisk 5 n false)
    {t : Finset (Vertex 5 n)} (ht : t ∈ candidates P) :
    ∃ s ∈ outermost P, interiorFaces P t ⊆ interiorFaces P s := by
  classical
  let A := (candidates P).filter fun s => interiorFaces P t ⊆ interiorFaces P s
  have nonempty : A.Nonempty := ⟨t,mem_filter.mpr ⟨ht,Subset.rfl⟩⟩
  obtain ⟨s,hs,largest⟩ := A.exists_max_image (fun s => (interiorFaces P s).card) nonempty
  obtain ⟨sc,ts⟩ := mem_filter.mp hs
  refine ⟨s,mem_filter.mpr ⟨sc,?_⟩,ts⟩
  intro u hu su
  have ua : u ∈ A := mem_filter.mpr ⟨hu,ts.trans su⟩
  exact (eq_of_subset_of_card_le su (largest u ua)).ge

theorem outermost_disjoint {n : ℕ} (P : LabeledDisk 5 n false) {s t : Finset (Vertex 5 n)}
    (hs : s ∈ outermost P) (ht : t ∈ outermost P) (h : s ≠ t) :
    Disjoint (interiorFaces P s) (interiorFaces P t) := by
  classical
  obtain ⟨sc,sm⟩ := mem_filter.mp hs
  obtain ⟨tc,tm⟩ := mem_filter.mp ht
  exact maximal_rims_disjoint P (candidates P) (fun r hr => (mem_filter.mp hr).2.1)
    sc tc h sm tm

/-- Keep the labels of the input disk here. Removing unused vertices and
showing the resulting face family is a valid simple core are separate steps. -/
noncomputable def rawCore {n : ℕ} (P : LabeledDisk 5 n false) : FaceFamily 5 n := by
  classical
  let covered := (outermost P).biUnion fun t => (interiorFaces P t).image Subtype.val
  exact (P.val \ covered) ∪ outermost P

/-- Restore the labelled face family by reopening each maximal rim and
putting back exactly the faces reachable on its interior side. -/
theorem restore_rawCore {n : ℕ} (P : LabeledDisk 5 n false) :
    (rawCore P \ outermost P) ∪
      ((outermost P).biUnion fun t => (interiorFaces P t).image Subtype.val) = P.val := by
  classical
  let carved := (outermost P).biUnion fun t => (interiorFaces P t).image Subtype.val
  have within : carved ⊆ P.val := by
    intro f hf
    obtain ⟨t,_,hf⟩ := mem_biUnion.mp hf
    obtain ⟨g,_,rfl⟩ := mem_image.mp hf
    exact g.property
  have fresh {t : Finset (Vertex 5 n)} (ht : t ∈ outermost P) : t ∉ P.val :=
    (mem_filter.mp (mem_filter.mp ht).1).2.2
  change (((P.val \ carved) ∪ outermost P) \ outermost P) ∪ carved = P.val
  ext f
  simp only [mem_union,mem_sdiff]
  constructor
  · rintro (⟨(h|h),hn⟩ | h)
    · exact h.1
    · exact (hn h).elim
    · exact within h
  · intro hf
    by_cases hc : f ∈ carved
    · exact Or.inr hc
    · exact Or.inl ⟨Or.inl ⟨hf,hc⟩,fun h => fresh h hf⟩

end A341920.DiskCount.Separator
