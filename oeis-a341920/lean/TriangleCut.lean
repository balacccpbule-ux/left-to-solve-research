import SeparatorRegion

/-! Cutting the augmented face-adjacency graph along a three-edge rim.
The extra node is the exterior of the disk. -/
namespace A341920.DiskCount.Separator
open Finset
variable {b n : ℕ} {simple : Bool} (D : LabeledDisk b n simple)

private def incidentFaces (e : Edge D) : Finset (Face D) :=
  univ.filter fun f => e.val ⊆ f.val

private theorem one_or_two (e : Edge D) :
    (incidentFaces D e).card = 1 ∨ (incidentFaces D e).card = 2 := by
  obtain ⟨size,witness⟩ := Finset.mem_filter.mp e.property
  obtain ⟨x,y,hxy,ep⟩ := Finset.card_eq_two.mp (mem_powersetCard.mp size).2
  obtain ⟨f,hf,sub⟩ := witness
  have exy : edge D.val x y := ⟨hxy,f,hf,sub (by simp [ep]),sub (by simp [ep])⟩
  have eqn : (incidentFaces D e).card = faceIncidence D.val x y := by
    simp only [incidentFaces, univ_eq_attach, ep, insert_subset_iff, singleton_subset_iff]
    rw [filter_attach (fun f : Finset (Vertex b n) => x ∈ f ∧ y ∈ f) D.val, card_map, card_attach]
    rfl
  have inc := D.property.2.2.2.2.2.1 x y exy
  rw [eqn,inc]; split <;> simp

/-- A boundary edge has the exterior as its second incident region. -/
def touches (e : Edge D) : Option (Face D) → Prop
  | none => (incidentFaces D e).card = 1
  | some f => e.val ⊆ f.val

/-- Cross a shared edge whose endpoints do not both lie on the rim. -/
def uncutStep (t : Finset (Vertex b n)) (p q : Option (Face D)) : Prop :=
  ∃ e : Edge D, ¬e.val ⊆ t ∧ touches D e p ∧ touches D e q

abbrev joined (t : Finset (Vertex b n)) :=
  Relation.EqvGen (uncutStep D t)

def label (c : Face D → ZMod 2) : Option (Face D) → ZMod 2
  | none => 0
  | some f => c f

private theorem boundary_row (e : Edge D) (c : Face D → ZMod 2) :
    (faceMatrix D).mulVec c e = ∑ f ∈ incidentFaces D e, c f := by
  simp [faceMatrix, Matrix.mulVec, dotProduct, incidentFaces, Finset.sum_filter, ite_mul]

/-- Zero boundary at one edge exactly says that its incident regions have
the same label, with the exterior labelled zero. -/
private theorem cross_iff (e : Edge D) (c : Face D → ZMod 2) :
    (faceMatrix D).mulVec c e = 0 ↔
    ∀ p q, touches D e p → touches D e q → label D c p = label D c q := by
  have some_iff (f : Face D) : touches D e (some f) ↔ f ∈ incidentFaces D e := by
    simp [touches,incidentFaces]
  rw [boundary_row]
  rcases one_or_two D e with one|two
  · obtain ⟨f,hf⟩ := card_eq_one.mp one
    have some_iff' (g : Face D) : touches D e (some g) ↔ g=f := by simp [some_iff,hf]
    rw [hf,sum_singleton]
    constructor
    · intro h p q hp hq
      cases p <;> cases q <;> simp_all [label]
    · intro h
      exact h (some f) none ((some_iff' _).mpr rfl) one
  · obtain ⟨f,g,ne,hfg⟩ := card_eq_two.mp two
    have mem (a : Face D) : touches D e (some a) ↔ a=f ∨ a=g := by simp [some_iff,hfg]
    have no : ¬ touches D e none := by change (incidentFaces D e).card ≠ 1; omega
    rw [hfg,sum_pair ne]
    have eqzero : ∀ a b : ZMod 2, a+b=0 ↔ a=b := by decide
    rw [eqzero]
    constructor
    · intro h p q hp hq
      cases p with
      | none => exact (no hp).elim
      | some p =>
        cases q with
        | none => exact (no hq).elim
        | some q => rcases (mem _).mp hp with rfl|rfl <;> rcases (mem _).mp hq with rfl|rfl <;> simp_all [label]
    · intro h
      exact h (some f) (some g) ((mem _).mpr (Or.inl rfl)) ((mem _).mpr (Or.inr rfl))

private theorem constant_on_joined {t : Finset (Vertex b n)} {c : Face D → ZMod 2}
    (off : ∀ e : Edge D, ¬e.val ⊆ t → (faceMatrix D).mulVec c e = 0)
    {p q} (path : joined D t p q) : label D c p = label D c q := by
  induction path with
  | rel a b h =>
    obtain ⟨e,h,ha,hb⟩ := h
    exact (cross_iff D e c).mp (off e h) _ _ ha hb
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- On the three sides of a triangle the only cycles are zero and the whole rim. -/
private theorem supported_cycle (x y z : Vertex b n) (xy : edge D.val x y)
    (yz : edge D.val y z) (zx : edge D.val z x) (w : Edge D → ZMod 2)
    (closed : (edgeMatrix D).mulVec w = 0)
    (off : ∀ e : Edge D, ¬ e.val ⊆ {x,y,z} → w e = 0) :
    w = 0 ∨ w = rim D {x,y,z} := by
  classical
  obtain ⟨a,b',c,ha,hb,hc,ab,ac,bc,three⟩ := triangle_edges D x y z xy yz zx
  have ne₁ := xy.1
  have ne₂ := yz.1
  have ne₃ := zx.1
  have value (v : Vertex b n) :
      edgeMatrix D v a*w a + (edgeMatrix D v b'*w b' + edgeMatrix D v c*w c) = 0 := by
    have sum0 := congrFun closed v
    change ∑ e, edgeMatrix D v e*w e = 0 at sum0
    have cut : (∑ e ∈ univ.filter (fun e : Edge D => e.val ⊆ {x,y,z}), edgeMatrix D v e*w e) =
        ∑ e, edgeMatrix D v e*w e := by
      apply Finset.sum_subset (filter_subset _ _)
      intro e _ h
      rw [off e (fun hs => h (mem_filter.mpr ⟨mem_univ _,hs⟩)),mul_zero]
    rw [three,sum_insert (by simp [ab,ac]),sum_pair bc] at cut
    exact cut.trans sum0
  have vx := value x
  have vy := value y
  simp [edgeMatrix, ha,hb,hc, ne₁,ne₂,Ne.symm ne₁,Ne.symm ne₃] at vx vy
  have charTwo : ∀ u v : ZMod 2, u+v=0 → u=v := by decide
  have ac' := charTwo _ _ vx
  have ab' := charTwo _ _ vy
  have common (e : Edge D) (he : e.val ⊆ {x,y,z}) : w e = w a := by
    have inside : e ∈ univ.filter (fun f : Edge D => f.val ⊆ {x,y,z}) := mem_filter.mpr ⟨mem_univ _,he⟩
    rw [three] at inside
    simp only [mem_insert,mem_singleton] at inside
    rcases inside with rfl|rfl|rfl <;> simp_all
  have cases : ∀ v : ZMod 2, v=0 ∨ v=1 := by decide
  rcases cases (w a) with ha0|ha1
  · left; funext e
    by_cases he : e.val ⊆ {x,y,z}
    · exact (common e he).trans ha0
    · exact off e he
  · right; funext e
    by_cases he : e.val ⊆ {x,y,z}
    · simpa [rim,he] using (common e he).trans ha1
    · simpa [rim,he] using off e he

/-- A graph triangle cuts the augmented dual graph into exactly two
components. Two nodes can be joined without crossing a rim edge precisely
when their mod-two region labels agree. Both labels occur. -/
theorem triangle_cut (x y z : Vertex b n) (xy : edge D.val x y)
    (yz : edge D.val y z) (zx : edge D.val z x) :
    ∃ region : Face D → ZMod 2,
      (faceMatrix D).mulVec region = rim D {x,y,z} ∧ (∃ f, region f=1) ∧
      ∀ p q : Option (Face D), joined D {x,y,z} p q ↔ label D region p = label D region q := by
  classical
  let t : Finset (Vertex b n) := {x,y,z}
  obtain ⟨region,hr,_⟩ := unique_triangle_region D x y z xy yz zx
  have off (e : Edge D) (h : ¬e.val ⊆ t) : (faceMatrix D).mulVec region e = 0 := by
    rw [hr]; exact if_neg h
  have hi : ∃ f, region f=1 := by
    by_contra neg
    have allzero : region=0 := by
      funext f
      have hz : ∀ v : ZMod 2, v≠1 → v=0 := by decide
      exact hz _ (fun h => neg ⟨f,h⟩)
    obtain ⟨a,_,_,ha,_⟩ := triangle_edges D x y z xy yz zx
    have atA := congrFun hr a
    rw [allzero,Matrix.mulVec_zero] at atA
    simp [rim,ha,insert_subset_iff,singleton_subset_iff] at atA
  have comp (p : Option (Face D)) (notOut : ¬ joined D t p none) :
      ∀ f, joined D t p (some f) ↔ region f=1 := by
    let c (f : Face D) : ZMod 2 := if joined D t p (some f) then 1 else 0
    have islabel (q : Option (Face D)) :
        label D c q = if joined D t p q then 1 else 0 := by
      cases q <;> simp [label,c,notOut]
    have outside (e : Edge D) (he : ¬e.val ⊆ t) : (faceMatrix D).mulVec c e = 0 := by
      apply (cross_iff D e c).mpr
      intro u v ue ve
      have step : joined D t u v := .rel _ _ ⟨e,he,ue,ve⟩
      have same : joined D t p u ↔ joined D t p v :=
        ⟨fun h => .trans _ _ _ h step,fun h => .trans _ _ _ h (.symm _ _ step)⟩
      simp only [islabel, same]
    have closed : (edgeMatrix D).mulVec ((faceMatrix D).mulVec c) = 0 := by
      rw [Matrix.mulVec_mulVec, boundary_squared D, Matrix.zero_mulVec]
    have same : c=region := by
      rcases supported_cycle D x y z xy yz zx _ closed outside with empty|full
      · have zero : c=0 := face_boundary_injective D (empty.trans (Matrix.mulVec_zero _).symm)
        cases p with
        | none => exact (notOut (.refl _)).elim
        | some f =>
          have one : c f=1 := if_pos (.refl _)
          simp [zero] at one
      · exact face_boundary_injective D (full.trans hr.symm)
    intro f
    rw [← same]
    by_cases h : joined D t p (some f) <;> simp [c,h]
  have classify (p : Option (Face D)) : ¬joined D t p none → label D region p=1 := by
    intro h
    cases p with
    | none => exact (h (.refl _)).elim
    | some f => exact (comp _ h _).mp (.refl _)
  refine ⟨region,hr,hi,?_⟩
  intro p q
  constructor
  · exact constant_on_joined D off
  · intro colors
    by_cases po : joined D t p none
    · by_cases qo : joined D t q none
      · exact .trans _ _ _ po (.symm _ _ qo)
      · have zero := constant_on_joined D off po
        have one := classify q qo
        change label D region p=0 at zero
        exact False.elim (zero_ne_one (zero.symm.trans (colors.trans one)))
    · have one := (classify p po).symm.trans colors
      cases q with
      | none => exact False.elim (one_ne_zero one)
      | some f => exact (comp p po f).mpr one.symm

end A341920.DiskCount.Separator
