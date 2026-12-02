import CountingPrototype

/-! Modulo-two face boundaries in the fixed-boundary disk model. -/

namespace A341920.DiskCount.Separator
open Finset
variable {b n : ℕ} {simple : Bool}

abbrev Face (D : LabeledDisk b n simple) := ↥D.val
abbrev Edge (D : LabeledDisk b n simple) := ↥(edges D.val)

private theorem triangular (D : LabeledDisk b n simple) (f : Face D) :
    f.val.card = 3 := D.property.2.1 _ f.property

private theorem other_vertex (D : LabeledDisk b n simple) (f : Face D)
    (v : Vertex b n) : ∃ u ∈ f.val, v ≠ u := by
  obtain ⟨x,y,z,hxy,hxz,hyz,hf⟩ := Finset.card_eq_three.mp (triangular D f)
  rw [hf]
  by_cases h : v = x
  · exact ⟨y,by simp,h ▸ hxy⟩
  · exact ⟨x,by simp,h⟩

/-- Propagation inside one vertex link only crosses edges incident on that vertex. -/
theorem star_induction (D : LabeledDisk b n simple) (v : Vertex b n) (P : Face D → Prop)
    (crossing : ∀ (f g : Face D) (w : Vertex b n), v ≠ w →
      v ∈ f.val → w ∈ f.val → v ∈ g.val → w ∈ g.val → P f → P g)
    (f : Face D) (hv : v ∈ f.val) (good : P f) :
    ∀ g : Face D, v ∈ g.val → P g := by
  obtain ⟨_,_,_,_,_,_,links,_⟩ := D.property
  obtain ⟨u,hu,hvu⟩ := other_vertex D f v
  let known (w : Vertex b n) := ∀ g : Face D, v ∈ g.val → w ∈ g.val → P g
  have first : known u := fun g hvg hug => crossing f g u hvu hv hu hvg hug good
  intro g hvg
  obtain ⟨w,hw,hvw⟩ := other_vertex D g v
  have path := links v u w ⟨hvu,f.val,f.property,hv,hu⟩ ⟨hvw,g.val,g.property,hvg,hw⟩
  have propagate {j : Vertex b n} (p : Relation.ReflTransGen (linkAdj D.val v) u j) : known j := by
    induction p with
    | refl => exact first
    | @tail x y _ step ih =>
      obtain ⟨_,_,hvy,mem⟩ := step
      let t : Face D := ⟨{v,x,y},mem⟩
      have vt : v ∈ t.val := by simp [t]
      have xt : x ∈ t.val := by simp [t]
      have yt : y ∈ t.val := by simp [t]
      exact fun a va ya => crossing t a y hvy vt yt va ya (ih t vt xt)
  exact propagate path g hvg hw

/-- If a property of faces passes across a common edge, it propagates from
one face to every face. Both connectivity hypotheses come from the disk. -/
theorem face_induction (D : LabeledDisk b n simple) (P : Face D → Prop)
    (crossing : ∀ (f g : Face D) (u v : Vertex b n), u ≠ v →
      u ∈ f.val → v ∈ f.val → u ∈ g.val → v ∈ g.val → P f → P g)
    (seed : Face D) (hseed : P seed) : ∀ f, P f := by
  obtain ⟨_,_,_,conn,_,_,links,_⟩ := D.property
  let star (v : Vertex b n) := ∀ g : Face D, v ∈ g.val → P g
  have spread (v : Vertex b n) (f : Face D) (hv : v ∈ f.val) (good : P f) : star v :=
    star_induction D v P (fun a c w => crossing a c v w) f hv good
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < seed.val.card by rw [triangular]; decide)
  have start : star v := spread v seed hv hseed
  intro g
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < g.val.card by rw [triangular]; decide)
  have reach {j : Vertex b n} (path : Relation.ReflTransGen (edge D.val) v j) : star j := by
    induction path with
    | refl => exact start
    | @tail x y _ step ih =>
      obtain ⟨_,f,hf,hx,hy⟩ := step
      exact spread y ⟨f,hf⟩ hy (ih ⟨f,hf⟩ hx)
  exact reach (conn v w) g hw

theorem edge_as_pair {D : LabeledDisk b n simple} {u v : Vertex b n}
    (h : edge D.val u v) : ({u,v} : Finset _) ∈ edges D.val := by
  obtain ⟨ne,f,hf,hu,hv⟩ := h
  simp only [edges, mem_filter, mem_powersetCard, subset_univ, true_and]
  exact ⟨by simp [ne], f, hf, by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro hu hv⟩

/-- Simplicial boundary matrices, over the field with two elements. -/
def faceMatrix (D : LabeledDisk b n simple) : Matrix (Edge D) (Face D) (ZMod 2) :=
  fun e f => if e.val ⊆ f.val then 1 else 0

def edgeMatrix (D : LabeledDisk b n simple) : Matrix (Vertex b n) (Edge D) (ZMod 2) :=
  fun v e => if v ∈ e.val then 1 else 0

private def incident (D : LabeledDisk b n simple) (u v : Vertex b n) : Finset (Face D) :=
  univ.filter fun f => u ∈ f.val ∧ v ∈ f.val

private theorem incident_card (D : LabeledDisk b n simple) {u v : Vertex b n}
    (he : edge D.val u v) : (incident D u v).card = if boundaryEdge u v then 1 else 2 := by
  obtain ⟨_,_,_,_,_,inc,_⟩ := D.property
  rw [← inc u v he]
  rw [incident, univ_eq_attach, filter_attach (fun f : Finset (Vertex b n) => u ∈ f ∧ v ∈ f) D.val,
    card_map,card_attach]
  rfl

private theorem row_sum (D : LabeledDisk b n simple) (c : Face D → ZMod 2)
    {u v : Vertex b n} (he : edge D.val u v) :
    ((faceMatrix D).mulVec c) ⟨{u,v},edge_as_pair he⟩ =
      ∑ f ∈ incident D u v, c f := by
  classical
  simp [Matrix.mulVec, dotProduct, faceMatrix, incident, Finset.sum_filter, ite_mul, insert_subset_iff,singleton_subset_iff]

private theorem base_edge (D : LabeledDisk b n simple) :
    ∃ u v : Vertex b n, boundaryEdge u v ∧ edge D.val u v := by
  have hb := D.property.1
  let u : Vertex b n := ⟨0,by omega⟩
  let v : Vertex b n := ⟨1,by omega⟩
  have rim : boundaryEdge u v := ⟨by exact (by omega : 0 < b), by exact (by omega : 1 < b),
    Or.inl (Nat.mod_eq_of_lt (by omega : 1 < b))⟩
  exact ⟨u,v,rim,D.property.2.2.2.2.1 _ _ rim⟩

/-- An edge boundary determines its face chain uniquely, even when the
three proposed rim edges meet the fixed outer boundary. -/
theorem face_boundary_injective (D : LabeledDisk b n simple) :
    Function.Injective (faceMatrix D).mulVec := by
  classical
  intro a c eqn
  have rows {u v : Vertex b n} (he : edge D.val u v) :
      ∑ f ∈ incident D u v, a f = ∑ f ∈ incident D u v, c f := by
    simpa only [row_sum D _ he] using congrFun eqn ⟨{u,v},edge_as_pair he⟩
  obtain ⟨u,v,rim,he⟩ := base_edge D
  obtain ⟨s,hs⟩ := Finset.card_eq_one.mp (by simpa [rim] using incident_card D he)
  have start := rows he
  rw [hs, sum_singleton, sum_singleton] at start
  apply funext
  apply face_induction D (fun f => a f = c f) _ s start
  intro f g x y hxy xf yf xg yg good
  by_cases same : f = g
  · simpa only [← same] using good
  have e : edge D.val x y := ⟨hxy,f.val,f.property,xf,yf⟩
  have mem (t : Face D) (hx : x ∈ t.val) (hy : y ∈ t.val) : t ∈ incident D x y :=
    mem_filter.mpr ⟨mem_univ _,hx,hy⟩
  have sub : ({f,g} : Finset _) ⊆ incident D x y := by
    simpa only [insert_subset_iff,singleton_subset_iff] using And.intro (mem f xf yf) (mem g xg yg)
  have le : (incident D x y).card ≤ 2 := by rw [incident_card D e]; split <;> decide
  have eqset : {f,g} = incident D x y :=
    eq_of_subset_of_card_le sub (by simpa [same] using le)
  have val := rows e
  rw [← eqset, sum_pair same, sum_pair same, good] at val
  exact add_left_cancel val

/-- Edge coordinates of a proposed rim. This definition does not ask for
the triangle itself to be a face. -/
def rim (D : LabeledDisk b n simple) (t : Finset (Vertex b n)) : Edge D → ZMod 2 :=
  fun e => if e.val ⊆ t then 1 else 0

private theorem pair_cases {V : Type*} [DecidableEq V] {e : Finset V} {x y z : V}
    (size : e.card = 2) (sub : e ⊆ {x,y,z}) :
    e = {x,y} ∨ e = {y,z} ∨ e = {z,x} := by
  obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp size
  have hi := sub (Finset.mem_insert_self i {j})
  have hj := sub (by simp : j ∈ ({i,j} : Finset V))
  simp only [mem_insert, mem_singleton] at hi hj
  rcases hi with hx|hy|hz <;> rcases hj with hx'|hy'|hz' <;>
    first | exact False.elim (hij (by grind)) | grind [Finset.pair_comm]

/-- The edge slots on a graph triangle are exactly its three distinct sides. -/
theorem triangle_edges (D : LabeledDisk b n simple) (x y z : Vertex b n)
    (xy : edge D.val x y) (yz : edge D.val y z) (zx : edge D.val z x) :
    ∃ a b' c : Edge D, a.val = {x,y} ∧ b'.val = {y,z} ∧ c.val = {z,x} ∧
      a ≠ b' ∧ a ≠ c ∧ b' ≠ c ∧
      (univ.filter fun e : Edge D => e.val ⊆ {x,y,z}) = {a,b',c} := by
  classical
  let a : Edge D := ⟨{x,y},edge_as_pair xy⟩
  let b' : Edge D := ⟨{y,z},edge_as_pair yz⟩
  let c : Edge D := ⟨{z,x},edge_as_pair zx⟩
  have hxy := xy.1
  have hyz := yz.1
  have hzx := zx.1
  have ab : a ≠ b' := by
    intro h
    have hx : x ∈ b'.val := h ▸ (by simp [a] : x ∈ a.val)
    simp [b',hxy,Ne.symm hzx] at hx
  have ac : a ≠ c := by
    intro h
    have hy : y ∈ c.val := h ▸ (by simp [a] : y ∈ a.val)
    simp [c,hyz,Ne.symm hxy] at hy
  have bc : b' ≠ c := by
    intro h
    have hy : y ∈ c.val := h ▸ (by simp [b'] : y ∈ b'.val)
    simp [c,hyz,Ne.symm hxy] at hy
  have three : (univ.filter fun e : Edge D => e.val ⊆ {x,y,z}) = {a,b',c} := by
    ext e
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro sub
      have sz := (mem_powersetCard.mp (mem_filter.mp e.property).1).2
      rcases pair_cases sz sub with h|h|h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Subtype.ext h))
    · rintro (rfl|rfl|rfl) <;> simp [a,b',c,insert_subset_iff,singleton_subset_iff]
  exact ⟨a,b',c,rfl,rfl,rfl,ab,ac,bc,three⟩

/-- Every graph triangle, facial or separating, is a mod-two edge cycle. -/
theorem triangle_cycle (D : LabeledDisk b n simple) (x y z : Vertex b n)
    (xy : edge D.val x y) (yz : edge D.val y z) (zx : edge D.val z x) :
    (edgeMatrix D).mulVec (rim D {x,y,z}) = 0 := by
  obtain ⟨a,b',c,ha,hb,hc,ab,ac,bc,three⟩ := triangle_edges D x y z xy yz zx
  have hxy := xy.1
  have hyz := yz.1
  have hzx := zx.1
  funext v
  change (∑ e, edgeMatrix D v e * (if e.val ⊆ {x,y,z} then 1 else 0)) = 0
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
  rw [three, sum_insert (by simp [ab,ac]), sum_pair bc]
  by_cases vx : v=x <;> by_cases vy : v=y <;> by_cases vz : v=z <;>
    simp_all [edgeMatrix] <;> decide

private theorem endpoints_constant (D : LabeledDisk b n simple)
    (g : Vertex b n → ZMod 2) (hg : (edgeMatrix D).transpose.mulVec g = 0)
    (x y : Vertex b n) : g x = g y := by
  have along {u v : Vertex b n} (h : edge D.val u v) : g u = g v := by
    have atEdge := congrFun hg (⟨{u,v},edge_as_pair h⟩ : Edge D)
    change (∑ w, (if w ∈ ({u,v} : Finset _) then (1 : ZMod 2) else 0)*g w) = 0 at atEdge
    simp only [ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter,
      univ_inter, sum_pair h.1] at atEdge
    exact (show ∀ a b : ZMod 2, a+b=0 → a=b by decide) _ _ atEdge
  have path := D.property.2.2.2.1 x y
  induction path with
  | refl => rfl
  | tail _ h ih => exact ih.trans (along h)

private theorem edge_rank_bound (D : LabeledDisk b n simple) :
    n+b ≤ (edgeMatrix D).rank + 1 := by
  classical
  let M := (edgeMatrix D).transpose.mulVecLin
  have hb := D.property.1
  let v : Vertex b n := ⟨0,by omega⟩
  let readAt : LinearMap.ker M →ₗ[ZMod 2] ZMod 2 :=
    (LinearMap.proj v).comp (LinearMap.ker M).subtype
  have inj : Function.Injective readAt := by
    intro a c eqn
    change a.val v = c.val v at eqn
    apply Subtype.ext
    funext x
    exact (endpoints_constant D _ a.property x v).trans
      (eqn.trans (endpoints_constant D _ c.property v x))
  have le := LinearMap.finrank_le_finrank_of_injective inj
  have rank := M.finrank_range_add_finrank_ker
  have tr := Matrix.rank_transpose (edgeMatrix D)
  change Module.finrank (ZMod 2) (LinearMap.range M) = (edgeMatrix D).rank at tr
  rw [tr] at rank
  simp only [Module.finrank_pi,Fintype.card_fin] at rank
  rw [Module.finrank_self] at le
  omega

theorem boundary_squared (D : LabeledDisk b n simple) :
    edgeMatrix D * faceMatrix D = 0 := by
  classical
  ext v f
  obtain ⟨x,y,z,hxy,hxz,hyz,eqn⟩ := Finset.card_eq_three.mp (triangular D f)
  have xmem : x ∈ f.val := by simp [eqn]
  have ymem : y ∈ f.val := by simp [eqn]
  have zmem : z ∈ f.val := by simp [eqn]
  have closed := triangle_cycle D x y z ⟨hxy,f.val,f.property,xmem,ymem⟩
    ⟨hyz,f.val,f.property,ymem,zmem⟩ ⟨Ne.symm hxz,f.val,f.property,zmem,xmem⟩
  simpa only [Matrix.mul_apply, faceMatrix, eqn, Matrix.zero_apply, rim, Matrix.mulVec,
    dotProduct, Pi.zero_apply] using congrFun closed v

/-- Every mod-two edge cycle on the concrete disk has a unique mod-two
face filling. This uses its Euler characteristic and both incidence maps. -/
theorem unique_region_of_cycle (D : LabeledDisk b n simple) (cycle : Edge D → ZMod 2)
    (closed : (edgeMatrix D).mulVec cycle = 0) :
    ∃! region : Face D → ZMod 2, (faceMatrix D).mulVec region = cycle := by
  classical
  let F := (faceMatrix D).mulVecLin
  let E := (edgeMatrix D).mulVecLin
  have incl : LinearMap.range F ≤ LinearMap.ker E := by
    rintro _ ⟨c,rfl⟩
    change (edgeMatrix D).mulVec ((faceMatrix D).mulVec c) = 0
    rw [Matrix.mulVec_mulVec, boundary_squared, Matrix.zero_mulVec]
  have euler := D.property.2.2.2.2.2.2.2.2.1
  have dimF := LinearMap.finrank_range_of_inj (f:=F) (face_boundary_injective D)
  have rankE := E.finrank_range_add_finrank_ker
  have lower := edge_rank_bound D
  change n + b ≤ Module.finrank (ZMod 2) (LinearMap.range E) + 1 at lower
  simp only [Module.finrank_pi, Fintype.card_coe] at dimF rankE
  have eqn := Submodule.eq_of_le_of_finrank_le incl (by omega)
  have inRange : cycle ∈ LinearMap.range F := eqn.symm ▸ (show cycle ∈ LinearMap.ker E from closed)
  obtain ⟨c,hc⟩ := inRange
  exact ⟨c,hc,fun d hd => face_boundary_injective D (hd.trans hc.symm)⟩

/-- The three edges of any triangle determine a unique region in the disk. -/
theorem unique_triangle_region (D : LabeledDisk b n simple) (x y z : Vertex b n)
    (xy : edge D.val x y) (yz : edge D.val y z) (zx : edge D.val z x) :
    ∃! region : Face D → ZMod 2, (faceMatrix D).mulVec region = rim D {x,y,z} :=
  unique_region_of_cycle D _ (triangle_cycle D x y z xy yz zx)

end A341920.DiskCount.Separator
