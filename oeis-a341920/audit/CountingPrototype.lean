import Mathlib

/-!
Finite, boundary-fixed combinatorial disk model for Tutte's triangulations.
The counting objects are independent of any conjectured counting formula.
A topological adequacy theorem and Tutte's enumeration theorems remain separate
obligations. The propositions at the end expose those obligations explicitly.
-/

namespace A341920.DiskCount

abbrev Vertex (boundary interior : ℕ) := Fin (interior + boundary)
abbrev FaceFamily (boundary interior : ℕ) := Finset (Finset (Vertex boundary interior))

def boundaryVertex {b n : ℕ} (v : Vertex b n) : Prop := v.val < b

instance {b n : ℕ} (v : Vertex b n) : Decidable (boundaryVertex v) := by
  unfold boundaryVertex
  infer_instance

def boundaryEdge {b n : ℕ} (u v : Vertex b n) : Prop :=
  boundaryVertex u ∧ boundaryVertex v ∧
    ((u.val + 1) % b = v.val ∨ (v.val + 1) % b = u.val)

instance {b n : ℕ} (u v : Vertex b n) : Decidable (boundaryEdge u v) := by
  unfold boundaryEdge
  infer_instance

def boundaryVertices (b n : ℕ) : Finset (Vertex b n) :=
  Finset.univ.filter boundaryVertex

def edge {b n : ℕ} (faces : FaceFamily b n) (u v : Vertex b n) : Prop :=
  u ≠ v ∧ ∃ f ∈ faces, u ∈ f ∧ v ∈ f

def edges {b n : ℕ} (faces : FaceFamily b n) : Finset (Finset (Vertex b n)) :=
  (Finset.univ.powersetCard 2).filter fun e => ∃ f ∈ faces, e ⊆ f

def faceIncidence {b n : ℕ} (faces : FaceFamily b n) (u v : Vertex b n) : ℕ :=
  (faces.filter fun f => u ∈ f ∧ v ∈ f).card

def linkAdj {b n : ℕ} (faces : FaceFamily b n) (v u w : Vertex b n) : Prop :=
  u ≠ w ∧ v ≠ u ∧ v ≠ w ∧ ({v, u, w} : Finset _) ∈ faces

instance {b n : ℕ} (faces : FaceFamily b n) (v u w : Vertex b n) :
    Decidable (linkAdj faces v u w) := by
  unfold linkAdj
  infer_instance

def linkDegree {b n : ℕ} (faces : FaceFamily b n) (v u : Vertex b n) : ℕ :=
  (Finset.univ.filter fun w => linkAdj faces v u w).card

def connected {b n : ℕ} (faces : FaceFamily b n) : Prop :=
  ∀ u v, Relation.ReflTransGen (edge faces) u v

def linksConnected {b n : ℕ} (faces : FaceFamily b n) : Prop :=
  ∀ v u w, edge faces v u → edge faces v w →
    Relation.ReflTransGen (linkAdj faces v) u w

def strong {b n : ℕ} (faces : FaceFamily b n) : Prop :=
  ∀ u v, boundaryVertex u → boundaryVertex v → edge faces u v → boundaryEdge u v

/-- The outer triangle is exempt from the separator test. For a pentagon
all graph triangles must be faces. -/
def noSeparatingTriangles {b n : ℕ} (faces : FaceFamily b n) : Prop :=
  ∀ u v w, edge faces u v → edge faces v w → edge faces w u →
    ({u, v, w} : Finset _) ∈ faces ∨
      (b = 3 ∧ ({u, v, w} : Finset _) = boundaryVertices b n)

/-- The vertex links describe a connected compact triangulated surface
with one specified boundary cycle. Euler characteristic one singles out a disk.
The final implication chooses Tutte's additional simple-core restriction. -/
def valid (b n : ℕ) (simple : Bool) (faces : FaceFamily b n) : Prop :=
  3 ≤ b ∧
  (∀ f ∈ faces, f.card = 3) ∧
  (∀ v, ∃ f ∈ faces, v ∈ f) ∧
  connected faces ∧
  (∀ u v, boundaryEdge u v → edge faces u v) ∧
  (∀ u v, edge faces u v →
    faceIncidence faces u v = if boundaryEdge u v then 1 else 2) ∧
  linksConnected faces ∧
  (∀ v u, edge faces v u → linkDegree faces v u =
    if boundaryVertex v then (if boundaryEdge v u then 1 else 2) else 2) ∧
  ((n + b : ℤ) - (edges faces).card + faces.card = 1) ∧
  strong faces ∧
  (simple = true → noSeparatingTriangles faces)

abbrev LabeledDisk (b n : ℕ) (simple : Bool) :=
  {faces : FaceFamily b n // valid b n simple faces}

def fixesBoundary {b n : ℕ} (σ : Equiv.Perm (Vertex b n)) : Prop :=
  ∀ v, boundaryVertex v → σ v = v

/-- Interior names can vary, and all boundary points are fixed individually. -/
def isomorphic {b n : ℕ} {simple : Bool}
    (T U : LabeledDisk b n simple) : Prop :=
  ∃ σ : Equiv.Perm (Vertex b n), fixesBoundary σ ∧
    ∀ f : Finset (Vertex b n), f ∈ T.val ↔ f.image σ ∈ U.val

private theorem iso_refl {b n : ℕ} {simple : Bool} (T : LabeledDisk b n simple) :
    isomorphic T T := by
  refine ⟨Equiv.refl _, ?_, ?_⟩
  · intro v _
    rfl
  · intro f
    simp

private theorem iso_symm {b n : ℕ} {simple : Bool} {T U : LabeledDisk b n simple}
    (h : isomorphic T U) : isomorphic U T := by
  obtain ⟨σ, fixed, faces⟩ := h
  refine ⟨σ.symm, ?_, ?_⟩
  · intro v hv
    simpa [fixed v hv] using σ.symm_apply_apply v
  · intro f
    simpa [Finset.image_image] using (faces (f.image σ.symm)).symm

private theorem iso_trans {b n : ℕ} {simple : Bool} {T U W : LabeledDisk b n simple}
    (h : isomorphic T U) (h' : isomorphic U W) : isomorphic T W := by
  obtain ⟨σ, fixed, faces⟩ := h
  obtain ⟨τ, fixed', faces'⟩ := h'
  refine ⟨σ.trans τ, ?_, ?_⟩
  · intro v hv
    change τ (σ v) = v
    rw [fixed v hv, fixed' v hv]
  · intro f
    simpa [Finset.image_image, Equiv.trans_apply] using (faces f).trans (faces' (f.image σ))

def diskSetoid (b n : ℕ) (simple : Bool) : Setoid (LabeledDisk b n simple) where
  r := isomorphic
  iseqv := ⟨iso_refl, iso_symm, iso_trans⟩

abbrev Disk (b n : ℕ) (simple : Bool) := Quotient (diskSetoid b n simple)

instance finite_labeledDisk (b n : ℕ) (simple : Bool) : Finite (LabeledDisk b n simple) := by
  infer_instance

instance finite_disk (b n : ℕ) (simple : Bool) : Finite (Disk b n simple) := by
  infer_instance

noncomputable def count (b n : ℕ) (simple : Bool) : ℕ := Nat.card (Disk b n simple)
noncomputable def pentagonCount (n : ℕ) : ℕ := count 5 n true

/-- A chordless fixed pentagon cannot be triangulated without an interior vertex. -/
instance empty_pentagon_zero (simple : Bool) : IsEmpty (LabeledDisk 5 0 simple) := by
  refine ⟨fun T => ?_⟩
  rcases T.property with ⟨_, triangular, covered, _, _, _, _, _, _, hstrong, _⟩
  obtain ⟨f, hf, _⟩ := covered (⟨0, by decide⟩ : Vertex 5 0)
  have chord : ∀ t : Finset (Vertex 5 0), t.card = 3 →
      ∃ u ∈ t, ∃ v ∈ t, u ≠ v ∧ ¬boundaryEdge u v := by decide
  obtain ⟨u, hu, v, hv, huv, missing⟩ := chord f (triangular f hf)
  apply missing
  exact hstrong u v (by exact u.isLt)
    (by exact v.isLt) ⟨huv, f, hf, hu, hv⟩

instance empty_pentagon_zero_quotient (simple : Bool) : IsEmpty (Disk 5 0 simple) := by
  infer_instance

theorem pentagon_zero (simple : Bool) : count 5 0 simple = 0 := by
  exact Nat.card_of_isEmpty

/-- The exact source conjecture, expressed using the independent counting object. -/
def pentagonConjectures : Prop :=
  (∀ n : ℕ, 1 ≤ n →
    (n+1)*(2*n+1)*(2*n+3)*pentagonCount n = 5*(5*n-3)*(3*n).choose n) ∧
  (∀ n : ℕ, 1 ≤ n →
    2*(n+2)*(2*n+5)*(5*n-3)*pentagonCount (n+1) =
      3*(3*n+1)*(3*n+2)*(5*n+2)*pentagonCount n)

/-- Finite face allocations in the separator substitution. -/
noncomputable def fillings (faces extra : ℕ) : ℕ :=
  ∑ allocation : Fin faces → Fin (extra+1),
    if (∑ i, (allocation i).val) = extra then
      ∏ i, count 3 (allocation i).val false
    else 0

/-- Three actual counting obligations in Tutte's 1962 theorem. These are
propositions, and no instance of this structure is postulated. -/
structure TutteCountingInputs : Prop where
  triangle : ∀ n : ℕ,
    (n+1).factorial*(3*n+2).factorial*count 3 n false = 2*(4*n+1).factorial
  pentagon : ∀ n : ℕ, 1 ≤ n →
    (n-1).factorial*(3*n+9).factorial*count 5 n false =
      60*(13*n+9)*(4*n+5).factorial
  separator : ∀ N : ℕ,
    count 5 N false = ∑ k ∈ Finset.range (N+1),
      pentagonCount k * fillings (2*k+3) (N-k)

end A341920.DiskCount
