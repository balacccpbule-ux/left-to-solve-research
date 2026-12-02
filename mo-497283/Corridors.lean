import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic

/-!
# A complete bipartite core with private corridor leaves

The abstract graph has `h` core row vertices and `v` core column vertices.
Every core row has `p` private column leaves, and every core column has `q`
private row leaves. A matching is encoded by a partial bijection in the
complete core and an optional private leaf at each unused core vertex.

`Core h v s` is an actual partial-bijection encoding: two subsets of size `s`
and a bijection between them. `Extensions` records the independent leaf
choices on the two complements. `compatibleLeavesEquiv` relates these choices
to assignments on all core vertices that are forced to be empty on the core
matching. `coreEdges` realizes a core datum as a finite set of edges.

The main finite-sum identity `partition_eq_closedForm` is unconditional for
this decomposition model, including zero parameters. It holds in every
commutative semiring; `rookPolynomial_eq` specializes it to a polynomial with
natural coefficients. Identification of a geometric board or a separately
defined edge-set matching type with this model is a separate bridge.
-/

open Finset

namespace CorridorRooks

abbrev SizedSubset (n s : ℕ) := {S : Finset (Fin n) // S.card = s}

/-- A size-`s` partial bijection between the two sides of a complete core. -/
abbrev Core (h v s : ℕ) :=
  (rows : SizedSubset h s) × (cols : SizedSubset v s) × (rows.val ≃ cols.val)

abbrev FreeRows {h v s : ℕ} (c : Core h v s) := {r : Fin h // r ∉ c.1.val}
abbrev FreeCols {h v s : ℕ} (c : Core h v s) := {j : Fin v // j ∉ c.2.1.val}

/-- Each unused core vertex either remains empty or chooses one private leaf. -/
abbrev Extensions {h v s : ℕ} (p q : ℕ) (c : Core h v s) :=
  (FreeRows c → Option (Fin p)) × (FreeCols c → Option (Fin q))

/-- The index bound includes every possible core matching. -/
theorem core_size_le_min {h v s : ℕ} (c : Core h v s) : s ≤ min h v := by
  apply le_min
  · simpa only [c.1.property, Fintype.card_fin] using Finset.card_le_univ c.1.val
  · simpa only [c.2.1.property, Fintype.card_fin] using Finset.card_le_univ c.2.1.val

theorem core_card (h v s : ℕ) :
    Fintype.card (Core h v s) = h.choose s * v.choose s * s.factorial := by
  classical
  have he (rows : SizedSubset h s) (cols : SizedSubset v s) :
      Fintype.card (rows.val ≃ cols.val) = s.factorial := by
    let e : rows.val ≃ cols.val := Finset.equivOfCardEq (rows.property.trans cols.property.symm)
    simpa only [Fintype.card_coe, rows.property] using Fintype.card_equiv e
  simp only [Core, Fintype.card_sigma]
  simp_rw [he]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    SizedSubset, Fintype.card_finset_len, Fintype.card_fin, Nat.cast_id]
  ring

@[simp] theorem freeRows_card {h v s : ℕ} (c : Core h v s) :
    Fintype.card (FreeRows c) = h-s := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, c.1.property]

@[simp] theorem freeCols_card {h v s : ℕ} (c : Core h v s) :
    Fintype.card (FreeCols c) = v-s := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, c.2.1.property]

theorem extensions_card {h v s : ℕ} (p q : ℕ) (c : Core h v s) :
    Fintype.card (Extensions p q c) = (p+1)^(h-s) * (q+1)^(v-s) := by
  classical
  simp only [Extensions, Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
    Fintype.card_fin, freeRows_card, freeCols_card]

/-- A complete matching datum in the abstract corridor decomposition model. -/
abbrev Matching (h v p q : ℕ) :=
  (s : Fin (min h v+1)) × (c : Core h v s.val) × Extensions p q c

theorem matching_card (h v p q : ℕ) :
    Fintype.card (Matching h v p q) =
      ∑ s ∈ range (min h v+1), h.choose s * v.choose s * s.factorial *
        (p+1)^(h-s)*(q+1)^(v-s) := by
  classical
  simp only [Matching, Fintype.card_sigma]
  simp_rw [extensions_card]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, core_card]
  simpa only [Nat.cast_id, mul_assoc] using
    (Fin.sum_univ_eq_sum_range (fun s : ℕ => h.choose s * v.choose s * s.factorial *
      (p+1)^(h-s)*(q+1)^(v-s)) (min h v+1))

/-- Full vertex assignments compatible with an already occupied core subset. -/
abbrev CompatibleLeaves (n p : ℕ) (used : Finset (Fin n)) :=
  {f : Fin n → Option (Fin p) // ∀ i, i ∈ used → f i = none}

/-- Restriction to unused vertices loses no information, since used ones are empty. -/
def compatibleLeavesEquiv (n p : ℕ) (used : Finset (Fin n)) :
    CompatibleLeaves n p used ≃ ({i : Fin n // i ∉ used} → Option (Fin p)) where
  toFun f i := f.val i.val
  invFun g := ⟨fun i => if hi : i ∈ used then none else g ⟨i,hi⟩, by
    intro i hi
    simp [hi]⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ used
    · simp [hi, f.property i hi]
    · simp [hi]
  right_inv g := by
    funext i
    simp [i.property]

/-- The concrete core edges represented by a partial bijection. -/
def coreEdges {h v s : ℕ} (c : Core h v s) : Finset (Fin h × Fin v) :=
  univ.image (fun r : c.1.val => (r.val, (c.2.2 r).val))

theorem coreEdges_card {h v s : ℕ} (c : Core h v s) : (coreEdges c).card = s := by
  unfold coreEdges
  rw [Finset.card_image_of_injective]
  · simpa only [Finset.card_univ, Fintype.card_coe] using c.1.property
  · intro r t he
    apply Subtype.ext
    exact congrArg Prod.fst he

theorem coreEdges_row_injective {h v s : ℕ} (c : Core h v s) :
    Set.InjOn Prod.fst (coreEdges c : Set (Fin h × Fin v)) := by
  intro e he f hf hrow
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hf
  have hrt : r = t := Subtype.ext hrow
  subst t
  rfl

theorem coreEdges_col_injective {h v s : ℕ} (c : Core h v s) :
    Set.InjOn Prod.snd (coreEdges c : Set (Fin h × Fin v)) := by
  intro e he f hf hcol
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hf
  have hrt : r = t := c.2.2.injective (Subtype.ext hcol)
  subst t
  rfl

section Weights

variable {R : Type*} [CommSemiring R]

def optionWeight (T : R) {p : ℕ} : Option (Fin p) → R
  | none => 1
  | some _ => T

def leafWeight {I : Type*} [Fintype I] {p : ℕ} (T : R) (f : I → Option (Fin p)) : R :=
  ∏ i, optionWeight T (f i)

def leafCount {I : Type*} [Fintype I] {p : ℕ} (f : I → Option (Fin p)) : ℕ :=
  (univ.filter (fun i => f i ≠ none)).card

theorem leafWeight_eq_pow {I : Type*} [Fintype I] {p : ℕ}
    (T : R) (f : I → Option (Fin p)) : leafWeight T f = T^(leafCount f) := by
  classical
  have he (i : I) : optionWeight T (f i) = if f i ≠ none then T else 1 := by
    cases f i <;> simp [optionWeight]
  unfold leafWeight leafCount
  simp_rw [he]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const, one_pow, mul_one]

/-- Weighted enumeration of independent optional choices at a finite vertex set. -/
theorem sum_leafWeight {I : Type*} [Fintype I] [DecidableEq I] (p : ℕ) (T : R) :
    (∑ f : I → Option (Fin p), leafWeight T f) =
      (1+(p:R)*T)^(Fintype.card I) := by
  classical
  calc
    _ = ∏ i : I, ∑ j : Option (Fin p), optionWeight T j := by
      simpa only [leafWeight, Fintype.piFinset_univ] using
        (Finset.prod_univ_sum (fun _ : I => (univ : Finset (Option (Fin p))))
          (fun _ => optionWeight T)).symm
    _ = _ := by
      simp only [Fintype.sum_option, optionWeight, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Finset.prod_const]

def extensionWeight {h v s : ℕ} {p q : ℕ} (T : R) (c : Core h v s)
    (e : Extensions p q c) : R := T^s * leafWeight T e.1 * leafWeight T e.2

theorem extensionWeight_eq_pow {h v s : ℕ} {p q : ℕ} (T : R) (c : Core h v s)
    (e : Extensions p q c) :
    extensionWeight T c e = T^(s + leafCount e.1 + leafCount e.2) := by
  simp only [extensionWeight, leafWeight_eq_pow, pow_add]

/-- Once a core matching is fixed, private leaves give two independent factors. -/
theorem sum_extensionWeight {h v s : ℕ} (p q : ℕ) (T : R) (c : Core h v s) :
    (∑ e : Extensions p q c, extensionWeight T c e) =
      T^s*(1+(p:R)*T)^(h-s)*(1+(q:R)*T)^(v-s) := by
  classical
  calc
    _ = T^s*(∑ f : FreeRows c → Option (Fin p), leafWeight T f)*
        (∑ g : FreeCols c → Option (Fin q), leafWeight T g) := by
      simp only [extensionWeight, Extensions, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = _ := by rw [sum_leafWeight, sum_leafWeight, freeRows_card, freeCols_card]

/-- Literal weighted enumeration of core partial bijections and compatible leaves. -/
noncomputable def partition (h v p q : ℕ) (T : R) : R := by
  classical
  exact ∑ s : Fin (min h v+1), ∑ c : Core h v s.val,
    ∑ e : Extensions p q c, extensionWeight T c e

/-- The partition function is a sum over genuine finite matching data. -/
theorem partition_eq_matchingSum (h v p q : ℕ) (T : R) :
    partition h v p q T =
      ∑ m : Matching h v p q, extensionWeight T m.2.1 m.2.2 := by
  classical
  simp only [partition, Matching, Fintype.sum_sigma]

theorem partition_eq_closedForm (h v p q : ℕ) (T : R) :
    partition h v p q T =
      ∑ s ∈ range (min h v+1),
        ((h.choose s * v.choose s * s.factorial : ℕ) : R) *
          T^s*(1+(p:R)*T)^(h-s)*(1+(q:R)*T)^(v-s) := by
  classical
  unfold partition
  simp_rw [sum_extensionWeight]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, core_card]
  simpa only [mul_assoc] using
    (Fin.sum_univ_eq_sum_range (fun s : ℕ =>
      ((h.choose s * v.choose s * s.factorial : ℕ) : R) *
        T^s*(1+(p:R)*T)^(h-s)*(1+(q:R)*T)^(v-s)) (min h v+1))

end Weights

/-- The rook polynomial of the abstract core-and-private-leaves model. -/
noncomputable def rookPolynomial (h v p q : ℕ) : Polynomial ℕ :=
  partition h v p q Polynomial.X

theorem rookPolynomial_eq (h v p q : ℕ) :
    rookPolynomial h v p q =
      ∑ s ∈ range (min h v+1),
        Polynomial.C (h.choose s * v.choose s * s.factorial) * Polynomial.X^s *
          (1+Polynomial.C p*Polynomial.X)^(h-s) *
          (1+Polynomial.C q*Polynomial.X)^(v-s) := by
  simpa only [rookPolynomial, ← Polynomial.C_eq_natCast, Nat.cast_id] using
    partition_eq_closedForm h v p q (Polynomial.X : Polynomial ℕ)

end CorridorRooks
