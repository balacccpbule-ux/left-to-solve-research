import Mathlib

/-!
# Fully labelled arrays and triangular-lattice walks

A column is a triple of labels in `Fin 3` whose adjacent entries differ.
`LabelledArray n` consists of `n` such columns. `Balanced` requires exactly
`n` occurrences of each label. All labels remain distinguished in this file.

The twelve possible columns have centered count displacements `(0,0)`
(multiplicity six) and `±(1,0)`, `±(0,1)`, `±(1,-1)` (multiplicity one each).
Balance is equivalent to the sum of the column displacements being zero.
Thus the labelled finite cardinal is the origin coefficient of
`(6 + x + x⁻¹ + y + y⁻¹ + x/y + y/x)^n`.

Every theorem is unconditional and also covers the empty array (`n = 0`).
First-occurrence normalization and the factor of six for positive width are
separate questions; no canonical-array identification is assumed here.
-/

open Finset

namespace A265233.ColumnCount

/-- A fully labelled proper column, written top to bottom. -/
abbrev Column := {t : Fin 3 × Fin 3 × Fin 3 //
  t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2}

abbrev LabelledArray (n : ℕ) := Fin n → Column

def rawCount (t : Fin 3 × Fin 3 × Fin 3) (i : Fin 3) : ℤ :=
  (if t.1 = i then 1 else 0) +
  (if t.2.1 = i then 1 else 0) +
  (if t.2.2 = i then 1 else 0)

def count (c : Column) (i : Fin 3) : ℤ := rawCount c.1 i

def rawStep (t : Fin 3 × Fin 3 × Fin 3) : ℤ × ℤ :=
  (rawCount t 0 - 1, rawCount t 1 - 1)

def step (c : Column) : ℤ × ℤ := rawStep c.1

def occurrences {n : ℕ} (a : LabelledArray n) (i : Fin 3) : ℤ :=
  ∑ j, count (a j) i

def Balanced {n : ℕ} (a : LabelledArray n) : Prop :=
  ∀ i, occurrences a i = (n : ℤ)

def endpoint {n : ℕ} (a : LabelledArray n) : ℤ × ℤ := ∑ j, step (a j)

theorem column_total : ∀ c : Column, count c 0 + count c 1 + count c 2 = 3 := by
  decide

theorem column_card : Fintype.card Column = 12 := by decide

lemma sum_column (f : Fin 3 × Fin 3 × Fin 3 → ℕ) :
    (∑ c : Column, f c.1) =
      ∑ t : Fin 3 × Fin 3 × Fin 3, if t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 then f t else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) f).symm

theorem column_sum (f : ℤ × ℤ → ℕ) :
    (∑ c : Column, f (step c)) =
      6 * f (0, 0) + f (1, 0) + f (-1, 0) + f (0, 1) + f (0, -1) +
        f (1, -1) + f (-1, 1) := by
  change (∑ c : Column, f (rawStep c.1)) = _
  rw [sum_column (fun t => f (rawStep t))]
  simp [Fintype.sum_prod_type, Fin.sum_univ_succ, rawStep, rawCount]
  omega

theorem occurrences_total {n : ℕ} (a : LabelledArray n) :
    occurrences a 0 + occurrences a 1 + occurrences a 2 = 3 * (n : ℤ) := by
  simp only [occurrences, ← Finset.sum_add_distrib]
  simp [column_total, mul_comm]

theorem endpoint_eq {n : ℕ} (a : LabelledArray n) :
    endpoint a = (occurrences a 0 - n, occurrences a 1 - n) := by
  apply Prod.ext <;> simp [endpoint, step, rawStep, occurrences, count,
    Finset.sum_sub_distrib, Prod.fst_sum, Prod.snd_sum]

theorem balanced_iff_return {n : ℕ} (a : LabelledArray n) :
    Balanced a ↔ endpoint a = 0 := by
  rw [endpoint_eq, Prod.mk_eq_zero]
  constructor
  · intro h
    simp [h 0, h 1]
  · rintro ⟨h0, h1⟩
    have ht := occurrences_total a
    intro i
    fin_cases i <;> dsimp at * <;> omega

def distribution (n : ℕ) (z : ℤ × ℤ) : ℕ :=
  ∑ a : LabelledArray n, if endpoint a = z then 1 else 0

noncomputable def arrayCount (n : ℕ) : ℕ := by
  classical
  exact Fintype.card {a : LabelledArray n // Balanced a}

theorem arrayCount_eq_return (n : ℕ) : arrayCount n = distribution n 0 := by
  classical
  simp only [arrayCount, Fintype.card_subtype, distribution, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro a _
  rw [balanced_iff_return]
  by_cases h : endpoint a = 0 <;> simp [h]

theorem distribution_zero (z : ℤ × ℤ) :
    distribution 0 z = if z = 0 then 1 else 0 := by
  simp [distribution, endpoint, eq_comm]

theorem endpoint_cons {n : ℕ} (c : Column) (a : LabelledArray n) :
    endpoint (Fin.cons c a) = step c + endpoint a := by
  simp [endpoint, Fin.sum_univ_succ]

theorem distribution_succ (n : ℕ) (z : ℤ × ℤ) :
    distribution (n + 1) z = ∑ c : Column, distribution n (z - step c) := by
  unfold distribution
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Column)).sum_comp]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro a _
  change (if endpoint (Fin.cons c a) = z then 1 else 0) =
    if endpoint a = z - step c then 1 else 0
  have h : step c + endpoint a = z ↔ endpoint a = z - step c := by
    rw [eq_sub_iff_add_eq, add_comm]
  simp only [endpoint_cons, h]

/-- The weighted triangular-lattice convolution, with weight six for staying put. -/
def walkCount : ℕ → (ℤ × ℤ) → ℕ
  | 0, z => if z = 0 then 1 else 0
  | n + 1, z =>
    6 * walkCount n z + walkCount n (z - (1, 0)) + walkCount n (z - (-1, 0)) +
      walkCount n (z - (0, 1)) + walkCount n (z - (0, -1)) +
        walkCount n (z - (1, -1)) + walkCount n (z - (-1, 1))

theorem distribution_eq_walkCount (n : ℕ) (z : ℤ × ℤ) :
    distribution n z = walkCount n z := by
  induction n generalizing z with
  | zero => exact distribution_zero z
  | succ n ih =>
    rw [distribution_succ, column_sum (fun s => distribution n (z - s))]
    simp only [show ((0 : ℤ), (0 : ℤ)) = (0 : ℤ × ℤ) from rfl, sub_zero, ih, walkCount]

/-- The Laurent polynomial `6 + x + x⁻¹ + y + y⁻¹ + x/y + y/x`. -/
noncomputable def kernel : AddMonoidAlgebra ℚ (ℤ × ℤ) :=
  AddMonoidAlgebra.single (0, 0) 6 +
    AddMonoidAlgebra.single (1, 0) 1 +
    AddMonoidAlgebra.single (-1, 0) 1 +
    AddMonoidAlgebra.single (0, 1) 1 +
    AddMonoidAlgebra.single (0, -1) 1 +
    AddMonoidAlgebra.single (1, -1) 1 +
    AddMonoidAlgebra.single (-1, 1) 1

theorem kernel_mul_coeff (f : AddMonoidAlgebra ℚ (ℤ × ℤ)) (z : ℤ × ℤ) :
    (kernel * f).coeff z =
      6 * f.coeff z + f.coeff (z - (1, 0)) + f.coeff (z - (-1, 0)) +
        f.coeff (z - (0, 1)) + f.coeff (z - (0, -1)) +
          f.coeff (z - (1, -1)) + f.coeff (z - (-1, 1)) := by
  simp [kernel, add_mul, sub_eq_add_neg, add_comm]
  change f.coeff (z + 0) = f.coeff z
  rw [add_zero]

theorem distribution_eq_coeff (n : ℕ) (z : ℤ × ℤ) :
    (distribution n z : ℚ) = (kernel ^ n).coeff z := by
  induction n generalizing z with
  | zero =>
    simp [distribution_zero, AddMonoidAlgebra.one_def, Finsupp.single_apply, eq_comm]
  | succ n ih =>
    rw [distribution_succ, column_sum (fun s => distribution n (z - s)),
      pow_succ', kernel_mul_coeff]
    simp only [show ((0 : ℤ), (0 : ℤ)) = (0 : ℤ × ℤ) from rfl, sub_zero,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ih]

/-- Fully labelled balanced arrays are the constant term of the column kernel. -/
theorem arrayCount_eq_constantTerm (n : ℕ) :
    (arrayCount n : ℚ) = (kernel ^ n).coeff (0, 0) := by
  rw [arrayCount_eq_return]
  exact distribution_eq_coeff n 0

theorem arrayCount_eq_walkCount (n : ℕ) : arrayCount n = walkCount n 0 := by
  rw [arrayCount_eq_return, distribution_eq_walkCount]

theorem arrayCount_zero : arrayCount 0 = 1 := by
  rw [arrayCount_eq_walkCount]
  decide

theorem arrayCount_one : arrayCount 1 = 6 := by
  rw [arrayCount_eq_walkCount]
  decide

theorem arrayCount_two : arrayCount 2 = 42 := by
  rw [arrayCount_eq_walkCount]
  decide

theorem arrayCount_three : arrayCount 3 = 336 := by
  rw [arrayCount_eq_walkCount]
  decide

end A265233.ColumnCount
