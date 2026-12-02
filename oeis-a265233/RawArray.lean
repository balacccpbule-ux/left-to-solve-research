import ColumnCount

/-!
# Raw matrices and the fully labelled column model

The raw matrix type and the two conditions in `RawLabelledValid` are exactly
the balance and vertical-adjacency conjuncts of the upstream `Valid` predicate.
No condition on first appearances is imposed here.  `labelledEquiv` proves
that these matrices and the balanced arrays of proper columns in `ColumnCount`
are equivalent, including the empty case.
-/

open Finset

namespace A265233.RawArray

abbrev Raw (n : ℕ) := Fin 3 → Fin n → Fin 3

def rawOccurrences {n : ℕ} (A : Raw n) (v : Fin 3) : ℕ :=
  (Finset.univ.filter fun p : Fin 3 × Fin n => A p.1 p.2 = v).card

def BalancedRaw {n : ℕ} (A : Raw n) : Prop :=
  ∀ v : Fin 3, rawOccurrences A v = n

def Vertical {n : ℕ} (A : Raw n) : Prop :=
  ∀ (r : Fin 2) (j : Fin n), A r.castSucc j ≠ A r.succ j

/-- The exact upstream labelled conditions, before first-appearance ordering. -/
def RawLabelledValid (n : ℕ) (A : Raw n) : Prop := BalancedRaw A ∧ Vertical A

instance (n : ℕ) : DecidablePred (RawLabelledValid n) := fun A => by
  unfold RawLabelledValid BalancedRaw Vertical
  infer_instance

abbrev RawLabelled (n : ℕ) := {A : Raw n // RawLabelledValid n A}

def toColumns {n : ℕ} (A : Raw n) (h : Vertical A) : ColumnCount.LabelledArray n :=
  fun j => ⟨(A 0 j, A 1 j, A 2 j), ⟨h 0 j, h 1 j⟩⟩

def ofColumns {n : ℕ} (a : ColumnCount.LabelledArray n) : Raw n :=
  fun r j => ![(a j).1.1, (a j).1.2.1, (a j).1.2.2] r

theorem ofColumns_vertical {n : ℕ} (a : ColumnCount.LabelledArray n) :
    Vertical (ofColumns a) := by
  intro r j
  fin_cases r
  · exact (a j).2.1
  · exact (a j).2.2

theorem ofColumns_toColumns {n : ℕ} (A : Raw n) (h : Vertical A) :
    ofColumns (toColumns A h) = A := by
  funext r j
  fin_cases r <;> rfl

theorem toColumns_ofColumns {n : ℕ} (a : ColumnCount.LabelledArray n) :
    toColumns (ofColumns a) (ofColumns_vertical a) = a := by
  funext j
  apply Subtype.ext
  rfl

/-- A raw filtered cell cardinal equals the sum of the three column indicators. -/
theorem occurrences_eq_card {n : ℕ} (a : ColumnCount.LabelledArray n) (v : Fin 3) :
    ColumnCount.occurrences a v = (rawOccurrences (ofColumns a) v : ℤ) := by
  simp only [rawOccurrences, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [ColumnCount.occurrences, ColumnCount.count, ColumnCount.rawCount,
    ofColumns, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.sum_univ_zero, add_zero, add_assoc]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp_all

theorem occurrences_toColumns_eq_card {n : ℕ} (A : Raw n) (h : Vertical A) (v : Fin 3) :
    ColumnCount.occurrences (toColumns A h) v = (rawOccurrences A v : ℤ) := by
  rw [occurrences_eq_card, ofColumns_toColumns]

theorem balanced_ofColumns_iff {n : ℕ} (a : ColumnCount.LabelledArray n) :
    BalancedRaw (ofColumns a) ↔ ColumnCount.Balanced a := by
  simp only [BalancedRaw, ColumnCount.Balanced, occurrences_eq_card, Nat.cast_inj]

theorem balanced_toColumns_iff {n : ℕ} (A : Raw n) (h : Vertical A) :
    ColumnCount.Balanced (toColumns A h) ↔ BalancedRaw A := by
  rw [← balanced_ofColumns_iff, ofColumns_toColumns]

/-- Unconditional equivalence between upstream labelled matrices and balanced columns. -/
def labelledEquiv (n : ℕ) : RawLabelled n ≃
    {a : ColumnCount.LabelledArray n // ColumnCount.Balanced a} where
  toFun A := ⟨toColumns A.1 A.2.2, (balanced_toColumns_iff A.1 A.2.2).2 A.2.1⟩
  invFun a := ⟨ofColumns a.1, ⟨(balanced_ofColumns_iff a.1).2 a.2,
    ofColumns_vertical a.1⟩⟩
  left_inv A := by
    apply Subtype.ext
    exact ofColumns_toColumns A.1 A.2.2
  right_inv a := by
    apply Subtype.ext
    exact toColumns_ofColumns a.1

theorem labelled_card_eq (n : ℕ) :
    Fintype.card (RawLabelled n) = ColumnCount.arrayCount n := by
  classical
  unfold ColumnCount.arrayCount
  exact Fintype.card_congr (labelledEquiv n)

theorem labelled_card_eq_constantTerm (n : ℕ) :
    (Fintype.card (RawLabelled n) : ℚ) = (ColumnCount.kernel ^ n).coeff (0, 0) := by
  rw [labelled_card_eq, ColumnCount.arrayCount_eq_constantTerm]

end A265233.RawArray
