import CountingPrototype
import CountingSeries

/-! Convert the finite face-allocation sum on the boundary-fixed quotient
to Tutte's power-series substitution. The separator bijection and the
two unrestricted enumeration formulas remain explicit inputs. -/

namespace A341920.DiskCount
open Finset PowerSeries AlgebraBridge A341920.Tree

noncomputable def diskSeries (b : ℕ) (simple : Bool) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (count b n simple : ℚ)

/-- Allocating extra vertices to labelled faces is coefficient extraction
from the product of one unrestricted triangle series for each face. -/
theorem coefficient_fillings (k n : ℕ) :
    coeff n ((diskSeries 3 false)^k) = (fillings k n : ℚ) := by
  classical
  let g := diskSeries 3 false
  have prod : g^k = ∏ _i : Fin k, g := by simp
  change coeff n (g^k) = _
  rw [prod, coeff_prod, fillings, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_zero, Nat.cast_prod, ← sum_filter]
  let pack (a : Fin k → Fin (n+1)) : Fin k →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (a i).val)
  have bound (v : Fin k →₀ ℕ) (hv : v ∈ finsuppAntidiag univ n) (i : Fin k) :
      v i < n+1 := by
    have total := (mem_finsuppAntidiag.mp hv).1
    have le := single_le_sum (f:=fun j => v j) (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact Nat.lt_succ_of_le (total ▸ le : v i ≤ n)
  refine sum_bij' (fun v hv i => (⟨v i, bound v hv i⟩ : Fin (n+1)))
    (fun a _ => pack a) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    exact mem_filter.mpr ⟨mem_univ _, (mem_finsuppAntidiag.mp hv).1⟩
  · intro a ha
    exact mem_finsuppAntidiag.mpr ⟨(mem_filter.mp ha).2, subset_univ _⟩
  · intro v _
    ext
    rfl
  · intro a _
    rfl
  · intro v _
    simp [g, diskSeries]

private theorem coeff_weighted_subst (g f : PowerSeries ℚ) (N : ℕ) :
    coeff N (g^3 * subst (X*g^2) f) =
      ∑ k ∈ range (N+1), coeff k f * coeff (N-k) (g^(2*k+3)) := by
  classical
  let inner := X*g^2
  have hi : HasSubst inner := HasSubst.of_constantCoeff_zero' (by simp [inner])
  let term (k : ℕ) := C (coeff k f) * inner^k
  let prefixSum := ∑ k ∈ range (N+1), term k
  have prefixCoeffs (j : ℕ) (hj : j ≤ N) : coeff j (subst inner f) = coeff j prefixSum := by
    rw [coeff_subst' hi, finsum_eq_sum_of_support_subset (s:=range (N+1))]
    · simp [prefixSum, term, smul_eq_mul]
    · intro k hk
      by_contra out
      have jk : ¬ k ≤ j := fun hk' => out (mem_range.mpr (by omega))
      apply hk
      simp [inner, mul_pow, coeff_X_pow_mul', jk]
  have replacePrefix : coeff N (g^3 * subst inner f) = coeff N (g^3*prefixSum) := by
    rw [coeff_mul, coeff_mul]
    apply sum_congr rfl
    intro p hp
    have eqn := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [prefixCoeffs p.2 (by omega)]
  change coeff N (g^3 * subst inner f) = _
  rw [replacePrefix]
  change coeff N (g^3 * ∑ k ∈ range (N+1), term k) = _
  rw [mul_sum, map_sum]
  apply sum_congr rfl
  intro k hk
  have kle : k ≤ N := by simpa only [mem_range, Nat.lt_succ_iff] using hk
  have rearr : g^3*term k = C (coeff k f)*(X^k*g^(2*k+3)) := by
    simp only [term, inner, mul_pow, pow_add, pow_mul]
    ring
  rw [rearr, coeff_C_mul, coeff_X_pow_mul', if_pos kle]

/-- The coefficient-level separator identity on genuine quotient counts
implies its series version. No generating-function substitution is assumed. -/
theorem series_of_separator
    (sep : ∀ N : ℕ, count 5 N false = ∑ k ∈ range (N+1),
      pentagonCount k * fillings (2*k+3) (N-k)) :
    diskSeries 5 false = (diskSeries 3 false)^3 *
      subst (X*(diskSeries 3 false)^2) (diskSeries 5 true) := by
  ext N
  rw [coeff_weighted_subst]
  simp only [diskSeries, coeff_mk] at *
  rw [sep, Nat.cast_sum]
  apply sum_congr rfl
  intro k _
  rw [Nat.cast_mul]
  exact congrArg ((pentagonCount k : ℚ) * ·) (coefficient_fillings _ _).symm

/-- The count is the finite isomorphism quotient. Only enumerative inputs
remain: the unrestricted series identifications and the separator count. -/
theorem disk_formulas_of_enumeration
    (triangle : diskSeries 3 false = triangleParameter (tree 4))
    (pentagon : diskSeries 5 false = pentagonParameter (tree 4))
    (separator : ∀ N : ℕ, count 5 N false = ∑ k ∈ range (N+1),
      pentagonCount k * fillings (2*k+3) (N-k)) :
    (∀ n : ℕ, 1 ≤ n → (pentagonCount n : ℚ) = closedForm n) ∧
    (∀ n : ℕ, 1 ≤ n → (pentagonCount (n+1) : ℚ) = recurrenceFactor n * pentagonCount n) := by
  have iden := series_of_separator separator
  rw [triangle, pentagon] at iden
  simpa only [diskSeries, coeff_mk, pentagonCount] using
    formula_of_tutte_series (diskSeries 5 true) iden

end A341920.DiskCount
