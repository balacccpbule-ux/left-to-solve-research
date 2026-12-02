import LabelledFranel
import RowMajor

namespace A265233
open OMA.S_oeis_a265233

/-- The explicit finite sum from Jin's Theorem 1, with the canonical row-major count. -/
theorem canonical_franel (n : ℕ) (hn : 0 < n) :
    6 * (a n : ℚ) = binomialFranel n := by
  have h : ColumnCount.arrayCount n = 6 * a n := by
    rw [← RawArray.labelled_card_eq, RowMajor.rawLabelled_card_eq_six_mul_a n hn]
  calc
    6 * (a n : ℚ) = (ColumnCount.arrayCount n : ℚ) := by exact_mod_cast h.symm
    _ = binomialFranel n := labelled_franel n

/-- The empty array and the first positive widths fix the recurrence uniquely. -/
theorem canonical_initial : a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 7 ∧ a 3 = 56 := by
  have h1 := canonical_franel 1 (by decide)
  have h2 := canonical_franel 2 (by decide)
  have h3 := canonical_franel 3 (by decide)
  rw [binomialFranel_initial.2.1] at h1
  rw [binomialFranel_initial.2.2] at h2
  have b3 : binomialFranel 3 = 336 := by decide +kernel
  rw [b3] at h3
  refine ⟨RowMajor.a_zero, ?_, ?_, ?_⟩
  · exact_mod_cast (show (a 1 : ℚ) = 1 by linarith)
  · exact_mod_cast (show (a 2 : ℚ) = 7 by linarith)
  · exact_mod_cast (show (a 3 : ℚ) = 56 by linarith)

/-- Mathar's recurrence with the corrected starting index, for the original array predicate. -/
theorem mathar_corrected (n : ℕ) (hn : 4 ≤ n) :
    (n : ℤ)^2 * a n + (-19*(n : ℤ)^2 + 19*n - 6) * a (n-1) +
    96*((n : ℤ)-1)^2 * a (n-2) - 144*((n : ℤ)-1)*((n : ℤ)-2)*a (n-3) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n-4, by omega⟩
  have h := binomialFranel_recurrence (m+1)
  rw [← canonical_franel (m+4) (by omega), ← canonical_franel (m+3) (by omega),
    ← canonical_franel (m+2) (by omega), ← canonical_franel (m+1) (by omega)] at h
  have hrat : (((m+4 : ℕ) : ℚ))^2 * a (m+4) +
      (-19*((m+4 : ℕ) : ℚ)^2 + 19*(m+4 : ℕ)-6)*a (m+3) +
      96*(((m+4 : ℕ) : ℚ)-1)^2*a (m+2) -
      144*(((m+4 : ℕ) : ℚ)-1)*(((m+4 : ℕ) : ℚ)-2)*a (m+1) = 0 := by
    push_cast at h ⊢
    linear_combination h / 6
  exact_mod_cast hrat

#print axioms canonical_initial
#print axioms canonical_franel
#print axioms mathar_corrected
end A265233
