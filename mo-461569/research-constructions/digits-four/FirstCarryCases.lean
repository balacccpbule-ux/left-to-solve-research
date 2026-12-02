import Mathlib.Tactic

namespace DecimalSquareFour

/-- Numerical exhaustion of the first carry for decimal root digits at most four.
The preceding digit mass and this column leave at least one later nonzero digit. -/
theorem first_carry_cases (low center column : ℕ)
    (h_low : 1 ≤ low) (h_center : center ≤ 4) (h_carry : 10 ≤ column)
    (h_bound : column ≤ center ^ 2 + 8 * low)
    (h_parity : column % 2 = center ^ 2 % 2)
    (h_mass : low ^ 2 + 2 * center * low + column % 10 ≤ 8) :
    (low = 1 ∧ center = 2 ∧ (column = 10 ∨ column = 12)) ∨
    (low = 1 ∧ center = 3 ∧ column = 11) ∨
    (low = 2 ∧ center = 0 ∧ (column = 10 ∨ column = 12 ∨ column = 14)) := by
  have h_two : low ≤ 2 := by nlinarith [Nat.zero_le (column % 10)]
  interval_cases low <;> interval_cases center <;> norm_num at * <;> omega

end DecimalSquareFour
