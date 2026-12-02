import Mathlib

/-! Concrete natural-number definitions for the two sequences in the original
MathOverflow question 434911.  Both definitions use well-founded recursion on
their natural-number input.  Their defining equations have no assumptions
beyond positivity where the original even equations require it. -/

namespace MO434911

/-- The number of trailing zeroes of a positive binary integer.  The value at
zero is fixed to zero, since no recurrence at zero is needed. -/
def trailingZeros (n : ℕ) : ℕ :=
  if hn : n = 0 then 0
  else if n % 2 = 0 then trailingZeros (n / 2) + 1 else 0
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega)

theorem trailingZeros_zero : trailingZeros 0 = 0 := by
  rw [trailingZeros]
  simp

theorem trailingZeros_odd (v : ℕ) : trailingZeros (2 * v + 1) = 0 := by
  rw [trailingZeros]
  simp

theorem trailingZeros_even (v : ℕ) (hv : 0 < v) :
    trailingZeros (2 * v) = trailingZeros v + 1 := by
  rw [trailingZeros]
  have hn : 2 * v ≠ 0 := by omega
  simp [hn]

/-- A329369, defined by its original binary recurrence. -/
def sequence (n : ℕ) : ℕ :=
  if _hn : n = 0 then 1
  else if n % 2 = 1 then sequence (n / 2)
  else sequence (n / 2) + sequence (n / 2 - 2 ^ trailingZeros (n / 2)) +
    sequence (n - 2 ^ trailingZeros (n / 2))
termination_by n
decreasing_by
  all_goals
    have hpos : 0 < n := Nat.pos_of_ne_zero _hn
    have hhalf : n / 2 < n := Nat.div_lt_self hpos (by omega)
    have hpow : 0 < 2 ^ trailingZeros (n / 2) := by positivity
    omega

theorem sequence_zero : sequence 0 = 1 := by
  rw [sequence]
  simp

theorem sequence_odd (v : ℕ) : sequence (2 * v + 1) = sequence v := by
  rw [sequence]
  have hm : (2 * v + 1) % 2 = 1 := by omega
  have hd : (2 * v + 1) / 2 = v := by omega
  simp [hm, hd]

theorem sequence_even (v : ℕ) (hv : 0 < v) :
    sequence (2 * v) = sequence v + sequence (v - 2 ^ trailingZeros v) +
      sequence (2 * v - 2 ^ trailingZeros v) := by
  rw [sequence]
  have hn : 2 * v ≠ 0 := by omega
  simp [hn]

end MO434911
