import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-! The logarithmic terms in the singular expansion of OEIS A265233.
At index m+j+1 the factorial quotient is an exact coefficient. -/
namespace A265233.Transfer

open PowerSeries

noncomputable def negLogOneSub : PowerSeries ℚ :=
  mk fun n => 1 / (n : ℚ)

theorem log_transfer (j m : ℕ) :
    coeff (m+j+1) (negLogOneSub * (1-X)^j) =
      (-1 : ℚ)^j * j.factorial * m.factorial / (m+j+1).factorial := by
  induction j generalizing m with
  | zero =>
    simp only [Nat.add_zero, pow_zero, mul_one, one_mul, Nat.factorial_zero,
      Nat.cast_one, negLogOneSub, coeff_mk]
    rw [Nat.factorial_succ]
    push_cast
    have h : (m.factorial : ℚ) ≠ 0 := by positivity
    field_simp
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, mul_sub, mul_one, map_sub]
    rw [show m + (j+1) + 1 = (m+j+1)+1 by omega, coeff_succ_mul_X]
    rw [show m+j+1+1 = (m+1)+j+1 by omega, ih (m+1), ih m]
    rw [show m+1+j+1 = (m+j+1)+1 by omega]
    rw [Nat.factorial_succ (m+j+1), Nat.factorial_succ m, Nat.factorial_succ j, pow_succ]
    push_cast
    have h : ((m+j+1).factorial : ℚ) ≠ 0 := by positivity
    have h' : (m : ℚ) + j + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

#print axioms log_transfer
end A265233.Transfer
