import Mathlib.Tactic

namespace SquareNineSignedFive

private def residue (z : ℤ) : ℕ := Int.toNat (z%9)

private def positiveResidue (z : ℤ) : ℕ :=
  if residue z=0 then 9 else residue z

/-- Minimum possible sum of decimal coefficient weights for the square
of A+B X-C X²+D X³+E X⁴, with all nine output coefficients nonnegative.
The constant, linear, middle, seventh and eighth coefficients are positive. -/
def lower (A B C D E : ℕ) : ℕ :=
  let a : ℤ := A
  let b : ℤ := B
  let c : ℤ := C
  let d : ℤ := D
  let e : ℤ := E
  positiveResidue (a*a) + positiveResidue (2*a*b) +
  residue (b*b-2*a*c) + residue (2*a*d-2*b*c) +
  positiveResidue (c*c+2*a*e+2*b*d) +
  residue (2*b*e-2*c*d) + residue (d*d-2*c*e) +
  positiveResidue (2*d*e) + positiveResidue (e*e)

set_option maxHeartbeats 0 in
theorem complete_table : ∀ b c d : Fin 9,
    10≤lower 1 b.val c.val d.val 1 ∧
    16≤lower 1 b.val c.val d.val 2 ∧
    18≤lower 1 b.val c.val d.val 7 ∧
    16≤lower 2 b.val c.val d.val 1 ∧
    18≤lower 7 b.val c.val d.val 1 := by
  decide

end SquareNineSignedFive
