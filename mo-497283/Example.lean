import Corridors

namespace CorridorRooks
open Finset Polynomial

/-- The core-and-leaves formula at the parameters of the source figure. -/
theorem sample_polynomial :
    rookPolynomial 3 3 5 5 =
      1 + 39 * X + 573 * X^2 + 4036 * X^3 + 14325 * X^4 + 24375 * X^5 + 15625 * X^6 := by
  rw [rookPolynomial_eq]
  norm_num [Finset.sum_range_succ, Polynomial.C_eq_natCast]
  ring

#print axioms sample_polynomial
end CorridorRooks
