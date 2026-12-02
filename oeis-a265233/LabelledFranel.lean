import ColumnCount
import ConstantTerm
import FranelRecurrence

namespace A265233

/-- For every width, Jin's binomial transform counts the *labelled* arrays. -/
theorem labelled_franel (n : ℕ) :
    (ColumnCount.arrayCount n : ℚ) = binomialFranel n := by
  rw [ColumnCount.arrayCount_eq_constantTerm]
  exact ConstantTerm.constantTerm_columnPolynomial_pow n

#print axioms labelled_franel
end A265233
