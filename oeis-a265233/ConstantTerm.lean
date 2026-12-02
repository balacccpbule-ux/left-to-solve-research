import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic
/-!
# A constant-term identity for OEIS A265233

The group algebra on ℤ × ℤ represents Laurent polynomials in two variables.
Its seven-term column polynomial is
`P = 6 + x + x⁻¹ + y + y⁻¹ + x/y + y/x`.
The identity below holds for every natural n, including n = 0:

`CT(P^n) = Σ j, choose(n,j) 4^(n-j) Σ k, choose(j,k)^3`.

The proof is unconditional: it expands
`P = 4 + (1+x)(1+1/y)(1+y/x)` and extracts the diagonal of
three binomial expansions. It formalizes the algebraic identity; the
interpretation as balanced arrays is supplied separately by ColumnCount.lean.
The mathematical Franel-transform formula is already in Juntao Jin,
Journal of Integer Sequences 29 (2026), Article 26.5.3.
-/
namespace A265233.ConstantTerm
open Finset
abbrev Laurent := AddMonoidAlgebra ℚ (ℤ × ℤ)
noncomputable def monomial (z : ℤ × ℤ) : Laurent := AddMonoidAlgebra.single z 1
noncomputable def columnPolynomial : Laurent :=
 AddMonoidAlgebra.single (0,0) 6 + AddMonoidAlgebra.single (1,0) 1 +
 AddMonoidAlgebra.single (-1,0) 1 + AddMonoidAlgebra.single (0,1) 1 +
 AddMonoidAlgebra.single (0,-1) 1 + AddMonoidAlgebra.single (1,-1) 1 +
 AddMonoidAlgebra.single (-1,1) 1
noncomputable def factor : Laurent :=
 (1+monomial (1,0))*(1+monomial (0,-1))*(1+monomial (-1,1))
/-- A Laurent binomial expansion with explicit exponents. -/
lemma monomial_binomial (z : ℤ × ℤ) (n : ℕ) :
 (1+monomial z)^n = ∑ k ∈ range (n+1), AddMonoidAlgebra.single (k • z) (n.choose k : ℚ) := by
 rw [add_comm, add_pow]
 simp [monomial, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.natCast_def,
  AddMonoidAlgebra.single_mul_single]
/-- Expansion of the three binomials before coefficient extraction. -/
lemma factor_pow (n : ℕ) : factor^n =
 ∑ k ∈ range (n+1), ∑ j ∈ range (n+1), ∑ i ∈ range (n+1),
  AddMonoidAlgebra.single ((i:ℤ)-k,(k:ℤ)-j)
   ((n.choose i:ℚ)*(n.choose j:ℚ)*(n.choose k:ℚ)) := by
 simp [factor, mul_pow, monomial_binomial, sum_mul, mul_sum,
  AddMonoidAlgebra.single_mul_single, Prod.smul_mk, sub_eq_add_neg, add_comm]
/-- The factorization behind the weighted Franel transform. -/
lemma columnPolynomial_factor : columnPolynomial = factor + 4 := by
 simp [columnPolynomial, factor, monomial, mul_add, add_mul,
  AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
 rw [show AddMonoidAlgebra.single ((0,0):ℤ×ℤ) (6:ℚ) = (6:Laurent) by rfl,
     show AddMonoidAlgebra.single ((0,0):ℤ×ℤ) (1:ℚ) = (1:Laurent) by rfl]
 change _ = 1 + _ + _ + (_ + _ + (_ + 1)) + 4
 ring
/-- The exponent equations force all three binomial indices to coincide. -/
lemma constantTerm_factor_pow (n : ℕ) : (factor^n).coeff (0,0) =
 ∑ k ∈ range (n+1), (n.choose k : ℚ)^3 := by
 rw [factor_pow]
 simp only [AddMonoidAlgebra.coeff_sum, Finset.sum_apply', AddMonoidAlgebra.coeff_single,
  Finsupp.single_apply]
 apply sum_congr rfl
 intro k hk
 have hk' : k < n+1 := mem_range.mp hk
 have eqtest (i j : ℕ) : ((i:ℤ)-k,(k:ℤ)-j)=(0,0) ↔ i=k ∧ j=k := by
  simp only [Prod.mk.injEq, sub_eq_zero, Nat.cast_inj]
  omega
 simp only [eqtest]
 rw [sum_eq_single k]
 · simp [show k ≤ n by omega]
   ring
 · intro j hj hjk
   apply sum_eq_zero
   intro i hi
   simp [hjk]
 · simp [hk]
/-- The full constant-term identity, for every natural n. -/
theorem constantTerm_columnPolynomial_pow (n : ℕ) :
 (columnPolynomial^n).coeff (0,0) =
 ∑ j ∈ range (n+1), (n.choose j : ℚ)*4^(n-j)*
  ∑ k ∈ range (j+1), (j.choose k : ℚ)^3 := by
 rw [columnPolynomial_factor, add_pow]
 simp only [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
 apply sum_congr rfl
 intro j hj
 simp only [AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.ofNat_def,
  AddMonoidAlgebra.single_pow, smul_zero, AddMonoidAlgebra.coeff_mul_single_zero]
 rw [constantTerm_factor_pow]
 ring
#print axioms constantTerm_columnPolynomial_pow
end A265233.ConstantTerm




