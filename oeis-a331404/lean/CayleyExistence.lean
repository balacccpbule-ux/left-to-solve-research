import Sign
import SeriesBridge

/-!
An unconditional rational formal solution of the Cayley-transform equation.
It is constructed by compositional inversion of an explicit formal primitive.
-/

noncomputable section

namespace A331404.Cayley

open PowerSeries

def inverseDensity : PowerSeries ℚ :=
  2 * (1 - 3 * X ^ 2) * ((1 + X ^ 2 : PowerSeries ℚ)⁻¹) ^ 2

def inverseCoordinate : PowerSeries ℚ := Series.primitive inverseDensity

lemma inverseCoordinate_zero : constantCoeff inverseCoordinate = 0 := by
  simpa only [inverseCoordinate, coeff_zero_eq_constantCoeff_apply] using
    Series.coeff_primitive_zero inverseDensity

lemma inverseCoordinate_one : coeff 1 inverseCoordinate = 2 := by
  have h := Series.coeff_primitive_succ inverseDensity 0
  simpa [inverseCoordinate, inverseDensity, coeff_zero_eq_constantCoeff_apply,
    map_mul, map_sub, map_add, map_pow, constantCoeff_inv, map_ofNat] using h

theorem linearCoefficientUnit : IsUnit (coeff 1 inverseCoordinate) := by
  rw [inverseCoordinate_one]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

def r : PowerSeries ℚ := inverseCoordinate.substInvOfIsUnit linearCoefficientUnit

lemma r_zero : coeff 0 r = 0 := by
  simp [r, coeff_zero_eq_constantCoeff_apply]

lemma r_constant : constantCoeff r = 0 := by
  simpa only [coeff_zero_eq_constantCoeff_apply] using r_zero

lemma r_hasSubst : HasSubst r := HasSubst.of_constantCoeff_zero' r_constant

lemma inverseCoordinate_hasSubst : HasSubst inverseCoordinate :=
  HasSubst.of_constantCoeff_zero' inverseCoordinate_zero

lemma inverseCoordinate_subst_r : inverseCoordinate.subst r = X := by
  exact subst_substInvOfIsUnit_right inverseCoordinate inverseCoordinate_zero linearCoefficientUnit

lemma r_subst_inverseCoordinate : r.subst inverseCoordinate = X := by
  exact subst_substInvOfIsUnit_left inverseCoordinate inverseCoordinate_zero linearCoefficientUnit

lemma derivative_inverseCoordinate : derivative ℚ inverseCoordinate = inverseDensity :=
  Series.derivative_primitive inverseDensity

theorem r_polynomial_ode :
    2 * (1 - 3 * r ^ 2) * derivative ℚ r = (1 + r ^ 2) ^ 2 := by
  let P : PowerSeries ℚ := 1 + X ^ 2
  let H : PowerSeries ℚ := P⁻¹.subst r
  have hP : constantCoeff P ≠ 0 := by simp [P, map_add, map_pow]
  have hcancel := PowerSeries.mul_inv_cancel P hP
  have hsubst : (1 + r ^ 2) * H = 1 := by
    have h := congrArg (substAlgHom r_hasSubst) hcancel
    simpa only [H, ← coe_substAlgHom r_hasSubst, map_mul, map_one, P, map_add,
      map_pow, substAlgHom_X] using h
  have hchain := congrArg (derivative ℚ) inverseCoordinate_subst_r
  rw [derivative_subst r_hasSubst, derivative_inverseCoordinate, derivative_X] at hchain
  have hdensity : inverseDensity.subst r = 2 * (1 - 3 * r ^ 2) * H ^ 2 := by
    simp only [inverseDensity, H, P, ← coe_substAlgHom r_hasSubst, map_mul,
      map_sub, map_pow, map_one, map_ofNat, substAlgHom_X]
  rw [hdensity] at hchain
  have hsquare : (1 + r ^ 2) ^ 2 * H ^ 2 = 1 := by
    rw [← mul_pow, hsubst, one_pow]
  calc
    2 * (1 - 3 * r ^ 2) * derivative ℚ r =
        (2 * (1 - 3 * r ^ 2) * derivative ℚ r) * ((1 + r ^ 2) ^ 2 * H ^ 2) := by
          rw [hsquare, mul_one]
    _ = (2 * (1 - 3 * r ^ 2) * H ^ 2 * derivative ℚ r) * (1 + r ^ 2) ^ 2 := by ring
    _ = (1 + r ^ 2) ^ 2 := by rw [hchain, one_mul]

theorem r_ode : Sign.CayleyODE r :=
  Sign.cayley_ode_of_polynomial_equation r r_polynomial_ode

theorem r_coeff_nonnegative (n : ℕ) : 0 ≤ coeff n r :=
  Sign.cayley_coeff_nonnegative r r_zero r_ode n

theorem r_odd_coefficient_positive (m : ℕ) : 0 < coeff (2 * m + 1) r :=
  Sign.cayley_odd_coefficient_positive r r_zero r_ode m

theorem evenModel_positive (m : ℕ) : 0 < coeff (2 * m) (Sign.evenModel r) :=
  Sign.evenModel_even_coefficient_positive r r_zero r_ode m

theorem oddModel_positive (m : ℕ) : 0 < coeff (2 * m + 1) (Sign.oddModel r) :=
  Sign.oddModel_odd_coefficient_positive r r_zero r_ode m

end A331404.Cayley

#print axioms A331404.Cayley.r_ode
#print axioms A331404.Cayley.evenModel_positive
#print axioms A331404.Cayley.oddModel_positive
