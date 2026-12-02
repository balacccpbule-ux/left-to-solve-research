import Sign

/-! The reflected Cayley solution has nonnegative coefficients as well.
Consequently the even coefficients have both signs and must vanish. -/
noncomputable section
namespace A331404.Reflection
open PowerSeries

lemma derivative_reflected (r : PowerSeries ℚ) :
    derivative ℚ (-(rescale (-1 : ℚ) r)) = rescale (-1 : ℚ) (derivative ℚ r) := by
  ext n
  simp only [coeff_derivative, map_neg, coeff_rescale, pow_succ]
  ring

theorem odd_of_ode (r : PowerSeries ℚ) (hz : coeff 0 r = 0)
    (h : 2 * (1 - 3*r^2) * derivative ℚ r = (1+r^2)^2) :
    rescale (-1 : ℚ) r = -r := by
  let q := -(rescale (-1 : ℚ) r)
  have hq : 2 * (1 - 3*q^2) * derivative ℚ q = (1+q^2)^2 := by
    have h' := congrArg (rescale (-1 : ℚ)) h
    dsimp only [q]
    rw [derivative_reflected, neg_sq]
    simpa only [map_mul, map_sub, map_add, map_pow, map_ofNat, map_one] using h'
  have hqz : coeff 0 q = 0 := by simp only [q, map_neg, coeff_rescale, hz, mul_zero, neg_zero]
  have hrpos := Sign.cayley_coeff_nonnegative r hz (Sign.cayley_ode_of_polynomial_equation r h)
  have hqpos := Sign.cayley_coeff_nonnegative q hqz (Sign.cayley_ode_of_polynomial_equation q hq)
  ext n
  rw [coeff_rescale, map_neg]
  rcases Nat.even_or_odd n with hEven | hOdd
  · have he : (-1 : ℚ)^n = 1 := hEven.neg_one_pow
    have hn := hqpos n
    simp only [q, map_neg, coeff_rescale, he, one_mul] at hn
    rw [he, one_mul]
    linarith [hrpos n]
  · have ho : (-1 : ℚ)^n = -1 := hOdd.neg_one_pow
    rw [ho, neg_one_mul]

end A331404.Reflection
end

#print axioms A331404.Reflection.odd_of_ode
