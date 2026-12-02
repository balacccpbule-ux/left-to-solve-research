import ComplexBridge
import Sign

/-! The differential and algebraic identities for the Cayley model at an imaginary argument. -/
noncomputable section
namespace A331404.CayleyIdentities
open PowerSeries

abbrev liftQ := PowerSeries.map (algebraMap ℚ ℂ)
abbrev J : PowerSeries ℂ := C Complex.I

lemma J_sq : J ^ 2 = -1 := by
  change (C Complex.I : PowerSeries ℂ) ^ 2 = -1
  rw [← map_pow, Complex.I_sq, map_neg, map_one]

lemma reflect_J : rescale (-1 : ℂ) J = J := by
  ext n
  cases n <;> simp [J, coeff_rescale, coeff_C]

lemma lift_derivative (r : PowerSeries ℚ) :
    liftQ (derivative ℚ r) = derivative ℂ (liftQ r) := by
  ext n
  simp [coeff_map, coeff_derivative]

lemma lift_reflect (r : PowerSeries ℚ) :
    rescale (-1 : ℂ) (liftQ r) = liftQ (rescale (-1 : ℚ) r) := by
  ext n
  simp [coeff_map, coeff_rescale]

lemma primitive_of_derivative (U V : PowerSeries ℂ)
    (hd : derivative ℂ U = J * V) (hz : constantCoeff U = 1) :
    U = 1 + J * ComplexBridge.primitive V := by
  ext n
  cases n with
  | zero =>
    simpa [coeff_zero_eq_constantCoeff_apply, ComplexBridge.primitive] using hz
  | succ k =>
    have h := congrArg (coeff k) hd
    rw [coeff_derivative, coeff_C_mul] at h
    rw [map_add, coeff_one, if_neg (Nat.succ_ne_zero k), zero_add, coeff_C_mul,
        ComplexBridge.primitive, coeff_succ_X_mul, coeff_mk]
    have hk : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    field_simp [hk]
    linear_combination h

/-- Rational model, before taking real and imaginary coefficients. -/
theorem model_identification (r : PowerSeries ℚ)
    (hz : coeff 0 r = 0)
    (href : rescale (-1 : ℚ) r = -r)
    (hode : 2 * (1 - 3 * r ^ 2) * derivative ℚ r = (1 + r ^ 2) ^ 2) :
    liftQ (Sign.evenModel r) + J * liftQ (Sign.oddModel r) =
      ComplexBridge.turn Series.actualEGF := by
  let s := liftQ r
  let k : PowerSeries ℂ := 1 - 3*s^2
  let d : PowerSeries ℂ := 1 - J*s
  let e : PowerSeries ℂ := 1 + J*s
  let D := liftQ (Sign.denominatorInverse r)
  let V := liftQ (Sign.evenModel r) + J * liftQ (Sign.oddModel r)
  let U := e * d⁻¹
  change V = ComplexBridge.turn Series.actualEGF
  have hr0 : constantCoeff r = 0 := by
    simpa only [coeff_zero_eq_constantCoeff_apply] using hz
  have hs0 : constantCoeff s = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, show s = liftQ r from rfl, coeff_map, hz, map_zero]
  have hd0 : constantCoeff d = 1 := by simp [d, map_sub, map_mul, hs0]
  have hdn : d ≠ 0 := by intro h; rw [h, map_zero] at hd0; exact zero_ne_one hd0
  have hk0 : constantCoeff k = 1 := by simp [k, map_sub, map_mul, map_pow, hs0]
  have hkn : k ≠ 0 := by intro h; rw [h, map_zero] at hk0; exact zero_ne_one hk0
  have hUd : U*d = e := by
    have h := PowerSeries.mul_inv_cancel d (hd0 ▸ one_ne_zero)
    calc
      U*d = e*(d*d⁻¹) := by dsimp [U]; ring
      _ = e := by rw [h, mul_one]
  have hU0 : constantCoeff U = 1 := by
    simp [U, e, map_add, map_mul, hs0, constantCoeff_inv, hd0]
  have hD : D*k = 1 := by
    have h := PowerSeries.mul_inv_cancel (1 - 3*r^2) (by simp [map_sub, map_mul, map_pow, hr0])
    have hm := congrArg liftQ h
    simpa only [map_mul, map_sub, map_one, map_ofNat, map_pow, D, k, s,
      Sign.denominatorInverse, mul_comm] using hm
  have hV : V*k = e^2 := by
    have h : V = ((1 - s^2) + J*(2*s))*D := by
      dsimp [V, Sign.evenModel, Sign.oddModel]
      simp only [map_mul, map_sub, map_one, map_pow]
      have htwo : liftQ (C (2 : ℚ)) = (2 : PowerSeries ℂ) := by
        simp only [liftQ, map_ofNat]
      rw [htwo]
      change (1-s^2)*D + J*(2*(s*D)) = _
      ring
    rw [h, mul_assoc, hD, mul_one]
    dsimp [e]
    linear_combination -s^2 * J_sq
  have hrefS : rescale (-1 : ℂ) s = -s := by
    rw [show s = liftQ r from rfl, lift_reflect r, href, map_neg]
  have hrefk : rescale (-1 : ℂ) k = k := by simp [k, map_sub, map_mul, map_pow, map_ofNat, hrefS]
  have hrefe : rescale (-1 : ℂ) e = d := by simp [e, d, map_mul, reflect_J, hrefS, sub_eq_add_neg]
  have hVm : rescale (-1 : ℂ) V * k = d^2 := by
    have h := congrArg (rescale (-1 : ℂ)) hV
    simpa only [map_mul, map_pow, hrefk, hrefe] using h
  have hdiffer : 2*k*derivative ℂ s = (1+s^2)^2 := by
    have h := congrArg liftQ hode
    simpa only [map_mul, map_sub, map_add, map_pow, map_one, map_ofNat, lift_derivative, k, s] using h
  have hde : d*e = 1+s^2 := by
    dsimp [d,e]
    linear_combination -s^2 * J_sq
  have hd' : derivative ℂ d = -(J*derivative ℂ s) := by
    simp [d, J, Derivation.leibniz, smul_eq_mul]
  have he' : derivative ℂ e = J*derivative ℂ s := by
    simp [e, J, Derivation.leibniz, smul_eq_mul]
  have hder := congrArg (derivative ℂ) hUd
  rw [Derivation.leibniz, hd', he', smul_eq_mul, smul_eq_mul] at hder
  have hsum : d+e = 2 := by dsimp [d,e]; ring
  have hder2 : derivative ℂ U * d^2 = 2*J*derivative ℂ s := by
    linear_combination d*hder + (J*derivative ℂ s)*hUd + (J*derivative ℂ s)*hsum
  have hderU : derivative ℂ U = J*V := by
    apply mul_right_cancel₀ hkn
    apply mul_right_cancel₀ (pow_ne_zero 2 hdn)
    calc
      derivative ℂ U*k*d^2 = (derivative ℂ U*d^2)*k := by ring
      _ = J*(1+s^2)^2 := by rw [hder2, ← hdiffer]; ring
      _ = J*(V*k)*d^2 := by rw [hV, ← hde]; ring
      _ = J*V*k*d^2 := by ring
  have hprim := primitive_of_derivative U V hderU hU0
  apply ComplexBridge.identify
  change V = 1 + rescale (-1 : ℂ) V * (J * ComplexBridge.primitive V)
  rw [show J * ComplexBridge.primitive V = U - 1 by rw [hprim]; ring]
  apply mul_right_cancel₀ hkn
  apply mul_right_cancel₀ hdn
  calc
    V*k*d = e^2*d := by rw [hV]
    _ = k*d + d^2*(e-d) := by
      dsimp [k,d,e]
      linear_combination 3*s^2*(1-J*s)*J_sq
    _ = (1 + rescale (-1 : ℂ) V * (U-1))*k*d := by
      rw [← hVm, ← hUd]
      ring

end A331404.CayleyIdentities
end

#print axioms A331404.CayleyIdentities.model_identification
