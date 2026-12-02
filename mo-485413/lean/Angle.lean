import Mathlib

/-!
Supporting angle and conjugate-power lemmas for MathOverflow 485413.
These are general in the exponent; no numerical testing is used.
-/

namespace MO485413

open Real Set
open scoped ComplexConjugate

/-- Every angle in the first quadrant has the cubic parameter required by
the conjugate-root construction. -/
theorem cubic_parameter_of_angle {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < π / 2) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      2 * cos θ = 3 * sqrt c - sqrt c ^ 3 := by
  have hcos0 : 0 < cos θ :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ1⟩
  have hcos1 : cos θ < 1 := by
    have h := cos_lt_cos_of_nonneg_of_le_pi_div_two (x := 0) (y := θ)
      (by norm_num) hθ1.le hθ0
    simpa using h
  let f : ℝ → ℝ := fun u => (3 * u - u ^ 3) / 2
  have hf : ContinuousOn f (Icc 0 1) := by
    dsimp [f]
    fun_prop
  have hc : cos θ ∈ Ioo (f 0) (f 1) := by
    norm_num [f]
    exact ⟨hcos0, hcos1⟩
  obtain ⟨u, hu, heq⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1) hf hc
  refine ⟨u ^ 2, by nlinarith [sq_pos_of_pos hu.1], by nlinarith [hu.1, hu.2], ?_⟩
  rw [Real.sqrt_sq hu.1.le]
  dsimp [f] at heq
  linarith

/-- The angle construction is valid for every real exponent at least two. -/
theorem exists_negative_cosine_parameter_real (s : ℝ) (hs : 2 ≤ s) :
    ∃ c θ : ℝ, 0 < c ∧ c < 1 ∧ 0 < θ ∧ θ < π / 2 ∧
      2 * cos θ = 3 * sqrt c - sqrt c ^ 3 ∧ cos (s * θ) < 0 := by
  let θ : ℝ := π / (s + 1)
  have hden : 0 < s + 1 := by linarith
  have hθ0 : 0 < θ := div_pos pi_pos hden
  have hθ1 : θ < π / 2 := by
    dsimp [θ]
    apply (div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)).2
    nlinarith [pi_pos]
  obtain ⟨c, hc0, hc1, heq⟩ := cubic_parameter_of_angle hθ0 hθ1
  refine ⟨c, θ, hc0, hc1, hθ0, hθ1, heq, ?_⟩
  have hid : s * θ = π - θ := by
    dsimp [θ]
    field_simp
    ring
  rw [hid, cos_pi_sub]
  exact neg_neg_of_pos (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ1⟩)

/-- Natural-number version used for powers of the two conjugate roots. -/
theorem exists_negative_cosine_parameter (s : ℕ) (hs : 2 ≤ s) :
    ∃ c θ : ℝ, 0 < c ∧ c < 1 ∧ 0 < θ ∧ θ < π / 2 ∧
      2 * cos θ = 3 * sqrt c - sqrt c ^ 3 ∧ cos ((s : ℝ) * θ) < 0 :=
  exists_negative_cosine_parameter_real s (by exact_mod_cast hs)

/-- Exact real part of the power sum for a scaled conjugate pair. -/
theorem conjugate_power_sum_real_part (r θ : ℝ) (s : ℕ) :
    ((((r : ℂ) * Complex.exp (θ * Complex.I)) ^ s +
      (star ((r : ℂ) * Complex.exp (θ * Complex.I))) ^ s).re) =
        2 * r ^ s * cos ((s : ℝ) * θ) := by
  rw [← star_pow]
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re, mul_pow]
  rw [← Complex.exp_nat_mul]
  have hcast : (s : ℂ) * ((θ : ℂ) * Complex.I) =
      (((s : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hcast]
  simp only [← Complex.ofReal_pow, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]
  ring

/-- The sum itself is real, not merely its real part. -/
theorem conjugate_power_sum_eq (r θ : ℝ) (s : ℕ) :
    ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ s +
      (star ((r : ℂ) * Complex.exp (θ * Complex.I))) ^ s =
        ((2 * r ^ s * cos ((s : ℝ) * θ) : ℝ) : ℂ) := by
  apply Complex.ext
  · exact conjugate_power_sum_real_part r θ s
  · change ((((r : ℂ) * Complex.exp (θ * Complex.I)) ^ s +
      (star ((r : ℂ) * Complex.exp (θ * Complex.I))) ^ s).im) = 0
    rw [← star_pow]
    simp only [Complex.add_im, Complex.star_def, Complex.conj_im, add_neg_cancel]

/-- Strict negativity is preserved by every positive scaling of that pair. -/
theorem conjugate_power_sum_negative (r θ : ℝ) (s : ℕ)
    (hr : 0 < r) (hcos : cos ((s : ℝ) * θ) < 0) :
    ((((r : ℂ) * Complex.exp (θ * Complex.I)) ^ s +
      (star ((r : ℂ) * Complex.exp (θ * Complex.I))) ^ s).re) < 0 := by
  rw [conjugate_power_sum_real_part]
  exact mul_neg_of_pos_of_neg (by positivity) hcos

theorem scaled_conjugate_sum (r θ : ℝ) :
    (r : ℂ) * Complex.exp (θ * Complex.I) +
        star ((r : ℂ) * Complex.exp (θ * Complex.I)) =
      ((2 * r * cos θ : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im]
    ring
  · simp

theorem scaled_conjugate_product (r θ : ℝ) :
    ((r : ℂ) * Complex.exp (θ * Complex.I)) *
        star ((r : ℂ) * Complex.exp (θ * Complex.I)) = ((r ^ 2 : ℝ) : ℂ) := by
  have hnorm : Complex.normSq (Complex.exp (θ * Complex.I)) = 1 := by
    rw [Complex.normSq_apply]
    simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    nlinarith [sin_sq_add_cos_sq θ]
  rw [Complex.star_def, Complex.mul_conj, map_mul, Complex.normSq_ofReal, hnorm]
  push_cast
  ring

/-- The roots of the transfer recurrence are obtained by choosing radius
`c * sqrt c` (equivalently `c^(3/2)` for positive `c`). -/
theorem transfer_quadratic_root (c θ : ℝ) (hc : 0 ≤ c)
    (hθ : 2 * cos θ = 3 * sqrt c - sqrt c ^ 3) :
    let z : ℂ := (c * sqrt c : ℝ) * Complex.exp (θ * Complex.I)
    z ^ 2 - ((3 * c ^ 2 - c ^ 3 : ℝ) : ℂ) * z + ((c ^ 3 : ℝ) : ℂ) = 0 := by
  let z : ℂ := (c * sqrt c : ℝ) * Complex.exp (θ * Complex.I)
  have hsquare : (c * sqrt c) ^ 2 = c ^ 3 := by
    rw [mul_pow, sq_sqrt hc]
    ring
  have htrace : 2 * (c * sqrt c) * cos θ = 3 * c ^ 2 - c ^ 3 := by
    calc
      2 * (c * sqrt c) * cos θ = c * sqrt c * (2 * cos θ) := by ring
      _ = c * sqrt c * (3 * sqrt c - sqrt c ^ 3) := by rw [hθ]
      _ = c * (sqrt c ^ 2) * (3 - sqrt c ^ 2) := by ring
      _ = 3 * c ^ 2 - c ^ 3 := by rw [sq_sqrt hc]; ring
  have hsum : z + star z = ((3 * c ^ 2 - c ^ 3 : ℝ) : ℂ) := by
    simpa only [z, htrace] using scaled_conjugate_sum (c * sqrt c) θ
  have hprod : z * star z = ((c ^ 3 : ℝ) : ℂ) := by
    simpa only [z, hsquare] using scaled_conjugate_product (c * sqrt c) θ
  change z ^ 2 - ((3 * c ^ 2 - c ^ 3 : ℝ) : ℂ) * z + ((c ^ 3 : ℝ) : ℂ) = 0
  rw [← hsum, ← hprod]
  ring

/-- Every exponent at least two admits transfer-quadratic conjugate roots
whose power sum is strictly negative (as a real number). -/
theorem exists_negative_transfer_power_sum (s : ℕ) (hs : 2 ≤ s) :
    ∃ c θ : ℝ, 0 < c ∧ c < 1 ∧ 0 < θ ∧ θ < π / 2 ∧
      let z : ℂ := (c * sqrt c : ℝ) * Complex.exp (θ * Complex.I)
      (z ^ 2 - ((3 * c ^ 2 - c ^ 3 : ℝ) : ℂ) * z + ((c ^ 3 : ℝ) : ℂ) = 0) ∧
      (((star z) ^ 2 - ((3 * c ^ 2 - c ^ 3 : ℝ) : ℂ) * star z +
        ((c ^ 3 : ℝ) : ℂ) = 0)) ∧ (z ^ s + (star z) ^ s).re < 0 := by
  obtain ⟨c, θ, hc0, hc1, hθ0, hθ1, heq, hcos⟩ :=
    exists_negative_cosine_parameter s hs
  refine ⟨c, θ, hc0, hc1, hθ0, hθ1, ?_⟩
  dsimp only
  have hz := transfer_quadratic_root c θ hc0.le heq
  dsimp only at hz
  refine ⟨hz, ?_, conjugate_power_sum_negative (c * sqrt c) θ s
    (mul_pos hc0 (sqrt_pos.2 hc0)) hcos⟩
  simpa only [map_sub, map_add, map_pow, map_mul, Complex.conj_ofReal,
    map_zero, Complex.star_def] using congrArg conj hz

#print axioms cubic_parameter_of_angle
#print axioms exists_negative_cosine_parameter_real
#print axioms exists_negative_cosine_parameter
#print axioms conjugate_power_sum_real_part
#print axioms conjugate_power_sum_eq
#print axioms conjugate_power_sum_negative
#print axioms transfer_quadratic_root
#print axioms exists_negative_transfer_power_sum

end MO485413
