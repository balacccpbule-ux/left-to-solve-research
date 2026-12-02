import Mathlib

/-!
Low-order obstruction to the inverse-function conjecture attached to OEIS A331404.
The analytic theorem concerns a real germ. Restricting a complex analytic inverse
to the real axis gives this obstruction as well.
-/

open Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false

namespace A331404

noncomputable section

def g (x : ℝ) : ℝ := x - x⁻¹ - Real.log x

def gPrime (x : ℝ) : ℝ := 1 + (x⁻¹) ^ 2 - x⁻¹

lemma hasDerivAt_g (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt g (gPrime x) x := by
  convert ((hasDerivAt_id x).sub (hasDerivAt_inv hx)).sub
    (Real.hasDerivAt_log hx) using 1 <;>
    first | rfl | simp [gPrime, inv_pow, sub_neg_eq_add]

lemma hasDerivAt_gPrime_one : HasDerivAt gPrime (-1) 1 := by
  have hi := hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
  convert ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).add (hi.pow 2)).sub hi using 1 <;>
    first | rfl | norm_num

/-- The derivatives `1` and `-1` are incompatible with the inverse germ. -/
theorem inverse_germ_obstruction
    (f : ℝ → ℝ) (hvalue : f 0 = 1)
    (hfirst : HasDerivAt f 1 0)
    (hsecond : HasDerivAt (deriv f) (-1) 0)
    (hdiff : ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ f x)
    (hinverse : (fun x => g (f x)) =ᶠ[𝓝 0] fun x => x) : False := by
  have hnonzero : ∀ᶠ x in 𝓝 0, f x ≠ 0 := by
    have hc := hfirst.continuousAt
    exact hc.eventually (by simpa [hvalue] using (eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0)))
  have hproduct :
      (fun x => gPrime (f x) * deriv f x) =ᶠ[𝓝 0] fun _ => (1 : ℝ) := by
    filter_upwards [hdiff, hnonzero, hinverse.deriv] with x hdx hnx heq
    have hd := ((hasDerivAt_g (f x) hnx).comp x hdx.hasDerivAt).deriv
    simpa only [deriv_id''] using hd.symm.trans heq
  have hgp : HasDerivAt (fun x => gPrime (f x)) (-1) 0 := by
    have hg : HasDerivAt gPrime (-1) (f 0) := by
      simpa [hvalue] using hasDerivAt_gPrime_one
    convert hg.comp 0 hfirst using 1 <;> first | rfl | norm_num
  have hp := hgp.mul hsecond
  have hp' : HasDerivAt (fun x => gPrime (f x) * deriv f x) (-2) 0 := by
    convert hp using 1 <;> first | rfl | norm_num [hvalue, gPrime, hfirst.deriv]
  have hz := hp'.congr_of_eventuallyEq hproduct.symm
  have : (-2 : ℝ) = 0 := hz.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  norm_num at this

/-- The shifted OEIS recurrence uses indices `k + 1`, for `0 ≤ k ≤ n`. -/
def Recurrence (a : ℕ → ℤ) : Prop :=
  a 0 = 1 ∧ ∀ n : ℕ,
    a (n + 1) = ∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ (n - k) * ((n + 1).choose (k + 1) : ℤ) * a k * a (n - k)

lemma first_two_coefficients (a : ℕ → ℤ) (ha : Recurrence a) :
    a 1 = 1 ∧ a 2 = -1 := by
  rcases ha with ⟨hzero, hrec⟩
  have hone := hrec 0
  norm_num [Finset.sum_range_succ, hzero] at hone
  have htwo := hrec 1
  norm_num [Finset.sum_range_succ, hzero, hone] at htwo
  exact ⟨hone, htwo⟩

theorem recurrence_excludes_inverse_germ
    (a : ℕ → ℤ) (ha : Recurrence a)
    (f : ℝ → ℝ) (hvalue : f 0 = (a 0 : ℝ))
    (hfirst : HasDerivAt f (a 1 : ℝ) 0)
    (hsecond : HasDerivAt (deriv f) (a 2 : ℝ) 0)
    (hdiff : ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ f x) :
    ¬ ((fun x => g (f x)) =ᶠ[𝓝 0] fun x => x) := by
  have hc := first_two_coefficients a ha
  simp only [ha.1, Int.cast_one] at hvalue
  simp only [hc.1, Int.cast_one] at hfirst
  simp only [hc.2, Int.cast_neg, Int.cast_one] at hsecond
  exact inverse_germ_obstruction f hvalue hfirst hsecond hdiff

end
end A331404

#print axioms A331404.recurrence_excludes_inverse_germ
