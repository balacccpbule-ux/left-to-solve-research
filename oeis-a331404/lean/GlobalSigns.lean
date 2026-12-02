import CayleyExistence
import CayleyIdentities
import Reflection

/-! The exact sign pattern for the integer recurrence, at every index. -/
noncomputable section
namespace A331404.GlobalSigns
open PowerSeries

private abbrev E := Sign.evenModel Cayley.r
private abbrev O := Sign.oddModel Cayley.r

private theorem coefficient_match (n : ℕ) :
    ((coeff n E : ℚ) : ℂ) + Complex.I * ((coeff n O : ℚ) : ℂ) =
      Complex.I^n * ((coeff n Series.actualEGF : ℚ) : ℂ) := by
  have href := Reflection.odd_of_ode Cayley.r Cayley.r_zero Cayley.r_polynomial_ode
  have h := CayleyIdentities.model_identification Cayley.r Cayley.r_zero href Cayley.r_polynomial_ode
  have hc := congrArg (coeff n) h
  simpa [coeff_C_mul, coeff_map, ComplexBridge.coeff_turn,
    E, O, CayleyIdentities.liftQ, CayleyIdentities.J] using hc

private theorem sign_transport (n m : ℕ)
    (hp : 0 < (-1 : ℚ)^m * coeff n Series.actualEGF) :
    0 < (-1 : ℤ)^m * Series.integerTerm n := by
  have he := congrFun Series.scaledCoeff_actualEGF n
  change (n.factorial : ℚ) * coeff n Series.actualEGF = (Series.integerTerm n : ℚ) at he
  have h : 0 < (-1 : ℚ)^m * (Series.integerTerm n : ℚ) := by
    rw [← he, mul_left_comm]
    exact mul_pos (by exact_mod_cast Nat.factorial_pos n) hp
  exact_mod_cast h

theorem even_index (m : ℕ) : 0 < (-1 : ℤ)^m * Series.integerTerm (2*m) := by
  have h := coefficient_match (2*m)
  rw [pow_mul, Complex.I_sq] at h
  let c : ℚ := (-1 : ℚ)^m * coeff (2*m) Series.actualEGF
  have hc : (((coeff (2*m) E : ℚ) : ℂ) + Complex.I * ((coeff (2*m) O : ℚ) : ℂ)) = (c : ℂ) := by
    push_cast [c]
    exact h
  have hreal := congrArg Complex.re hc
  have he : coeff (2*m) E = c := by
    apply Rat.cast_injective (α := ℝ)
    simpa [Complex.mul_re] using hreal
  have hp := Cayley.evenModel_positive m
  change 0 < coeff (2*m) E at hp
  rw [he] at hp
  exact sign_transport _ _ hp

theorem odd_index (m : ℕ) : 0 < (-1 : ℤ)^m * Series.integerTerm (2*m+1) := by
  have h := coefficient_match (2*m+1)
  rw [pow_succ, pow_mul, Complex.I_sq] at h
  let c : ℚ := (-1 : ℚ)^m * coeff (2*m+1) Series.actualEGF
  have hc : (((coeff (2*m+1) E : ℚ) : ℂ) + Complex.I * ((coeff (2*m+1) O : ℚ) : ℂ)) =
      Complex.I * (c : ℂ) := by
    rw [h]
    push_cast [c]
    ring
  have him := congrArg Complex.im hc
  have ho : coeff (2*m+1) O = c := by
    apply Rat.cast_injective (α := ℝ)
    simpa [Complex.mul_im] using him
  have hp := Cayley.oddModel_positive m
  change 0 < coeff (2*m+1) O at hp
  rw [ho] at hp
  exact sign_transport _ _ hp

theorem sign_at (n : ℕ) : 0 < (-1 : ℤ)^(n/2) * Series.integerTerm n := by
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · have he : n = 2*(n/2) := by omega
    calc
      0 < (-1 : ℤ)^(n/2) * Series.integerTerm (2*(n/2)) := even_index _
      _ = _ := by rw [← he]
  · have ho : n = 2*(n/2)+1 := by omega
    calc
      0 < (-1 : ℤ)^(n/2) * Series.integerTerm (2*(n/2)+1) := odd_index _
      _ = _ := by rw [← ho]

end A331404.GlobalSigns
end

#print axioms A331404.GlobalSigns.sign_at
