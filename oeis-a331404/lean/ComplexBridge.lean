import SeriesBridge

/-! Identify a complex series evaluated at the imaginary argument with the
EGF of the integer recurrence. The primitive is normalized to vanish at zero. -/

noncomputable section
namespace A331404.ComplexBridge
open PowerSeries

def primitive (V : PowerSeries ℂ) : PowerSeries ℂ :=
  X * mk (fun k => coeff k V / (k + 1 : ℂ))

def turn : PowerSeries ℚ →+* PowerSeries ℂ :=
  (rescale Complex.I).comp (PowerSeries.map (algebraMap ℚ ℂ))

lemma coeff_turn (A : PowerSeries ℚ) (n : ℕ) :
    coeff n (turn A) = Complex.I ^ n * ((coeff n A : ℚ) : ℂ) := by
  simp [turn, coeff_rescale, coeff_map]

lemma turn_primitive (A : PowerSeries ℚ) :
    turn (Series.primitive A) = C Complex.I * primitive (turn A) := by
  ext n
  cases n with
  | zero =>
      simp only [coeff_turn, Series.coeff_primitive_zero, Rat.cast_zero, mul_zero,
        coeff_C_mul, primitive, coeff_zero_X_mul]
  | succ k =>
      rw [coeff_turn, Series.coeff_primitive_succ, coeff_C_mul, primitive,
        coeff_succ_X_mul, coeff_mk, coeff_turn, pow_succ]
      push_cast
      ring

lemma turn_reflect (A : PowerSeries ℚ) :
    turn (rescale (-1 : ℚ) A) = rescale (-1 : ℂ) (turn A) := by
  ext n
  rw [coeff_turn, coeff_rescale, coeff_rescale, coeff_turn]
  push_cast
  ring

def Equation (V : PowerSeries ℂ) : Prop :=
  V = 1 + rescale (-1 : ℂ) V * (C Complex.I * primitive V)

theorem rotated_actual : Equation (turn Series.actualEGF) := by
  have h := congrArg turn Series.actualEGF_functional_equation
  simpa only [map_add, map_one, map_mul, turn_reflect, turn_primitive, Equation] using h

private lemma equation_coeff (V : PowerSeries ℂ) (h : Equation V) :
    coeff 0 V = 1 ∧ ∀ n : ℕ, coeff (n+1) V =
      ∑ k ∈ Finset.range (n+1), (coeff k V / (k+1 : ℂ)) *
          (Complex.I * ((-1 : ℂ)^(n-k) * coeff (n-k) V)) := by
  have hp : rescale (-1 : ℂ) V * (C Complex.I * primitive V) =
      X * (mk (fun k => coeff k V / (k+1 : ℂ)) * (C Complex.I * rescale (-1 : ℂ) V)) := by
    unfold primitive
    ring
  have hv : V = 1 + rescale (-1 : ℂ) V * (C Complex.I * primitive V) := h
  constructor
  · simpa only [map_add, coeff_zero_one, hp, coeff_zero_X_mul, add_zero] using congrArg (coeff 0) hv
  · intro n
    have hs := congrArg (coeff (n+1)) hv
    rw [map_add, coeff_one, if_neg (Nat.succ_ne_zero n), zero_add, hp, coeff_succ_X_mul,
      coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hs
    simpa only [coeff_mk, coeff_C_mul, coeff_rescale] using hs

theorem rotated_unique (V W : PowerSeries ℂ) (hv : Equation V) (hw : Equation W) : V = W := by
  obtain ⟨vz, vs⟩ := equation_coeff V hv
  obtain ⟨wz, ws⟩ := equation_coeff W hw
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact vz.trans wz.symm
    | succ k =>
      rw [vs, ws]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [ih j hj', ih (k-j) (by omega)]

theorem identify (V : PowerSeries ℂ) (hv : Equation V) :
    V = rescale Complex.I (PowerSeries.map (algebraMap ℚ ℂ) Series.actualEGF) :=
  rotated_unique _ _ hv rotated_actual

end A331404.ComplexBridge
end

#print axioms A331404.ComplexBridge.identify
