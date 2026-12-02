import Mathlib

/-!
An exact coefficient bridge for the literal recurrence of OEIS A331404.
The formal primitive has zero constant coefficient.
-/

noncomputable section

namespace A331404.Series

open PowerSeries

def primitive (A : PowerSeries ℚ) : PowerSeries ℚ :=
  X * mk (fun n => coeff n A / (n + 1 : ℚ))

def scaledCoeff (A : PowerSeries ℚ) (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * coeff n A

def Recurrence (a : ℕ → ℚ) : Prop :=
  a 0 = 1 ∧ ∀ n : ℕ,
    a (n + 1) = ∑ k ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ (n - k) * ((n + 1).choose (k + 1) : ℚ) * a k * a (n - k)

lemma coeff_primitive_zero (A : PowerSeries ℚ) : coeff 0 (primitive A) = 0 := by
  simp [primitive]

lemma coeff_primitive_succ (A : PowerSeries ℚ) (n : ℕ) :
    coeff (n + 1) (primitive A) = coeff n A / (n + 1 : ℚ) := by
  simp only [primitive, coeff_succ_X_mul, coeff_mk]

lemma derivative_primitive (A : PowerSeries ℚ) : derivative ℚ (primitive A) = A := by
  ext n
  rw [coeff_derivative, coeff_primitive_succ]
  have hn : (n + 1 : ℚ) ≠ 0 := by positivity
  exact div_mul_cancel₀ _ hn

lemma product_primitive (A : PowerSeries ℚ) :
    rescale (-1 : ℚ) A * primitive A =
      X * (mk (fun n => coeff n A / (n + 1 : ℚ)) * rescale (-1 : ℚ) A) := by
  unfold primitive
  ring

lemma functional_equation_coefficients (A : PowerSeries ℚ)
    (hA : A = 1 + rescale (-1 : ℚ) A * primitive A) :
    coeff 0 A = 1 ∧ ∀ n : ℕ,
      coeff (n + 1) A = ∑ k ∈ Finset.range (n + 1),
        (coeff k A / (k + 1 : ℚ)) * ((-1 : ℚ) ^ (n - k) * coeff (n - k) A) := by
  constructor
  · have h := congrArg (coeff 0) hA
    simpa only [map_add, coeff_zero_one, product_primitive, coeff_zero_X_mul, add_zero] using h
  · intro n
    have h := congrArg (coeff (n + 1)) hA
    rw [map_add, coeff_one, if_neg (Nat.succ_ne_zero n), zero_add,
      product_primitive, coeff_succ_X_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simpa only [coeff_mk, coeff_rescale] using h

lemma factorial_choose_factor (n k : ℕ) (hk : k ≤ n) :
    ((n + 1).factorial : ℚ) / (k + 1 : ℚ) =
      ((n + 1).choose (k + 1) : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.add_le_add_right hk 1)
  rw [Nat.add_sub_add_right] at h
  have hcast : ((n + 1).choose (k + 1) : ℚ) * ((k + 1).factorial : ℚ) *
      ((n - k).factorial : ℚ) = ((n + 1).factorial : ℚ) := by exact_mod_cast h
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  apply (div_eq_iff (by positivity : (k + 1 : ℚ) ≠ 0)).2
  nlinarith [hcast]

theorem functional_equation_implies_recurrence (A : PowerSeries ℚ)
    (hA : A = 1 + rescale (-1 : ℚ) A * primitive A) : Recurrence (scaledCoeff A) := by
  obtain ⟨hzero, hnext⟩ := functional_equation_coefficients A hA
  constructor
  · simp [scaledCoeff, hzero]
  · intro n
    unfold scaledCoeff
    rw [hnext, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hfact := factorial_choose_factor n k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    calc
      _ = (((n + 1).factorial : ℚ) / (k + 1 : ℚ)) * coeff k A *
          ((-1 : ℚ) ^ (n - k) * coeff (n - k) A) := by ring
      _ = _ := by rw [hfact]; ring

theorem recurrence_implies_functional_equation (A : PowerSeries ℚ)
    (hA : Recurrence (scaledCoeff A)) : A = 1 + rescale (-1 : ℚ) A * primitive A := by
  ext n
  cases n with
  | zero =>
    have hzero := hA.1
    simpa only [scaledCoeff, Nat.factorial_zero, Nat.cast_one, one_mul,
      map_add, coeff_zero_one, product_primitive, coeff_zero_X_mul, add_zero] using hzero
  | succ n =>
    apply mul_left_cancel₀ (show ((n + 1).factorial : ℚ) ≠ 0 by
      exact_mod_cast Nat.factorial_ne_zero (n + 1))
    rw [map_add, coeff_one, if_neg (Nat.succ_ne_zero n), zero_add,
      product_primitive, coeff_succ_X_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    have hnext := hA.2 n
    unfold scaledCoeff at hnext
    rw [hnext]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [coeff_mk, coeff_rescale]
    have hfact := factorial_choose_factor n k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    calc
      _ = (((n + 1).factorial : ℚ) / (k + 1 : ℚ)) * coeff k A *
          ((-1 : ℚ) ^ (n - k) * coeff (n - k) A) := by rw [hfact]; ring
      _ = _ := by ring

theorem functional_equation_iff_recurrence (A : PowerSeries ℚ) :
    A = 1 + rescale (-1 : ℚ) A * primitive A ↔ Recurrence (scaledCoeff A) :=
  ⟨functional_equation_implies_recurrence A, recurrence_implies_functional_equation A⟩

/-- The original OEIS integer terms, with no analytic or sign assumptions. -/
def integerTerm : ℕ → ℤ
  | 0 => 1
  | n + 1 => ∑ k : Fin (n + 1),
      (-1 : ℤ) ^ (n - k.val) * ((n + 1).choose (k.val + 1) : ℤ) *
        integerTerm k.val * integerTerm (n - k.val)
termination_by n => n
decreasing_by all_goals omega

lemma integerTerm_succ (n : ℕ) :
    integerTerm (n + 1) = ∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ (n - k) * ((n + 1).choose (k + 1) : ℤ) *
        integerTerm k * integerTerm (n - k) := by
  rw [integerTerm]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    (-1 : ℤ) ^ (n - k) * ((n + 1).choose (k + 1) : ℤ) *
      integerTerm k * integerTerm (n - k)) (n + 1)

lemma integerTerm_cast_recurrence : Recurrence (fun n => (integerTerm n : ℚ)) := by
  constructor
  · norm_num [integerTerm]
  · intro n
    change (integerTerm (n + 1) : ℚ) = _
    rw [integerTerm_succ, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]

/-- Every original integer term is odd. -/
theorem integerTerm_mod_two (n : ℕ) : (integerTerm n : ZMod 2) = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => norm_num [integerTerm]
    | succ n =>
      rw [integerTerm_succ, Int.cast_sum]
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
      have hneg : (-1 : ZMod 2) = 1 := by decide
      simp only [hneg, one_pow, one_mul]
      calc
        _ = ∑ k ∈ Finset.range (n + 1), ((n + 1).choose (k + 1) : ZMod 2) := by
          apply Finset.sum_congr rfl
          intro k hk
          have hk' : k < n + 1 := Finset.mem_range.mp hk
          rw [ih k hk', ih (n - k) (by omega), mul_one, mul_one]
        _ = 1 := by
          have hs := congrArg (fun j : ℕ => (j : ZMod 2)) (Nat.sum_range_choose (n + 1))
          rw [Finset.sum_range_succ'] at hs
          norm_num [Nat.cast_sum, Nat.cast_add, Nat.cast_pow, pow_succ] at hs
          have htwo : (2 : ZMod 2) = 0 := by decide
          rw [htwo, mul_zero] at hs
          have hone : (1 : ZMod 2) + 1 = 0 := by decide
          exact add_right_cancel (hs.trans hone.symm)

theorem integerTerm_ne_zero (n : ℕ) : integerTerm n ≠ 0 := by
  intro hzero
  have h := integerTerm_mod_two n
  rw [hzero, Int.cast_zero] at h
  exact zero_ne_one h

theorem recurrence_unique (a b : ℕ → ℚ) (ha : Recurrence a) (hb : Recurrence b) : a = b := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ha.1.trans hb.1.symm
    | succ n =>
      rw [ha.2, hb.2]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k < n + 1 := Finset.mem_range.mp hk
      rw [ih k hk', ih (n - k) (by omega)]

theorem functional_equation_unique (A B : PowerSeries ℚ)
    (hA : A = 1 + rescale (-1 : ℚ) A * primitive A)
    (hB : B = 1 + rescale (-1 : ℚ) B * primitive B) : A = B := by
  have h := recurrence_unique (scaledCoeff A) (scaledCoeff B)
    (functional_equation_implies_recurrence A hA)
    (functional_equation_implies_recurrence B hB)
  ext n
  have hn := congrFun h n
  exact mul_left_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n) hn

/-- Any proposed coefficient model satisfying the equation has the original integer terms. -/
theorem scaledCoeff_eq_integerTerm (A : PowerSeries ℚ)
    (hA : A = 1 + rescale (-1 : ℚ) A * primitive A) (n : ℕ) :
    scaledCoeff A n = (integerTerm n : ℚ) := by
  exact congrFun (recurrence_unique _ _ (functional_equation_implies_recurrence A hA)
    integerTerm_cast_recurrence) n

def actualEGF : PowerSeries ℚ := mk (fun n => (integerTerm n : ℚ) / (n.factorial : ℚ))

lemma scaledCoeff_actualEGF : scaledCoeff actualEGF = fun n => (integerTerm n : ℚ) := by
  funext n
  simp only [scaledCoeff, actualEGF, coeff_mk]
  have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  exact mul_div_cancel₀ _ hn

/-- The true OEIS EGF is the unique formal solution of the integral equation. -/
theorem actualEGF_functional_equation :
    actualEGF = 1 + rescale (-1 : ℚ) actualEGF * primitive actualEGF := by
  apply recurrence_implies_functional_equation
  rw [scaledCoeff_actualEGF]
  exact integerTerm_cast_recurrence

end A331404.Series

#print axioms A331404.Series.functional_equation_implies_recurrence
#print axioms A331404.Series.functional_equation_unique
#print axioms A331404.Series.scaledCoeff_eq_integerTerm
#print axioms A331404.Series.actualEGF_functional_equation
#print axioms A331404.Series.integerTerm_mod_two
