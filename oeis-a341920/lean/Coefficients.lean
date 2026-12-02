import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
The coefficient calculation for OEIS A341920.

The input is the three-binomial expression supplied by Lagrange inversion
for T+2T²-4T³, where T=X(1+T)³. The triangulation enumeration and that
Lagrange-inversion bridge are explicit hypotheses of the final transfer
theorem below. This file proves the subsequent closed form and recurrence.
-/

namespace A341920

/-- A binomial with a potentially negative lower index, interpreted as zero. -/
def shiftedChoose (top n shift : ℕ) : ℚ :=
  if shift ≤ n then (top.choose (n-shift) : ℚ) else 0

/-- The three coefficients obtained from Lagrange inversion. -/
def lagrangeCoefficient (n : ℕ) : ℚ :=
  (shiftedChoose (3*n) n 1 + 4*shiftedChoose (3*n) n 2 -
    12*shiftedChoose (3*n) n 3) / (n : ℚ)

def closedForm (n : ℕ) : ℚ :=
  5*(5*(n : ℚ)-3)*(Nat.choose (3*n) n : ℚ) /
    (((n : ℚ)+1)*(2*(n : ℚ)+1)*(2*(n : ℚ)+3))

def recurrenceFactor (n : ℕ) : ℚ :=
  3*(3*(n : ℚ)+1)*(3*(n : ℚ)+2)*(5*(n : ℚ)+2) /
    (2*((n : ℚ)+2)*(2*(n : ℚ)+5)*(5*(n : ℚ)-3))

private theorem choose_lower_identity (N k : ℕ) :
    (Nat.choose N (k+1) : ℚ)*(k+1 : ℕ) =
      (Nat.choose N k : ℚ)*(N-k : ℕ) := by
  exact_mod_cast Nat.choose_succ_right_eq N k

/-- All positive indices, including the two lower-index boundary cases. -/
theorem lagrange_closed (n : ℕ) (hn : 1≤n) :
    lagrangeCoefficient n=closedForm n := by
  by_cases h1 : n=1
  · subst n
    norm_num [lagrangeCoefficient,shiftedChoose,closedForm,Nat.choose]
  by_cases h2 : n=2
  · subst n
    norm_num [lagrangeCoefficient,shiftedChoose,closedForm,Nat.choose]
  have hn3 : 3≤n := by omega
  have e1 := choose_lower_identity (3*n) (n-1)
  have e2 := choose_lower_identity (3*n) (n-2)
  have e3 := choose_lower_identity (3*n) (n-3)
  rw [show n-1+1=n by omega,show 3*n-(n-1)=2*n+1 by omega] at e1
  rw [show n-2+1=n-1 by omega,show 3*n-(n-2)=2*n+2 by omega] at e2
  rw [show n-3+1=n-2 by omega,show 3*n-(n-3)=2*n+3 by omega] at e3
  push_cast at e1 e2 e3
  rw [Nat.cast_sub (by omega : 1≤n)] at e2
  rw [Nat.cast_sub (by omega : 2≤n)] at e3
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at e2 e3
  have nzero : (n : ℚ)≠0 := by exact_mod_cast (by omega : n≠0)
  have denom : ((n : ℚ)+1)*(2*(n : ℚ)+1)*(2*(n : ℚ)+3)≠0 := by positivity
  simp only [lagrangeCoefficient,shiftedChoose,if_pos hn,if_pos (by omega : 2≤n),
    if_pos hn3,closedForm]
  apply (div_eq_div_iff nzero denom).mpr
  linear_combination -(5*(5*(n : ℚ)-3))*e1 -
    (2*(2*(n : ℚ)+1)*(9-(n : ℚ)))*e2 +
    (12*((n : ℚ)+1)*(2*(n : ℚ)+1))*e3

private theorem choose_next (n : ℕ) :
    (Nat.choose (3*(n+1)) (n+1) : ℚ) =
      3*(3*(n : ℚ)+1)*(3*(n : ℚ)+2)*(Nat.choose (3*n) n : ℚ) /
        (2*((n : ℚ)+1)*(2*(n : ℚ)+1)) := by
  have e1 : (3*(n : ℚ)+1)*(Nat.choose (3*n) n : ℚ) =
      (Nat.choose (3*n+1) (n+1) : ℚ)*((n : ℚ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (3*n) n
  have e2raw := Nat.choose_mul_succ_eq (3*n+1) (n+1)
  have e3raw := Nat.choose_mul_succ_eq (3*n+2) (n+1)
  rw [show 3*n+1+1=3*n+2 by omega,show 3*n+1+1-(n+1)=2*n+1 by omega] at e2raw
  rw [show 3*n+2+1=3*n+3 by omega,show 3*n+2+1-(n+1)=2*n+2 by omega] at e3raw
  have e2 : (Nat.choose (3*n+1) (n+1) : ℚ)*(3*(n : ℚ)+2) =
      (Nat.choose (3*n+2) (n+1) : ℚ)*(2*(n : ℚ)+1) := by exact_mod_cast e2raw
  have e3 : (Nat.choose (3*n+2) (n+1) : ℚ)*(3*(n : ℚ)+3) =
      (Nat.choose (3*n+3) (n+1) : ℚ)*(2*(n : ℚ)+2) := by exact_mod_cast e3raw
  have nz : (n : ℚ)+1≠0 := by positivity
  have last : 3*(Nat.choose (3*n+2) (n+1) : ℚ) =
      2*(Nat.choose (3*n+3) (n+1) : ℚ) := by
    apply mul_left_cancel₀ nz
    linear_combination e3
  have scaled : 2*((n : ℚ)+1)*(2*(n : ℚ)+1)*
      (Nat.choose (3*n+3) (n+1) : ℚ) =
      3*(3*(n : ℚ)+1)*(3*(n : ℚ)+2)*(Nat.choose (3*n) n : ℚ) := by
    linear_combination -((n : ℚ)+1)*(2*(n : ℚ)+1)*last -
      3*((n : ℚ)+1)*e2 - 3*(3*(n : ℚ)+2)*e1
  rw [show 3*(n+1)=3*n+3 by omega]
  apply (eq_div_iff (by positivity : 2*((n : ℚ)+1)*(2*(n : ℚ)+1)≠0)).mpr
  linear_combination scaled

theorem closed_recurrence (n : ℕ) (hn : 1≤n) :
    closedForm (n+1)=recurrenceFactor n*closedForm n := by
  have hnq : (1 : ℚ)≤n := by exact_mod_cast hn
  have h1 : (n : ℚ)+1≠0 := by positivity
  have h2 : (n : ℚ)+2≠0 := by positivity
  have h3 : 2*(n : ℚ)+1≠0 := by positivity
  have h4 : 2*(n : ℚ)+3≠0 := by positivity
  have h5 : 5*(n : ℚ)-3≠0 := by linarith
  have h6 : 2*(n : ℚ)+5≠0 := by positivity
  unfold closedForm recurrenceFactor
  rw [choose_next n]
  push_cast
  field_simp [h1,h2,h3,h4,h5,h6]
  ring

theorem lagrange_recurrence (n : ℕ) (hn : 1≤n) :
    lagrangeCoefficient (n+1)=recurrenceFactor n*lagrangeCoefficient n := by
  rw [lagrange_closed (n+1) (by omega),lagrange_closed n hn,closed_recurrence n hn]

/-- The counting/Lagrange bridge is stated as an explicit premise. -/
theorem formula_and_recurrence_of_lagrange (a : ℕ→ℚ)
    (input : ∀ n : ℕ, 1≤n → a n=lagrangeCoefficient n) :
    (∀ n : ℕ, 1≤n → a n=closedForm n) ∧
    (∀ n : ℕ, 1≤n → a (n+1)=recurrenceFactor n*a n) := by
  constructor
  · intro n hn
    rw [input n hn,lagrange_closed n hn]
  · intro n hn
    rw [input (n+1) (by omega),input n hn,lagrange_recurrence n hn]

end A341920
