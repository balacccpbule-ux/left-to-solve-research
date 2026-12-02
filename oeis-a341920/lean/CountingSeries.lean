import TreeCoefficients
import AlgebraBridge
import Coefficients

/-! From a parameterized Tutte identity to enumerated coefficients.
The input series is arbitrary. The fixed-point series and coefficient
identities used to recover it are constructed here. -/

namespace A341920.Tree
open PowerSeries AlgebraBridge

/-- Reversion of X/(1+X)^d constructs the zero-constant branch. -/
theorem exists_tree (d : ℕ) : ∃ T : PowerSeries ℚ, T = X*(1+T)^d := by
  let V : PowerSeries ℚ := (1+X)^d
  have hv : V.constantCoeff = 1 := by simp [V]
  let P := X * V.invOfUnit 1
  have hp0 : P.constantCoeff = 0 := by simp [P]
  have hp1 : coeff 1 P = 1 := by
    rw [show P = X * V.invOfUnit 1 from rfl, coeff_succ_X_mul 0,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_invOfUnit]
    rfl
  have unit : IsUnit (coeff 1 P) := hp1 ▸ isUnit_one
  let T := P.substInvOfIsUnit unit
  have inner : HasSubst T := HasSubst.substInvOfIsUnit P unit
  let sub := substAlgHom (R:=ℚ) inner
  have hp : sub P = X := by
    rw [show sub P = subst T P from congrFun (coe_substAlgHom inner) P]
    exact P.subst_substInvOfIsUnit_right hp0 unit
  have hx : sub X = T := substAlgHom_X inner
  have eqn : P * V = X := by
    rw [show P = X * V.invOfUnit 1 from rfl, mul_assoc, invOfUnit_mul V 1 hv, mul_one]
  refine ⟨T, ?_⟩
  have mapped := congrArg sub eqn
  rw [map_mul, hp, hx] at mapped
  simpa only [V, map_pow, map_add, map_one, hx] using mapped.symm

noncomputable def tree (d : ℕ) : PowerSeries ℚ := (exists_tree d).choose

theorem tree_eq (d : ℕ) : tree d = X*(1+tree d)^d := (exists_tree d).choose_spec

/-- Extract the core polynomial's coefficients at every positive degree. -/
theorem coeff_core (T : PowerSeries ℚ) (ht : T = X*(1+T)^3) (n : ℕ) (hn : 1 ≤ n) :
    coeff n (coreParameter T) = lagrangeCoefficient n := by
  have h (k : ℕ) : (n : ℚ)*coeff n (T^k) = k*shiftedChoose (3*n) n k :=
    coeff_tree_pow 3 (by decide) T ht n k hn
  have a := h 1
  have b := h 2
  have c := h 3
  simp only [pow_one, Nat.cast_one, one_mul] at a
  norm_num only [Nat.cast_ofNat] at b c
  have nz : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  apply (eq_div_iff nz).mpr
  rw [coreParameter, map_sub, map_add, ← Nat.cast_ofNat (R:=PowerSeries ℚ) (n:=2),
    ← Nat.cast_ofNat (R:=PowerSeries ℚ) (n:=4), ← nsmul_eq_mul, ← nsmul_eq_mul,
    map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
  norm_num only [Nat.cast_ofNat]
  linear_combination a + 2*b - 4*c

/-- The only premise is the parameterized enumerative identity, with fixed,
constructed series. Both conclusions concern coefficients of the input F. -/
theorem formula_of_tutte_series (F : PowerSeries ℚ)
    (h : pentagonParameter (tree 4) = triangleParameter (tree 4)^3 *
      subst (X * triangleParameter (tree 4)^2) F) :
    (∀ n : ℕ, 1 ≤ n → coeff n F = closedForm n) ∧
    (∀ n : ℕ, 1 ≤ n → coeff (n+1) F = recurrenceFactor n * coeff n F) := by
  let u := tree 4
  have hu : u.constantCoeff = 0 := by
    simpa [u] using congrArg (constantCoeff (R:=ℚ)) (tree_eq 4)
  let V := 1-u
  have hv : V.constantCoeff = 1 := by simp [V, hu]
  let t := V.invOfUnit 1 * u
  have relation : (1-u)*t = u := by
    change V*(V.invOfUnit 1*u) = u
    rw [← mul_assoc, mul_invOfUnit V 1 hv, one_mul]
  have recover := generating_function_of_tutte u t (tree 3) F (tree_eq 4)
    relation (tree_eq 3) h
  apply formula_and_recurrence_of_lagrange (fun n => coeff n F)
  intro n hn
  rw [recover]
  exact coeff_core (tree 3) (tree_eq 3) n hn

end A341920.Tree
