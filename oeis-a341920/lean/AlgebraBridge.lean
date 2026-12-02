import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic

/-!
Polynomial algebra used in the Tutte substitution for A341920.
These identities hold in every commutative ring, including a formal power
series ring. The enumerative generating functions and their substitution
identity enter only through the explicit premises of core_of_tutte.
-/

namespace A341920.AlgebraBridge

variable {R : Type*} [CommRing R]

def triangleParameter (u : R) : R := (1-u)*(1+u)^2

def pentagonParameter (u : R) : R := u*(1-5*u^2)*(1+u)^6

def coreParameter (t : R) : R := t+2*t^2-4*t^3

theorem triangle_numerator (n : R) :
    (3*n+2)*(3*n+3)-2*(n-1)*(3*n+3)-3*(n-1)*(n-2)=6*(4*n+1) := by
  ring

theorem pentagon_numerator (n : R) :
    (3*n+7)*(3*n+8)*(3*n+9)+7*(n-1)*(3*n+8)*(3*n+9) -
      15*(n-1)*(n-2)*(3*n+9)-45*(n-1)*(n-2)*(n-3)=60*n*(13*n+9) := by
  ring

theorem closed_numerator (n : R) :
    (n+1)*(2*n+3)+2*(n-1)*(2*n+3)-6*(n-1)*(n-2)=5*(5*n-3) := by
  ring

/-- The parameter change t=u/(1-u), expressed without division. -/
theorem parameter_equation (u t : R) (relation : (1-u)*t=u) :
    u*(1-u)^2*(1+t)^3=t := by
  linear_combination
    (u*(1-u)*t^2+u*(3-2*u)*t-(1-u)^2)*relation

theorem core_polynomial_identity (u t : R) (relation : (1-u)*t=u) :
    (1-u)^3*coreParameter t=u*(1-5*u^2) := by
  unfold coreParameter
  linear_combination
    (-4*(1-u)^2*t^2+2*(1-u)*(1-3*u)*t+1-5*u^2)*relation

/-- The explicit triangle and pentagon parameters satisfy the simple-core
substitution with the proposed core polynomial. -/
theorem substitution_identity (u t : R) (relation : (1-u)*t=u) :
    triangleParameter u^3*coreParameter t=pentagonParameter u := by
  calc
    triangleParameter u^3*coreParameter t =
        (1+u)^6*((1-u)^3*coreParameter t) := by unfold triangleParameter; ring
    _ = (1+u)^6*(u*(1-5*u^2)) := by rw [core_polynomial_identity u t relation]
    _ = pentagonParameter u := by unfold pentagonParameter; ring

/-- After x=y*g², the quartic parameter becomes the ternary-tree equation. -/
theorem variable_substitution (y u t : R)
    (quartic : y*(1+u)^4=u) (relation : (1-u)*t=u) :
    (y*triangleParameter u^2)*(1+t)^3=t := by
  have changeVariable : y*triangleParameter u^2=u*(1-u)^2 := by
    unfold triangleParameter
    linear_combination (1-u)^2*quartic
  rw [changeVariable]
  exact parameter_equation u t relation

/-- Tutte's enumerative substitution is an explicit premise, and the
nonzero prefactor is the only cancellation assumption. -/
theorem core_of_tutte [IsDomain R] (u t core : R)
    (relation : (1-u)*t=u) (nonzero : triangleParameter u≠0)
    (tutte : pentagonParameter u=triangleParameter u^3*core) :
    core=coreParameter t := by
  apply mul_left_cancel₀ (pow_ne_zero 3 nonzero)
  calc
    triangleParameter u^3*core=pentagonParameter u := tutte.symm
    _ = triangleParameter u^3*coreParameter t := (substitution_identity u t relation).symm

private theorem ternary_difference (x a b : R)
    (ha : a=x*(1+a)^3) (hb : b=x*(1+b)^3) :
    (1-x*((1+a)^2+(1+a)*(1+b)+(1+b)^2))*(a-b)=0 := by
  linear_combination ha-hb

theorem triangle_parameter_nonzero (u : PowerSeries ℚ) (hu : u.constantCoeff=0) :
    triangleParameter u≠0 := by
  intro zero
  have h := congrArg (PowerSeries.constantCoeff (R:=ℚ)) zero
  simp [triangleParameter,hu] at h

/-- A zero-constant inner series makes the ternary fixed-point equation
unique. This proves uniqueness independently of its Lagrange coefficients. -/
theorem ternary_root_unique (x a b : PowerSeries ℚ) (hx : x.constantCoeff=0)
    (ha : a=x*(1+a)^3) (hb : b=x*(1+b)^3) : a=b := by
  have nonzero : 1-x*((1+a)^2+(1+a)*(1+b)+(1+b)^2)≠0 := by
    intro zero
    have h := congrArg (PowerSeries.constantCoeff (R:=ℚ)) zero
    simp [hx] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp (ternary_difference x a b ha hb)).resolve_left nonzero)

/-- A change of formal variable with unit linear coefficient can be cancelled. -/
theorem subst_injective (x : PowerSeries ℚ) (hx0 : x.constantCoeff=0)
    (hx1 : IsUnit (PowerSeries.coeff 1 x)) :
    Function.Injective (PowerSeries.subst (R:=ℚ) x : PowerSeries ℚ→PowerSeries ℚ) := by
  intro f g equality
  have hx := PowerSeries.HasSubst.of_constantCoeff_zero' hx0
  have hi := PowerSeries.HasSubst.substInvOfIsUnit x hx1
  have inverse : PowerSeries.subst (x.substInvOfIsUnit hx1) x=PowerSeries.X :=
    PowerSeries.subst_substInvOfIsUnit_right x hx0 hx1
  have h := congrArg (PowerSeries.subst (x.substInvOfIsUnit hx1)) equality
  simpa only [PowerSeries.subst_comp_subst_apply hx hi,inverse,PowerSeries.X_subst] using h

/-- Formal generating-function recovery. The quartic and ternary parameter
equations, the parameter relation, and Tutte's independently established
counting substitution are explicit inputs. The conclusion identifies the
original core series, after cancelling the invertible change of variable. -/
theorem generating_function_of_tutte (u t T actualCore : PowerSeries ℚ)
    (quartic : u=PowerSeries.X*(1+u)^4)
    (relation : (1-u)*t=u)
    (ternary : T=PowerSeries.X*(1+T)^3)
    (tutte : pentagonParameter u=triangleParameter u^3*
      (PowerSeries.subst (PowerSeries.X*triangleParameter u^2) actualCore)) :
    actualCore=coreParameter T := by
  have hu0 : u.constantCoeff=0 := by
    have h := congrArg (PowerSeries.constantCoeff (R:=ℚ)) quartic
    simpa using h
  let x : PowerSeries ℚ := PowerSeries.X*triangleParameter u^2
  have hx0 : x.constantCoeff=0 := by simp [x]
  have hg0 : (triangleParameter u).constantCoeff=1 := by simp [triangleParameter,hu0]
  have hx1value : PowerSeries.coeff 1 x=1 := by
    dsimp [x]
    rw [PowerSeries.coeff_succ_X_mul 0,PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [hg0]
  have hx1 : IsUnit (PowerSeries.coeff 1 x) := by rw [hx1value]; exact isUnit_one
  have hx := PowerSeries.HasSubst.of_constantCoeff_zero' hx0
  have derived : t=x*(1+t)^3 :=
    (variable_substitution PowerSeries.X u t quartic.symm relation).symm
  have substituted : PowerSeries.subst x T=x*(1+PowerSeries.subst x T)^3 := by
    have h := congrArg (PowerSeries.substAlgHom (R:=ℚ) hx) ternary
    simpa only [map_mul,map_pow,map_add,map_one,PowerSeries.substAlgHom_X,
      PowerSeries.coe_substAlgHom] using h
  have ht := ternary_root_unique x (PowerSeries.subst x T) t hx0 substituted derived
  have ht' : (PowerSeries.substAlgHom (R:=ℚ) hx) T=t := by
    rw [PowerSeries.coe_substAlgHom hx]
    exact ht
  have core : PowerSeries.subst x actualCore=coreParameter t :=
    core_of_tutte u t (PowerSeries.subst x actualCore) relation
      (triangle_parameter_nonzero u hu0) tutte
  have two : (PowerSeries.substAlgHom (R:=ℚ) hx) (2 : PowerSeries ℚ)=2 := by
    simp only [show (2 : PowerSeries ℚ)=(1 : PowerSeries ℚ)+1 by ring,map_add,map_one]
  have four : (PowerSeries.substAlgHom (R:=ℚ) hx) (4 : PowerSeries ℚ)=4 := by
    simp only [show (4 : PowerSeries ℚ)=(2 : PowerSeries ℚ)*2 by ring,map_mul,two]
  have mapped : PowerSeries.subst x (coreParameter T)=coreParameter t := by
    rw [← PowerSeries.coe_substAlgHom hx]
    simp [coreParameter,ht',two,four]
  exact subst_injective x hx0 hx1 (core.trans mapped.symm)

end A341920.AlgebraBridge
