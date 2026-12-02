import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

/-! Coefficients of powers of the series T = X (1+T)^d.
The proof uses Pascal's identity and coefficient induction. -/

namespace A341920.Tree

open PowerSeries

private def forest (d : ℕ) : ℕ → ℕ → ℚ
  | 0, _ => 1
  | n+1, k => ((d*(n+1)+k).choose (n+1) : ℚ) -
      d * ((d*(n+1)+k-1).choose n : ℚ)

private theorem forest_empty (d n : ℕ) (hd : 0 < d) : forest d (n+1) 0 = 0 := by
  have hp : 0 < d*(n+1) := Nat.mul_pos hd (by omega)
  have h := Nat.add_one_mul_choose_eq (d*(n+1)-1) n
  rw [Nat.sub_add_cancel hp] at h
  have hq : (d : ℚ)*(n+1) * ((d*(n+1)-1).choose n : ℚ) =
      ((d*(n+1)).choose (n+1) : ℚ)*(n+1) := by exact_mod_cast h
  simp only [forest, Nat.add_zero]
  have hn : (n : ℚ)+1 ≠ 0 := by positivity
  apply mul_right_cancel₀ hn
  linear_combination -hq

private theorem forest_step (d n k : ℕ) (hd : 0 < d) :
    forest d (n+1) (k+1) = forest d (n+1) k + forest d n (k+d) := by
  cases n with
  | zero => simp [forest]
  | succ n =>
    let m := d*(n+2)+k
    have hm : 0 < m := by dsimp [m]; positivity
    have a : d*(n+2)+(k+1) = m+1 := by dsimp [m]; omega
    have b : d*(n+1)+(k+d) = m := by dsimp [m]; ring
    simp only [forest, a, b, Nat.add_sub_cancel]
    have p := Nat.choose_succ_succ' m (n+1)
    have q := Nat.choose_succ_succ' (m-1) n
    rw [Nat.sub_add_cancel hm] at q
    change (((m+1).choose (n+2) : ℕ) : ℚ) - d * (m.choose (n+1) : ℚ) = _
    rw [p]
    push_cast
    change _ = (m.choose (n+2) : ℚ) - d * ((m-1).choose (n+1) : ℚ) +
      ((m.choose (n+1) : ℚ) - d * ((m-1).choose n : ℚ))
    have eqn : (m.choose (n+1) : ℚ) = ((m-1).choose n : ℚ) +
        ((m-1).choose (n+1) : ℚ) := by exact_mod_cast q
    linear_combination -(d : ℚ)*eqn

private theorem coeff_forest (d : ℕ) (hd : 0 < d) (C : PowerSeries ℚ)
    (hc : C = 1 + X*C^d) (n k : ℕ) : coeff n (C^k) = forest d n k := by
  induction n generalizing k with
  | zero =>
    have h : C.constantCoeff = 1 := by
      simpa using congrArg (constantCoeff (R:=ℚ)) hc
    simp [coeff_zero_eq_constantCoeff_apply, h, forest]
  | succ n ih =>
    induction k with
    | zero => simp [coeff_one, forest_empty d n hd]
    | succ k ik =>
      have eqn : C^(k+1) = C^k + X*C^(k+d) := by
        calc
          C^(k+1) = C^k*C := pow_succ _ _
          _ = C^k*(1+X*C^d) := congrArg (C^k * ·) hc
          _ = _ := by rw [pow_add]; ring
      rw [eqn, map_add, coeff_succ_X_mul, ik, ih, forest_step d n k hd]

/-- The coefficient formula with the denominator cleared, valid for every
positive arity and every exponent, including indices below the exponent. -/
theorem coeff_tree_pow (d : ℕ) (hd : 0 < d) (T : PowerSeries ℚ)
    (ht : T = X*(1+T)^d) (n k : ℕ) (hn : 0 < n) :
    (n : ℚ)*coeff n (T^k) =
      k * (if k ≤ n then ((d*n).choose (n-k) : ℚ) else 0) := by
  let C := 1+T
  have hc : C = 1 + X*C^d := congrArg (1 + ·) ht
  have power : T^k = X^k*C^(d*k) := by
    calc
      T^k = (X*C^d)^k := congrArg (· ^ k) ht
      _ = _ := by rw [mul_pow, pow_mul]
  rw [power, coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_forest d hd C hc]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    cases m with
    | zero => simp [forest]
    | succ m =>
      have top : d*(m+1)+d*k=d*(k+(m+1)) := by ring
      have pos : 0 < d*(k+(m+1)) := by positivity
      have eqn := Nat.add_one_mul_choose_eq (d*(k+(m+1))-1) m
      rw [Nat.sub_add_cancel pos] at eqn
      have hq : (d : ℚ)*(k+(m+1)) * ((d*(k+(m+1))-1).choose m : ℚ) =
          ((d*(k+(m+1))).choose (m+1) : ℚ)*(m+1) := by exact_mod_cast eqn
      simp only [forest, top, Nat.cast_add, Nat.cast_one]
      linear_combination -hq
  · simp

/-- The quartic forest coefficient in factorial form, including degree zero.
Writing the exponent as k+1 avoids truncated factorial offsets. -/
theorem quartic_forest (u : PowerSeries ℚ) (hu : u = X*(1+u)^4) (n k : ℕ) :
    (n.factorial : ℚ) * (3*n+(k+1)).factorial * coeff n ((1+u)^(k+1)) =
      (k+1 : ℚ) * (4*n+k).factorial := by
  rw [coeff_forest 4 (by decide) (1+u) (congrArg (1 + ·) hu)]
  cases n with
  | zero => simp [forest, Nat.factorial_succ]
  | succ n =>
    let m := 4*(n+1)+k
    let r := 3*(n+1)+(k+1)
    have first := Nat.choose_mul_factorial_mul_factorial (n:=m+1) (k:=n+1)
      (by dsimp [m]; omega)
    have second := Nat.choose_mul_factorial_mul_factorial (n:=m) (k:=n)
      (by dsimp [m]; omega)
    rw [show m+1-(n+1)=r by dsimp [m,r]; omega, Nat.factorial_succ m] at first
    rw [show m-n=r by dsimp [m,r]; omega] at second
    have a : ((m+1).choose (n+1) : ℚ) * (n+1).factorial * r.factorial =
        (m+1 : ℚ) * m.factorial := by exact_mod_cast first
    have b : (m.choose n : ℚ) * n.factorial * r.factorial = m.factorial := by
      exact_mod_cast second
    change _ * (r.factorial : ℚ) * (((m+1).choose (n+1) : ℚ) -
      4 * ((m+1-1).choose n : ℚ)) = _ * (m.factorial : ℚ)
    simp only [Nat.add_sub_cancel, Nat.factorial_succ n, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one] at a ⊢
    have index : (m : ℚ) = 4*((n : ℚ)+1)+k := by dsimp [m]; push_cast; ring
    linear_combination a - 4*((n : ℚ)+1)*b + (m.factorial : ℚ)*index

end A341920.Tree
