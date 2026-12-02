import DiskSeries

/-! The three finite counting propositions exposed by CountingPrototype
suffice for the two original, denominator-cleared conjectures. -/

namespace A341920.DiskCount
open PowerSeries AlgebraBridge A341920.Tree

private theorem coeff_scale (k : ℕ) (f : PowerSeries ℚ) (n : ℕ) :
    coeff n ((k : PowerSeries ℚ)*f) = k * coeff n f := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

private theorem fac_next (j : ℕ) :
    ((j+1).factorial : ℚ) = ((j : ℚ)+1) * j.factorial := by
  exact_mod_cast Nat.factorial_succ j

/-- Tutte's triangle coefficients identify the entire unrestricted series. -/
theorem triangle_series_of_counts (enum : ∀ n : ℕ,
    (n+1).factorial*(3*n+2).factorial*count 3 n false = 2*(4*n+1).factorial) :
    diskSeries 3 false = triangleParameter (tree 4) := by
  ext n
  let u := tree 4
  let v := 1+u
  have a := quartic_forest u (tree_eq 4) n 1
  have b := quartic_forest u (tree_eq 4) n 2
  norm_num only [Nat.cast_ofNat, Nat.cast_one, Nat.reduceAdd] at a b
  change _ * ((3*n+2).factorial : ℚ) * coeff n (v^2) = 2 * (4*n+1).factorial at a
  change _ * ((3*n+3).factorial : ℚ) * coeff n (v^3) = 3 * (4*n+2).factorial at b
  have s : triangleParameter u = (2:ℕ)*v^2 - v^3 := by unfold triangleParameter; dsimp [v]; ring
  simp only [diskSeries, coeff_mk]
  change (count 3 n false : ℚ) = coeff n (triangleParameter u)
  rw [s, map_sub, coeff_scale]
  have c : ((n+1).factorial : ℚ)*(3*n+2).factorial*(count 3 n false : ℚ) =
      2*(4*n+1).factorial := by exact_mod_cast enum n
  rw [fac_next n] at c
  rw [fac_next (3*n+2), fac_next (4*n+1)] at b
  push_cast at b
  apply mul_left_cancel₀ (show (3:ℚ)*((n:ℚ)+1)*n.factorial*(3*n+2).factorial ≠ 0 by positivity)
  linear_combination 3*c - 6*((n:ℚ)+1)*a + b

/-- Tutte's pentagon coefficients identify the unrestricted pentagon series. -/
theorem pentagon_series_of_counts (enum : ∀ n : ℕ, 1 ≤ n →
    (n-1).factorial*(3*n+9).factorial*count 5 n false = 60*(13*n+9)*(4*n+5).factorial) :
    diskSeries 5 false = pentagonParameter (tree 4) := by
  ext n
  let u := tree 4
  let v := 1+u
  simp only [diskSeries, coeff_mk]
  change (count 5 n false : ℚ) = coeff n (pentagonParameter u)
  by_cases hz : n = 0
  · subst n
    have hu : u.constantCoeff=0 := by simpa [u] using congrArg (constantCoeff (R:=ℚ)) (tree_eq 4)
    simp [pentagon_zero, coeff_zero_eq_constantCoeff_apply, pentagonParameter, hu]
  have a := quartic_forest u (tree_eq 4) n 5
  have b := quartic_forest u (tree_eq 4) n 6
  have c := quartic_forest u (tree_eq 4) n 7
  have d := quartic_forest u (tree_eq 4) n 8
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd] at a b c d
  change _ * ((3*n+6).factorial : ℚ) * coeff n (v^6) = 6 * (4*n+5).factorial at a
  change _ * ((3*n+7).factorial : ℚ) * coeff n (v^7) = 7 * (4*n+6).factorial at b
  change _ * ((3*n+8).factorial : ℚ) * coeff n (v^8) = 8 * (4*n+7).factorial at c
  change _ * ((3*n+9).factorial : ℚ) * coeff n (v^9) = 9 * (4*n+8).factorial at d
  have s : pentagonParameter u = (4:ℕ)*v^6 - (14:ℕ)*v^7 + (15:ℕ)*v^8 - (5:ℕ)*v^9 := by
    unfold pentagonParameter; dsimp [v]; ring
  rw [s, map_sub, map_add, map_sub, coeff_scale, coeff_scale, coeff_scale, coeff_scale]
  have e : ((n-1).factorial : ℚ)*(3*n+9).factorial*(count 5 n false : ℚ) =
      60*(13*(n:ℚ)+9)*(4*n+5).factorial := by exact_mod_cast enum n (by omega)
  have nf : (n.factorial : ℚ) = n * ((n-1).factorial : ℚ) := by
    have eqn := Nat.factorial_succ (n-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at eqn
    exact_mod_cast eqn
  apply mul_left_cancel₀ (show (n.factorial : ℚ)*(3*n+9).factorial ≠ 0 by positivity)
  simp only [fac_next (3*n+8), fac_next (3*n+7), fac_next (3*n+6),
    fac_next (4*n+7), fac_next (4*n+6), fac_next (4*n+5), nf] at *
  push_cast at *
  linear_combination (n:ℚ)*e - 4*(3*(n:ℚ)+7)*(3*(n:ℚ)+8)*(3*(n:ℚ)+9)*a +
    14*(3*(n:ℚ)+8)*(3*(n:ℚ)+9)*b - 15*(3*(n:ℚ)+9)*c + 5*d

/-- Conditional enumeration of the independently defined quotient. -/
theorem pentagonConjectures_of_tutte (h : TutteCountingInputs) : pentagonConjectures := by
  obtain ⟨closed, recur⟩ := disk_formulas_of_enumeration (triangle_series_of_counts h.triangle)
    (pentagon_series_of_counts h.pentagon) h.separator
  constructor
  · intro n hn
    have hq := closed n hn
    have den : (((n:ℚ)+1)*(2*n+1)*(2*n+3)) ≠ 0 := by positivity
    have eqn := (eq_div_iff den).mp hq
    have sub : 3 ≤ 5*n := by omega
    apply (Nat.cast_inj (R:=ℚ)).mp
    push_cast [Nat.cast_sub sub]
    linear_combination eqn
  · intro n hn
    have hq := recur n hn
    have pos : (1:ℚ) ≤ n := by exact_mod_cast hn
    have nz : 5*(n:ℚ)-3 ≠ 0 := by linarith
    rw [recurrenceFactor, div_mul_eq_mul_div] at hq
    have den : 2*((n:ℚ)+2)*(2*n+5)*(5*n-3) ≠ 0 := mul_ne_zero (by positivity) nz
    have eqn := (eq_div_iff den).mp hq
    have sub : 3 ≤ 5*n := by omega
    apply (Nat.cast_inj (R:=ℚ)).mp
    push_cast [Nat.cast_sub sub]
    linear_combination eqn

end A341920.DiskCount
