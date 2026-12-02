import Mathlib.Tactic

namespace SquareNineSuffixes

private theorem ten_mod_eleven (m : ℕ) :
    10^m%11 = if m%2=0 then 1 else 10 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    have r : m%2=0 ∨ m%2=1 := by omega
    rcases r with r | r
    · have next : (m+1)%2=1 := by omega
      simp [r, next]
    · have next : (m+1)%2=0 := by omega
      simp [r, next]

private theorem excluded_eleven (x : ℕ) :
    x^2%11≠6 ∧ x^2%11≠8 ∧ x^2%11≠10 := by
  have test : ∀ r : Fin 11, r.val^2%11≠6 ∧ r.val^2%11≠8 ∧ r.val^2%11≠10 := by decide
  simpa only [← Nat.pow_mod] using test ⟨x%11, Nat.mod_lt _ (by decide)⟩

/-- The equation needed after a weight-nine square ending in 61 is reduced
modulo eight has no solutions at any exponent. -/
theorem no_square_add_161 (x m : ℕ) : x^2 ≠ 10^m+161 := by
  intro eq
  have reduced := congrArg (fun z : ℕ => z%11) eq
  rw [Nat.add_mod, ten_mod_eleven] at reduced
  split_ifs at reduced <;> norm_num at reduced
  · exact (excluded_eleven x).2.1 reduced
  · exact (excluded_eleven x).1 reduced

/-- A square of the form 10^m+44 is uniquely 144=12². -/
theorem square_add_44 (x m : ℕ) (eq : x^2=10^m+44) : m=2 ∧ x=12 := by
  have reduced := congrArg (fun z : ℕ => z%11) eq
  rw [Nat.add_mod, ten_mod_eleven] at reduced
  have even : m%2=0 := by
    by_contra h
    simp [h] at reduced
    exact (excluded_eleven x).2.2 reduced
  obtain ⟨h, rfl⟩ := Nat.dvd_of_mod_eq_zero even
  have hsq : (10:ℕ)^(2*h)=(10^h)^2 := by rw [← pow_mul, Nat.mul_comm h 2]
  rw [hsq] at eq
  have hsmall : h≤1 := by
    by_contra hneg
    have big : 100≤(10:ℕ)^h := by
      have := Nat.pow_le_pow_right (by decide : 1≤(10:ℕ)) (show 2≤h by omega)
      simpa using this
    have low : 10^h<x := by nlinarith only [eq]
    have sq := Nat.pow_le_pow_left (show 10^h+1≤x by omega) 2
    nlinarith only [eq, sq, big]
  interval_cases h
  · norm_num at eq
    have bounds : 6<x ∧ x<7 := by constructor <;> nlinarith only [eq]
    omega
  · norm_num at eq ⊢
    nlinarith only [eq]

private theorem ten_mod_seven (m : ℕ) :
    (m%2=0 ∧ (10^m%7=1 ∨ 10^m%7=2 ∨ 10^m%7=4)) ∨
    (m%2=1 ∧ (10^m%7=3 ∨ 10^m%7=5 ∨ 10^m%7=6)) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rcases ih with ⟨hp,hv⟩ | ⟨hp,hv⟩
    · right
      constructor
      · omega
      · rcases hv with hv | hv | hv <;> rw [pow_succ, Nat.mul_mod, hv] <;> norm_num
    · left
      constructor
      · omega
      · rcases hv with hv | hv | hv <;> rw [pow_succ, Nat.mul_mod, hv] <;> norm_num

/-- In the suffix-24 split, the 224 branch has only the old root 18. -/
theorem square_add_224 (x m : ℕ) (hm : 2≤m) (eq : x^2=10^m+224) :
    m=2 ∧ x=18 := by
  have excluded : ∀ r : Fin 7, r.val^2%7≠3 ∧ r.val^2%7≠5 ∧ r.val^2%7≠6 := by decide
  have notodd := excluded ⟨x%7, Nat.mod_lt _ (by decide)⟩
  simp only [← Nat.pow_mod] at notodd
  have reduced := congrArg (fun z : ℕ => z%7) eq
  norm_num only [Nat.add_mod, show 224%7=0 by decide, Nat.add_zero, Nat.mod_mod] at reduced
  have even : m%2=0 := by
    rcases ten_mod_seven m with ⟨he,_⟩ | ⟨_,hv⟩
    · exact he
    · rcases hv with hv | hv | hv <;> omega
  obtain ⟨h,rfl⟩ := Nat.dvd_of_mod_eq_zero even
  have hsq : (10:ℕ)^(2*h)=(10^h)^2 := by rw [← pow_mul, Nat.mul_comm h 2]
  rw [hsq] at eq
  have small : h≤2 := by
    by_contra neg
    have big : 1000≤(10:ℕ)^h := by
      have p := Nat.pow_le_pow_right (by decide : 1≤(10:ℕ)) (show 3≤h by omega)
      simpa using p
    have low : 10^h<x := by nlinarith only [eq]
    have sq := Nat.pow_le_pow_left (show 10^h+1≤x by omega) 2
    nlinarith only [eq, sq, big]
  interval_cases h
  · omega
  · norm_num at eq ⊢
    nlinarith only [eq]
  · have no : ∀ r : Fin 19, r.val^2%19≠2 := by decide
    have r := congrArg (fun z : ℕ => z%19) eq
    norm_num at r
    exact False.elim (no ⟨x%19, Nat.mod_lt _ (by decide)⟩ (by simpa only [← Nat.pow_mod] using r))

/-- Once the largest exponent of the 1024 branch is odd, the smaller
exponent must be even. -/
theorem even_lower_1024 (x a b : ℕ) (ha : a%2=1)
    (eq : x^2=10^a+10^b+1024) : b%2=0 := by
  by_contra neg
  have hane : a%2≠0 := by omega
  have reduced := congrArg (fun z : ℕ => z%11) eq
  simp [Nat.add_mod,ten_mod_eleven,hane,neg] at reduced
  exact (excluded_eleven x).2.2 reduced

/-- The univariate 1124 branch can only have odd highest exponent. -/
theorem odd_power_1124 (x m : ℕ) (hm : 4≤m)
    (eq : x^2=10^m+1124) : m%2=1 := by
  by_contra neg
  have even : m%2=0 := by omega
  obtain ⟨h,rfl⟩ := Nat.dvd_of_mod_eq_zero even
  have hsq : (10:ℕ)^(2*h)=(10^h)^2 := by rw [← pow_mul,Nat.mul_comm h 2]
  rw [hsq] at eq
  have small : h≤2 := by
    by_contra hneg
    have big : 1000≤(10:ℕ)^h := by
      have p := Nat.pow_le_pow_right (by decide : 1≤(10:ℕ)) (show 3≤h by omega)
      simpa using p
    have low : 10^h<x := by nlinarith only [eq]
    have sq := Nat.pow_le_pow_left (show 10^h+1≤x by omega) 2
    nlinarith only [eq,sq,big]
  have he : h=2 := by omega
  subst h
  have test : ∀ r : Fin 17, r.val^2%17≠6 := by decide
  have reduced := congrArg (fun z : ℕ => z%17) eq
  norm_num at reduced
  exact test ⟨x%17,Nat.mod_lt _ (by decide)⟩ (by simpa only [← Nat.pow_mod] using reduced)

end SquareNineSuffixes
