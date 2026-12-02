import OMAStatements.S_oeis_a290268

/-! A finite falling-factorial and finite-difference model for the exact
coefficient recurrence of OEIS A290268. No formal power series are used. -/

namespace A290268Kernel

noncomputable section

open Polynomial Finset

def fallingPoly (n : ℕ) : Polynomial ℚ :=
  ∏ i ∈ range n, (X - C (i : ℚ))

def shiftCoeff (n D : ℕ) (z : ℚ) : ℚ :=
  ((fallingPoly n).comp (C z + X)).coeff D

def diffCoeff (n D k : ℕ) : ℚ :=
  (fwdDiff (2 : ℚ))^[k] (shiftCoeff n D) (2 * (D : ℚ))

theorem diffCoeff_eq_sum (n D k : ℕ) :
    diffCoeff n D k = ∑ u ∈ range (k + 1),
      (-1 : ℚ) ^ (k - u) * (k.choose u : ℚ) *
        shiftCoeff n D (2 * (D : ℚ) + 2 * (u : ℚ)) := by
  unfold diffCoeff
  rw [fwdDiff_iter_eq_sum_shift]
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, nsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro u hu
  rw [show 2 * (D : ℚ) + (u : ℚ) * 2 = 2 * (D : ℚ) + 2 * (u : ℚ) by ring]

lemma fallingPoly_succ (n : ℕ) :
    fallingPoly (n + 1) = (X - C (n : ℚ)) * fallingPoly n := by
  simp only [fallingPoly, prod_range_succ]
  ring

lemma shiftCoeff_succ_zero (n : ℕ) (z : ℚ) :
    shiftCoeff (n + 1) 0 z = (z - n) * shiftCoeff n 0 z := by
  unfold shiftCoeff
  rw [fallingPoly_succ]
  have hp : ((X - C (n : ℚ)) * fallingPoly n).comp (C z + X) =
      (X + C (z - n)) * (fallingPoly n).comp (C z + X) := by
    simp only [mul_comp, sub_comp, X_comp, C_comp, map_sub]
    ring
  rw [hp, add_mul, coeff_add, coeff_X_mul_zero, coeff_C_mul]
  ring

lemma shiftCoeff_succ_succ (n D : ℕ) (z : ℚ) :
    shiftCoeff (n + 1) (D + 1) z =
      (z - n) * shiftCoeff n (D + 1) z + shiftCoeff n D z := by
  unfold shiftCoeff
  rw [fallingPoly_succ]
  have hp : ((X - C (n : ℚ)) * fallingPoly n).comp (C z + X) =
      (X + C (z - n)) * (fallingPoly n).comp (C z + X) := by
    simp only [mul_comp, sub_comp, X_comp, C_comp, map_sub]
    ring
  rw [hp, add_mul, coeff_add, coeff_X_mul, coeff_C_mul]
  ring

lemma diff_iter_zero (k : ℕ) :
    (fwdDiff (2 : ℚ))^[k] (fun _ : ℚ ↦ (0 : ℚ)) = fun _ ↦ 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; simp only [fwdDiff_const]

lemma diff_iter_mul_linear (f : ℚ → ℚ) (k : ℕ) (x a : ℚ) :
    (fwdDiff (2 : ℚ))^[k + 1] (fun z ↦ (z - a) * f z) x =
      (x + 2 * ((k : ℚ) + 1) - a) * (fwdDiff (2 : ℚ))^[k + 1] f x +
        (2 * ((k : ℚ) + 1)) * (fwdDiff (2 : ℚ))^[k] f x := by
  induction k generalizing x with
  | zero => simp only [Nat.zero_add, Function.iterate_one, Function.iterate_zero, id_eq, fwdDiff]; ring
  | succ k ih =>
      rw [Function.iterate_succ_apply', fwdDiff, ih, ih]
      simp only [Nat.cast_add, Nat.cast_one]
      simp only [Function.iterate_succ_apply', fwdDiff]
      ring

lemma diff_iter_shift (f : ℚ → ℚ) (k : ℕ) (x : ℚ) :
    (fwdDiff (2 : ℚ))^[k] f (x + 2) =
      (fwdDiff (2 : ℚ))^[k] f x + (fwdDiff (2 : ℚ))^[k + 1] f x := by
  rw [Function.iterate_succ_apply', fwdDiff]
  ring

lemma diffCoeff_zero_zero (k : ℕ) :
    diffCoeff 0 0 k = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp [diffCoeff, shiftCoeff, fallingPoly]
  | succ k =>
      unfold diffCoeff
      have hf : shiftCoeff 0 0 = fun _ : ℚ ↦ (1 : ℚ) := by
        funext x
        simp [shiftCoeff, fallingPoly]
      rw [hf, Function.iterate_succ_apply, fwdDiff_const, diff_iter_zero]
      simp

lemma diffCoeff_zero_succ (D k : ℕ) : diffCoeff 0 (D + 1) k = 0 := by
  unfold diffCoeff
  have hf : shiftCoeff 0 (D + 1) = fun _ : ℚ ↦ (0 : ℚ) := by
    funext x
    simp [shiftCoeff, fallingPoly, Polynomial.coeff_one]
  rw [hf, diff_iter_zero]

lemma diffCoeff_succ_zero_zero (n : ℕ) :
    diffCoeff (n + 1) 0 0 = -(n : ℚ) * diffCoeff n 0 0 := by
  simp only [diffCoeff, Function.iterate_zero, id_eq, Nat.cast_zero, mul_zero]
  rw [shiftCoeff_succ_zero]
  ring

lemma diffCoeff_succ_zero_succ (n k : ℕ) :
    diffCoeff (n + 1) 0 (k + 1) =
      (2 * ((k : ℚ) + 1) - n) * diffCoeff n 0 (k + 1) +
        (2 * ((k : ℚ) + 1)) * diffCoeff n 0 k := by
  unfold diffCoeff
  have hf : shiftCoeff (n + 1) 0 = fun z ↦ (z - n) * shiftCoeff n 0 z :=
    funext (shiftCoeff_succ_zero n)
  rw [hf, diff_iter_mul_linear]
  simp

lemma diffCoeff_succ_succ (n D k : ℕ) :
    diffCoeff (n + 1) (D + 1) k =
      (2 * ((D : ℚ) + (k : ℚ) + 1) - n) * diffCoeff n (D + 1) k +
        (if k = 0 then 0 else 2 * (k : ℚ) * diffCoeff n (D + 1) (k - 1)) +
          diffCoeff n D k + diffCoeff n D (k + 1) := by
  have hf : shiftCoeff (n + 1) (D + 1) =
      (fun z ↦ (z - n) * shiftCoeff n (D + 1) z) + shiftCoeff n D := by
    funext z
    exact shiftCoeff_succ_succ n D z
  have hshift : (fwdDiff (2 : ℚ))^[k] (shiftCoeff n D) (2 * ((D + 1 : ℕ) : ℚ)) =
      diffCoeff n D k + diffCoeff n D (k + 1) := by
    rw [show 2 * ((D + 1 : ℕ) : ℚ) = 2 * (D : ℚ) + 2 by push_cast; ring]
    exact diff_iter_shift (shiftCoeff n D) k (2 * (D : ℚ))
  unfold diffCoeff at hshift
  unfold diffCoeff
  rw [hf, fwdDiff_iter_add]
  simp only [Pi.add_apply]
  rw [hshift]
  cases k with
  | zero => simp; ring
  | succ k =>
      rw [diff_iter_mul_linear]
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte]
      ring

/-- The original coefficient array vanishes above its logarithmic triangle. -/
theorem original_triangle_zero : ∀ (n : ℕ) (i : ℤ) (k : ℕ),
    (n : ℤ) + i < 2 * (k : ℤ) → OMA.S_oeis_a290268.c n i k = 0
  | 0, i, k, h => by
      rw [OMA.S_oeis_a290268.c]
      split_ifs with hi
      · obtain ⟨rfl, rfl⟩ := hi
        norm_num at h
      · rfl
  | n + 1, i, k, h => by
      have h1 := original_triangle_zero n (i - 1) k (by omega)
      have h2 := original_triangle_zero n (i + 1) k (by omega)
      have h3 := original_triangle_zero n (i + 1) (k + 1) (by push_cast; omega)
      rw [OMA.S_oeis_a290268.c, h1, h2, h3]
      by_cases hk : k = 0
      · simp [hk]
      · have h4 := original_triangle_zero n (i - 1) (k - 1) (by omega)
        rw [if_neg hk, h4]
        ring

/-- The finite polynomial formula, directly for the official coefficient array.
The index equation is only the change of variables from `(j,k)` to `(D,k)`. -/
theorem factorial_mul_c_of_index (n : ℕ) : ∀ (D k : ℕ) (j : ℤ),
    2 * ((k : ℤ) + D) = (n : ℤ) + j →
      (k.factorial : ℚ) * (OMA.S_oeis_a290268.c n j k : ℚ) = diffCoeff n D k := by
  induction n with
  | zero =>
      intro D k j hj
      cases D with
      | zero =>
          cases k with
          | zero =>
              have hj0 : j = 0 := by omega
              subst j
              simp [OMA.S_oeis_a290268.c, diffCoeff_zero_zero]
          | succ k =>
              have hj0 : j ≠ 0 := by omega
              simp [OMA.S_oeis_a290268.c, hj0, diffCoeff_zero_zero]
      | succ D =>
          have hj0 : j ≠ 0 := by omega
          simp [OMA.S_oeis_a290268.c, hj0, diffCoeff_zero_succ]
  | succ n ih =>
      intro D k j hj
      cases D with
      | zero =>
          have hz1 := original_triangle_zero n (j - 1) k (by omega)
          have hz3 := original_triangle_zero n (j + 1) (k + 1) (by omega)
          have h2 := ih 0 k (j + 1) (by omega)
          have hjq : (j : ℚ) + 1 = 2 * (k : ℚ) - n := by
            have hz : j + 1 = 2 * (k : ℤ) - n := by omega
            exact_mod_cast hz
          cases k with
          | zero =>
              rw [OMA.S_oeis_a290268.c, hz1, hz3]
              simp only [Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_add,
                zero_mul, add_zero, ↓reduceIte, one_mul] at h2 ⊢
              rw [diffCoeff_succ_zero_zero]
              push_cast
              rw [hjq]
              simp only [Nat.cast_zero, mul_zero, zero_sub] at h2 ⊢
              exact congrArg (fun z : ℚ ↦ -(n : ℚ) * z) h2
          | succ k =>
              have h4 := ih 0 k (j - 1) (by omega)
              rw [OMA.S_oeis_a290268.c, hz1, hz3, if_neg (by omega)]
              rw [diffCoeff_succ_zero_succ]
              simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul,
                Nat.cast_add, Nat.cast_one] at h2 h4 ⊢
              push_cast
              simp only [Nat.cast_add, Nat.cast_one] at hjq
              rw [← hjq]
              linear_combination ((j : ℚ) + 1) * h2 + 2 * ((k : ℚ) + 1) * h4
      | succ D =>
          have h1 := ih D k (j - 1) (by omega)
          have h2 := ih (D + 1) k (j + 1) (by omega)
          have h3 := ih D (k + 1) (j + 1) (by omega)
          have hjq : (j : ℚ) + 1 = 2 * ((D : ℚ) + (k : ℚ) + 1) - n := by
            have hz : j + 1 = 2 * ((D : ℤ) + (k : ℤ) + 1) - n := by omega
            exact_mod_cast hz
          cases k with
          | zero =>
              rw [OMA.S_oeis_a290268.c]
              rw [diffCoeff_succ_succ]
              simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
                Nat.cast_zero, zero_add, zero_mul, add_zero,
                ↓reduceIte, one_mul] at h1 h2 h3 ⊢
              push_cast
              simp only [Nat.cast_zero, add_zero] at hjq
              rw [← hjq]
              linear_combination h1 + ((j : ℚ) + 1) * h2 + h3
          | succ k =>
              have h4 := ih (D + 1) k (j - 1) (by omega)
              rw [OMA.S_oeis_a290268.c, if_neg (by omega)]
              rw [diffCoeff_succ_succ]
              simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul,
                Nat.cast_add, Nat.cast_one, Nat.succ_ne_zero, ↓reduceIte] at h1 h2 h3 h4 ⊢
              push_cast
              simp only [Nat.cast_add, Nat.cast_one] at hjq
              rw [← hjq]
              linear_combination h1 + ((j : ℚ) + 1) * h2 + h3 +
                2 * ((k : ℚ) + 1) * h4

/-- Unconditional normalized falling-factorial bridge in the usual deficit coordinates. -/
theorem factorial_mul_original_coeff (n D k : ℕ) :
    (k.factorial : ℚ) *
      (OMA.S_oeis_a290268.c n (2 * ((k : ℤ) + D) - n) k : ℚ) = diffCoeff n D k :=
  factorial_mul_c_of_index n D k _ (by omega)

end

end A290268Kernel
