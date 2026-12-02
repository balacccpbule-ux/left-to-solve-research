import Mathlib.Tactic

/-! Arithmetic lemmas used in the written proof of OEIS A392732(iii). -/
namespace TriangularDiscriminator

def tri (i : ℤ) : ℤ := i * (i + 1) / 2

/-- If the two opposite-parity factors are B and A = B+2i+1,
    shifting both indices by k*A retains the collision modulo d. -/
theorem shifted_gap (i B A d k : ℤ)
    (hA : A = B + 2*i + 1) (hd : A * B = 2*d) :
    tri (i + k*A + B) - tri (i + k*A) = d * (2*k + 1) := by
  have he : (i + k*A + B) * (i + k*A + B + 1) =
      (i + k*A) * (i + k*A + 1) + 2 * (d * (2*k + 1)) := by
    calc
      _ = (i + k*A) * (i + k*A + 1) + (A*B)*(2*k+1) := by rw [hA]; ring
      _ = _ := by rw [hd]; ring
  unfold tri
  omega

/-- Interior dyadic factors cannot reach the separation threshold. -/
theorem interior_bound (L b n : ℤ) (hL : 4 ≤ L) (hupper : 2*L ≤ n)
    (hproduct : L*b < 4*n) : b + 2*L < n + 8 := by
  by_contra! h
  nlinarith [mul_nonneg (show 0 ≤ L-4 by omega) (show 0 ≤ n-2*L by omega),
    mul_nonneg (show 0 ≤ L by omega) (show 0 ≤ b+2*L-(n+8) by omega)]

/-- Each exponent 12t+1 gives the same residue modulo 105. -/
theorem progression (t : ℕ) : ∃ w : ℕ, 2^(12*t+1) = 105*w+2 := by
  induction t with
  | zero => exact ⟨0, by decide⟩
  | succ t ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨4096*w+78, ?_⟩
    rw [show 12*(t+1)+1 = (12*t+1)+12 by omega, pow_add, hw]
    ring

theorem five_divisors (n w : ℤ) (h : n = 105*w+2) :
    3 ∣ n+1 ∧ 5 ∣ 2*n+1 ∧ 7 ∣ 3*n+1 ∧ 3 ∣ 4*n-5 ∧ 7 ∣ 4*n-1 := by
  omega

end TriangularDiscriminator
