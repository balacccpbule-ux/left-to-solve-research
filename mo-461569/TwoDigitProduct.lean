import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace SquareNine

/-- If the low part of a square is t², a full power of five divides
one of the factors of the difference of squares. -/
theorem lift_from_square_tail (x t b k : ℕ) (ht : 1 ≤ t) (ht' : t ≤ 4)
    (hxt : t < x) (hx : x ^ 2 = t ^ 2 + 10 ^ k * b) :
    5 ^ k ≤ x + t := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hxt.le
  have hu : 0 < u := by omega
  have ten : (10 : ℕ) ^ k = 5 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  rw [ten] at hx
  have prod : 5 ^ k ∣ u * (t + u + t) := by
    refine ⟨2 ^ k * b, ?_⟩
    nlinarith only [hx]
  have prime : Prime (5 : ℕ) := Nat.prime_iff.mp (by decide : Nat.Prime 5)
  by_cases hd : 5 ∣ u
  · have hn : ¬5 ∣ t + u + t := by omega
    have h := prime.pow_dvd_of_dvd_mul_right k hn prod
    exact (Nat.le_of_dvd hu h).trans (by omega)
  · exact Nat.le_of_dvd (by omega) (prime.pow_dvd_of_dvd_mul_left k hd prod)

private theorem power_gap (k : ℕ) :
    5 * 10 ^ (90 + k) < (5 ^ (67 + k) - 4 : ℕ) ^ 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    set q : ℕ := 5 ^ (67 + k) with hq
    have step : 5 * (q - 4) ≤ q * 5 - 4 := by omega
    change 5 * 10 ^ (90+k+1) < (5 ^ (67+k+1) - 4 : ℕ) ^ 2
    rw [pow_succ 10 (90+k), pow_succ 5 (67+k), ← hq]
    calc
      5 * (10 ^ (90+k) * 10) < (q-4)^2 * 25 := by omega
      _ = (5 * (q-4))^2 := by ring
      _ ≤ (q*5-4)^2 := Nat.pow_le_pow_left step 2

/-- The contradiction after the low digits of U and C have been separated,
for a two-digit cross term with exponent m=90+k. -/
theorem exclude_two_digit_product (x y t d b c k : ℕ)
    (ht : 1 ≤ t) (ht' : t ≤ 4) (hd : d ≤ 9) (hx : 1 < x) (hy : t < y)
    (x_tail : x ^ 2 = 1 + 10 ^ (67+k) * b)
    (y_tail : y ^ 2 = t ^ 2 + 10 ^ (67+k) * c)
    (product : 2*x*y = d * 10 ^ (90+k) + 2*t) : False := by
  have xlarge := lift_from_square_tail x 1 b (67+k) (by decide) (by decide) hx
    (by simpa using x_tail)
  have ylarge := lift_from_square_tail y t c (67+k) ht ht' hy y_tail
  have xbound : 5 ^ (67+k) - 4 ≤ x := by omega
  have ybound : 5 ^ (67+k) - 4 ≤ y := by omega
  have lower := Nat.mul_le_mul xbound ybound
  rw [← pow_two] at lower
  have cap := Nat.mul_le_mul_right (10 ^ (90+k)) hd
  have big : 8 < (10 : ℕ) ^ (90+k) := by
    calc
      8 < 10 ^ 1 := by decide
      _ ≤ 10 ^ (90+k) := Nat.pow_le_pow_right (by decide) (by omega)
  have gap := power_gap k
  rw [Nat.mul_assoc] at product
  omega

end SquareNine
