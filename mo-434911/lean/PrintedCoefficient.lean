import MarkedPartitions

/-! Recover the literal coefficient in MathOverflow 434911 after grouping
partitions by how many new blocks the suffix introduces. -/

namespace MO434911
open Finset

/-- The binomial difference is divided only after its (integer) numerator
has been formed. This gives the same rational value as the printed formula. -/
def dividedPower (i : ℤ) (p j : ℕ) : ℤ :=
  (∑ k ∈ range (j + 1), (-1 : ℤ) ^ k * (j.choose k : ℤ) * (i - k) ^ p) /
    (j.factorial : ℤ)

theorem dividedPower_eq (i : ℤ) (p j : ℕ) :
    dividedPower i p j = generalizedStirling (i - j) p j := by
  unfold dividedPower
  rw [binomial_power_sum_eq_factorial_mul]
  have h : (j.factorial : ℤ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  exact Int.mul_ediv_cancel_left _ h

/-- Original coefficient with n=d+p. For d>0, Nat subtraction in the
second Stirling argument implements the source's negative-index convention
because S(d,0)=0. The range p-1 is empty when p=1. -/
def printedCoefficient (d p i : ℕ) : ℤ :=
  ((i : ℤ) - p + 1) * (Nat.stirlingSecond (d + p) i : ℤ) -
    (Nat.stirlingSecond d (i - p) : ℤ) +
    ∑ j ∈ range (p - 1), ((p : ℤ) - j - 1) *
      (Nat.stirlingSecond d (i - j) : ℤ) * dividedPower i p j

theorem strip_last_two_weights (i : ℤ) (p : ℕ) (hp : 0 < p) (w : ℕ → ℤ) :
    (∑ j ∈ range (p + 1), (i - j) * w j) =
      (i - p + 1) * (∑ j ∈ range (p + 1), w j) - w p +
        ∑ j ∈ range (p - 1), ((p : ℤ) - j - 1) * w j := by
  cases p with
  | zero => omega
  | succ u =>
    simp only [Nat.succ_sub_one, Nat.cast_succ]
    rw [sum_range_succ, sum_range_succ (n := u)]
    rw [sum_range_succ (f := w), sum_range_succ (f := w) (n := u)]
    have h :
        (∑ j ∈ range u, (i - j) * w j) =
          (i - ((u : ℤ) + 1) + 1) * (∑ j ∈ range u, w j) +
            ∑ j ∈ range u, (((u : ℤ) + 1) - j - 1) * w j := by
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      ring
    rw [h]
    push_cast
    ring

theorem marked_eq_printedCoefficient (d p i : ℕ) (hd : 0 < d) (hp : 0 < p) :
    markedPartitionRow d p i = printedCoefficient d p i := by
  let w (j : ℕ) : ℤ :=
    (Nat.stirlingSecond d (i - j) : ℤ) * generalizedStirling ((i : ℤ) - j) p j
  calc
    _ = ∑ j ∈ range (p + 1), ((i : ℤ) - j) * w j := by
      rw [markedPartitionRow_extension_signed d p i hd]
      apply sum_congr rfl
      intro j _
      simp only [w, mul_assoc]
    _ = ((i : ℤ) - p + 1) * (∑ j ∈ range (p + 1), w j) - w p +
          ∑ j ∈ range (p - 1), ((p : ℤ) - j - 1) * w j :=
      strip_last_two_weights (i : ℤ) p hp w
    _ = _ := by
      unfold printedCoefficient
      simp only [w, ← stirlingSecond_extension_signed d p i hd,
        generalizedStirling_self, mul_one, dividedPower_eq, mul_assoc]

end MO434911
