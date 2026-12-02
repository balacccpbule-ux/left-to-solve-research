import PrintedCoefficient
import SpectralBridge
import SimplifiedCoefficient
import Sequence

/-! MathOverflow 434911 / A329369 conjecture 5, with the literal rational
coefficient and the shorter integer formula. All exponents are unbounded. -/

namespace MO434911
open Finset

/-- The coefficient as printed. range(p-1) represents 0 ≤ j ≤ p-2,
including the empty sum at p=1. Subtraction in powers is rational. -/
def sourceCoefficient (n p i : ℕ) : ℚ :=
  ((i : ℚ) - p + 1) * (Nat.stirlingSecond n i : ℚ) -
  (Nat.stirlingSecond (n - p) (i - p) : ℚ) +
  ∑ j ∈ range (p - 1), (((p : ℚ) - j - 1) / (j.factorial : ℚ)) *
    (Nat.stirlingSecond (n - p) (i - j) : ℚ) *
    ∑ k ∈ range (j + 1), ((i : ℚ) - k)^p * (j.choose k : ℚ) * (-1 : ℚ)^k

theorem sourceCoefficient_eq (n p i : ℕ) (hp : 0 < p) (hpn : p < n) :
    sourceCoefficient n p i = (markedPartitionRow (n - p) p i : ℚ) := by
  rw [marked_eq_printedCoefficient _ _ _ (by omega) hp]
  unfold sourceCoefficient printedCoefficient
  push_cast
  rw [Nat.sub_add_cancel hpn.le]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [dividedPower_eq]
  have h := divided_binomial_power_sum_eq_generalizedStirling p j (i : ℤ)
  push_cast at h
  rw [← h]
  have hn : (∑ k ∈ range (j + 1), ((i : ℚ) - k)^p * (j.choose k : ℚ) * (-1 : ℚ)^k) =
      ∑ k ∈ range (j + 1), (-1 : ℚ)^k * (j.choose k : ℚ) * ((i : ℚ) - k)^p := by
    apply sum_congr rfl
    intro k hk
    ring
  rw [hn]
  ring

private theorem spectral_positive_indices (n m : ℕ) (v : ℕ → ℤ) (hv : v 0 = 0) :
    spectralEval n v m =
    ∑ b ∈ range n, (-1 : ℤ)^(n - (b + 1)) * ((b + 1).factorial : ℤ) *
      ((b + 1 : ℕ) : ℤ)^m * v (b + 1) := by
  unfold spectralEval
  rw [sum_range_succ']
  simp only [hv, mul_zero, add_zero]
  apply sum_congr rfl
  intro b hb
  have hb' : b < n := mem_range.mp hb
  have hpow : n + (b + 1) = n - (b + 1) + 2 * (b + 1) := by omega
  rw [hpow, pow_add, pow_mul]
  norm_num

/-- Index b in range n means the printed i=b+1. This statement covers the
entire source domain n>2, 0<p<n-1 and m≥0 (indeed it permits p=n-1). -/
theorem original_conjecture (a q : ℕ → ℕ) (a0 : a 0 = 1)
    (qo : ∀ v, q (2*v+1) = 0) (qe : ∀ v, 0<v → q (2*v) = q v + 1)
    (ao : ∀ v, a (2*v+1) = a v)
    (ae : ∀ v, 0<v → a (2*v) = a v + a (v-2^q v) + a (2*v-2^q v))
    (n p m : ℕ) (hp : 0 < p) (hpn : p < n) :
    (a (2^m * (2^n-2^p-1)) : ℚ) =
      ∑ b ∈ range n, (-1 : ℚ)^(n-(b+1)) * ((b+1).factorial : ℚ) *
        ((b+1 : ℕ) : ℚ)^m * sourceCoefficient n p (b+1) := by
  have ha := original_recurrence_spectral (fun v ↦ (a v : ℤ)) q
    (by exact_mod_cast a0) qo qe (fun v ↦ by exact_mod_cast ao v)
    (fun v hv ↦ by exact_mod_cast ae v hv) n p m hpn
  rw [spectral_positive_indices n m _ (markedPartitionRow_index_zero _ _)] at ha
  simp_rw [sourceCoefficient_eq n p _ hp hpn]
  exact_mod_cast ha

/-- The simplified integer answer counts a distinguished block meeting
the first n-p elements; h in the range p denotes actual size h+1. -/
theorem simplified_conjecture (a q : ℕ → ℕ) (a0 : a 0 = 1)
    (qo : ∀ v, q (2*v+1) = 0) (qe : ∀ v, 0<v → q (2*v) = q v + 1)
    (ao : ∀ v, a (2*v+1) = a v)
    (ae : ∀ v, 0<v → a (2*v) = a v + a (v-2^q v) + a (2*v-2^q v))
    (n p m : ℕ) (hpn : p < n) :
    (a (2^m * (2^n-2^p-1)) : ℤ) =
      ∑ b ∈ range n, (-1 : ℤ)^(n-(b+1)) * ((b+1).factorial : ℤ) * ((b+1 : ℕ) : ℤ)^m *
        (((b : ℤ)+1) * (Nat.stirlingSecond n (b+1) : ℤ) -
          ∑ h ∈ range p, (p.choose (h+1) : ℤ) * (Nat.stirlingSecond (n-(h+1)) b : ℤ)) := by
  have ha := original_recurrence_spectral (fun v ↦ (a v : ℤ)) q
    (by exact_mod_cast a0) qo qe (fun v ↦ by exact_mod_cast ao v)
    (fun v hv ↦ by exact_mod_cast ae v hv) n p m hpn
  rw [spectral_positive_indices n m _ (markedPartitionRow_index_zero _ _)] at ha
  simpa only [markedPartitionRow_simplified_reverse _ _ _ (by omega : 0 < n - p),
    Nat.sub_add_cancel hpn.le] using ha

/-- Unconditional version for the explicitly constructed OEIS sequence. -/
theorem conjecture_five (n p m : ℕ) (hp : 0 < p) (hpn : p < n) :
    (sequence (2^m * (2^n-2^p-1)) : ℚ) =
      ∑ b ∈ range n, (-1 : ℚ)^(n-(b+1)) * ((b+1).factorial : ℚ) *
        ((b+1 : ℕ) : ℚ)^m * sourceCoefficient n p (b+1) :=
  original_conjecture sequence trailingZeros sequence_zero trailingZeros_odd
    trailingZeros_even sequence_odd sequence_even n p m hp hpn

theorem conjecture_five_simplified (n p m : ℕ) (hpn : p < n) :
    (sequence (2^m * (2^n-2^p-1)) : ℤ) =
      ∑ b ∈ range n, (-1 : ℤ)^(n-(b+1)) * ((b+1).factorial : ℤ) * ((b+1 : ℕ) : ℤ)^m *
        (((b : ℤ)+1) * (Nat.stirlingSecond n (b+1) : ℤ) -
          ∑ h ∈ range p, (p.choose (h+1) : ℤ) * (Nat.stirlingSecond (n-(h+1)) b : ℤ)) :=
  simplified_conjecture sequence trailingZeros sequence_zero trailingZeros_odd
    trailingZeros_even sequence_odd sequence_even n p m hpn

#print axioms conjecture_five
#print axioms conjecture_five_simplified

end MO434911
