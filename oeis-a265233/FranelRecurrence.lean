import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

/-!
# Exact recurrences for the Franel representation of A265233

Let `franel n = sum (k <= n) (choose n k)^3` and let `binomialFranel`
be its binomial transform with parameter four. This file proves the
Franel recurrence by an explicit telescoping certificate and derives
the Mathar--Jin recurrence for that transform by finite-sum algebra.
It also independently proves the recurrence for the central-binomial
auxiliary sum `triangleSum`.

For the mathematical context and the representation
`6 * a(n) = binomialFranel n` for positive `n`, see Juntao Jin,
*An Explicit Formula and a Recurrence for OEIS A265233*, Journal of Integer Sequences
29 (2026), Article 26.5.3:
https://cs.uwaterloo.ca/journals/JIS/VOL29/Jin/jin48.pdf

The theorems in this file concern the displayed explicit rational sums.
The identification with the original array-counting definition and the
analytic asymptotic transfer are separate statements.
-/

open Finset
namespace A265233

/-- The central-binomial summand for the triangular-lattice constant term. -/
def term (n k : ℕ) : ℚ := (n.choose k : ℚ)^2 * (Nat.centralBinom k : ℚ)

lemma choose_up (n k : ℕ) :
    ((n : ℚ) + 1) * (n.choose k : ℚ) =
      ((n : ℚ) + 1 - k) * ((n + 1).choose k : ℚ) := by
  by_cases hk : k ≤ n + 1
  · have h := congrArg (fun z : ℕ => (z : ℚ)) (Nat.choose_mul_succ_eq n k)
    push_cast [Nat.cast_sub hk] at h
    linear_combination h
  · simp [Nat.choose_eq_zero_of_lt (show n < k by omega),
      Nat.choose_eq_zero_of_lt (show n + 1 < k by omega)]

lemma term_up (n k : ℕ) :
    ((n : ℚ) + 1)^2 * term n k = ((n : ℚ) + 1 - k)^2 * term (n + 1) k := by
  have h := congrArg (fun z : ℚ => z^2 * (Nat.centralBinom k : ℚ)) (choose_up n k)
  dsimp [term]
  linear_combination h

lemma choose_right (n k : ℕ) :
    (n.choose (k + 1) : ℚ) * ((k : ℚ) + 1) =
      (n.choose k : ℚ) * ((n : ℚ) - k) := by
  by_cases hk : k ≤ n
  · have h := congrArg (fun z : ℕ => (z : ℚ)) (Nat.choose_succ_right_eq n k)
    push_cast [Nat.cast_sub hk] at h
    exact h
  · simp [Nat.choose_eq_zero_of_lt (show n < k by omega),
      Nat.choose_eq_zero_of_lt (show n < k + 1 by omega)]

lemma term_right (n k : ℕ) :
    ((k : ℚ) + 1)^3 * term n (k + 1) =
      2 * (2 * k + 1) * ((n : ℚ) - k)^2 * term n k := by
  have hc := congrArg (fun z : ℕ => (z : ℚ)) (Nat.succ_mul_centralBinom_succ k)
  push_cast at hc
  unfold term
  calc
    _ = ((n.choose (k + 1) : ℚ) * ((k : ℚ) + 1))^2 *
        (((k : ℚ) + 1) * (Nat.centralBinom (k + 1) : ℚ)) := by ring
    _ = ((n.choose k : ℚ) * ((n : ℚ) - k))^2 *
        (2 * (2 * k + 1) * (Nat.centralBinom k : ℚ)) := by rw [choose_right, hc]
    _ = _ := by ring

def certificate (n k : ℕ) : ℚ :=
  (k : ℚ)^3 * (3 * k - 4 * n) * term n k

lemma term_certificate (n k : ℕ) :
    ((n : ℚ) + 2)^2 *
      (((n : ℚ) + 2)^2 * term (n + 2) k -
        (10 * ((n : ℚ) + 2)^2 - 10 * ((n : ℚ) + 2) + 3) * term (n + 1) k +
        9 * ((n : ℚ) + 1)^2 * term n k) =
      certificate (n + 2) (k + 1) - certificate (n + 2) k := by
  have h0 := term_up n k
  have h1 := term_up (n + 1) k
  have hr := term_right (n + 2) k
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h1 hr
  unfold certificate
  push_cast
  linear_combination
    9 * ((n : ℚ) + 2)^2 * h0 +
    (9 * ((n : ℚ) + 1 - k)^2 -
      (10 * ((n : ℚ) + 2)^2 - 10 * ((n : ℚ) + 2) + 3)) * h1 -
    (3 * ((k : ℚ) + 1) - 4 * ((n : ℚ) + 2)) * hr

/-- An explicit auxiliary sum, proved to satisfy its own recurrence below. -/
def triangleSum (n : ℕ) : ℚ := ∑ k ∈ range (n + 1), term n k

lemma term_above (n k : ℕ) (hk : n < k) : term n k = 0 := by
  simp [term, Nat.choose_eq_zero_of_lt hk]

theorem triangleSum_recurrence (n : ℕ) :
    ((n : ℚ) + 2)^2 * triangleSum (n + 2) =
      (10 * ((n : ℚ) + 2)^2 - 10 * ((n : ℚ) + 2) + 3) * triangleSum (n + 1) -
        9 * ((n : ℚ) + 1)^2 * triangleSum n := by
  have hsum := Finset.sum_congr rfl (fun k (_ : k ∈ range (n + 3)) => term_certificate n k)
  have hzero : (∑ k ∈ range (n + 3),
      (certificate (n + 2) (k + 1) - certificate (n + 2) k)) = 0 := by
    rw [Finset.sum_range_sub]
    simp [certificate, term_above (n + 2) (n + 3) (by omega)]
  have hprev : (∑ k ∈ range (n + 3), term (n + 1) k) = triangleSum (n + 1) := by
    rw [show n + 3 = (n + 2) + 1 by omega, Finset.sum_range_succ]
    simp [term_above (n + 1) (n + 2) (by omega), triangleSum]
  have hprevprev : (∑ k ∈ range (n + 3), term n k) = triangleSum n := by
    rw [show n + 3 = (n + 2) + 1 by omega, Finset.sum_range_succ,
      show n + 2 = (n + 1) + 1 by omega, Finset.sum_range_succ]
    simp [term_above n (n + 2) (by omega), term_above n (n + 1) (by omega), triangleSum]
  rw [hzero] at hsum
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  rw [hprev, hprevprev] at hsum
  have hcur : (∑ k ∈ range (n + 3), term (n + 2) k) = triangleSum (n + 2) := by
    simp only [triangleSum, Nat.add_assoc]
  rw [hcur] at hsum
  have hn : ((n : ℚ) + 2)^2 ≠ 0 := by positivity
  apply (mul_left_cancel₀ hn)
  linear_combination hsum

/-- The summand in the ordinary Franel numbers. -/
def franelTerm (n k : ℕ) : ℚ := (n.choose k : ℚ)^3

/-- The ordinary Franel number, defined as a finite sum of binomial cubes. -/
def franel (n : ℕ) : ℚ := ∑ k ∈ range (n + 1), franelTerm n k

lemma franelTerm_up (n k : ℕ) :
    ((n : ℚ) + 1)^3 * franelTerm n k =
      ((n : ℚ) + 1 - k)^3 * franelTerm (n + 1) k := by
  have h := congrArg (fun z : ℚ => z^3) (choose_up n k)
  unfold franelTerm
  linear_combination h

lemma franelTerm_right (n k : ℕ) :
    ((k : ℚ) + 1)^3 * franelTerm n (k + 1) =
      ((n : ℚ) - k)^3 * franelTerm n k := by
  have h := congrArg (fun z : ℚ => z^3) (choose_right n k)
  unfold franelTerm
  linear_combination h

/-- A polynomial certificate; clearing denominators keeps the proof algebraic. -/
def franelCertificatePolynomial (n k : ℚ) : ℚ :=
  4*k^3 + (6-18*n)*k^2 + (27*n^2-15*n)*k - 14*n^3 + 10*n^2

def franelCertificate (n k : ℕ) : ℚ :=
  (k : ℚ)^3 * franelCertificatePolynomial n k * franelTerm n k

lemma franelTerm_certificate (n k : ℕ) :
    ((n : ℚ) + 2)^3 * ((n : ℚ) + 1) *
      (((n : ℚ) + 2)^2 * franelTerm (n + 2) k -
        (7*((n : ℚ) + 2)^2 - 7*((n : ℚ) + 2) + 2) * franelTerm (n + 1) k -
        8*((n : ℚ) + 1)^2 * franelTerm n k) =
      franelCertificate (n + 2) (k + 1) - franelCertificate (n + 2) k := by
  have h0 := franelTerm_up n k
  have h1 := franelTerm_up (n + 1) k
  have hr := franelTerm_right (n + 2) k
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h1 hr
  unfold franelCertificate franelCertificatePolynomial
  push_cast
  linear_combination
    -8*((n : ℚ) + 2)^3 * h0 +
    (-(7*((n : ℚ) + 2)^2 - 7*((n : ℚ) + 2) + 2)*((n : ℚ) + 1) -
      8*((n : ℚ) + 1 - k)^3) * h1 -
    (4*((k : ℚ) + 1)^3 + (6-18*((n : ℚ) + 2))*((k : ℚ) + 1)^2 +
      (27*((n : ℚ) + 2)^2-15*((n : ℚ) + 2))*((k : ℚ) + 1) -
        14*((n : ℚ) + 2)^3+10*((n : ℚ) + 2)^2) * hr

lemma franelTerm_above (n k : ℕ) (hk : n < k) : franelTerm n k = 0 := by
  simp [franelTerm, Nat.choose_eq_zero_of_lt hk]

theorem franel_recurrence (n : ℕ) :
    ((n : ℚ) + 2)^2 * franel (n + 2) =
      (7*((n : ℚ) + 2)^2 - 7*((n : ℚ) + 2) + 2) * franel (n + 1) +
        8*((n : ℚ) + 1)^2 * franel n := by
  have hsum := Finset.sum_congr rfl (fun k (_ : k ∈ range (n + 3)) => franelTerm_certificate n k)
  have hzero : (∑ k ∈ range (n + 3),
      (franelCertificate (n + 2) (k + 1) - franelCertificate (n + 2) k)) = 0 := by
    rw [Finset.sum_range_sub]
    simp [franelCertificate, franelTerm_above (n + 2) (n + 3) (by omega)]
  have hprev : (∑ k ∈ range (n + 3), franelTerm (n + 1) k) = franel (n + 1) := by
    rw [show n + 3 = (n + 2) + 1 by omega, Finset.sum_range_succ]
    simp [franelTerm_above (n + 1) (n + 2) (by omega), franel]
  have hprevprev : (∑ k ∈ range (n + 3), franelTerm n k) = franel n := by
    rw [show n + 3 = (n + 2) + 1 by omega, Finset.sum_range_succ,
      show n + 2 = (n + 1) + 1 by omega, Finset.sum_range_succ]
    simp [franelTerm_above n (n + 2) (by omega), franelTerm_above n (n + 1) (by omega), franel]
  rw [hzero] at hsum
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  rw [hprev, hprevprev] at hsum
  have hcur : (∑ k ∈ range (n + 3), franelTerm (n + 2) k) = franel (n + 2) := by
    simp only [franel, Nat.add_assoc]
  rw [hcur] at hsum
  have hn : ((n : ℚ) + 2)^3 * ((n : ℚ) + 1) ≠ 0 := by positivity
  apply (mul_left_cancel₀ hn)
  linear_combination hsum

def weight (n k : ℕ) : ℚ := (n.choose k : ℚ) * 4^(n-k)

lemma weight_above (n k : ℕ) (hk : n < k) : weight n k = 0 := by
  simp [weight, Nat.choose_eq_zero_of_lt hk]

lemma weight_up (n k : ℕ) :
    4*((n : ℚ) + 1)*weight n k = ((n : ℚ) + 1-k)*weight (n+1) k := by
  by_cases hk : k ≤ n
  · have he : n+1-k = (n-k)+1 := by omega
    unfold weight
    rw [he, pow_succ]
    linear_combination 4*(4:ℚ)^(n-k)*(choose_up n k)
  · by_cases hk1 : k = n+1
    · subst k
      simp [weight, Nat.choose_succ_self]
    · simp [weight_above n k (by omega), weight_above (n+1) k (by omega)]

lemma weight_right (n k : ℕ) :
    4*((k : ℚ) + 1)*weight n (k+1) = ((n : ℚ)-k)*weight n k := by
  by_cases hk : k < n
  · have he : n-k = (n-(k+1))+1 := by omega
    unfold weight
    rw [he, pow_succ]
    linear_combination 4*(4:ℚ)^(n-(k+1))*(choose_right n k)
  · by_cases hkn : k = n
    · subst k
      simp [weight_above n (n+1) (by omega)]
    · simp [weight_above n k (by omega), weight_above n (k+1) (by omega)]

def franelResidual (k : ℕ) : ℚ :=
  (k : ℚ)^3*franel k -
    k*(7*(k : ℚ)^2-7*k+2)*franel (k-1) - 8*k*((k : ℚ)-1)^2*franel (k-2)

lemma franelResidual_zero (k : ℕ) : franelResidual k = 0 := by
  rcases k with _ | k
  · simp [franelResidual]
  rcases k with _ | n
  · norm_num [franelResidual, franel, franelTerm, Finset.sum_range_succ]
  · have h := franel_recurrence n
    change franelResidual (n+2) = 0
    unfold franelResidual
    rw [show n+2-1 = n+1 by omega, show n+2-2 = n by omega]
    push_cast
    linear_combination ((n:ℚ)+2)*h

/-- The adjoint polynomial for the fourfold binomial transform. -/
def adjointPolynomial (n k : ℚ) : ℚ :=
  9*k^3 - 3*k^2*n + 3*k^2 - 2*k*n^2-k*n-2*n^2

lemma adjoint_identity (n k : ℕ) :
    4*(weight n k*(k:ℚ)^3*franel k -
      weight n (k+1)*((k:ℚ)+1)*(7*((k:ℚ)+1)^2-7*((k:ℚ)+1)+2)*franel k -
      8*weight n (k+2)*((k:ℚ)+2)*((k:ℚ)+1)^2*franel k) =
        adjointPolynomial n k * weight n k * franel k := by
  have h1 := weight_right n k
  have h2 := weight_right n (k+1)
  simp only [Nat.cast_add, Nat.cast_one] at h2
  unfold adjointPolynomial
  linear_combination
    -((7*(k:ℚ)^2+7*k+2) + 2*((k:ℚ)+1)*((n:ℚ)-k-1))*franel k*h1 -
      8*((k:ℚ)+1)^2*franel k*h2

lemma sum_shift (f : ℕ → ℚ) (N : ℕ) (h0 : f 0 = 0) (hN : f N = 0) :
    (∑ k ∈ range N, f k) = ∑ k ∈ range N, f (k+1) := by
  have h1 := Finset.sum_range_succ f N
  have h2 := Finset.sum_range_succ' f N
  rw [hN, add_zero] at h1
  rw [h0, add_zero] at h2
  exact h1.symm.trans h2

lemma sum_shift_two (f : ℕ → ℚ) (N : ℕ) (h0 : f 0 = 0) (h1 : f 1 = 0)
    (hN : f N = 0) (hN1 : f (N+1) = 0) :
    (∑ k ∈ range N, f k) = ∑ k ∈ range N, f (k+2) := by
  rw [sum_shift f N h0 hN]
  exact sum_shift (fun k => f (k+1)) N h1 hN1

theorem adjoint_sum (n N : ℕ) (hN : n < N) :
    (∑ k ∈ range N, adjointPolynomial n k * weight n k * franel k) = 0 := by
  let f1 : ℕ → ℚ := fun k => weight n k * k *
    (7*(k:ℚ)^2-7*k+2)*franel (k-1)
  let f2 : ℕ → ℚ := fun k => 8*weight n k*k*((k:ℚ)-1)^2*franel (k-2)
  have hz : (∑ k ∈ range N, weight n k * franelResidual k) = 0 := by
    simp only [franelResidual_zero, mul_zero, Finset.sum_const_zero]
  have hexpr (k : ℕ) : weight n k * franelResidual k =
      weight n k*(k:ℚ)^3*franel k - f1 k - f2 k := by
    dsimp [franelResidual, f1, f2]
    ring
  simp_rw [hexpr] at hz
  simp only [Finset.sum_sub_distrib] at hz
  have hs1 := sum_shift f1 N (by simp [f1]) (by simp [f1, weight_above n N hN])
  have hs2 := sum_shift_two f2 N (by simp [f2]) (by simp [f2])
    (by simp [f2, weight_above n N hN])
    (by simp [f2, weight_above n (N+1) (by omega)])
  have hpoint (k : ℕ) : adjointPolynomial n k * weight n k * franel k =
      4*(weight n k*(k:ℚ)^3*franel k - f1 (k+1) - f2 (k+2)) := by
    dsimp [f1, f2]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    linear_combination -(adjoint_identity n k)
  calc
    _ = ∑ k ∈ range N, 4*(weight n k*(k:ℚ)^3*franel k - f1 (k+1) - f2 (k+2)) := by
      apply Finset.sum_congr rfl
      intro k _
      exact hpoint k
    _ = 4*((∑ k ∈ range N, weight n k*(k:ℚ)^3*franel k) -
        (∑ k ∈ range N, f1 (k+1)) - (∑ k ∈ range N, f2 (k+2))) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    _ = 0 := by
      rw [← hs1, ← hs2]
      linear_combination 4*hz

/-- The explicit fourfold binomial transform of the Franel numbers. -/
def binomialFranel (n : ℕ) : ℚ := ∑ k ∈ range (n+1), weight n k * franel k

lemma weight_recurrence_identity (n k : ℕ) :
    4*((n:ℚ)+3) *
      (((n:ℚ)+3)^2*weight (n+3) k -
        (19*((n:ℚ)+3)^2-19*((n:ℚ)+3)+6)*weight (n+2) k +
        96*((n:ℚ)+2)^2*weight (n+1) k -
        144*((n:ℚ)+2)*((n:ℚ)+1)*weight n k) =
      adjointPolynomial (n+3) k * weight (n+3) k := by
  have h0 := weight_up n k
  have h1 := weight_up (n+1) k
  have h2 := weight_up (n+2) k
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h1 h2
  unfold adjointPolynomial
  linear_combination
    -144*((n:ℚ)+3)*((n:ℚ)+2)*h0 +
    (96*((n:ℚ)+3)*((n:ℚ)+2)-36*((n:ℚ)+3)*((n:ℚ)+1-k))*h1 +
    (-(19*((n:ℚ)+3)^2-19*((n:ℚ)+3)+6) +
      (24*((n:ℚ)+2)-9*((n:ℚ)+1-k))*((n:ℚ)+2-k))*h2

lemma binomialFranel_sum_eq (n N : ℕ) (hN : n < N) :
    (∑ k ∈ range N, weight n k * franel k) = binomialFranel n := by
  unfold binomialFranel
  symm
  apply Finset.sum_subset (Finset.range_mono (show n+1 ≤ N by omega))
  intro k _ hk
  have hnk : n < k := by
    simp only [Finset.mem_range] at hk
    omega
  simp [weight_above n k hnk]

/-- The Mathar--Jin recurrence for the explicit Franel representation of `6 * a(n)`.
The recurrence is derived from the finite sum, rather than assumed. -/
theorem binomialFranel_recurrence (n : ℕ) :
    ((n:ℚ)+3)^2*binomialFranel (n+3) =
      (19*((n:ℚ)+3)^2-19*((n:ℚ)+3)+6)*binomialFranel (n+2) -
        96*((n:ℚ)+2)^2*binomialFranel (n+1) +
        144*((n:ℚ)+2)*((n:ℚ)+1)*binomialFranel n := by
  have hpoint (k : ℕ) :
      4*((n:ℚ)+3) *
        (((n:ℚ)+3)^2*(weight (n+3) k * franel k) -
          (19*((n:ℚ)+3)^2-19*((n:ℚ)+3)+6)*(weight (n+2) k * franel k) +
          96*((n:ℚ)+2)^2*(weight (n+1) k * franel k) -
          144*((n:ℚ)+2)*((n:ℚ)+1)*(weight n k * franel k)) =
        adjointPolynomial (n+3) k * weight (n+3) k * franel k := by
    linear_combination franel k*(weight_recurrence_identity n k)
  have hsum := Finset.sum_congr rfl (fun k (_ : k ∈ range (n+4)) => hpoint k)
  have hz := adjoint_sum (n+3) (n+4) (by omega)
  simp only [Nat.cast_add, Nat.cast_ofNat] at hz
  rw [hz] at hsum
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [binomialFranel_sum_eq (n+3) (n+4) (by omega),
    binomialFranel_sum_eq (n+2) (n+4) (by omega),
    binomialFranel_sum_eq (n+1) (n+4) (by omega),
    binomialFranel_sum_eq n (n+4) (by omega)] at hsum
  have hn : 4*((n:ℚ)+3) ≠ 0 := by positivity
  apply mul_left_cancel₀ hn
  linear_combination hsum

theorem binomialFranel_initial :
    binomialFranel 0 = 1 ∧ binomialFranel 1 = 6 ∧ binomialFranel 2 = 42 := by
  norm_num [binomialFranel, weight, franel, franelTerm, Finset.sum_range_succ]

end A265233

