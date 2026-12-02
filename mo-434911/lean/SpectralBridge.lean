import BinaryBridge
import MarkedPartitions

/-! The two binary operations on the signed factorial-weighted Stirling row. -/

namespace MO434911

open Finset

/-- Signed factorial-weighted evaluation of a row, including the harmless zero index. -/
def spectralEval (t : ℕ) (V : ℕ → ℤ) (m : ℕ) : ℤ :=
  ∑ i ∈ range (t + 1), (-1 : ℤ) ^ (t + i) * (i.factorial : ℤ) * (i : ℤ) ^ m * V i

/-- Appending a binary zero shifts the external exponent by one. -/
theorem spectralEval_zero (t m : ℕ) (V : ℕ → ℤ) :
    spectralEval t (fun i ↦ (i : ℤ) * V i) m = spectralEval t V (m + 1) := by
  unfold spectralEval
  apply sum_congr rfl
  intro i hi
  rw [pow_succ]
  ring

/-- Evaluation after a Stirling transition is the exponential difference. -/
theorem spectralEval_transition (t m : ℕ) (V : ℕ → ℤ) (hV : V (t + 1) = 0) :
    spectralEval (t + 1) (stirlingTransition V) m =
      ∑ i ∈ range (t + 1),
        (-1 : ℤ) ^ (t + i) * (i.factorial : ℤ) *
          (((i : ℤ) + 1) ^ (m + 1) - (i : ℤ) ^ (m + 1)) * V i := by
  let F (i : ℕ) : ℤ :=
    (-1 : ℤ) ^ (t + i) * (i.factorial : ℤ) * (i : ℤ) ^ (m + 1) * V i
  let H (i : ℕ) : ℤ :=
    (-1 : ℤ) ^ (t + i) * (i.factorial : ℤ) * ((i : ℤ) + 1) ^ (m + 1) * V i
  have hFzero : F 0 = 0 := by simp [F]
  have hFtop : F (t + 1) = 0 := by simp [F, hV]
  have hsumF : (∑ i ∈ range (t + 1), F (i + 1)) =
      ∑ i ∈ range (t + 1), F i := by
    have hs := sum_range_succ' F (t + 1)
    rw [sum_range_succ, hFzero, hFtop] at hs
    simpa using hs.symm
  unfold spectralEval
  rw [sum_range_succ']
  simp only [stirlingTransition, mul_zero, add_zero]
  calc
    _ = ∑ i ∈ range (t + 1), (H i - F (i + 1)) := by
      apply sum_congr rfl
      intro i hi
      have hs₁ : (-1 : ℤ) ^ (t + 1 + (i + 1)) = (-1 : ℤ) ^ (t + i) := by
        rw [show t + 1 + (i + 1) = t + i + 2 by omega, pow_add]
        simp
      have hs₂ : (-1 : ℤ) ^ (t + (i + 1)) = -((-1 : ℤ) ^ (t + i)) := by
        rw [show t + (i + 1) = t + i + 1 by omega, pow_succ]
        ring
      simp only [H, F, hs₁, hs₂, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one, pow_succ]
      ring
    _ = (∑ i ∈ range (t + 1), H i) - ∑ i ∈ range (t + 1), F i := by
      rw [sum_sub_distrib, hsumF]
    _ = _ := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i hi
      simp only [H, F]
      ring

/-- Appending a binary one applies precisely the original truncated binomial transform. -/
theorem spectralEval_one (t m : ℕ) (V : ℕ → ℤ) (hV : V (t + 1) = 0) :
    spectralEval (t + 1) (stirlingTransition V) m =
      ∑ j ∈ range (m + 1), ((m + 1).choose j : ℤ) * spectralEval t V j := by
  rw [spectralEval_transition t m V hV]
  unfold spectralEval
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← truncated_binomial_power]
  rw [mul_sum, sum_mul]
  apply sum_congr rfl
  intro j hj
  ring

/-- A finite support bound grows by one under the Stirling transition. -/
theorem stirlingTransition_support (t : ℕ) (V : ℕ → ℤ)
    (hV : ∀ i, t < i → V i = 0) :
    ∀ i, t + 1 < i → stirlingTransition V i = 0 := by
  intro i hi
  cases i with
  | zero => omega
  | succ i =>
    simp only [stirlingTransition]
    rw [hV (i + 1) (by omega), hV i (by omega)]
    ring

theorem stirlingTransition_iterate_support (t p : ℕ) (V : ℕ → ℤ)
    (hV : ∀ i, t < i → V i = 0) :
    ∀ i, t + p < i → (stirlingTransition^[p] V) i = 0 := by
  induction p with
  | zero => simpa using hV
  | succ p ih =>
    rw [Function.iterate_succ_apply']
    simpa [Nat.add_assoc] using stirlingTransition_support (t + p)
      (stirlingTransition^[p] V) ih

/-- A run of ones propagates any finite spectral row through the binary recurrence. -/
theorem sequence_append_ones
    (a : ℕ → ℤ)
    (abin : ∀ v m, a (2 ^ m * (2 * v + 1)) =
      ∑ j ∈ range (m + 1), ((m + 1).choose j : ℤ) * a (2 ^ j * v))
    (v t : ℕ) (V : ℕ → ℤ)
    (hv : ∀ m, a (2 ^ m * v) = spectralEval t V m)
    (hV : ∀ i, t < i → V i = 0) (p m : ℕ) :
    a (2 ^ m * (2 ^ p * v + (2 ^ p - 1))) =
      spectralEval (t + p) (stirlingTransition^[p] V) m := by
  induction p generalizing m with
  | zero => simpa using hv m
  | succ p ih =>
    have hp : 1 ≤ 2 ^ p := by
      have hp' : 0 < (2 : ℕ) ^ p := by positivity
      omega
    have hw : 2 ^ (p + 1) * v + (2 ^ (p + 1) - 1) =
        2 * (2 ^ p * v + (2 ^ p - 1)) + 1 := by
      rw [pow_succ, show (2 ^ p * 2) * v = 2 * (2 ^ p * v) by ring]
      omega
    rw [hw, abin, show t + (p + 1) = (t + p) + 1 by omega,
      Function.iterate_succ_apply', spectralEval_one]
    · apply sum_congr rfl
      intro j hj
      rw [ih]
    · exact stirlingTransition_iterate_support t p V hV _ (by omega)

/-- The ordinary Stirling row advances by the same transition. -/
theorem stirlingTransition_ordinary (d : ℕ) :
    stirlingTransition (fun i ↦ (Nat.stirlingSecond d i : ℤ)) =
      (fun i ↦ (Nat.stirlingSecond (d + 1) i : ℤ)) := by
  funext i
  cases i <;> simp [stirlingTransition, Nat.stirlingSecond, Nat.cast_add, Nat.cast_mul]

theorem stirlingTransition_iterate_ordinary (d p : ℕ) :
    stirlingTransition^[p] (fun i ↦ (Nat.stirlingSecond d i : ℤ)) =
      (fun i ↦ (Nat.stirlingSecond (d + p) i : ℤ)) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [Function.iterate_succ_apply', ih, stirlingTransition_ordinary]
    simp [Nat.add_assoc]

/-- The row at the zero seed is the first ordinary Stirling row. -/
theorem spectralEval_initial (m : ℕ) :
    spectralEval 1 (fun i ↦ (Nat.stirlingSecond 1 i : ℤ)) m = 1 := by
  simp [spectralEval, sum_range_succ, Nat.stirlingSecond]

/-- The known all-ones formula follows from the original binomial transform. -/
theorem sequence_all_ones
    (a : ℕ → ℤ) (a0 : a 0 = 1)
    (abin : ∀ v m, a (2 ^ m * (2 * v + 1)) =
      ∑ j ∈ range (m + 1), ((m + 1).choose j : ℤ) * a (2 ^ j * v))
    (r m : ℕ) :
    a (2 ^ m * (2 ^ r - 1)) =
      spectralEval (r + 1) (fun i ↦ (Nat.stirlingSecond (r + 1) i : ℤ)) m := by
  have h := sequence_append_ones a abin 0 1
    (fun i ↦ (Nat.stirlingSecond 1 i : ℤ))
    (fun m ↦ by simpa [a0] using (spectralEval_initial m).symm)
    (fun i hi ↦ by simp [Nat.stirlingSecond_eq_zero_of_lt hi]) r m
  simpa [stirlingTransition_iterate_ordinary, Nat.add_comm] using h

/-- Binary word with a run of `r` ones, one zero, and then `p` ones. -/
theorem sequence_one_zero_word
    (a : ℕ → ℤ) (a0 : a 0 = 1)
    (abin : ∀ v m, a (2 ^ m * (2 * v + 1)) =
      ∑ j ∈ range (m + 1), ((m + 1).choose j : ℤ) * a (2 ^ j * v))
    (r p m : ℕ) :
    a (2 ^ m * (2 ^ (r + p + 1) - 2 ^ p - 1)) =
      spectralEval (r + p + 1) (markedPartitionRow (r + 1) p) m := by
  let V (i : ℕ) : ℤ := (i : ℤ) * (Nat.stirlingSecond (r + 1) i : ℤ)
  have hseed (k : ℕ) : a (2 ^ k * (2 * (2 ^ r - 1))) =
      spectralEval (r + 1) V k := by
    rw [show 2 ^ k * (2 * (2 ^ r - 1)) = 2 ^ (k + 1) * (2 ^ r - 1) by
      rw [pow_succ]; ring]
    rw [sequence_all_ones a a0 abin]
    exact (spectralEval_zero (r + 1) k _).symm
  have hsupp (i : ℕ) (hi : r + 1 < i) : V i = 0 := by
    simp [V, Nat.stirlingSecond_eq_zero_of_lt hi]
  have h := sequence_append_ones a abin (2 * (2 ^ r - 1)) (r + 1) V hseed hsupp p m
  have hpow : 2 ^ (r + p + 1) = 2 ^ p * 2 * 2 ^ r := by
    simp only [pow_add, pow_one]
    ring
  have hr : 1 ≤ 2 ^ r := by
    have hr' : 0 < (2 : ℕ) ^ r := by positivity
    omega
  have hp : 1 ≤ 2 ^ p := by
    have hp' : 0 < (2 : ℕ) ^ p := by positivity
    omega
  have hprefix : 2 ^ p * (2 * (2 ^ r - 1)) =
      2 ^ (r + p + 1) - 2 * 2 ^ p := by
    calc
      _ = (2 ^ p * 2) * (2 ^ r - 1) := by ring
      _ = (2 ^ p * 2) * 2 ^ r - (2 ^ p * 2) * 1 := Nat.mul_sub_left_distrib _ _ _
      _ = _ := by rw [← hpow]; congr 1; ring
  have hbound : 2 * 2 ^ p ≤ 2 ^ (r + p + 1) := by rw [hpow]; nlinarith
  have hword : 2 ^ p * (2 * (2 ^ r - 1)) + (2 ^ p - 1) =
      2 ^ (r + p + 1) - 2 ^ p - 1 := by rw [hprefix]; omega
  rw [hword] at h
  simpa only [markedPartitionRow, V, show r + 1 + p = r + p + 1 by omega] using h

/-- Full original recurrence-to-Stirling-row bridge, with no numerical bounds. -/
theorem original_recurrence_one_zero_spectral
    (a : ℕ → ℤ) (q : ℕ → ℕ) (a0 : a 0 = 1)
    (q_odd : ∀ v, q (2 * v + 1) = 0)
    (q_even : ∀ v, 0 < v → q (2 * v) = q v + 1)
    (a_odd : ∀ v, a (2 * v + 1) = a v)
    (a_even : ∀ v, 0 < v →
      a (2 * v) = a v + a (v - 2 ^ q v) + a (2 * v - 2 ^ q v))
    (r p m : ℕ) :
    a (2 ^ m * (2 ^ (r + p + 1) - 2 ^ p - 1)) =
      spectralEval (r + p + 1) (markedPartitionRow (r + 1) p) m := by
  apply sequence_one_zero_word a a0
  intro v k
  exact original_recurrence_binomial_bridge a q q_odd q_even a_odd a_even k v

/-- Original `n,p,m` indexing of the all-parameter spectral bridge. -/
theorem original_recurrence_spectral
    (a : ℕ → ℤ) (q : ℕ → ℕ) (a0 : a 0 = 1)
    (q_odd : ∀ v, q (2 * v + 1) = 0)
    (q_even : ∀ v, 0 < v → q (2 * v) = q v + 1)
    (a_odd : ∀ v, a (2 * v + 1) = a v)
    (a_even : ∀ v, 0 < v →
      a (2 * v) = a v + a (v - 2 ^ q v) + a (2 * v - 2 ^ q v))
    (n p m : ℕ) (hpn : p < n) :
    a (2 ^ m * (2 ^ n - 2 ^ p - 1)) =
      spectralEval n (markedPartitionRow (n - p) p) m := by
  have h := original_recurrence_one_zero_spectral a q a0 q_odd q_even a_odd a_even
    (n - p - 1) p m
  have hn : n - p - 1 + p + 1 = n := by omega
  have hd : n - p - 1 + 1 = n - p := by omega
  simpa only [hn, hd] using h

end MO434911
