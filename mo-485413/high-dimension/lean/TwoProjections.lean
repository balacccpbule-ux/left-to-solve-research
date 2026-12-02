import Commutator

/-!
Every positive integer power of a product of two real orthogonal projections
satisfies the Frobenius upper bound. The proof is deterministic and valid in
every finite matrix size, with no rank or probability assumptions.
-/

noncomputable section

namespace MO485413.HighDimension

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section PositiveOrder

open scoped MatrixOrder Matrix.Norms.L2Operator

omit [DecidableEq ι] in
theorem orthogonal_projection_posSemidef (P : Matrix ι ι ℝ)
    (hPs : Pᵀ = P) (hPi : P * P = P) : P.PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hPs, hPi] using
    Matrix.posSemidef_conjTranspose_mul_self P

theorem projection_complement_posSemidef (P : Matrix ι ι ℝ)
    (hPs : Pᵀ = P) (hPi : P * P = P) : (1 - P).PosSemidef := by
  apply orthogonal_projection_posSemidef
  · simp only [Matrix.transpose_sub, Matrix.transpose_one, hPs]
  · calc
      (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hPi]; abel

theorem compressed_projection_positive_contraction (P Q : Matrix ι ι ℝ)
    (hPs : Pᵀ = P) (hPi : P * P = P)
    (hQs : Qᵀ = Q) (hQi : Q * Q = Q) :
    (P * Q * P).PosSemidef ∧ (1 - P * Q * P).PosSemidef := by
  constructor
  · have hQ := orthogonal_projection_posSemidef Q hQs hQi
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hPs] using
      hQ.conjTranspose_mul_mul_same P
  · have hIP := projection_complement_posSemidef P hPs hPi
    have hIQ := projection_complement_posSemidef Q hQs hQi
    have heq : Pᴴ * (1 - Q) * P = P - P * Q * P := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hPs, mul_sub, mul_one,
        sub_mul, hPi]
    have hmid : (P - P * Q * P).PosSemidef :=
      heq ▸ hIQ.conjTranspose_mul_mul_same P
    have h := hIP.add hmid
    convert h using 1
    abel

/-- Traces of powers of a positive contraction decrease with the exponent. -/
theorem positive_contraction_trace_antitone (G : Matrix ι ι ℝ)
    (hG : G.PosSemidef) (hIG : (1 - G).PosSemidef) :
    Antitone (fun n : ℕ => (G ^ n).trace) := by
  apply antitone_nat_of_succ_le
  intro n
  have hc : Commute (G ^ n) (1 - G) := by
    unfold Commute SemiconjBy
    rw [mul_sub, sub_mul, mul_one, one_mul, ← pow_succ, ← pow_succ']
  have hnon : 0 ≤ G ^ n * (1 - G) :=
    Commute.mul_nonneg (hG.pow n).nonneg hIG.nonneg hc
  have ht := hnon.posSemidef.trace_nonneg
  rw [mul_sub, mul_one, ← pow_succ, Matrix.trace_sub] at ht
  linarith

end PositiveOrder

theorem projection_product_left (P Q : Matrix ι ι ℝ) (hPi : P * P = P) (n : ℕ) :
    P * (P * Q) ^ (n + 1) = (P * Q) ^ (n + 1) := by
  have hPM : P * (P * Q) = P * Q := by rw [← mul_assoc, hPi]
  rw [pow_succ']
  rw [← mul_assoc, hPM]

theorem compressed_power (P Q : Matrix ι ι ℝ) (hPi : P * P = P) (n : ℕ) :
    (P * Q * P) ^ (n + 1) = (P * Q) ^ (n + 1) * P := by
  have hPM : P * (P * Q) = P * Q := by rw [← mul_assoc, hPi]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (P * Q * P) (n + 1), ih, pow_succ (P * Q) (n + 1)]
    calc
      ((P * Q) ^ (n + 1) * P) * (P * Q * P) =
          (P * Q) ^ (n + 1) * (P * (P * Q)) * P := by noncomm_ring
      _ = ((P * Q) ^ (n + 1) * (P * Q)) * P := by rw [hPM]

theorem product_power_trace_compressed (P Q : Matrix ι ι ℝ)
    (hPi : P * P = P) (n : ℕ) :
    ((P * Q) ^ (n + 1)).trace = ((P * Q * P) ^ (n + 1)).trace := by
  rw [compressed_power P Q hPi n, Matrix.trace_mul_comm,
    projection_product_left P Q hPi n]

theorem product_power_factor (P Q : Matrix ι ι ℝ) (hPi : P * P = P) (n : ℕ) :
    (P * Q) ^ (n + 1) = (P * Q * P) ^ n * (P * Q) := by
  have hGM : (P * Q * P) * (P * Q) = (P * Q) * (P * Q) := by
    calc
      (P * Q * P) * (P * Q) = (P * Q) * (P * P) * Q := by noncomm_ring
      _ = (P * Q) * (P * Q) := by rw [hPi]; noncomm_ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    calc
      ((P * Q * P) ^ n * (P * Q)) * (P * Q) =
          (P * Q * P) ^ n * ((P * Q) * (P * Q)) := by noncomm_ring
      _ = (P * Q * P) ^ n * ((P * Q * P) * (P * Q)) := by rw [hGM]
      _ = (P * Q * P) ^ (n + 1) * (P * Q) := by rw [pow_succ]; noncomm_ring

theorem product_power_mul_transpose (P Q : Matrix ι ι ℝ)
    (hPs : Pᵀ = P) (hPi : P * P = P)
    (hQs : Qᵀ = Q) (hQi : Q * Q = Q) (n : ℕ) :
    (P * Q) ^ (n + 1) * ((P * Q) ^ (n + 1))ᵀ =
      (P * Q * P) ^ (2 * n + 1) := by
  have hG : (P * Q * P)ᵀ = P * Q * P := by
    simp only [Matrix.transpose_mul, hPs, hQs]
    noncomm_ring
  have hMM : (P * Q) * (P * Q)ᵀ = P * Q * P := by
    rw [Matrix.transpose_mul, hPs, hQs]
    calc
      (P * Q) * (Q * P) = P * (Q * Q) * P := by noncomm_ring
      _ = P * Q * P := by rw [hQi]
  rw [product_power_factor P Q hPi n, Matrix.transpose_mul, Matrix.transpose_pow, hG]
  calc
    ((P * Q * P) ^ n * (P * Q)) * ((P * Q)ᵀ * (P * Q * P) ^ n) =
        ((P * Q * P) ^ n * ((P * Q) * (P * Q)ᵀ)) * (P * Q * P) ^ n := by
      noncomm_ring
    _ = ((P * Q * P) ^ n * (P * Q * P)) * (P * Q * P) ^ n := by rw [hMM]
    _ = (P * Q * P) ^ (2 * n + 1) := by
      rw [← pow_succ, ← pow_add]
      congr 1
      omega

section Frobenius

open scoped Matrix.Norms.Frobenius

theorem product_power_frobenius_trace (P Q : Matrix ι ι ℝ)
    (hPs : Pᵀ = P) (hPi : P * P = P)
    (hQs : Qᵀ = Q) (hQi : Q * Q = Q) (n : ℕ) :
    ‖(P * Q) ^ (n + 1)‖ ^ 2 = ((P * Q * P) ^ (2 * n + 1)).trace := by
  rw [← frobeniusSq_eq_norm_sq, frobeniusSq_eq_trace, Matrix.trace_mul_comm,
    product_power_mul_transpose P Q hPs hPi hQs hQi n]

/-- The requested universal upper bound, for all positive integer powers. -/
theorem two_projections_power_upper (P Q : Matrix ι ι ℝ)
    (hPs : Pᵀ = P) (hPi : P * P = P)
    (hQs : Qᵀ = Q) (hQi : Q * Q = Q) (s : ℕ) (hs : 1 ≤ s) :
    ‖(P * Q) ^ s‖ ^ 2 ≤ ((P * Q) ^ s).trace := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  rw [product_power_frobenius_trace P Q hPs hPi hQs hQi n,
    product_power_trace_compressed P Q hPi n]
  obtain ⟨hG, hIG⟩ := compressed_projection_positive_contraction P Q hPs hPi hQs hQi
  exact positive_contraction_trace_antitone (P * Q * P) hG hIG (by omega)

/-- For the first power the upper bound is always an equality. -/
theorem two_projections_first_power_equality (P Q : Matrix ι ι ℝ)
    (hPs : Pᵀ = P) (hPi : P * P = P)
    (hQs : Qᵀ = Q) (hQi : Q * Q = Q) : ‖P * Q‖ ^ 2 = (P * Q).trace := by
  simpa using (product_power_frobenius_trace P Q hPs hPi hQs hQi 0).trans
    (product_power_trace_compressed P Q hPi 0).symm

end Frobenius

#print axioms compressed_projection_positive_contraction
#print axioms positive_contraction_trace_antitone
#print axioms product_power_frobenius_trace
#print axioms two_projections_power_upper
#print axioms two_projections_first_power_equality

end MO485413.HighDimension
