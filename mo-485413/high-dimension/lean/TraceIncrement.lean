import Mathlib

/-!
Exact finite-dimensional real matrix algebra for the trace-defect increment
under one orthogonal hyperplane projection. No probability or asymptotics.
-/

noncomputable section

open Matrix

namespace MO485413.TraceIncrement

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι ℝ

def projection (v : ι → ℝ) : Mat := 1 - Matrix.vecMulVec v v

def sym (A : Mat) : Mat := (1/2 : ℝ) • (A + Aᵀ)

def H (A : Mat) : Mat := A * Aᵀ - sym A

def defect (A : Mat) : ℝ := A.trace - (A * Aᵀ).trace

omit [Fintype ι] in
theorem projection_transpose (v : ι → ℝ) : (projection v)ᵀ = projection v := by
  ext i j
  simp [projection, Matrix.transpose_apply, Matrix.vecMulVec, Matrix.one_apply, eq_comm, mul_comm]

theorem projection_mul_self (v : ι → ℝ) (hv : v ⬝ᵥ v = 1) :
    projection v * projection v = projection v := by
  have he : Matrix.vecMulVec v v * Matrix.vecMulVec v v = Matrix.vecMulVec v v := by
    rw [Matrix.vecMulVec_mul_vecMulVec, hv, one_smul]
  unfold projection
  noncomm_ring [he]

omit [DecidableEq ι] in
theorem trace_outer_mul (A : Mat) (v : ι → ℝ) :
    (Matrix.vecMulVec v v * A).trace = v ⬝ᵥ (A *ᵥ v) := by
  rw [Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

theorem projection_trace (A : Mat) (v : ι → ℝ) :
    (projection v * A).trace = A.trace - v ⬝ᵥ (A *ᵥ v) := by
  rw [projection, sub_mul, one_mul, Matrix.trace_sub, trace_outer_mul]

omit [DecidableEq ι] in
theorem sym_quadratic (A : Mat) (v : ι → ℝ) :
    v ⬝ᵥ (sym A *ᵥ v) = v ⬝ᵥ (A *ᵥ v) := by
  simp [sym, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, Matrix.dotProduct_transpose_mulVec]
  ring

theorem projected_square_trace (A : Mat) (v : ι → ℝ) (hv : v ⬝ᵥ v = 1) :
    ((projection v * A) * (projection v * A)ᵀ).trace =
      (A * Aᵀ).trace - v ⬝ᵥ ((A * Aᵀ) *ᵥ v) := by
  rw [Matrix.transpose_mul, projection_transpose]
  calc
    ((projection v * A) * (Aᵀ * projection v)).trace =
        (projection v * (A * Aᵀ) * projection v).trace := by
          congr 1
          noncomm_ring
    _ = (projection v * projection v * (A * Aᵀ)).trace :=
      Matrix.trace_mul_cycle _ _ _
    _ = (projection v * (A * Aᵀ)).trace := by rw [projection_mul_self v hv]
    _ = _ := projection_trace _ _

theorem defect_increment (A : Mat) (v : ι → ℝ) (hv : v ⬝ᵥ v = 1) :
    defect (projection v * A) = defect A + v ⬝ᵥ (H A *ᵥ v) := by
  unfold defect
  rw [projection_trace, projected_square_trace A v hv]
  simp only [H, Matrix.sub_mulVec, dotProduct_sub, sym_quadratic]
  ring

theorem trace_increment (A : Mat) (v : ι → ℝ) (hv : v ⬝ᵥ v = 1) :
    (projection v * A).trace - ((projection v * A) * (projection v * A)ᵀ).trace =
      A.trace - (A * Aᵀ).trace +
        v ⬝ᵥ ((A * Aᵀ - (1/2 : ℝ) • (A + Aᵀ)) *ᵥ v) :=
  defect_increment A v hv

omit [DecidableEq ι] in
theorem H_transpose (A : Mat) : (H A)ᵀ = H A := by
  simp [H, sym, Matrix.transpose_mul, add_comm]

omit [DecidableEq ι] in
theorem H_trace (A : Mat) : (H A).trace = -defect A := by
  simp [H, sym, defect, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add]
  ring

theorem H_square_trace (A : Mat) :
    (H A ^ 2).trace = ((A * Aᵀ) ^ 2).trace - 2 * (A ^ 2 * Aᵀ).trace +
      (1/2 : ℝ) * (A ^ 2).trace + (1/2 : ℝ) * (A * Aᵀ).trace := by
  have hcross : (A * Aᵀ * Aᵀ).trace = (A ^ 2 * Aᵀ).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul]
    simp only [Matrix.transpose_transpose, pow_two]
    rw [← Matrix.mul_assoc]
  have hcycle : (Aᵀ * (A * Aᵀ)).trace = (A ^ 2 * Aᵀ).trace := by
    rw [Matrix.trace_mul_comm]
    exact hcross
  have hAA : (Aᵀ * A).trace = (A * Aᵀ).trace := Matrix.trace_mul_comm _ _
  have hexpand : H A ^ 2 =
      (A * Aᵀ) ^ 2 - (1/2 : ℝ) • (A * Aᵀ * A) -
      (1/2 : ℝ) • (A * Aᵀ * Aᵀ) - (1/2 : ℝ) • (A * (A * Aᵀ)) -
      (1/2 : ℝ) • (Aᵀ * (A * Aᵀ)) +
      (1/4 : ℝ) • (A ^ 2) + (1/4 : ℝ) • (A * Aᵀ) +
      (1/4 : ℝ) • (Aᵀ * A) + (1/4 : ℝ) • (Aᵀ * Aᵀ) := by
    simp only [H, sym, pow_two, mul_sub, sub_mul, mul_add, add_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul]
    module
  rw [hexpand]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_transpose_mul, hcross, hcycle, hAA]
  have hleft : (A * Aᵀ * A).trace = (A ^ 2 * Aᵀ).trace := by
    rw [Matrix.trace_mul_cycle, pow_two]
  have hright : (A * (A * Aᵀ)).trace = (A ^ 2 * Aᵀ).trace := by rw [← Matrix.mul_assoc, pow_two]
  rw [hleft, hright]
  simp only [pow_two]
  ring

#print axioms defect_increment
#print axioms trace_increment
#print axioms H_square_trace

end MO485413.TraceIncrement
