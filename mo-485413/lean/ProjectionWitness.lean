import Mathlib

/-!
An exact three-projection certificate in the basis formed by the normals.
The Gram matrix has diagonal 1 and off-diagonal c. Projection matrices are
oblique in standard coordinates, and self-adjoint for this Gram matrix.
-/

noncomputable section

open Matrix Polynomial

namespace MO485413

variable {R : Type*} [CommRing R]

namespace General3

/-! Here x, y, z are the inner products of normal pairs (0,1), (0,2), (1,2). -/

def gram (x y z : R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, x, y; x, 1, z; y, z, 1]

def proj0 (x y : R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, -x, -y; 0, 1, 0; 0, 0, 1]

def proj1 (x z : R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, 0, 0; -x, 0, -z; 0, 0, 1]

def proj2 (y z : R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, 0, 0; 0, 1, 0; -y, -z, 0]

def product (x y z : R) : Matrix (Fin 3) (Fin 3) R :=
  proj2 y z * proj1 x z * proj0 x y

theorem product_eq (x y z : R) : product x y z =
    !![0, -x, -y; 0, x^2, x*y-z;
      0, x*y-x^2*z, y^2+z^2-x*y*z] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [product, proj0, proj1, proj2, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem projections_idempotent (x y z : R) :
    proj0 x y ^ 2 = proj0 x y ∧
    proj1 x z ^ 2 = proj1 x z ∧ proj2 y z ^ 2 = proj2 y z := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [proj0, pow_two, Matrix.mul_apply, Fin.sum_univ_succ]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [proj1, pow_two, Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [proj2, pow_two, Matrix.mul_apply, Fin.sum_univ_succ]

theorem projections_gram_selfadjoint (x y z : R) :
    (proj0 x y)ᵀ * gram x y z = gram x y z * proj0 x y ∧
    (proj1 x z)ᵀ * gram x y z = gram x y z * proj1 x z ∧
    (proj2 y z)ᵀ * gram x y z = gram x y z * proj2 y z := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [proj0, gram, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [proj1, gram, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [proj2, gram, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]

theorem product_trace (x y z : R) :
    (product x y z).trace = x^2+y^2+z^2-x*y*z := by
  rw [product_eq]
  simp [Matrix.trace, Fin.sum_univ_succ]
  ring

theorem product_det (x y z : R) : (product x y z).det = 0 := by
  rw [product_eq, Matrix.det_fin_three]
  simp

theorem product_charpoly (x y z : R) : (product x y z).charpoly =
    (X : R[X]) * (X^2 - C (x^2+y^2+z^2-x*y*z)*X + C (x*y*z)) := by
  rw [product_eq, Matrix.charpoly, Matrix.det_fin_three]
  simp
  ring

theorem product_square_trace (x y z : R) :
    (product x y z ^ 2).trace = (x^2+y^2+z^2-x*y*z)^2 - 2*x*y*z := by
  rw [product_eq]
  simp [pow_two, Matrix.trace, Fin.sum_univ_succ]
  ring

end General3

def gram (c : R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, c, c; c, 1, c; c, c, 1]

def proj0 (c : R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, -c, -c; 0, 1, 0; 0, 0, 1]

def proj1 (c : R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, 0, 0; -c, 0, -c; 0, 0, 1]

def proj2 (c : R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, 0, 0; 0, 1, 0; -c, -c, 0]

def product (c : R) : Matrix (Fin 3) (Fin 3) R :=
  proj2 c * proj1 c * proj0 c

theorem product_eq (c : R) : product c =
    !![0, -c, -c; 0, c^2, c^2-c; 0, c^2-c^3, 2*c^2-c^3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [product, proj0, proj1, proj2, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem projections_idempotent (c : R) :
    proj0 c ^ 2 = proj0 c ∧ proj1 c ^ 2 = proj1 c ∧ proj2 c ^ 2 = proj2 c := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [proj0, pow_two, Matrix.mul_apply, Fin.sum_univ_succ]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [proj1, pow_two, Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [proj2, pow_two, Matrix.mul_apply, Fin.sum_univ_succ]

theorem projections_gram_selfadjoint (c : R) :
    (proj0 c)ᵀ * gram c = gram c * proj0 c ∧
    (proj1 c)ᵀ * gram c = gram c * proj1 c ∧
    (proj2 c)ᵀ * gram c = gram c * proj2 c := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [proj0, gram, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [proj1, gram, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [proj2, gram, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]

theorem product_trace (c : R) : (product c).trace = 3*c^2-c^3 := by
  rw [product_eq]
  simp [Matrix.trace, Fin.sum_univ_succ]
  ring

theorem product_det (c : R) : (product c).det = 0 := by
  rw [product_eq, Matrix.det_fin_three]
  simp

theorem product_charpoly (c : R) : (product c).charpoly =
    (X : R[X]) * (X^2 - C (3*c^2-c^3)*X + C (c^3)) := by
  rw [product_eq, Matrix.charpoly, Matrix.det_fin_three]
  simp [Polynomial.C_ofNat]
  ring

theorem product_square_trace (c : R) :
    (product c ^ 2).trace = (3*c^2-c^3)^2 - 2*c^3 := by
  rw [product_eq]
  simp [pow_two, Matrix.trace, Fin.sum_univ_succ]
  ring

theorem quarter_square_trace :
    (product (1/4 : ℚ) ^ 2).trace = -7/4096 := by
  rw [product_square_trace]
  norm_num

theorem quarter_real_square_trace :
    (product (1/4 : ℝ) ^ 2).trace = -7/4096 := by
  rw [product_square_trace]
  norm_num

theorem gram_quadratic (c : R) (x : Fin 3 → R) :
    x ⬝ᵥ (gram c *ᵥ x) =
      (1-c) * ((x 0)^2 + (x 1)^2 + (x 2)^2) + c * (x 0+x 1+x 2)^2 := by
  simp [gram, dotProduct, Matrix.mulVec, Fin.sum_univ_succ]
  ring

theorem gram_quarter_posDef : (gram (1/4 : ℝ)).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [gram, Matrix.conjTranspose_apply]
  · intro x hx
    have hpos : 0 < (x 0)^2 + (x 1)^2 + (x 2)^2 := by
      by_contra h
      have hs : (x 0)^2 + (x 1)^2 + (x 2)^2 ≤ 0 := le_of_not_gt h
      have h0 : x 0 = 0 := by
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      have h1 : x 1 = 0 := by
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      have h2 : x 2 = 0 := by
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      apply hx
      ext i
      fin_cases i <;> assumption
    simp only [star_trivial]
    rw [gram_quadratic]
    nlinarith [sq_nonneg (x 0+x 1+x 2)]

namespace RationalEuclidean

/-- Three rational unit normals in ordinary Euclidean three-space. -/
def normal (i : Fin 3) : Fin 3 → ℚ :=
  fun j => if i.val = j.val then -7/43 else 30/43

def projection (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℚ :=
  1 - Matrix.vecMulVec (normal i) (normal i)

def walk : Matrix (Fin 3) (Fin 3) ℚ :=
  projection 2 * projection 1 * projection 0

theorem normal_dot (i j : Fin 3) :
    normal i ⬝ᵥ normal j = if i = j then 1 else 480/1849 := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  fin_cases i <;> fin_cases j <;>
    norm_num [normal, dotProduct, Fin.sum_univ_succ, h02, h12, h20, h21]

theorem normal_unit (i : Fin 3) : normal i ⬝ᵥ normal i = 1 := by
  simp [normal_dot]

theorem walk_square_trace :
    (walk ^ 2).trace = -35275682635776000/39959630797262576401 := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  norm_num [walk, projection, normal, pow_two, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_succ, Matrix.vecMulVec, Matrix.one_apply, h02, h12, h20, h21]

theorem walk_square_trace_neg : (walk ^ 2).trace < 0 := by
  rw [walk_square_trace]
  norm_num

end RationalEuclidean

#print axioms product_charpoly
#print axioms quarter_square_trace
#print axioms gram_quarter_posDef
#print axioms RationalEuclidean.walk_square_trace_neg
#print axioms General3.product_charpoly
#print axioms General3.projections_idempotent
#print axioms General3.projections_gram_selfadjoint
#print axioms General3.product_square_trace

end MO485413
