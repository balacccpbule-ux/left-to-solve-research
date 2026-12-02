import Mathlib

/-!
Exact variance of a real symmetric quadratic form from supplied spherical
second and fourth coordinate moments. All integrability assumptions are stated;
the theorem does not assume or construct the uniform sphere distribution.
-/

noncomputable section

open MeasureTheory Matrix
open scoped BigOperators

namespace MO485413.SphericalVariance

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
variable [MeasurableSpace Ω] {μ : Measure Ω}

def delta (i j : ι) : ℝ := if i = j then 1 else 0

def quadratic (H : Matrix ι ι ℝ) (v : Ω → ι → ℝ) (ω : Ω) : ℝ :=
  ∑ i, ∑ j, H i j * (v ω i * v ω j)

def normalizedTrace (H : Matrix ι ι ℝ) : ℝ := H.trace / Fintype.card ι

omit [DecidableEq ι] [MeasurableSpace Ω] in
theorem quadratic_eq_dotProduct (H : Matrix ι ι ℝ) (v : Ω → ι → ℝ) (ω : Ω) :
    quadratic H v ω = v ω ⬝ᵥ (H *ᵥ v ω) := by
  simp only [quadratic, Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [DecidableEq ι] [MeasurableSpace Ω] in
theorem quadratic_square_expand (H : Matrix ι ι ℝ) (v : Ω → ι → ℝ) (ω : Ω) :
    quadratic H v ω ^ 2 =
      ∑ i, ∑ j, ∑ k, ∑ l,
        (H i j * H k l) * (v ω i * v ω j * v ω k * v ω l) := by
  simp only [quadratic, pow_two, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

omit [DecidableEq ι] in
theorem integrable_quadratic (H : Matrix ι ι ℝ) (v : Ω → ι → ℝ)
    (h2 : ∀ i j, Integrable (fun ω => v ω i * v ω j) μ) :
    Integrable (quadratic H v) μ := by
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  exact (h2 i j).const_mul _

omit [DecidableEq ι] in
theorem integrable_quadratic_square (H : Matrix ι ι ℝ) (v : Ω → ι → ℝ)
    (h4 : ∀ i j k l, Integrable (fun ω => v ω i * v ω j * v ω k * v ω l) μ) :
    Integrable (fun ω => quadratic H v ω ^ 2) μ := by
  simp_rw [quadratic_square_expand]
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  apply integrable_finsetSum
  intro k _
  apply integrable_finsetSum
  intro l _
  exact (h4 i j k l).const_mul _

theorem integral_quadratic (H : Matrix ι ι ℝ) (v : Ω → ι → ℝ)
    (h2 : ∀ i j, Integrable (fun ω => v ω i * v ω j) μ)
    (m2 : ∀ i j, (∫ ω, v ω i * v ω j ∂μ) = delta i j / Fintype.card ι) :
    (∫ ω, quadratic H v ω ∂μ) = normalizedTrace H := by
  unfold quadratic
  rw [integral_finsetSum]
  · simp_rw [integral_finsetSum _ (fun j _ => (h2 _ j).const_mul _),
      integral_const_mul, m2]
    simp [delta, normalizedTrace, Matrix.trace, div_eq_mul_inv, mul_ite,
      Finset.sum_mul]
  · intro i _
    exact integrable_finsetSum _ (fun j _ => (h2 i j).const_mul _)

theorem fourth_contraction (H : Matrix ι ι ℝ) (hH : Hᵀ = H) :
    (∑ i, ∑ j, ∑ k, ∑ l, H i j * H k l *
      (delta i j * delta k l + delta i k * delta j l + delta i l * delta j k)) =
      H.trace ^ 2 + 2 * (H ^ 2).trace := by
  have hs (i j : ι) : H j i = H i j := congrFun (congrFun hH i) j
  have hdiag : (∑ i, ∑ j, H i i * H j j) = H.trace ^ 2 := by
    simp [Matrix.trace, pow_two, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hS : (∑ i, ∑ j, H i j ^ 2) = (H ^ 2).trace := by
    simp [Matrix.trace, Matrix.mul_apply, pow_two, hs]
  simp only [Finset.sum_add_distrib, mul_add]
  simp [delta, hs, ← pow_two, hdiag, hS]
  ring

theorem integral_quadratic_square (H : Matrix ι ι ℝ) (hH : Hᵀ = H)
    (v : Ω → ι → ℝ)
    (h4 : ∀ i j k l, Integrable (fun ω => v ω i * v ω j * v ω k * v ω l) μ)
    (m4 : ∀ i j k l, (∫ ω, v ω i * v ω j * v ω k * v ω l ∂μ) =
      (delta i j * delta k l + delta i k * delta j l + delta i l * delta j k) /
        ((Fintype.card ι : ℝ) * (Fintype.card ι + 2))) :
    (∫ ω, quadratic H v ω ^ 2 ∂μ) =
      (H.trace ^ 2 + 2 * (H ^ 2).trace) /
        ((Fintype.card ι : ℝ) * (Fintype.card ι + 2)) := by
  simp_rw [quadratic_square_expand]
  rw [integral_finsetSum]
  · simp_rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _
      (fun k _ => integrable_finsetSum _ (fun l _ => (h4 _ j k l).const_mul _))),
      integral_finsetSum _ (fun k _ => integrable_finsetSum _
        (fun l _ => (h4 _ _ k l).const_mul _)),
      integral_finsetSum _ (fun l _ => (h4 _ _ _ l).const_mul _),
      integral_const_mul, m4, ← mul_div_assoc, ← Finset.sum_div]
    rw [fourth_contraction H hH]
  · intro i _
    exact integrable_finsetSum _ (fun j _ => integrable_finsetSum _
      (fun k _ => integrable_finsetSum _ (fun l _ => (h4 i j k l).const_mul _)))

theorem spherical_quadratic_variance [IsProbabilityMeasure μ]
    (hd : 0 < Fintype.card ι) (H : Matrix ι ι ℝ) (hH : Hᵀ = H)
    (v : Ω → ι → ℝ)
    (h2 : ∀ i j, Integrable (fun ω => v ω i * v ω j) μ)
    (h4 : ∀ i j k l, Integrable (fun ω => v ω i * v ω j * v ω k * v ω l) μ)
    (m2 : ∀ i j, (∫ ω, v ω i * v ω j ∂μ) = delta i j / Fintype.card ι)
    (m4 : ∀ i j k l, (∫ ω, v ω i * v ω j * v ω k * v ω l ∂μ) =
      (delta i j * delta k l + delta i k * delta j l + delta i l * delta j k) /
        ((Fintype.card ι : ℝ) * (Fintype.card ι + 2))) :
    (∫ ω, (v ω ⬝ᵥ (H *ᵥ v ω) - normalizedTrace H) ^ 2 ∂μ) =
      (2 / (Fintype.card ι + 2 : ℝ)) *
        (normalizedTrace (H ^ 2) - normalizedTrace H ^ 2) := by
  simp_rw [← quadratic_eq_dotProduct]
  have hq := integrable_quadratic H v h2
  have hq2 := integrable_quadratic_square H v h4
  have he := integral_quadratic H v h2 m2
  have he2 := integral_quadratic_square H hH v h4 m4
  have hexpand (ω : Ω) : (quadratic H v ω - normalizedTrace H) ^ 2 =
      quadratic H v ω ^ 2 - (2 * normalizedTrace H) * quadratic H v ω +
        normalizedTrace H ^ 2 := by ring
  simp_rw [hexpand]
  have hlin : Integrable (fun ω => quadratic H v ω ^ 2 -
      (2 * normalizedTrace H) * quadratic H v ω) μ :=
    hq2.sub (hq.const_mul (2 * normalizedTrace H))
  rw [integral_add (f := fun ω => quadratic H v ω ^ 2 -
      (2 * normalizedTrace H) * quadratic H v ω)
      (g := fun _ => normalizedTrace H ^ 2) hlin (integrable_const _),
    integral_sub (f := fun ω => quadratic H v ω ^ 2)
      (g := fun ω => (2 * normalizedTrace H) * quadratic H v ω)
      hq2 (hq.const_mul (2 * normalizedTrace H)),
    integral_const_mul, he, he2]
  have hmu : μ.real Set.univ = 1 := by simp [measureReal_def]
  simp only [integral_const, hmu, one_smul]
  have hd' : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
  have hd2 : (Fintype.card ι : ℝ) + 2 ≠ 0 := by positivity
  unfold normalizedTrace
  field_simp
  ring

#print axioms spherical_quadratic_variance

end MO485413.SphericalVariance
