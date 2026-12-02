import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-!
Numerical question in https://mathoverflow.net/questions/265658.
For a fixed block incidence pattern, take bᵢ = max(0,2-tᵢ) private vertices
as the mandatory minimum and distribute the remaining private vertices.
The vertex-cost formula and its equality cases hold for every real p > 1.
-/
namespace BlockInequality

open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def cost (p : ℝ) (w b u : ι → ℝ) : ℝ :=
  ∑ i, w i * (b i + u i) ^ p

noncomputable def gain (p R : ℝ) (w b : ι → ℝ) (i : ι) : ℝ :=
  w i * ((b i + R) ^ p - (b i) ^ p)

def atIndex (R : ℝ) (j i : ι) : ℝ := if i = j then R else 0

theorem vertexCost (p R : ℝ) (w b : ι → ℝ) (j : ι) :
    cost p w b (atIndex R j) = cost p w b 0 + gain p R w b j := by
  classical
  have id (i : ι) : w i * (b i + atIndex R j i) ^ p =
      w i * b i ^ p + (if i = j then gain p R w b j else 0) := by
    by_cases h : i = j
    · subst i; simp [atIndex, gain]; ring
    · simp [atIndex, h]
  simp [cost, id, Finset.sum_add_distrib]

private theorem chord {a u R p : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hR : 0 < R) (hU : u ≤ R) (hp : 1 < p) :
    (a+u)^p ≤ a^p + (u/R) * ((a+R)^p-a^p) ∧
    (0 < u → u < R → (a+u)^p < a^p + (u/R) * ((a+R)^p-a^p)) := by
  have h₀ : 0 ≤ u/R := div_nonneg hu hR.le
  have h₁ : u/R ≤ 1 := (div_le_one hR).2 hU
  have key : (1-u/R)*a + u/R*(a+R) = a+u := by field_simp; ring
  have hab : 0 ≤ a+R := by linarith
  have cv := (convexOn_rpow hp.le).2 ha hab (sub_nonneg.mpr h₁) h₀
    (show 1-u/R+u/R=1 by ring)
  simp only [smul_eq_mul, key] at cv
  constructor
  · linarith only [cv]
  · intro hz hl
    have strict := (strictConvexOn_rpow hp).2 ha hab (by linarith : a ≠ a+R)
      (sub_pos.mpr ((div_lt_one hR).2 hl)) (div_pos hz hR) (show 1-u/R+u/R=1 by ring)
    simp only [smul_eq_mul, key] at strict
    linarith only [strict]

/-- A maximizing index for the vertex gains gives the exact maximum.
For a positive budget, equality forces all surplus onto a single index
whose gain is maximal. -/
theorem sharpEnvelope {p R : ℝ} (hp : 1 < p) (hR : 0 < R)
    (w b u : ι → ℝ) (hw : ∀ i, 0 < w i) (hb : ∀ i, 0 ≤ b i)
    (hu : ∀ i, 0 ≤ u i) (ht : ∑ i, u i = R) (j : ι)
    (hj : ∀ i, gain p R w b i ≤ gain p R w b j) :
    cost p w b u ≤ cost p w b (atIndex R j) ∧
    (cost p w b u = cost p w b (atIndex R j) ↔
      ∃ k, u = atIndex R k ∧ gain p R w b k = gain p R w b j) := by
  classical
  let upper (i : ι) := w i * b i^p + u i/R * gain p R w b j
  have htotal : ∑ i, upper i = cost p w b (atIndex R j) := by
    rw [vertexCost]
    simp only [upper, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, ht,
      div_self hR.ne', one_mul, cost, Pi.zero_apply, add_zero]
  have terms (i : ι) : w i*(b i+u i)^p ≤ upper i ∧
      (0 < u i → u i < R → w i*(b i+u i)^p < upper i) := by
    have hUi : u i ≤ R := ht ▸ Finset.single_le_sum (fun a _ => hu a) (Finset.mem_univ i)
    obtain ⟨hle, hlt⟩ := chord (hb i) (hu i) hR hUi hp
    have hlast := mul_le_mul_of_nonneg_left (hj i) (div_nonneg (hu i) hR.le)
    have expand : w i * ((b i)^p + u i/R*((b i+R)^p-(b i)^p)) =
        w i*(b i)^p + u i/R * gain p R w b i := by unfold gain; ring
    have bound : w i * ((b i)^p + u i/R*((b i+R)^p-(b i)^p)) ≤ upper i := by
      rw [expand]
      exact add_le_add (le_refl (w i * b i^p)) hlast
    constructor
    · exact (mul_le_mul_of_nonneg_left hle (hw i).le).trans bound
    · intro h₀ h₁
      exact (mul_lt_mul_of_pos_left (hlt h₀ h₁) (hw i)).trans_le bound
  have ub : cost p w b u ≤ ∑ i, upper i := Finset.sum_le_sum fun i _ => (terms i).1
  refine ⟨htotal ▸ ub, ?_⟩
  constructor
  · intro h
    have ends (i : ι) : u i = 0 ∨ u i = R := by
      by_contra! neither
      have hUi : u i ≤ R := ht ▸ Finset.single_le_sum (fun a _ => hu a) (Finset.mem_univ i)
      have bad : cost p w b u < ∑ i, upper i := Finset.sum_lt_sum
        (fun k _ => (terms k).1)
        ⟨i, Finset.mem_univ _, (terms i).2 (lt_of_le_of_ne (hu i) (Ne.symm neither.1))
          (lt_of_le_of_ne hUi neither.2)⟩
      linarith
    obtain ⟨k,hk⟩ : ∃ k, u k ≠ 0 := by
      by_contra! allzero
      simp [allzero] at ht
      linarith
    have ek := (ends k).resolve_left hk
    have other : ∀ i, i ≠ k → u i = 0 := by
      intro i hi
      have hsum : ∑ a ∈ Finset.univ.erase k, u a = 0 := by
        have split := Finset.sum_erase_add (s := Finset.univ) u (Finset.mem_univ k)
        linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hu a)).1 hsum i (by simp [hi])
    have eu : u = atIndex R k := by
      funext i
      by_cases hi : i = k
      · subst i; simp [atIndex,ek]
      · simp [atIndex,hi,other i hi]
    refine ⟨k,eu,?_⟩
    rw [eu, vertexCost, vertexCost] at h
    linarith
  · rintro ⟨k,rfl,hk⟩
    rw [vertexCost,vertexCost,hk]

theorem maximumValue {p R : ℝ} (hp : 1 < p) (hR : 0 < R)
    (w b : ι → ℝ) (hw : ∀ i, 0 < w i) (hb : ∀ i, 0 ≤ b i) (j : ι)
    (hj : ∀ i, gain p R w b i ≤ gain p R w b j) :
    IsGreatest {z : ℝ | ∃ u : ι → ℝ, (∀ i, 0 ≤ u i) ∧ (∑ i, u i) = R ∧
      z = cost p w b u} (cost p w b 0 + gain p R w b j) := by
  classical
  rw [← vertexCost]
  constructor
  · refine ⟨atIndex R j, fun i => ?_, ?_, rfl⟩
    · unfold atIndex
      split <;> positivity
    · simp [atIndex]
  · rintro z ⟨u,hu,ht,rfl⟩
    exact (sharpEnvelope hp hR w b u hw hb hu ht j hj).1

omit [DecidableEq ι] in
theorem zeroBudget (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (ht : ∑ i, u i = 0) :
    u = 0 := by
  funext i
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hu a)).1 ht i (Finset.mem_univ _)

omit [DecidableEq ι] in
/-- An exact test along every integer or real ray of private-vertex counts.
Here c is the number of cut vertices and u gives the ray direction. -/
theorem rayCriterion {p c h : ℝ} (hp : 0 < p) (hc : 0 ≤ c) (hh : 0 ≤ h)
    (w u : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, 0 ≤ u i) :
    let V := ∑ i, u i
    let L := (∑ i, w i * (u i)^p)^(p⁻¹)
    ((∑ i, w i*(h*u i)^p) < (c+h*V)^p ↔ h*(L-V) < c) ∧
    ((∑ i, w i*(h*u i)^p) = (c+h*V)^p ↔ h*(L-V) = c) := by
  dsimp only
  let V := ∑ i, u i
  let W := ∑ i, w i*(u i)^p
  have hv : 0 ≤ V := Finset.sum_nonneg fun i _ => hu i
  have hw' : 0 ≤ W := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (hu i) _)
  have lhs : (∑ i, w i*(h*u i)^p) = (h*W^(p⁻¹))^p := by
    rw [Real.mul_rpow hh (Real.rpow_nonneg hw' _), Real.rpow_inv_rpow hw' hp.ne']
    dsimp [W]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.mul_rpow hh (hu i)]
    ring
  rw [lhs]
  change (_ < (c+h*V)^p ↔ _) ∧ (_ = (c+h*V)^p ↔ _)
  have leftNonneg := mul_nonneg hh (Real.rpow_nonneg hw' p⁻¹)
  have rightNonneg := add_nonneg hc (mul_nonneg hh hv)
  rw [Real.rpow_lt_rpow_iff leftNonneg rightNonneg hp, Real.rpow_left_inj leftNonneg rightNonneg hp.ne']
  change (h*W^(p⁻¹) < c+h*V ↔ _) ∧ (h*W^(p⁻¹) = c+h*V ↔ _)
  constructor <;> constructor <;> intro hx <;> linarith

/-- Split the source's block-order identity into distinct cut vertices and private vertices. -/
theorem blockOrder {k n : ℕ} (size t : Fin k → ℕ) (ht : ∀ i, 1 ≤ t i)
    (hs : ∀ i, t i ≤ size i) (hn : n = 1 + ∑ i, (size i - 1)) :
    n = (1 + ∑ i, (t i - 1)) + ∑ i, (size i - t i) := by
  have per (i : Fin k) : size i - 1 = (t i - 1) + (size i - t i) := by
    have := ht i
    have := hs i
    omega
  simp_rw [per] at hn
  simpa only [Finset.sum_add_distrib, Nat.add_assoc] using hn

/-- Direct specialization to the private-vertex proportions in the source question. -/
theorem blockRay {k : ℕ} (t v : Fin k → ℕ) (c h : ℕ) :
    let p : ℝ := 281 / 100
    let V : ℝ := ∑ i, (v i : ℝ)
    let L : ℝ := (∑ i, (2 : ℝ)^(t i) * (v i : ℝ)^p)^(p⁻¹)
    ((∑ i, (2 : ℝ)^(t i) * ((h : ℝ)*(v i : ℝ))^p) < ((c : ℝ)+h*V)^p ↔
      (h : ℝ)*(L-V) < c) ∧
    ((∑ i, (2 : ℝ)^(t i) * ((h : ℝ)*(v i : ℝ))^p) = ((c : ℝ)+h*V)^p ↔
      (h : ℝ)*(L-V) = c) := by
  exact rayCriterion (p := (281:ℝ)/100) (by norm_num) (Nat.cast_nonneg c) (Nat.cast_nonneg h)
    (fun i => (2:ℝ)^(t i)) (fun i => (v i:ℝ)) (fun _ => by positivity) (fun _ => by positivity)

/-- Direct specialization to the mandatory private-vertex counts in blocks of order at least two. -/
theorem blockEnvelope {k R : ℕ} (hR : 0 < R) (t u : Fin k → ℕ) (ht : ∑ i, u i = R)
    (j : Fin k) :
    let p : ℝ := 281 / 100
    let w := fun i => (2 : ℝ)^(t i)
    let b := fun i => ((2 - t i : ℕ) : ℝ)
    (∀ i, gain p R w b i ≤ gain p R w b j) →
      cost p w b (fun i => (u i : ℝ)) ≤ cost p w b (atIndex R j) ∧
      (cost p w b (fun i => (u i : ℝ)) = cost p w b (atIndex R j) ↔
        ∃ a, (fun i => (u i : ℝ)) = atIndex R a ∧ gain p R w b a = gain p R w b j) := by
  dsimp only
  intro hj
  apply sharpEnvelope (by norm_num) (by exact_mod_cast hR) _ _ _ (fun _ => by positivity)
    (fun _ => by positivity) (fun _ => by positivity) _ j hj
  exact_mod_cast ht

/-- If all blocks meet the unique cut vertex, the worst allocation has
one large block and all the others of order two. -/
theorem oneCut {k : ℕ} {p R : ℝ} (hp : 1 < p) (hR : 0 < R)
    (u : Fin k → ℝ) (hu : ∀ i, 0 ≤ u i) (ht : ∑ i, u i = R) (j : Fin k) :
    (∑ i, 2 * (1 + u i)^p) ≤ 2 * (((k : ℝ)-1) + (1+R)^p) ∧
    ((∑ i, 2 * (1 + u i)^p) = 2 * (((k : ℝ)-1) + (1+R)^p) ↔
      ∃ a, u = atIndex R a) := by
  let w : Fin k → ℝ := fun _ => 2
  let b : Fin k → ℝ := fun _ => 1
  have e := sharpEnvelope hp hR w b u (fun _ => by norm_num [w])
    (fun _ => by norm_num [b]) hu ht j (fun _ => le_rfl)
  have cv : cost p w b (atIndex R j) = 2 * (((k : ℝ)-1) + (1+R)^p) := by
    rw [vertexCost]
    simp [cost, gain, w, b]
    all_goals ring
  rw [cv] at e
  simpa [cost, w, b, gain] using e

/-- This monotonicity compares leaf and internal gains after division by R^p
and substitution x = 1/R. -/
theorem incrementStrictMono {p : ℝ} (hp : 1 < p) :
    StrictMonoOn (fun x : ℝ => (x+1)^p-x^p) (Set.Ici 0) := by
  intro x hx y _ hxy
  let R := y-x+1
  have hr : 1 < R := by dsimp [R]; linarith
  have hr₀ : 0 < R := by linarith
  have hd : 0 < y-x := sub_pos.mpr hxy
  have hd' : y-x < R := by dsimp [R]; linarith
  have ha := (chord (a := x) (u := 1) (R := R) hx zero_le_one hr₀ hr.le hp).2 zero_lt_one hr
  have hb := (chord (a := x) (u := y-x) (R := R) hx hd.le hr₀ hd'.le hp).2 hd hd'
  have top : x+R=y+1 := by dsimp [R]; ring
  have mid : x+(y-x)=y := by ring
  rw [top] at ha hb
  rw [mid] at hb
  have weights : 1/R+(y-x)/R=1 := by
    rw [← add_div, div_eq_iff hr₀.ne']
    dsimp [R]
    ring
  have total := congrArg (fun z : ℝ => z * ((y+1)^p-x^p)) weights
  simp only [add_mul, one_mul] at total
  change (x+1)^p-x^p < (y+1)^p-y^p
  linarith only [ha, hb, total]

end BlockInequality
