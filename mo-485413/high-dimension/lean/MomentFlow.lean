import Mathlib

/-!
Conditional consequences of the length-at-most-four limiting moment ODE.
This file does not establish convergence from random projection products to
the ODE. It proves uniqueness on [0,1], explicit solutions, and endpoint bounds
once the displayed ODE and initial conditions are assumed.
-/

noncomputable section

open Set Real

namespace MO485413.MomentFlow

def interval : Set ℝ := Set.Icc 0 1

/-- Integrating-factor uniqueness, restricted to the actual interval [0,1]. -/
theorem linear_unique (f g r : ℝ → ℝ) (c : ℝ)
    (hf : ∀ t ∈ interval, HasDerivAt f (-c*f t+r t) t)
    (hg : ∀ t ∈ interval, HasDerivAt g (-c*g t+r t) t)
    (h0 : f 0 = g 0) : Set.EqOn f g interval := by
  let h : ℝ → ℝ := fun t => Real.exp (c*t) * (f t-g t)
  have hd : ∀ t ∈ interval, HasDerivAt h 0 t := by
    intro t ht
    have he : HasDerivAt (fun x : ℝ => Real.exp (c*x))
        (c*Real.exp (c*t)) t := by
      have he0 := ((hasDerivAt_id t).const_mul c).exp
      change HasDerivAt (fun x : ℝ => Real.exp (c*x)) (Real.exp (c*t)*(c*1)) t at he0
      exact he0.congr_deriv (by ring)
    have hh := he.mul ((hf t ht).sub (hg t ht))
    change HasDerivAt h
      (c*Real.exp (c*t)*(f t-g t)+Real.exp (c*t)*((-c*f t+r t)-(-c*g t+r t))) t at hh
    exact hh.congr_deriv (by ring)
  have hc : ContinuousOn h (Icc 0 1) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hc
    (fun t ht => (hd t (Set.mem_Icc_of_Ico ht)).hasDerivWithinAt)
  intro t ht
  have hz : Real.exp (c*t) * (f t-g t) = 0 := by
    simpa [h, h0] using hconst t ht
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (Real.exp_ne_zero _))

def aStar (t : ℝ) : ℝ := Real.exp (-t)
def pStar (t : ℝ) : ℝ := (1+t)*aStar t^2
def fStar (t : ℝ) : ℝ := aStar t^2+(t+t^2)*aStar t^3

theorem aStar_deriv (t : ℝ) : HasDerivAt aStar (-aStar t) t := by
  change HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t
  simpa using (hasDerivAt_id t).neg.exp

theorem pStar_deriv (t : ℝ) :
    HasDerivAt pStar (-2*pStar t+aStar t^2) t := by
  have hp := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).mul
    ((aStar_deriv t).pow 2)
  change HasDerivAt pStar _ t at hp
  exact hp.congr_deriv (by simp [pStar]; ring)

theorem fStar_deriv (t : ℝ) : HasDerivAt fStar
    (-3*fStar t+aStar t^2+2*aStar t*pStar t-aStar t^3) t := by
  have hp := ((aStar_deriv t).pow 2).add
    (((hasDerivAt_id t).add ((hasDerivAt_id t).pow 2)).mul ((aStar_deriv t).pow 3))
  change HasDerivAt fStar _ t at hp
  exact hp.congr_deriv (by simp [fStar, pStar]; ring)

/-- The actual six scalar ODEs; a,b,p2,q2,u,f all start at one. -/
structure IsFlow (a b p2 q2 u f : ℝ → ℝ) : Prop where
  initial : a 0=1 ∧ b 0=1 ∧ p2 0=1 ∧ q2 0=1 ∧ u 0=1 ∧ f 0=1
  da : ∀ t ∈ interval, HasDerivAt a (-a t) t
  db : ∀ t ∈ interval, HasDerivAt b (-b t) t
  dp2 : ∀ t ∈ interval, HasDerivAt p2 (-2*p2 t+a t^2) t
  dq2 : ∀ t ∈ interval, HasDerivAt q2 (-2*q2 t+b t^2) t
  du : ∀ t ∈ interval, HasDerivAt u (-2*u t+a t*b t) t
  df : ∀ t ∈ interval, HasDerivAt f (-3*f t+b t^2+2*a t*u t-a t^2*b t) t

theorem explicit_isFlow : IsFlow aStar aStar pStar pStar pStar fStar := by
  constructor
  · simp [aStar, pStar, fStar]
  · exact fun t _ => aStar_deriv t
  · exact fun t _ => aStar_deriv t
  · exact fun t _ => pStar_deriv t
  · exact fun t _ => pStar_deriv t
  · intro t _
    simpa only [pow_two] using pStar_deriv t
  · intro t _
    exact (fStar_deriv t).congr_deriv (by ring)

theorem solution_unique {a b p2 q2 u f : ℝ → ℝ} (h : IsFlow a b p2 q2 u f) :
    ∀ t ∈ interval, a t=aStar t ∧ b t=aStar t ∧ p2 t=pStar t ∧
      q2 t=pStar t ∧ u t=pStar t ∧ f t=fStar t := by
  obtain ⟨ha0,hb0,hp0,hq0,hu0,hf0⟩ := h.initial
  have ha : Set.EqOn a aStar interval := linear_unique a aStar (fun _ => 0) 1
    (fun t ht => by simpa using h.da t ht)
    (fun t _ => by simpa using aStar_deriv t) (by simpa [aStar] using ha0)
  have hb : Set.EqOn b aStar interval := linear_unique b aStar (fun _ => 0) 1
    (fun t ht => by simpa using h.db t ht)
    (fun t _ => by simpa using aStar_deriv t) (by simpa [aStar] using hb0)
  have hp : Set.EqOn p2 pStar interval := linear_unique p2 pStar (fun t => aStar t^2) 2
    (fun t ht => by simpa only [ha ht] using h.dp2 t ht)
    (fun t _ => pStar_deriv t) (by simpa [pStar,aStar] using hp0)
  have hq : Set.EqOn q2 pStar interval := linear_unique q2 pStar (fun t => aStar t^2) 2
    (fun t ht => by simpa only [hb ht] using h.dq2 t ht)
    (fun t _ => pStar_deriv t) (by simpa [pStar,aStar] using hq0)
  have hu : Set.EqOn u pStar interval := linear_unique u pStar (fun t => aStar t^2) 2
    (fun t ht => by simpa only [ha ht,hb ht,pow_two] using h.du t ht)
    (fun t _ => pStar_deriv t) (by simpa [pStar,aStar] using hu0)
  have hf : Set.EqOn f fStar interval := linear_unique f fStar
    (fun t => aStar t^2+2*aStar t*pStar t-aStar t^3) 3
    (fun t ht => by
      have hd := h.df t ht
      rw [ha ht,hb ht,hu ht] at hd
      exact hd.congr_deriv (by ring))
    (fun t _ => (fStar_deriv t).congr_deriv (by ring))
    (by simpa [fStar,aStar] using hf0)
  exact fun t ht => ⟨ha ht,hb ht,hp ht,hq ht,hu ht,hf ht⟩

theorem exp_neg_pow (t : ℝ) (n : ℕ) :
    Real.exp (-t)^n = Real.exp (-(n : ℝ)*t) := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem pStar_closed (t : ℝ) : pStar t = (1+t)*Real.exp (-2*t) := by
  simp [pStar,aStar,exp_neg_pow]

theorem fStar_closed (t : ℝ) :
    fStar t = Real.exp (-2*t)+(t+t^2)*Real.exp (-3*t) := by
  simp [fStar,aStar,exp_neg_pow]

def DStar : ℝ := 2*(pStar 1-fStar 1)

theorem DStar_formula : DStar = 2*Real.exp (-3)*(Real.exp 1-2) := by
  unfold DStar
  rw [pStar_closed, fStar_closed]
  have he : Real.exp (-3)*Real.exp 1 = Real.exp (-2) := by
    rw [← Real.exp_add]
    norm_num
  norm_num
  nlinarith

theorem DStar_gt_one_sixteen : (1/16 : ℝ) < DStar := by
  have hlo : (8/3 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hhi : Real.exp 1 < (11/4 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hcube : Real.exp 1 ^ 3 < (11/4 : ℝ)^3 :=
    pow_lt_pow_left₀ hhi (Real.exp_pos 1).le (by decide)
  rw [DStar_formula, Real.exp_neg]
  have he3 : Real.exp (3 : ℝ) = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he3]
  have hp : 0 < Real.exp 1 ^ 3 := pow_pos (Real.exp_pos 1) _
  have hr : (1/16 : ℝ) < 2*(Real.exp 1-2)/(Real.exp 1^3) := by
    apply (lt_div_iff₀ hp).mpr
    nlinarith
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hr

theorem conditional_endpoint {a b p2 q2 u f : ℝ → ℝ} (h : IsFlow a b p2 q2 u f) :
    2*(q2 1-f 1)=DStar ∧ (1/16 : ℝ) < 2*(q2 1-f 1) := by
  obtain ⟨_,_,_,hq,_,hf⟩ := solution_unique h 1 (by norm_num [interval])
  rw [hq,hf]
  exact ⟨rfl,DStar_gt_one_sixteen⟩

/-- The deterministic bracket integral used by a separate martingale limit argument. -/
theorem bracket_integral :
    Real.exp (-2) * (∫ t in (0 : ℝ)..1, Real.exp t-1-t) =
      Real.exp (-2)*(Real.exp 1-5/2) := by
  have he : IntervalIntegrable Real.exp MeasureTheory.volume (0 : ℝ) 1 :=
    Real.continuous_exp.intervalIntegrable 0 1
  have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hi : IntervalIntegrable (fun t : ℝ => t) MeasureTheory.volume 0 1 :=
    continuous_id.intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub (he.sub hc) hi, intervalIntegral.integral_sub he hc,
    integral_exp, intervalIntegral.integral_const, integral_id]
  norm_num
  ring

theorem bracket_positive : 0 < Real.exp (-2)*(Real.exp 1-5/2) := by
  have h : (5/2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  exact mul_pos (Real.exp_pos _) (sub_pos.mpr h)

#print axioms linear_unique
#print axioms explicit_isFlow
#print axioms solution_unique
#print axioms conditional_endpoint
#print axioms bracket_integral

end MO485413.MomentFlow
