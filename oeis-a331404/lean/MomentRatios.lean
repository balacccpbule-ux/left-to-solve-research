import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
Strict log-convexity of moments of a positive, nonconstant random variable.

The hypotheses are stated for an arbitrary measure space. Integrability of
all natural powers includes integrability of the constant function at power
zero. The nonconstant hypothesis concerns almost-everywhere equality and
does not assume a moment inequality.
-/

open MeasureTheory Filter
open scoped Topology

namespace A331404.MomentRatios

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}

noncomputable def moment (μ : Measure α) (f : α → ℝ) (n : ℕ) : ℝ :=
  ∫ x, f x ^ n ∂μ

theorem moment_pos [NeZero μ]
    (hpos : ∀ᵐ x ∂μ, 0 < f x)
    (hint : ∀ n : ℕ, Integrable (fun x => f x ^ n) μ) (n : ℕ) :
    0 < moment μ f n := by
  have hnonneg : 0 ≤ᵐ[μ] fun x => f x ^ n :=
    hpos.mono fun _ hx => (pow_pos hx n).le
  apply lt_of_le_of_ne (integral_nonneg_of_ae hnonneg)
  intro heq
  have hz : (fun x => f x ^ n) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg (hint n)).mp heq.symm
  have hfalse : ∀ᵐ x ∂μ, False := by
    filter_upwards [hpos, hz] with x hx hzero
    exact (pow_pos hx n).ne' hzero
  exact (NeZero.ne μ) (by simpa using hfalse)

theorem weighted_square_integrable
    (hint : ∀ n : ℕ, Integrable (fun x => f x ^ n) μ)
    (n : ℕ) (c : ℝ) :
    Integrable (fun x => f x ^ n * (f x - c) ^ 2) μ := by
  have h := ((hint (n + 2)).sub ((hint (n + 1)).const_mul (2 * c))).add
    ((hint n).const_mul (c ^ 2))
  apply h.congr
  exact Eventually.of_forall fun x => by
    simp only [Pi.add_apply, Pi.sub_apply, pow_add, pow_one]
    ring

theorem weighted_square_pos
    (hpos : ∀ᵐ x ∂μ, 0 < f x)
    (hint : ∀ n : ℕ, Integrable (fun x => f x ^ n) μ)
    (hnonconstant : ∀ c : ℝ, ¬ f =ᵐ[μ] fun _ => c)
    (n : ℕ) (c : ℝ) :
    0 < ∫ x, f x ^ n * (f x - c) ^ 2 ∂μ := by
  have hnonneg : 0 ≤ᵐ[μ] fun x => f x ^ n * (f x - c) ^ 2 :=
    hpos.mono fun _ hx => mul_nonneg (pow_pos hx n).le (sq_nonneg _)
  apply lt_of_le_of_ne (integral_nonneg_of_ae hnonneg)
  intro heq
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnonneg
    (weighted_square_integrable hint n c)).mp heq.symm
  apply hnonconstant c
  filter_upwards [hpos, hz] with x hx hzero
  have hsquare : (f x - c) ^ 2 = 0 := (mul_eq_zero.mp hzero).resolve_left
    (pow_pos hx n).ne'
  nlinarith [sq_nonneg (f x - c)]

theorem weighted_square_integral
    (hint : ∀ n : ℕ, Integrable (fun x => f x ^ n) μ)
    (n : ℕ) (c : ℝ) :
    (∫ x, f x ^ n * (f x - c) ^ 2 ∂μ) =
      moment μ f (n + 2) - 2 * c * moment μ f (n + 1) + c ^ 2 * moment μ f n := by
  have hpoint : (fun x => f x ^ n * (f x - c) ^ 2) =
      fun x => f x ^ (n + 2) - (2 * c) * f x ^ (n + 1) + c ^ 2 * f x ^ n := by
    ext x
    simp only [pow_add, pow_one]
    ring
  rw [hpoint]
  change (∫ x, ((fun x => f x ^ (n + 2)) -
    (fun x => (2 * c) * f x ^ (n + 1))) x + c ^ 2 * f x ^ n ∂μ) = _
  rw [integral_add ((hint (n + 2)).sub
    ((hint (n + 1)).const_mul (2 * c))) ((hint n).const_mul (c ^ 2))]
  simp only [Pi.sub_apply]
  rw [integral_sub (hint (n + 2)) ((hint (n + 1)).const_mul (2 * c)),
    integral_const_mul, integral_const_mul]
  rfl

theorem strict_log_convex [NeZero μ]
    (hpos : ∀ᵐ x ∂μ, 0 < f x)
    (hint : ∀ n : ℕ, Integrable (fun x => f x ^ n) μ)
    (hnonconstant : ∀ c : ℝ, ¬ f =ᵐ[μ] fun _ => c)
    (n : ℕ) :
    moment μ f (n + 1) ^ 2 < moment μ f n * moment μ f (n + 2) := by
  have hm := moment_pos hpos hint n
  have hs := weighted_square_pos hpos hint hnonconstant n
    (moment μ f (n + 1) / moment μ f n)
  rw [weighted_square_integral hint] at hs
  have hmul := mul_pos hm hs
  field_simp at hmul
  nlinarith

theorem successive_ratio_lt [NeZero μ]
    (hpos : ∀ᵐ x ∂μ, 0 < f x)
    (hint : ∀ n : ℕ, Integrable (fun x => f x ^ n) μ)
    (hnonconstant : ∀ c : ℝ, ¬ f =ᵐ[μ] fun _ => c)
    (n : ℕ) :
    moment μ f (n + 1) / moment μ f n <
      moment μ f (n + 2) / moment μ f (n + 1) := by
  apply (div_lt_div_iff₀ (moment_pos hpos hint n)
    (moment_pos hpos hint (n + 1))).2
  simpa only [pow_two, mul_comm] using strict_log_convex hpos hint hnonconstant n

theorem ratio_strictMono [NeZero μ]
    (hpos : ∀ᵐ x ∂μ, 0 < f x)
    (hint : ∀ n : ℕ, Integrable (fun x => f x ^ n) μ)
    (hnonconstant : ∀ c : ℝ, ¬ f =ᵐ[μ] fun _ => c) :
    StrictMono (fun n => moment μ f (n + 1) / moment μ f n) := by
  apply strictMono_nat_of_lt_succ
  intro n
  simpa only [Nat.add_assoc] using successive_ratio_lt hpos hint hnonconstant n

/-- A strict almost-everywhere bound for the variable is also a strict bound
for every successive moment ratio. -/
theorem ratio_lt_upper [NeZero μ]
    (hpos : ∀ᵐ x ∂μ, 0 < f x)
    (hint : ∀ n : ℕ, Integrable (fun x => f x ^ n) μ)
    {L : ℝ} (hupper : ∀ᵐ x ∂μ, f x < L) (n : ℕ) :
    moment μ f (n + 1) / moment μ f n < L := by
  have hintdiff : Integrable (fun x => L * f x ^ n - f x ^ (n + 1)) μ :=
    ((hint n).const_mul L).sub (hint (n + 1))
  have hstrict : ∀ᵐ x ∂μ, 0 < L * f x ^ n - f x ^ (n + 1) := by
    filter_upwards [hpos, hupper] with x hx hL
    have h := mul_pos (pow_pos hx n) (sub_pos.mpr hL)
    simpa only [pow_succ] using (show 0 < L * f x ^ n - f x ^ n * f x by
      nlinarith)
  have hnonneg : 0 ≤ᵐ[μ] fun x => L * f x ^ n - f x ^ (n + 1) :=
    hstrict.mono fun _ hx => hx.le
  have hd : 0 < ∫ x, L * f x ^ n - f x ^ (n + 1) ∂μ := by
    apply lt_of_le_of_ne (integral_nonneg_of_ae hnonneg)
    intro heq
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnonneg hintdiff).mp heq.symm
    have hfalse : ∀ᵐ x ∂μ, False := by
      filter_upwards [hstrict, hz] with x hx hzero
      exact hx.ne' hzero
    exact (NeZero.ne μ) (by simpa using hfalse)
  rw [integral_sub ((hint n).const_mul L) (hint (n + 1)),
    integral_const_mul] at hd
  apply (div_lt_iff₀ (moment_pos hpos hint n)).2
  change moment μ f (n + 1) < L * moment μ f n
  exact sub_pos.mp hd

/-- Positive mass above a threshold supplies an exponential lower bound for
the moments. This lemma makes the endpoint hypothesis in the convergence
theorem directly usable for measures with full support on an interval. -/
theorem moment_lower_bound [IsFiniteMeasure μ]
    (hf : Measurable f) (hpos : ∀ᵐ x ∂μ, 0 < f x)
    (hint : ∀ n : ℕ, Integrable (fun x => f x ^ n) μ)
    {c : ℝ} (hc : 0 < c) (n : ℕ) :
    μ.real {x | c < f x} * c ^ n ≤ moment μ f n := by
  have hs : MeasurableSet {x | c < f x} := measurableSet_lt measurable_const hf
  have hle : (fun x => Set.indicator {x | c < f x} (fun _ => c ^ n) x) ≤ᵐ[μ]
      (fun x => f x ^ n) := by
    filter_upwards [hpos] with x hx
    change Set.indicator {x | c < f x} (fun _ => c ^ n) x ≤ f x ^ n
    by_cases hxset : c < f x
    · rw [Set.indicator_of_mem (show x ∈ {x | c < f x} from hxset)]
      exact pow_le_pow_left₀ hc.le hxset.le n
    · rw [Set.indicator_of_notMem (show x ∉ {x | c < f x} from hxset)]
      exact (pow_pos hx n).le
  have hi := integral_mono_ae ((integrable_const (c ^ n)).indicator hs) (hint n) hle
  rw [integral_indicator_const _ hs, smul_eq_mul] at hi
  exact hi

/-- The successive ratios converge to the essential upper endpoint. The
endpoint hypothesis is positive mass above every positive threshold below
`L`, and all powers remain the actual integral moments. -/
theorem ratio_tendsto_upper [IsFiniteMeasure μ] [NeZero μ]
    (hf : Measurable f) (hpos : ∀ᵐ x ∂μ, 0 < f x)
    (hint : ∀ n : ℕ, Integrable (fun x => f x ^ n) μ)
    (hnonconstant : ∀ c : ℝ, ¬ f =ᵐ[μ] fun _ => c)
    {L : ℝ} (hupper : ∀ᵐ x ∂μ, f x < L)
    (hmass : ∀ c : ℝ, 0 < c → c < L → 0 < μ {x | c < f x}) :
    Tendsto (fun n => moment μ f (n + 1) / moment μ f n) atTop (𝓝 L) := by
  have hmono := (ratio_strictMono hpos hint hnonconstant).monotone
  apply tendsto_order.2
  constructor
  · intro c hc
    by_cases hcpos : 0 < c
    · obtain ⟨d, hcd, hdL⟩ := exists_between hc
      have hd : 0 < d := hcpos.trans hcd
      have hC : 0 < μ.real {x | d < f x} :=
        ENNReal.toReal_pos (hmass d hd hdL).ne' (measure_ne_top μ _)
      have hex : ∃ N : ℕ, c < moment μ f (N + 1) / moment μ f N := by
        by_contra! hnone
        have hbound : ∀ n : ℕ, moment μ f n ≤ moment μ f 0 * c ^ n := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
              have hr := (div_le_iff₀ (moment_pos hpos hint n)).mp (hnone n)
              calc
                moment μ f (n + 1) ≤ c * moment μ f n := hr
                _ ≤ c * (moment μ f 0 * c ^ n) := mul_le_mul_of_nonneg_left ih hcpos.le
                _ = moment μ f 0 * c ^ (n + 1) := by rw [pow_succ]; ring
        have hdiv : 1 < d / c := (one_lt_div hcpos).2 hcd
        obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hdiv).eventually
          (eventually_gt_atTop (moment μ f 0 / μ.real {x | d < f x}))).exists
        have hlower := moment_lower_bound hf hpos hint hd n
        have huppern := hbound n
        have hpow : 0 < c ^ n := pow_pos hcpos n
        rw [div_pow] at hn
        have hfrac : d ^ n / c ^ n ≤ moment μ f 0 / μ.real {x | d < f x} := by
          apply (div_le_div_iff₀ hpow hC).2
          nlinarith
        exact (not_lt_of_ge hfrac) (by simpa only [div_pow] using hn)
      obtain ⟨N, hN⟩ := hex
      filter_upwards [eventually_ge_atTop N] with n hn
      exact hN.trans_le (hmono hn)
    · have hc0 : c ≤ 0 := le_of_not_gt hcpos
      exact Eventually.of_forall fun n => hc0.trans_lt
        (div_pos (moment_pos hpos hint (n + 1)) (moment_pos hpos hint n))
  · intro c hc
    exact Eventually.of_forall fun n => (ratio_lt_upper hpos hint hupper n).trans hc

/-!
## Nonnegative variables, including an atom at zero

The following variants allow arbitrary mass on `f = 0`. Their
nondegeneracy hypothesis says that the positive part of the distribution
is not concentrated at a single value. Equivalently, for every real `c`,
the set where `f ≠ 0` and `f ≠ c` has positive measure. Together with
almost-everywhere nonnegativity, this supplies the strictness of every
weighted-square integral, including the case of zeroth moments.
-/

theorem nondegenerate_of_positive_mass
    (hmass : ∀ c : ℝ, 0 < μ {x | 0 < f x ∧ f x ≠ c}) :
    ∀ c : ℝ, ¬ ∀ᵐ x ∂μ, f x = 0 ∨ f x = c := by
  intro c hconcentrated
  have hnull : ∀ᵐ x ∂μ, ¬ (0 < f x ∧ f x ≠ c) := by
    filter_upwards [hconcentrated] with x hx
    rcases hx with hx | hx
    · simp [hx]
    · simp [hx]
  have hz : μ {x | 0 < f x ∧ f x ≠ c} = 0 := by
    simpa only [ae_iff, not_not] using hnull
  exact (hmass c).ne' hz

theorem moment_pos_nonneg
    (hnonneg : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hint : ∀ n : ℕ, Integrable (fun x => f x ^ n) μ)
    (hnonzero : ¬ f =ᵐ[μ] 0) (n : ℕ) :
    0 < moment μ f n := by
  have hpow : 0 ≤ᵐ[μ] fun x => f x ^ n :=
    hnonneg.mono fun _ hx => pow_nonneg hx n
  apply lt_of_le_of_ne (integral_nonneg_of_ae hpow)
  intro heq
  have hz := (integral_eq_zero_iff_of_nonneg_ae hpow (hint n)).mp heq.symm
  apply hnonzero
  filter_upwards [hnonneg, hz] with x hx hzero
  change f x = 0
  by_contra hne
  exact (pow_pos (lt_of_le_of_ne hx (Ne.symm hne)) n).ne' hzero

theorem weighted_square_pos_nonneg
    (hnonneg : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hint : ∀ n : ℕ, Integrable (fun x => f x ^ n) μ)
    (hnondegenerate : ∀ c : ℝ, ¬ ∀ᵐ x ∂μ, f x = 0 ∨ f x = c)
    (n : ℕ) (c : ℝ) :
    0 < ∫ x, f x ^ n * (f x - c) ^ 2 ∂μ := by
  have hpow : 0 ≤ᵐ[μ] fun x => f x ^ n * (f x - c) ^ 2 :=
    hnonneg.mono fun _ hx => mul_nonneg (pow_nonneg hx n) (sq_nonneg _)
  apply lt_of_le_of_ne (integral_nonneg_of_ae hpow)
  intro heq
  have hz := (integral_eq_zero_iff_of_nonneg_ae hpow
    (weighted_square_integrable hint n c)).mp heq.symm
  apply hnondegenerate c
  filter_upwards [hnonneg, hz] with x hx hzero
  by_cases hzero' : f x = 0
  · exact Or.inl hzero'
  · right
    have hsquare : (f x - c) ^ 2 = 0 :=
      (mul_eq_zero.mp hzero).resolve_left
        (pow_pos (lt_of_le_of_ne hx (Ne.symm hzero')) n).ne'
    nlinarith

theorem strict_log_convex_nonneg
    (hnonneg : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hint : ∀ n : ℕ, Integrable (fun x => f x ^ n) μ)
    (hnondegenerate : ∀ c : ℝ, ¬ ∀ᵐ x ∂μ, f x = 0 ∨ f x = c)
    (n : ℕ) :
    moment μ f (n + 1) ^ 2 < moment μ f n * moment μ f (n + 2) := by
  have hnonzero : ¬ f =ᵐ[μ] 0 := by
    intro hz
    exact hnondegenerate 0 (hz.mono fun _ hx => Or.inl hx)
  have hm := moment_pos_nonneg hnonneg hint hnonzero n
  have hs := weighted_square_pos_nonneg hnonneg hint hnondegenerate n
    (moment μ f (n + 1) / moment μ f n)
  rw [weighted_square_integral hint] at hs
  have hmul := mul_pos hm hs
  field_simp at hmul
  nlinarith

theorem successive_ratio_lt_nonneg
    (hnonneg : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hint : ∀ n : ℕ, Integrable (fun x => f x ^ n) μ)
    (hnondegenerate : ∀ c : ℝ, ¬ ∀ᵐ x ∂μ, f x = 0 ∨ f x = c)
    (n : ℕ) :
    moment μ f (n + 1) / moment μ f n <
      moment μ f (n + 2) / moment μ f (n + 1) := by
  have hnonzero : ¬ f =ᵐ[μ] 0 := by
    intro hz
    exact hnondegenerate 0 (hz.mono fun _ hx => Or.inl hx)
  apply (div_lt_div_iff₀ (moment_pos_nonneg hnonneg hint hnonzero n)
    (moment_pos_nonneg hnonneg hint hnonzero (n + 1))).2
  simpa only [pow_two, mul_comm] using strict_log_convex_nonneg hnonneg hint hnondegenerate n

theorem ratio_strictMono_nonneg
    (hnonneg : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hint : ∀ n : ℕ, Integrable (fun x => f x ^ n) μ)
    (hnondegenerate : ∀ c : ℝ, ¬ ∀ᵐ x ∂μ, f x = 0 ∨ f x = c) :
    StrictMono (fun n => moment μ f (n + 1) / moment μ f n) := by
  apply strictMono_nat_of_lt_succ
  intro n
  simpa only [Nat.add_assoc] using successive_ratio_lt_nonneg hnonneg hint hnondegenerate n

theorem ratio_lt_upper_nonneg
    (hnonneg : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hint : ∀ n : ℕ, Integrable (fun x => f x ^ n) μ)
    (hnondegenerate : ∀ c : ℝ, ¬ ∀ᵐ x ∂μ, f x = 0 ∨ f x = c)
    {L : ℝ} (hupper : ∀ᵐ x ∂μ, f x ≤ L) (n : ℕ) :
    moment μ f (n + 1) / moment μ f n < L := by
  have hnonzero : ¬ f =ᵐ[μ] 0 := by
    intro hz
    exact hnondegenerate 0 (hz.mono fun _ hx => Or.inl hx)
  have hintdiff : Integrable (fun x => L * f x ^ n - f x ^ (n + 1)) μ :=
    ((hint n).const_mul L).sub (hint (n + 1))
  have hsign : 0 ≤ᵐ[μ] fun x => L * f x ^ n - f x ^ (n + 1) := by
    filter_upwards [hnonneg, hupper] with x hx hL
    change 0 ≤ L * f x ^ n - f x ^ (n + 1)
    have h := mul_nonneg (pow_nonneg hx n) (sub_nonneg.mpr hL)
    simpa only [pow_succ] using (show 0 ≤ L * f x ^ n - f x ^ n * f x by
      nlinarith)
  have hd : 0 < ∫ x, L * f x ^ n - f x ^ (n + 1) ∂μ := by
    apply lt_of_le_of_ne (integral_nonneg_of_ae hsign)
    intro heq
    have hz := (integral_eq_zero_iff_of_nonneg_ae hsign hintdiff).mp heq.symm
    apply hnondegenerate L
    filter_upwards [hnonneg, hz] with x hx hzero
    change L * f x ^ n - f x ^ (n + 1) = 0 at hzero
    by_cases hzero' : f x = 0
    · exact Or.inl hzero'
    · right
      have hprod : f x ^ n * (L - f x) = 0 := by
        rw [pow_succ] at hzero
        nlinarith [hzero]
      have hdiff := (mul_eq_zero.mp hprod).resolve_left
        (pow_pos (lt_of_le_of_ne hx (Ne.symm hzero')) n).ne'
      linarith
  rw [integral_sub ((hint n).const_mul L) (hint (n + 1)), integral_const_mul] at hd
  apply (div_lt_iff₀ (moment_pos_nonneg hnonneg hint hnonzero n)).2
  exact sub_pos.mp hd

theorem moment_lower_bound_nonneg [IsFiniteMeasure μ]
    (hf : Measurable f) (hnonneg : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hint : ∀ n : ℕ, Integrable (fun x => f x ^ n) μ)
    {c : ℝ} (hc : 0 < c) (n : ℕ) :
    μ.real {x | c < f x} * c ^ n ≤ moment μ f n := by
  have hs : MeasurableSet {x | c < f x} := measurableSet_lt measurable_const hf
  have hle : (fun x => Set.indicator {x | c < f x} (fun _ => c ^ n) x) ≤ᵐ[μ]
      (fun x => f x ^ n) := by
    filter_upwards [hnonneg] with x hx
    change Set.indicator {x | c < f x} (fun _ => c ^ n) x ≤ f x ^ n
    by_cases hxset : c < f x
    · rw [Set.indicator_of_mem (show x ∈ {x | c < f x} from hxset)]
      exact pow_le_pow_left₀ hc.le hxset.le n
    · rw [Set.indicator_of_notMem (show x ∉ {x | c < f x} from hxset)]
      exact pow_nonneg hx n
  have hi := integral_mono_ae ((integrable_const (c ^ n)).indicator hs) (hint n) hle
  rw [integral_indicator_const _ hs, smul_eq_mul] at hi
  exact hi

theorem ratio_tendsto_upper_nonneg [IsFiniteMeasure μ]
    (hf : Measurable f) (hnonneg : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hint : ∀ n : ℕ, Integrable (fun x => f x ^ n) μ)
    (hnondegenerate : ∀ c : ℝ, ¬ ∀ᵐ x ∂μ, f x = 0 ∨ f x = c)
    {L : ℝ} (hupper : ∀ᵐ x ∂μ, f x ≤ L)
    (hmass : ∀ c : ℝ, 0 < c → c < L → 0 < μ {x | c < f x}) :
    Tendsto (fun n => moment μ f (n + 1) / moment μ f n) atTop (𝓝 L) := by
  have hnonzero : ¬ f =ᵐ[μ] 0 := by
    intro hz
    exact hnondegenerate 0 (hz.mono fun _ hx => Or.inl hx)
  have hmono := (ratio_strictMono_nonneg hnonneg hint hnondegenerate).monotone
  apply tendsto_order.2
  constructor
  · intro c hc
    by_cases hcpos : 0 < c
    · obtain ⟨d, hcd, hdL⟩ := exists_between hc
      have hd : 0 < d := hcpos.trans hcd
      have hC : 0 < μ.real {x | d < f x} :=
        ENNReal.toReal_pos (hmass d hd hdL).ne' (measure_ne_top μ _)
      have hex : ∃ N : ℕ, c < moment μ f (N + 1) / moment μ f N := by
        by_contra! hnone
        have hbound : ∀ n : ℕ, moment μ f n ≤ moment μ f 0 * c ^ n := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
              have hr := (div_le_iff₀ (moment_pos_nonneg hnonneg hint hnonzero n)).mp (hnone n)
              calc
                moment μ f (n + 1) ≤ c * moment μ f n := hr
                _ ≤ c * (moment μ f 0 * c ^ n) := mul_le_mul_of_nonneg_left ih hcpos.le
                _ = moment μ f 0 * c ^ (n + 1) := by rw [pow_succ]; ring
        have hdiv : 1 < d / c := (one_lt_div hcpos).2 hcd
        obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hdiv).eventually
          (eventually_gt_atTop (moment μ f 0 / μ.real {x | d < f x}))).exists
        have hlower := moment_lower_bound_nonneg hf hnonneg hint hd n
        have huppern := hbound n
        have hpow : 0 < c ^ n := pow_pos hcpos n
        rw [div_pow] at hn
        have hfrac : d ^ n / c ^ n ≤ moment μ f 0 / μ.real {x | d < f x} := by
          apply (div_le_div_iff₀ hpow hC).2
          nlinarith
        exact (not_lt_of_ge hfrac) hn
      obtain ⟨N, hN⟩ := hex
      filter_upwards [eventually_ge_atTop N] with n hn
      exact hN.trans_le (hmono hn)
    · have hc0 : c ≤ 0 := le_of_not_gt hcpos
      exact Eventually.of_forall fun n => hc0.trans_lt
        (div_pos (moment_pos_nonneg hnonneg hint hnonzero (n + 1))
          (moment_pos_nonneg hnonneg hint hnonzero n))
  · intro c hc
    exact Eventually.of_forall fun n => (ratio_lt_upper_nonneg hnonneg hint hnondegenerate hupper n).trans hc

end A331404.MomentRatios

#print axioms A331404.MomentRatios.strict_log_convex
#print axioms A331404.MomentRatios.successive_ratio_lt
#print axioms A331404.MomentRatios.ratio_strictMono
#print axioms A331404.MomentRatios.ratio_lt_upper
#print axioms A331404.MomentRatios.ratio_tendsto_upper
#print axioms A331404.MomentRatios.strict_log_convex_nonneg
#print axioms A331404.MomentRatios.successive_ratio_lt_nonneg
#print axioms A331404.MomentRatios.ratio_strictMono_nonneg
#print axioms A331404.MomentRatios.ratio_lt_upper_nonneg
#print axioms A331404.MomentRatios.ratio_tendsto_upper_nonneg
