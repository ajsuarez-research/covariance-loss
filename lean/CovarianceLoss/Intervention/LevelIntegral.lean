import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.CDF














open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology unitInterval

namespace CovarianceLoss.Intervention

variable {b C : ℝ} {N : ℕ} {φ ψ : ℝ → ℝ}

 
noncomputable def endpoint (b : ℝ) (N k : ℕ) : ℝ := -b + 2 * b * ((k + 1) / N)

 
noncomputable def endpointSum (b : ℝ) (N : ℕ) (φ : ℝ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, 2 * b / N * φ (endpoint b N k)

 
theorem abs_endpointSum_sub_le (hb : 0 ≤ b) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ y, |φ y - ψ y| ≤ δ) :
    |endpointSum b N φ - endpointSum b N ψ| ≤ 2 * b * δ := by
  have h1 : endpointSum b N φ - endpointSum b N ψ =
      ∑ k ∈ Finset.range N, 2 * b / N * (φ (endpoint b N k) - ψ (endpoint b N k)) := by
    rw [endpointSum, endpointSum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h0 : 0 ≤ 2 * b / N := by positivity
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun k _ => (abs_mul _ _).le.trans
    (mul_le_mul (abs_of_nonneg h0).le (h _) (abs_nonneg _) h0)).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos N with h2 | h2
  · subst h2
    simp only [Nat.cast_zero, zero_mul]
    positivity
  · refine le_of_eq ?_
    field_simp

theorem abs_endpointSum_le (hb : 0 ≤ b) (hC : 0 ≤ C) (h : ∀ y, |φ y| ≤ C) :
    |endpointSum b N φ| ≤ 2 * b * C := by
  have h1 := abs_endpointSum_sub_le (N := N) (ψ := fun _ => 0) hb hC fun y => by simpa using h y
  have h2 : endpointSum b N (fun _ => 0) = 0 := by simp [endpointSum]
  rwa [h2, sub_zero] at h1

 
private theorem integral_cell (ψ : ℝ → ℝ) (hN : 0 < N) (k : ℕ) :
    ∫ u in ((k : ℝ) / N)..((k + 1 : ℕ) : ℝ) / N, ψ (⌈(u * N : ℝ)⌉₊ / N) =
      1 / N * ψ ((k + 1) / N) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have h1 : (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N := by
    gcongr
    exact Nat.le_succ k
  have h2 : ∫ u in ((k : ℝ) / N)..((k + 1 : ℕ) : ℝ) / N, ψ (⌈(u * N : ℝ)⌉₊ / N) =
      ∫ _ in ((k : ℝ) / N)..((k + 1 : ℕ) : ℝ) / N, ψ ((k + 1) / N) := by
    rw [intervalIntegral.integral_of_le h1, intervalIntegral.integral_of_le h1]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have h3 : ⌈(u * N : ℝ)⌉₊ = k + 1 := by
      exact (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).2
        ⟨(div_lt_iff₀ hN').1 hu.1, (le_div_iff₀ hN').1 hu.2⟩
    simp only [h3, Nat.cast_add, Nat.cast_one]
  rw [h2, intervalIntegral.integral_const, smul_eq_mul]
  congr 1
  rw [← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]

private theorem le_ceil_div (u : ℝ) (hN : 0 < N) :
    u ≤ (⌈(u * N : ℝ)⌉₊ : ℝ) / N := by
  rw [le_div_iff₀ (Nat.cast_pos.2 hN)]
  exact Nat.le_ceil _



theorem tendsto_average_endpoint (hm : Measurable φ) (hC : ∀ u, |φ u| ≤ C)
    (hr : ∀ u, ContinuousWithinAt φ (Ici u) u) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, 1 / (N : ℝ) * φ ((k + 1) / N)) atTop
      (𝓝 (∫ u in (0 : ℝ)..1, φ u)) := by
  have h1 : ∀ N : ℕ, 0 < N → ∑ k ∈ Finset.range N, 1 / (N : ℝ) * φ ((k + 1) / N) =
      ∫ u in (0 : ℝ)..1, φ (⌈(u * N : ℝ)⌉₊ / N) := fun N hN => by
    have hmN : Measurable fun u : ℝ => φ (⌈(u * N : ℝ)⌉₊ / N) :=
      hm.comp ((measurable_from_nat.comp (Nat.measurable_ceil.comp
        (measurable_id.mul_const _))).div_const _)
    have h2 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := N)
      (f := fun u : ℝ => φ (⌈(u * N : ℝ)⌉₊ / N)) (a := fun k : ℕ => (k : ℝ) / N) fun k _ => by
        refine (intervalIntegrable_const (c := C)).mono_fun hmN.aestronglyMeasurable
          (ae_of_all _ fun u => ?_)
        exact (hC _).trans (le_abs_self C)
    rw [Nat.cast_zero, zero_div, div_self (Nat.cast_ne_zero.2 hN.ne')] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun k _ => (integral_cell φ hN k).symm
  have h3 : Tendsto (fun N : ℕ => ∫ u in (0 : ℝ)..1, φ (⌈(u * N : ℝ)⌉₊ / N)) atTop
      (𝓝 (∫ u in (0 : ℝ)..1, φ u)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun N => ?_) (Eventually.of_forall fun N => ae_of_all _ fun u _ => hC _)
      intervalIntegrable_const (ae_of_all _ fun u hu => ?_)
    · exact (hm.comp ((measurable_from_nat.comp (Nat.measurable_ceil.comp
        (measurable_id.mul_const _))).div_const _)).aestronglyMeasurable
    · rw [uIoc_of_le zero_le_one] at hu
      refine (hr u).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact (tendsto_nat_ceil_mul_div_atTop hu.1.le).comp tendsto_natCast_atTop_atTop
      · filter_upwards [eventually_gt_atTop 0] with N hN using le_ceil_div u hN
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN using (h1 N hN).symm

 
theorem tendsto_endpointSum (hb : 0 ≤ b) (hm : Measurable φ) (hC : ∀ y, |φ y| ≤ C)
    (hr : ∀ y, ContinuousWithinAt φ (Ici y) y) :
    Tendsto (fun N => endpointSum b N φ) atTop (𝓝 (∫ y in (-b)..b, φ y)) := by
  have h1 : Continuous fun u : ℝ => -b + 2 * b * u := by fun_prop
  have h2 := tendsto_average_endpoint (φ := fun u => φ (-b + 2 * b * u)) (hm.comp h1.measurable)
    (fun u => hC _) fun u => by
      refine (hr _).comp h1.continuousWithinAt fun v hv => ?_
      have h3 : 2 * b * u ≤ 2 * b * v := mul_le_mul_of_nonneg_left hv (by positivity)
      exact add_le_add_right h3 (-b)
  have h4 := h2.const_mul (2 * b)
  have h5 : 2 * b * ∫ u in (0 : ℝ)..1, φ (-b + 2 * b * u) = ∫ y in (-b)..b, φ y := by
    have h6 := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) φ (2 * b) (-b)
    rw [smul_eq_mul, mul_zero, add_zero, mul_one, show -b + 2 * b = b by ring] at h6
    exact h6
  rw [h5] at h4
  refine h4.congr fun N => ?_
  rw [Finset.mul_sum, endpointSum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [endpoint]
    ring

 
theorem integral_indicator_Ici {x : ℝ} (hx : x ∈ Icc (-b) b) :
    ∫ y in (-b)..b, (Ici x).indicator (fun _ => (1 : ℝ)) y = b - x := by
  have h1 (u v : ℝ) : IntervalIntegrable ((Ici x).indicator fun _ => (1 : ℝ)) volume u v :=
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
      ((measurable_const.indicator measurableSet_Ici).aestronglyMeasurable)
      (ae_of_all _ fun y => by
        simp only [indicator]
        split_ifs <;> simp)
  rw [← intervalIntegral.integral_add_adjacent_intervals (h1 (-b) x) (h1 x b),
    intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => (0 : ℝ)) hx.1 fun y hy =>
      indicator_of_notMem (fun hy' => absurd hy.2 (not_lt.2 hy')) _,
    intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => (1 : ℝ)) hx.2 fun y hy =>
      indicator_of_mem (mem_Ici.2 hy.1.le) _]
  simp



theorem integral_real_Iic (hb : 0 ≤ b) (m : Measure ℝ) [IsProbabilityMeasure m]
    (h : ∀ᵐ x ∂m, x ∈ Icc (-b) b) :
    ∫ y in (-b)..b, m.real (Iic y) = b - ∫ x, x ∂m := by
  have hbb : -b ≤ b := by linarith
  have h4 : ∀ y : ℝ, m.real (Iic y) = ∫ x, (Ici x).indicator (fun _ => (1 : ℝ)) y ∂m := fun y => by
    rw [← integral_indicator_one measurableSet_Iic]
    exact integral_congr_ae (ae_of_all _ fun x => by
      by_cases hx : x ≤ y
      · simp [hx]
      · simp [hx])
  have h5 : Integrable (Function.uncurry fun y x => (Ici x).indicator (fun _ => (1 : ℝ)) y)
      ((volume.restrict (Ioc (-b) b)).prod m) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (ae_of_all _ fun p => ?_)
    · have h6 : (Function.uncurry fun y x : ℝ => (Ici x).indicator (fun _ => (1 : ℝ)) y) =
          {p : ℝ × ℝ | p.2 ≤ p.1}.indicator fun _ => 1 := by
        funext p
        by_cases hp : p.2 ≤ p.1
        · simp [Function.uncurry, hp]
        · simp [Function.uncurry, hp]
      rw [h6]
      exact (measurable_const.indicator
        (measurableSet_le measurable_snd measurable_fst)).aestronglyMeasurable
    · simp only [Function.uncurry, indicator]
      split_ifs <;> simp
  have h7 : Integrable (fun x : ℝ => x) m :=
    Integrable.mono' (integrable_const b) measurable_id.aestronglyMeasurable
      (h.mono fun x hx => abs_le.2 hx)
  rw [intervalIntegral.integral_of_le hbb]
  simp_rw [h4]
  rw [integral_integral_swap h5]
  calc ∫ x, (∫ y in Ioc (-b) b, (Ici x).indicator (fun _ => (1 : ℝ)) y) ∂m
      = ∫ x, (b - x) ∂m := integral_congr_ae (h.mono fun x hx => by
        have h8 := integral_indicator_Ici hx
        rwa [intervalIntegral.integral_of_le hbb] at h8)
    _ = b - ∫ x, x ∂m := by
        rw [integral_sub (integrable_const b) h7, integral_const]
        simp

section Level

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

 
noncomputable def level (y : ℝ) : I := ⟨ν.real (Iic y), measureReal_nonneg, measureReal_le_one⟩

theorem coe_level (y : ℝ) : (level ν y : ℝ) = ν.real (Iic y) := rfl

theorem monotone_level : Monotone (level ν) := fun _ _ h =>
  Subtype.coe_le_coe.1 (measureReal_mono (Iic_subset_Iic.2 h))

theorem measurable_level : Measurable (level ν) := (monotone_level ν).measurable

theorem continuousWithinAt_level (y : ℝ) : ContinuousWithinAt (level ν) (Ici y) y := by
  refine tendsto_subtype_rng.2 ?_
  have h : ContinuousWithinAt (cdf ν) (Ici y) y := (cdf ν).right_continuous y
  exact (h.congr (fun z _ => (cdf_eq_real ν z).symm) (cdf_eq_real ν y).symm).tendsto



theorem continuousWithinAt_comp_level {g : I → ℝ} (hg : ∀ t, ContinuousWithinAt g (Ici t) t)
    (y : ℝ) : ContinuousWithinAt (fun z => g (level ν z)) (Ici y) y :=
  (hg _).comp (continuousWithinAt_level ν y) fun _ hz => monotone_level ν hz

end Level

end CovarianceLoss.Intervention
