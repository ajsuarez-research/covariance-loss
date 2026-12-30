import CovarianceLoss.WeakTransport
import Mathlib.Probability.Moments.Variance

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace CovarianceLoss.GaussianInterval

variable {E : Type*} [MeasurableSpace E] [MetricSpace E] [BorelSpace E]

theorem lipschitz_test_transport {P Q : Measure E} (f : E → ℝ) {C : ℝ}
    (hb : ∀ x y, dist (f x) (f y) ≤ C) {L : ℝ≥0} (hL : 0 < L) (hf : LipschitzWith L f) :
    ENNReal.ofReal (((∫ x, f x ∂P) - ∫ x, f x ∂Q) ^ 2) ≤
      ENNReal.ofReal ((L : ℝ) ^ 2) * quadraticTransportSq P Q := by
  have h₀ : ENNReal.ofReal ((L : ℝ) ^ 2) ≠ 0 := by positivity
  have h₁ := ENNReal.ofReal_ne_top (r := (L : ℝ) ^ 2)
  unfold quadraticTransportSq
  rw [ENNReal.mul_iInf_of_ne h₀ h₁]
  refine le_iInf fun γ ↦ ?_
  rw [ENNReal.mul_iInf_of_ne h₀ h₁]
  refine le_iInf fun hγ ↦ ?_
  rw [ENNReal.mul_iInf_of_ne h₀ h₁]
  refine le_iInf fun hp ↦ ?_
  rw [ENNReal.mul_iInf_of_ne h₀ h₁]
  refine le_iInf fun hq ↦ ?_
  let := nonempty_of_isProbabilityMeasure γ
  obtain ⟨a, _⟩ := Classical.arbitrary (E × E)
  have hi (g : E × E → E) (hg : Measurable g) : MemLp (fun z ↦ f (g z)) 2 γ := by
    refine MemLp.of_bound (hf.continuous.measurable.comp hg).aestronglyMeasurable
      (C + ‖f a‖) (ae_of_all _ fun z ↦ ?_)
    exact (norm_le_norm_sub_add _ _).trans (add_le_add_left
      (by rw [← dist_eq_norm]; exact hb _ _) _)
  have hX := hi _ measurable_fst
  have hY := hi _ measurable_snd
  let g (z : E × E) := f z.1 - f z.2
  have hZ : MemLp g 2 γ := hX.sub hY
  have hv : (∫ z, g z ∂γ) ^ 2 ≤ ∫ z, g z ^ 2 ∂γ := by
    have h := variance_nonneg g γ
    rw [variance_eq_sub hZ] at h
    exact sub_nonneg.mp h
  have he : (∫ z, g z ∂γ) = (∫ x, f x ∂P) - ∫ x, f x ∂Q := by
    unfold g
    rw [integral_sub (hX.integrable (by norm_num)) (hY.integrable (by norm_num)),
      ← hp, ← hq, integral_map measurable_fst.aemeasurable hf.continuous.aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable hf.continuous.aestronglyMeasurable]
  rw [← he]
  refine le_trans (ENNReal.ofReal_le_ofReal hv) ?_
  rw [ofReal_integral_eq_lintegral_ofReal hZ.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _),
    ← lintegral_const_mul' _ _ h₁]
  refine lintegral_mono fun z ↦ ?_
  rw [edist_dist, ← ENNReal.ofReal_pow dist_nonneg, ← ENNReal.ofReal_mul (sq_nonneg _),
    ← mul_pow, ← sq_abs (g z)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (by
    rw [show |g z| = dist (f z.1) (f z.2) from (Real.dist_eq _ _).symm]
    exact hf.dist_le_mul _ _) 2)

omit [BorelSpace E] in
theorem tendsto_transport_iff_wassersteinTwo {P Q : ℕ → Measure E} :
    Tendsto (fun n ↦ quadraticTransportSq (P n) (Q n)) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ wassersteinTwo (P n) (Q n)) atTop (𝓝 0) := by
  constructor
  · intro ht
    have h := (ENNReal.continuous_rpow_const (y := 1 / 2)).continuousAt.tendsto.comp ht
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      wassersteinTwo] using h
  · intro ht
    simpa only [← sq, wassersteinTwo_sq_eq_quadraticTransportSq, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] using
      ENNReal.Tendsto.mul ht (.inr ENNReal.zero_ne_top) ht (.inr ENNReal.zero_ne_top)

theorem tendsto_weak_of_transport {P : ProbabilityMeasure E} {Q R : ℕ → ProbabilityMeasure E}
    (ht : Tendsto Q atTop (𝓝 P))
    (hd : Tendsto (fun n ↦ quadraticTransportSq (R n : Measure E) (Q n : Measure E)) atTop (𝓝 0)) :
    Tendsto R atTop (𝓝 P) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨C, hb⟩ ⟨L, hf⟩
  have hQ := tendsto_iff_forall_lipschitz_integral_tendsto.mp ht f ⟨C, hb⟩ ⟨L, hf⟩
  let D (n : ℕ) := (∫ x, f x ∂(R n : Measure E)) - ∫ x, f x ∂(Q n : Measure E)
  have h : Tendsto (fun n ↦ ENNReal.ofReal (D n ^ 2)) atTop (𝓝 0) := by
    have hc := ENNReal.Tendsto.const_mul hd
      (.inr (ENNReal.ofReal_ne_top (r := ((L + 1 : ℝ≥0) : ℝ) ^ 2)))
    rw [mul_zero] at hc
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ ↦ bot_le)
      (fun _ ↦ lipschitz_test_transport f hb (by positivity : 0 < L + 1) (hf.weaken le_self_add))
  have hz : Tendsto D atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_zero,
      Real.sqrt_sq_eq_abs, Real.sqrt_zero] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).sqrt
  simpa only [D, sub_add_cancel, zero_add] using hz.add hQ

theorem tendsto_weak_of_wassersteinTwo {P : ProbabilityMeasure E} {Q : ℕ → ProbabilityMeasure E}
    (ht : Tendsto (fun n ↦ wassersteinTwo (Q n : Measure E) (P : Measure E)) atTop (𝓝 0)) :
    Tendsto Q atTop (𝓝 P) :=
  tendsto_weak_of_transport tendsto_const_nhds (tendsto_transport_iff_wassersteinTwo.mpr ht)

end CovarianceLoss.GaussianInterval
