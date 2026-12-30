import CovarianceLoss.ScalarStickLimit
import CovarianceLoss.FeatureLawLimit
import CovarianceLoss.UniformLoss.BridgeLimit





















namespace CovarianceLoss.GaussianInterval.HarmonicRule

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.DistributionLimit CovarianceLoss.UniformLoss CovarianceLoss.Intervention

open scoped ENNReal NNReal Topology unitInterval

universe u v

section Marginal

variable {Ω : Type*} [MeasurableSpace Ω] {Pβ : Measure Ω} {β : I → Ω → ℝ}

 
theorem map_bridge_eval (hβ : IsBridge β Pβ) (u : I) :
    Pβ.map (β u) = gaussianReal 0 ((u : ℝ) * (1 - u)).toNNReal := by
  have h := (hβ.isGaussianProcess.hasGaussianLaw_eval u).map_eq_gaussianReal
  have h1 : Var[β u; Pβ] = (u : ℝ) * (1 - u) := by
    rw [← covariance_self (hβ.measurable u).aemeasurable, hβ.covariance_eq, min_self]
    ring
  rwa [hβ.integral_eq_zero, h1] at h

variable {E : Type u} [MeasurableSpace E] {f : E → ℝ}

 
theorem featureVariance_threshold (hf : Measurable f) (q : Measure E) (t : ℝ) :
    featureVariance q (thresholdFeature f t) =
      q.real {y | f y ≤ t} * (1 - q.real {y | f y ≤ t}) := by
  have hA : MeasurableSet {y | f y ≤ t} := measurableSet_le hf measurable_const
  have h1 : (fun y => ‖thresholdFeature f t y‖ ^ 2) = {y | f y ≤ t}.indicator fun _ => 1 := by
    funext y
    by_cases hy : y ∈ {y | f y ≤ t}
    · rw [thresholdFeature, Set.indicator_of_mem hy]
      norm_num
    · rw [thresholdFeature, Set.indicator_of_notMem hy]
      norm_num
  rw [featureVariance, h1, thresholdFeature, integral_indicator_eq_real hA, Real.norm_eq_abs,
    sq_abs]
  ring

variable [StandardBorelSpace E] [Nonempty E] {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)

 
theorem scaledFeatureLaw_threshold (hf : Measurable f) (n : ℕ) (x : Fin n → E) (t : ℝ) :
    (R.scaledFeatureLaw (thresholdFeature f t) n x : Measure ℝ) =
      (continuation (R.future n) x).map fun y => R.limitPath ha n x f y t := by
  have hA : MeasurableSet {y | f y ≤ t} := measurableSet_le hf measurable_const
  rw [scaledFeatureLaw, Measure.coe_toProbabilityMeasure]
  refine Measure.map_congr ?_
  filter_upwards [R.posteriorMean_feature ha n x (stronglyMeasurable_thresholdFeature hf t)
    ((memLp_indicator_one hA (R.opinion n x) 1).integrable le_rfl)] with y hy
  rw [Function.comp_apply, hy.2, thresholdFeature, integral_indicator_eq_real hA,
    integral_indicator_eq_real hA]
  rfl

end Marginal

section Sequence

variable {Ω : Type v} [MeasurableSpace Ω] {Pβ : Measure Ω} {β : I → Ω → ℝ}
  {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 < a) {f : E → ℝ} {P : Measure E} [IsProbabilityMeasure P]

 
theorem eventually_limitPath_within (hβ : IsBridge β Pβ) (hf : Measurable f) {ι : Type*}
    {l : Filter ι} {n : ι → ℕ} (hn : Tendsto n l atTop) {x : ∀ i, Fin (n i) → E}
    (hP : Tendsto (fun i => thresholdDist f (R.opinion (n i) (x i)) P) l (𝓝 0))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ t,
      R.featureLoss (thresholdFeature f t) (n i) (x i) ≤ ε) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, PathsWithin Pβ (fun ω t => β (featureLevel P f t) ω)
      (continuation (R.future (n i)) (x i)) (R.limitPath ha (n i) (x i) f) ε := by
  obtain ⟨s₀, δ, w, _, hδ, hw, h1⟩ := exists_limitPath_within.{u, v} hβ hε
  have h2 : Tendsto (fun i => a + (n i : ℝ)) l atTop :=
    tendsto_atTop_add_const_left _ a (tendsto_natCast_atTop_atTop.comp hn)
  have h3 : Tendsto (fun i => √((n i : ℝ) / (a + n i))) l (𝓝 1) := by
    have h4 := (Real.continuous_sqrt.tendsto 1).comp
      ((SpectralCollapse.tendsto_natCast_div_add a).comp hn)
    rwa [Real.sqrt_one] at h4
  filter_upwards [h2.eventually_ge_atTop s₀, h3.eventually_const_le (by linarith : 1 - δ < 1),
    hP.eventually_le_const hδ, h w hw] with i h4 h5 h6 h7
  exact h1 R ha (n i) (x i) f P hf h4 h5 h6 h7

 
theorem tendsto_scaledFeatureLaw_of_within (hβ : IsBridge β Pβ) (hf : Measurable f) {n : ℕ → ℕ}
    {x : ∀ i, Fin (n i) → E}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, PathsWithin Pβ (fun ω t => β (featureLevel P f t) ω)
      (continuation (R.future (n i)) (x i)) (R.limitPath ha (n i) (x i) f) ε) (t : ℝ) :
    Tendsto (fun i => R.scaledFeatureLaw (thresholdFeature f t) (n i) (x i)) atTop
      (𝓝 (gaussianReal 0 (P.real {y | f y ≤ t} *
        (1 - P.real {y | f y ≤ t})).toNNReal).toProbabilityMeasure) := by
  refine tendsto_weak_of_boundedLipschitz (ENNReal.tendsto_nhds_zero.2 fun r hr => ?_)
  obtain ⟨ε, hε, hεr⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal (3 * ε) ≤ r := by
    rcases eq_or_ne r ∞ with rfl | hr'
    · exact ⟨1, one_pos, le_top⟩
    · refine ⟨r.toReal / 3, div_pos (ENNReal.toReal_pos hr.ne' hr') (by norm_num), ?_⟩
      rw [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0), ENNReal.ofReal_toReal hr']
  filter_upwards [h ε hε] with i hi
  have h1 := hi.boundedLipschitz_le hε.le (R.measurable_limitPath ha (n i) (x i) hf)
    (Measurable.of_eval fun t => hβ.measurable _) t
  rw [← R.scaledFeatureLaw_threshold ha hf] at h1
  have h2 : Pβ.map (fun ω => β (featureLevel P f t) ω) =
      gaussianReal 0 (P.real {y | f y ≤ t} * (1 - P.real {y | f y ≤ t})).toNNReal :=
    map_bridge_eval hβ _
  rw [h2] at h1
  rw [Measure.coe_toProbabilityMeasure]
  exact h1.trans hεr

include ha in


theorem tendsto_threshold_iff_loss (hf : Measurable f) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {x : ∀ i, Fin (n i) → E}
    (hP : Tendsto (fun i => thresholdDist f (R.opinion (n i) (x i)) P) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun i => R.scaledFeatureLaw (thresholdFeature f t) (n i) (x i)) atTop
        (𝓝 (gaussianReal 0 (P.real {y | f y ≤ t} *
          (1 - P.real {y | f y ≤ t})).toNNReal).toProbabilityMeasure) ↔
      Tendsto (fun i => R.featureLoss (thresholdFeature f t) (n i) (x i)) atTop (𝓝 0) := by
  have h0 : 0 ≤ P.real {y | f y ≤ t} * (1 - P.real {y | f y ≤ t}) :=
    mul_nonneg measureReal_nonneg (sub_nonneg.2 measureReal_le_one)
  have h1 : Tendsto (fun i => (R.opinion (n i) (x i)).real {y | f y ≤ t}) atTop
      (𝓝 (P.real {y | f y ≤ t})) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun i => ?_) hP)
    exact le_thresholdDist f _ _ t
  refine (R.common_limit_iff_loss ha (stronglyMeasurable_thresholdFeature hf t)
    (norm_thresholdFeature_le f t) n x ?_).1
  refine R.tendsto_stick_scalar ha (stronglyMeasurable_thresholdFeature hf t).measurable
    (B := 1) (norm_thresholdFeature_le f t) hn x ?_ ?_
  · rw [Real.coe_toNNReal _ h0]
    nlinarith [sq_nonneg (P.real {y | f y ≤ t})]
  · rw [Real.coe_toNNReal _ h0]
    simp only [featureVariance_threshold hf]
    exact h1.mul (h1.const_sub 1)








theorem bridge_limit_tfae (hβ : IsBridge β Pβ) (hf : Measurable f) {n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) {x : ∀ i, Fin (n i) → E}
    (hP : Tendsto (fun i => thresholdDist f (R.opinion (n i) (x i)) P) atTop (𝓝 0)) {S : Set ℝ}
    (hS : Dense S) :
    List.TFAE [
      ∀ t ∈ S, Tendsto (fun i => R.featureLoss (thresholdFeature f t) (n i) (x i)) atTop (𝓝 0),
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ t, R.featureLoss (thresholdFeature f t) (n i) (x i) ≤ ε,
      Tendsto (fun i => ∫ ω, n i * thresholdDist f (R.limitLaw ha (n i) (x i) ω)
        (initialMeasure (Fin (n i) → E) E ω) ^ 2 ∂R.jointLaw ha (n i) (x i)) atTop (𝓝 0),
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, PathsWithin Pβ (fun ω t => β (featureLevel P f t) ω)
        (continuation (R.future (n i)) (x i)) (R.limitPath ha (n i) (x i) f) ε,
      ∀ t ∈ S, Tendsto (fun i => R.scaledFeatureLaw (thresholdFeature f t) (n i) (x i)) atTop
        (𝓝 (gaussianReal 0 (P.real {y | f y ≤ t} *
          (1 - P.real {y | f y ≤ t})).toNNReal).toProbabilityMeasure)] := by
  tfae_have 1 → 2 := fun h ε hε => R.uniform_loss_of_dense ha hf hP hS h hε
  tfae_have 3 ↔ 2 := R.tendsto_limitDist_iff_uniform ha hf hn
  tfae_have 2 → 4 := fun h ε hε => R.eventually_limitPath_within ha hβ hf hn hP h hε
  tfae_have 4 → 5 := fun h t _ => R.tendsto_scaledFeatureLaw_of_within ha hβ hf h t
  tfae_have 5 → 1 := fun h t ht => (R.tendsto_threshold_iff_loss ha hf hn hP t).1 (h t ht)
  tfae_finish

end Sequence

end CovarianceLoss.GaussianInterval.HarmonicRule
