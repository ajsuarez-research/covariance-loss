import CovarianceLoss.GaussianInterval.PastOccupation
import CovarianceLoss.SimultaneousBands.EmpiricalOscillation
import CovarianceLoss.UniformPredictive.KernelRuleLimit



















namespace CovarianceLoss.UniformPredictive

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.UniformLoss CovarianceLoss.GaussianInterval CovarianceLoss.Intervention
open CovarianceLoss.DistributionLimit CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal Topology unitInterval

universe u

variable {E : Type u} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P] {f : E → ℝ}

section Values

 
noncomputable def empiricalPath (P : Measure E) (f : E → ℝ) (n : ℕ) (ω : ℕ → E) (t : ℝ) : ℝ :=
  thresholdValue √n (empiricalLaw (samplePrefix n ω)) P f t

omit [IsProbabilityMeasure P] in
theorem measurable_empiricalPath (hf : Measurable f) (n : ℕ) (t : ℝ) :
    Measurable fun ω => empiricalPath P f n ω t := by
  have hA : MeasurableSet {z | f z ≤ t} := measurableSet_le hf measurable_const
  have h1 : (fun ω : ℕ → E => (empiricalLaw (samplePrefix n ω)).real {z | f z ≤ t}) =
      fun ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, thresholdFeature f t (ω i) := by
    funext ω
    rw [← smul_eq_mul, ← TraceClass.integral_empiricalLaw
      (stronglyMeasurable_thresholdFeature hf t), thresholdFeature, integral_indicator_const _ hA,
      smul_eq_mul, mul_one]
  have h2 : Measurable fun ω : ℕ → E => (empiricalLaw (samplePrefix n ω)).real {z | f z ≤ t} := by
    rw [h1]
    exact (Finset.measurable_fun_sum _ fun i _ =>
      (stronglyMeasurable_thresholdFeature hf t).measurable.comp
        (measurable_pi_apply i)).const_mul _
  exact (h2.sub_const _).const_mul _

 
theorem integral_thresholdFeature (hf : Measurable f) (t : ℝ) :
    ∫ y, thresholdFeature f t y ∂P = featureLevel P f t :=
  integral_indicator_eq_real (measurableSet_le hf measurable_const) P



theorem covariance_thresholdFeature (hf : Measurable f) (s t : ℝ) :
    cov[thresholdFeature f s, thresholdFeature f t; P] =
      min (featureLevel P f s : ℝ) (featureLevel P f t) -
        featureLevel P f s * featureLevel P f t := by
  have h2 (t : ℝ) : MemLp (thresholdFeature f t) 2 P := memLp_two_of_abs_le
    (stronglyMeasurable_thresholdFeature hf t).measurable (norm_thresholdFeature_le f t)
  have key {s t : ℝ} (hst : s ≤ t) :
      ∫ y, (thresholdFeature f s * thresholdFeature f t) y ∂P =
        min (featureLevel P f s : ℝ) (featureLevel P f t) := by
    have h3 : thresholdFeature f s * thresholdFeature f t = thresholdFeature f s := by
      funext y
      by_cases h : f y ≤ s
      · have h4 : thresholdFeature f t y = 1 :=
          Set.indicator_of_mem (show y ∈ {x | f x ≤ t} from h.trans hst) _
        rw [Pi.mul_apply, h4, mul_one]
      · have h4 : thresholdFeature f s y = 0 :=
          Set.indicator_of_notMem (show y ∉ {x | f x ≤ s} from h) _
        rw [Pi.mul_apply, h4, zero_mul]
    rw [h3, integral_thresholdFeature hf, min_eq_left]
    exact measureReal_mono fun y (hy : f y ≤ s) => hy.trans hst
  rw [covariance_eq_sub (h2 s) (h2 t), integral_thresholdFeature hf, integral_thresholdFeature hf]
  congr 1
  rcases le_total s t with h | h
  · exact key h
  · rw [mul_comm, min_comm]
    exact key h

end Values

section Donsker

variable [StandardBorelSpace E] [Nonempty E] {Ω : Type*} [MeasurableSpace Ω] {Pβ : Measure Ω}
  [IsProbabilityMeasure Pβ] {β : I → Ω → ℝ}

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem tendsto_empiricalPath_vector (hβ : IsBridge β Pβ) (hf : Measurable f) {k : ℕ}
    (τ : Fin k → ℝ) : Tendsto (fun n : ℕ => ((Measure.infinitePi fun _ : ℕ => P).map fun ω =>
      WithLp.toLp 2 fun i => empiricalPath P f n ω (τ i)).toProbabilityMeasure) atTop
        (𝓝 (Pβ.map fun ω => WithLp.toLp 2 fun i =>
          β (featureLevel P f (τ i)) ω).toProbabilityMeasure) := by
  have hY := isContinuousGaussian_iff_isBridge.2 hβ
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : E → EuclideanSpace ℝ (Fin k),
      Φ = fun y => WithLp.toLp 2 fun i => thresholdFeature f (τ i) y := ⟨_, rfl⟩
  have hm (i : Fin k) : Measurable (thresholdFeature f (τ i)) :=
    (stronglyMeasurable_thresholdFeature hf _).measurable
  have hΦi (i : Fin k) : (Φ · i) = thresholdFeature f (τ i) := by rw [hΦ]
  have hΦm : Measurable Φ := by
    rw [hΦ]
    exact (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval hm)
  have hΦ2 : MemLp Φ 2 P := .of_eval_piLp fun i => by
    rw [hΦi]
    exact memLp_two_of_abs_le (hm i) (norm_thresholdFeature_le f _)
  have h1 := tendstoInDistribution_empiricalMean (P := P) (ν := Pβ) hΦm hΦ2
    (S := Matrix.of fun i j => min (featureLevel P f (τ i) : ℝ) (featureLevel P f (τ j)) -
      featureLevel P f (τ i) * featureLevel P f (τ j))
    (fun i j => by
      rw [hΦi, hΦi, covariance_thresholdFeature hf]
      rfl)
    (Z := fun ω => WithLp.toLp 2 fun i => β (featureLevel P f (τ i)) ω)
    ⟨(hY.measurable_vector _).aemeasurable, hY.map_vector fun i => featureLevel P f (τ i)⟩
  refine h1.tendsto.congr fun n => Subtype.ext ?_
  change (Measure.infinitePi fun _ : ℕ => P).map _ = (Measure.infinitePi fun _ : ℕ => P).map _
  congr 1
  funext ω
  ext i
  have h2 : empiricalMean Φ n (samplePrefix n ω) i =
      (empiricalLaw (samplePrefix n ω)).real {y | f y ≤ τ i} := by
    rw [real_empiricalLaw _ (measurableSet_le hf measurable_const), empiricalMean, empiricalMean,
      hΦ]
    simp [thresholdFeature]
  have h3 : (∫ y, Φ y ∂P) i = P.real {y | f y ≤ τ i} := by
    rw [eval_integral_piLp fun i => (hΦ2.eval_piLp i).integrable one_le_two]
    change ∫ y, (Φ · i) y ∂P = _
    rw [hΦi]
    exact integral_thresholdFeature hf _
  change √(n : ℝ) * (empiricalMean Φ n (samplePrefix n ω) i - (∫ y, Φ y ∂P) i) = _
  rw [h2, h3]
  rfl




theorem eventually_empiricalPath_within (hβ : IsBridge β Pβ) (hf : Measurable f) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, PathsWithin Pβ (fun ω t => β (featureLevel P f t) ω)
      (Measure.infinitePi fun _ : ℕ => P) (empiricalPath P f n) ε := by
  refine eventually_pathsWithin (A := fun _ => ℕ → E)
    (μ := fun _ => Measure.infinitePi fun _ : ℕ => P)
    (X := fun n t ω => empiricalPath P f n ω t) (F := featureLevel P f) (r := ((↑) : ℚ → ℝ))
    hβ.measurable hβ.continuous (fun n t => measurable_empiricalPath hf n t)
    (fun η hη => exists_rational_net hf P hη) (fun ε hε => ?_)
    (fun k τ => tendsto_empiricalPath_vector hβ hf fun i => (τ i : ℝ)) hε
  obtain ⟨k₀, hk, n₀, H⟩ := exists_empirical_oscillation_bound.{u} hε
  refine ⟨1 / (2 * k₀), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop n₀] with n hn
  exact H n hn P hf

omit [StandardBorelSpace E] [Nonempty E] in
 
theorem pathSup_thresholdValue (hf : Measurable f) (b : ℝ) (A p : Measure E)
    [IsProbabilityMeasure A] [IsProbabilityMeasure p] :
    pathSup (thresholdValue b A p f) = |b| * thresholdDist f A p := by
  rw [pathSup, thresholdDist_eq_iSup_rat hf, Real.mul_iSup_of_nonneg (abs_nonneg _)]
  exact iSup_congr fun r => by rw [thresholdValue, abs_mul]



theorem tendsto_empiricalSupremum_law (hβ : IsBridge β Pβ) (hf : Measurable f) :
    Tendsto (fun n : ℕ => ((Measure.infinitePi fun _ : ℕ => P).map fun ω => √n *
      thresholdDist f (empiricalLaw (samplePrefix n ω)) P).toProbabilityMeasure) atTop
        (𝓝 (Pβ.map fun ω => ⨆ t : ℝ, |β (featureLevel P f t) ω|).toProbabilityMeasure) := by
  have h1 := tendsto_pathSup_law (P := Pβ) (μ := fun _ => Measure.infinitePi fun _ : ℕ => P)
    (Measurable.of_eval fun t => hβ.measurable (featureLevel P f t))
    (fun n => Measurable.of_eval fun t => measurable_empiricalPath (P := P) hf n t)
    fun ε hε => eventually_empiricalPath_within hβ hf hε
  simp only [pathSup_bridge hβ hf] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : NeZero n := ⟨hn.ne'⟩
  refine Subtype.ext ?_
  change (Measure.infinitePi fun _ : ℕ => P).map _ = (Measure.infinitePi fun _ : ℕ => P).map _
  congr 1
  funext ω
  exact (pathSup_thresholdValue hf _ _ _).trans (by rw [abs_of_nonneg (Real.sqrt_nonneg _)])

end Donsker

end CovarianceLoss.UniformPredictive
