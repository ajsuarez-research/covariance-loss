import CovarianceLoss.GeneralGains.BertiPratelliRigo
import CovarianceLoss.UniformLoss.Supremum
import CovarianceLoss.UniformPredictive.KernelCovariance
import CovarianceLoss.UniformPredictive.PathConvergence



























namespace CovarianceLoss.UniformPredictive

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.UniformLoss CovarianceLoss.GaussianInterval CovarianceLoss.GeneralGains
open CovarianceLoss.StationaryPrediction CovarianceLoss.Intervention
open CovarianceLoss.DistributionLimit CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal Topology unitInterval

section Functionals

variable {Ω T : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A : ℕ → Type*} [∀ n, MeasurableSpace (A n)] {μ : ∀ n, Measure (A n)}
  [∀ n, IsProbabilityMeasure (μ n)]

omit [IsProbabilityMeasure P] [∀ n, IsProbabilityMeasure (μ n)] in


theorem tendsto_integral_functional {Z : Ω → T → ℝ} {X : ∀ n, A n → T → ℝ} (hZ : Measurable Z)
    (hX : ∀ n, Measurable (X n))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, PathsWithin P Z (μ n) (X n) ε) {H : (T → ℝ) → ℝ}
    (hH : IsPathFunctional H) :
    Tendsto (fun n => ∫ a, H (X n a) ∂μ n) atTop (𝓝 (∫ ω, H (Z ω) ∂P)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [h (ε / 6) (by positivity)] with n hn
  have h1 := hn.abs_integral_sub_le (by positivity) (hX n) hZ hH
  rw [Real.dist_eq]
  linarith



theorem tendsto_pathSup_law {Z : Ω → ℝ → ℝ} {X : ∀ n, A n → ℝ → ℝ} (hZ : Measurable Z)
    (hX : ∀ n, Measurable (X n))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, PathsWithin P Z (μ n) (X n) ε) :
    Tendsto (fun n => ((μ n).map fun a => pathSup (X n a)).toProbabilityMeasure) atTop
      (𝓝 (P.map fun ω => pathSup (Z ω)).toProbabilityMeasure) := by
  refine tendsto_weak_of_boundedLipschitz (ENNReal.tendsto_nhds_zero.2 fun r hr => ?_)
  obtain ⟨ε, hε, hεr⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal (3 * ε) ≤ r := by
    rcases eq_or_ne r ∞ with rfl | hr'
    · exact ⟨1, one_pos, le_top⟩
    · refine ⟨r.toReal / 3, div_pos (ENNReal.toReal_pos hr.ne' hr') (by norm_num), ?_⟩
      rw [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0), ENNReal.ofReal_toReal hr']
  filter_upwards [h ε hε] with n hn
  rw [Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure]
  exact (hn.boundedLipschitz_pathSup_le hε.le (hX n) hZ).trans hεr

 
theorem pathSup_level {E : Type*} [MeasurableSpace E] {f : E → ℝ} (hf : Measurable f)
    (p : Measure E) [IsProbabilityMeasure p] {y : I → ℝ} (hy : Continuous y) :
    pathSup (fun t => y (featureLevel p f t)) = ⨆ t : ℝ, |y (featureLevel p f t)| := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hy.continuousOn
  exact pathSup_eq_iSup (fun t => (hy.tendsto _).comp (tendsto_featureLevel_nhdsGT hf p t))
    fun t => hC _ (Set.mem_univ _)

end Functionals

variable {E : Type*} [MeasurableSpace E] {Q : ∀ n, Kernel (Fin n → E) E} {M : Kernel (ℕ → E) E}
  {b : ℕ → ℝ} {f : E → ℝ}

section ErrorPath

variable [∀ n, IsMarkovKernel (Q n)] [IsMarkovKernel M]

omit [∀ n, IsMarkovKernel (Q n)] [IsMarkovKernel M] in
theorem measurable_errorPath_path (hf : Measurable f) (n : ℕ) (x : Fin n → E) :
    Measurable (errorPath Q M b f n x) :=
  Measurable.of_eval fun t => measurable_errorPath hf n x t



theorem pathSup_errorPath (hf : Measurable f) (n : ℕ) (x : Fin n → E) (y : ℕ → E) :
    pathSup (errorPath Q M b f n x y) = |b n| * thresholdDist f (M y) (Q n x) := by
  rw [pathSup, thresholdDist_eq_iSup_rat hf, Real.mul_iSup_of_nonneg (abs_nonneg _)]
  exact iSup_congr fun r => by rw [errorPath, thresholdValue, abs_mul]

end ErrorPath

end CovarianceLoss.UniformPredictive

namespace CovarianceLoss.GeneralGains.IsKernelRule

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.UniformLoss CovarianceLoss.GaussianInterval CovarianceLoss.UniformPredictive
open CovarianceLoss.StationaryPrediction CovarianceLoss.Intervention CovarianceLoss.FixedKernel
open CovarianceLoss.DistributionLimit CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal Topology unitInterval

universe u v

variable {E : Type u} [MeasurableSpace E] {P : Measure (ℕ → E)} {Q : ∀ n, Kernel (Fin n → E) E}
  {α : Kernel E E} {M : Kernel (ℕ → E) E} {q d : ℕ → ℝ} {f : E → ℝ} {c : ℝ}
  {κ : ∀ n, Kernel (Fin n → E) (ℕ → E)} [IsProbabilityMeasure P]
  [∀ n, IsMarkovKernel (Q n)] [IsMarkovKernel α] [IsMarkovKernel M] [StandardBorelSpace E]
  [Nonempty E] [∀ n, IsMarkovKernel (κ n)]

omit [Nonempty E] in
 
theorem ae_exists_levelGaussian (h : IsKernelRule P Q α q) (h0 : ∀ n, 0 ≤ q n) (h1 : ∀ n, q n ≤ 1)
    (hc : 0 ≤ c) (hM : IsDirectingMeasure P Q M) (hf : Measurable f) :
    ∀ᵐ ω ∂P, ∃ (P' : Measure (I → ℝ)) (Y : I → (I → ℝ) → ℝ),
      IsContinuousGaussian (levelCovariance c α (M ω) f) Y P' := by
  filter_upwards [ae_comp_directing hM fun n => (h.map_eq_and_invariant h0 h1 n).2] with ω hω
  exact exists_levelGaussian hω hf hc

 
theorem ae_eventually_pathsWithin (h : IsKernelRule P Q α q) (h0 : ∀ n, 0 ≤ q n)
    (h1 : ∀ n, q n ≤ 1) (hd : IsScale (fun n => 1 - q n) d c) (hM : IsDirectingMeasure P Q M)
    (hf : Measurable f) (hκ : ∀ n, HasCondDistrib id (samplePrefix n) (κ n) P) :
    ∀ᵐ ω ∂P, ∀ (Ω : Type v) [MeasurableSpace Ω] (P' : Measure Ω) (Y : I → Ω → ℝ),
      IsContinuousGaussian (levelCovariance c α (M ω) f) Y P' →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, PathsWithin P' (fun z t => Y (featureLevel (M ω) f t) z)
          (κ n (samplePrefix n ω)) (errorPath Q M d f n (samplePrefix n ω)) ε := by
  have hm (t : ℝ) : Measurable (thresholdFeature f t) :=
    (stronglyMeasurable_thresholdFeature hf t).measurable
  have hS (s t : ℚ) := h.ae_tendsto_rowCovariance h0 h1 hM (hm s) (norm_thresholdFeature_le f s)
    (hm t) (norm_thresholdFeature_le f t)
  filter_upwards [UniformPredictive.ae_eventually_pathsWithin.{u, v} (h.gainRecursion h0 h1) hd hM
      hf (S := fun ω s t => ∫ y, cellMean α (thresholdFeature f s) y *
        cellMean α (thresholdFeature f t) y ∂M ω -
          (∫ y, thresholdFeature f s y ∂M ω) * ∫ y, thresholdFeature f t y ∂M ω) hS hκ,
    ae_comp_directing hM fun n => (h.map_eq_and_invariant h0 h1 n).2]
      with ω h2 h3 Ω _ P' Y hY ε hε
  exact h2 Ω P' _ Y hY (fun s t => levelCovariance_featureLevel h3 hf s t) ε hε




theorem ae_tendsto_supremumLaw (h : IsKernelRule P Q α q) (h0 : ∀ n, 0 ≤ q n)
    (h1 : ∀ n, q n ≤ 1) (hd : IsScale (fun n => 1 - q n) d c) (hM : IsDirectingMeasure P Q M)
    (hf : Measurable f) (hκ : ∀ n, HasCondDistrib id (samplePrefix n) (κ n) P) :
    ∀ᵐ ω ∂P, ∀ (Ω : Type v) [MeasurableSpace Ω] (P' : Measure Ω) [IsProbabilityMeasure P']
      (Y : I → Ω → ℝ), IsContinuousGaussian (levelCovariance c α (M ω) f) Y P' →
        Tendsto (fun n => ((κ n (samplePrefix n ω)).map fun y => |d n| *
          thresholdDist f (M y) (Q n (samplePrefix n ω))).toProbabilityMeasure) atTop
            (𝓝 (P'.map fun z => ⨆ t : ℝ,
              |Y (featureLevel (M ω) f t) z|).toProbabilityMeasure) := by
  filter_upwards [h.ae_eventually_pathsWithin.{u, v} h0 h1 hd hM hf hκ] with ω hω Ω _ P' _ Y hY
  have h2 := tendsto_pathSup_law (Measurable.of_eval fun t => hY.measurable _)
    (fun n => measurable_errorPath_path hf n (samplePrefix n ω)) (hω Ω P' Y hY)
  simp only [pathSup_errorPath hf] at h2
  have h3 : (fun z => pathSup fun t => Y (featureLevel (M ω) f t) z) =
      fun z => ⨆ t : ℝ, |Y (featureLevel (M ω) f t) z| :=
    funext fun z => pathSup_level hf (M ω) (hY.continuous z)
  rwa [h3] at h2








theorem uniform_central_limit (h : IsKernelRule P Q α q) (hq : GainConditions q)
    (hκ : ∀ n, HasCondDistrib id (samplePrefix n) (κ n) P) :
    ∃ (μ : Kernel (ℕ → E) E) (_ : IsMarkovKernel μ), IsDirectingMeasure P Q μ ∧
      ∀ f : E → ℝ, Measurable f → ∀ᵐ ω ∂P,
        ∃ (P' : Measure (I → ℝ)) (_ : IsProbabilityMeasure P') (Y : I → (I → ℝ) → ℝ),
          IsContinuousGaussian (levelCovariance 1 α (μ ω) f) Y P' ∧
          (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
            PathsWithin P' (fun z t => Y (featureLevel (μ ω) f t) z) (κ n (samplePrefix n ω))
              (errorPath Q μ (norming q) f n (samplePrefix n ω)) ε) ∧
          Tendsto (fun n => ((κ n (samplePrefix n ω)).map fun y => norming q n *
            thresholdDist f (μ y) (Q n (samplePrefix n ω))).toProbabilityMeasure) atTop
              (𝓝 (P'.map fun z => ⨆ t : ℝ,
                |Y (featureLevel (μ ω) f t) z|).toProbabilityMeasure) := by
  have h0 (n : ℕ) : 0 ≤ q n := (hq.pos n).le
  have h1 (n : ℕ) : q n ≤ 1 := (hq.lt_one n).le
  obtain ⟨μ, hμ, hM⟩ := h.exists_isDirectingMeasure h0 h1
  refine ⟨μ, hμ, hM, fun f hf => ?_⟩
  filter_upwards [h.ae_exists_levelGaussian h0 h1 zero_le_one hM hf,
    h.ae_eventually_pathsWithin.{u, 0} h0 h1 hq.isScale hM hf hκ,
    h.ae_tendsto_supremumLaw.{u, 0} h0 h1 hq.isScale hM hf hκ] with ω ⟨P', Y, hY⟩ h2 h3
  have := hY.isProbabilityMeasure
  refine ⟨P', this, Y, hY, h2 _ P' Y hY, ?_⟩
  simpa only [abs_of_nonneg (norming_nonneg q _)] using h3 _ P' Y hY





theorem ae_tendsto_supremumLaw_rpow {b : ℝ} (h : IsKernelRule P Q α q) (h0 : ∀ n, 0 ≤ q n)
    (h1 : ∀ n, q n ≤ 1) (hq : GainCondition q b c) (hM : IsDirectingMeasure P Q M)
    (hf : Measurable f) (hκ : ∀ n, HasCondDistrib id (samplePrefix n) (κ n) P) :
    ∀ᵐ ω ∂P, ∀ (Ω : Type v) [MeasurableSpace Ω] (P' : Measure Ω) [IsProbabilityMeasure P']
      (Y : I → Ω → ℝ), IsContinuousGaussian (levelCovariance (c ^ 2 / (2 * b - 1)) α (M ω) f) Y P' →
        Tendsto (fun n : ℕ => ((κ n (samplePrefix n ω)).map fun y => (n : ℝ) ^ (b - 1 / 2) *
          thresholdDist f (M y) (Q n (samplePrefix n ω))).toProbabilityMeasure) atTop
            (𝓝 (P'.map fun z => ⨆ t : ℝ,
              |Y (featureLevel (M ω) f t) z|).toProbabilityMeasure) := by
  have h2 (n : ℕ) : |(n : ℝ) ^ (b - 1 / 2)| = (n : ℝ) ^ (b - 1 / 2) :=
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  simpa only [h2] using h.ae_tendsto_supremumLaw.{u, v} h0 h1 (isScale_rpow hq h1) hM hf hκ

end CovarianceLoss.GeneralGains.IsKernelRule
