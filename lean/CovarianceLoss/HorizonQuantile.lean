import CovarianceLoss.ExternalHorizon
import CovarianceLoss.GaussianInterval.ExitLevels

open MeasureTheory ProbabilityTheory Filter Topology Set
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

theorem tendsto_normal_lawQuantile {ν : ℕ → ProbabilityMeasure ℝ} {s : ℝ} (hs : 0 < s)
    (h : Tendsto ν atTop (𝓝 (gaussianReal 0 (s ^ 2).toNNReal).toProbabilityMeasure))
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ lawQuantile (ν n : Measure ℝ) p) atTop (𝓝 (s * normalQuantile p)) := by
  have hc : ContinuousAt (lawQuantile (gaussianReal 0 1)) p := by
    refine continuousAt_lawQuantile hp fun c hcp ↦ ?_
    rw [lawQuantile_gaussianReal] at hcp
    rw [← cdf_eq_real]
    exact (stdCDF_normalQuantile hp.1 hp.2).symm.trans_lt (strictMono_stdCDF hcp)
  have he : gaussianReal 0 (s ^ 2).toNNReal =
      (gaussianReal 0 1).map (fun z ↦ s * z) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    exact Real.coe_toNNReal _ (sq_nonneg s)
  have hq : lawQuantile (gaussianReal 0 (s ^ 2).toNNReal) =ᶠ[𝓝 p]
      fun t ↦ s * lawQuantile (gaussianReal 0 1) t := by
    filter_upwards [Ioo_mem_nhds hp.1 hp.2] with t ht
    rw [he, lawQuantile_map_const_mul _ hs ht]
  have hlim := tendsto_lawQuantile_of_continuousAt h hp
    (show ContinuousAt (lawQuantile (gaussianReal 0 (s ^ 2).toNNReal)) p from
      (continuousAt_const.mul hc).congr hq.symm)
  change Tendsto _ _ (𝓝 (lawQuantile (gaussianReal 0 (s ^ 2).toNNReal) p)) at hlim
  rwa [hq.eq_of_nhds, lawQuantile_gaussianReal] at hlim

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a) {f : E → ℝ} {B : ℝ}

omit [StandardBorelSpace E] [Nonempty E] in
theorem featureLoss_real (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) (n : ℕ) (x : Fin n → E) :
    R.featureLoss f n x = R.futureLoss f n x := by
  unfold featureLoss futureLoss
  congr 1
  funext j ω
  unfold stepDeficit kernelLoss pathStepLoss
  exact integral_congr_ae (ae_of_all _ fun y ↦
    featureVariance_eq_variance (memLp_two_of_abs_le hf hB))

theorem tendsto_abs_error_iff {X : ℕ → ℝ} {b : ℝ} :
    Tendsto (fun i ↦ ENNReal.ofReal |X i - b|) atTop (𝓝 0) ↔ Tendsto X atTop (𝓝 b) := by
  rw [tendsto_iff_norm_sub_tendsto_zero (f := X), tendsto_zero_iff_eNorm_tendsto_zero]
  simp [Real.eNorm_eq_ofReal_abs]

include ha in
theorem _root_.CovarianceLoss.PrintedSteps.tendsto_quantile_of_prefixLoss (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    {n k : ℕ → ℕ} (hn : Tendsto n atTop atTop) (x : ∀ i, Fin (n i) → E)
    {r : ℝ} (hr : 1 < r) (hk : Tendsto (fun i => ((n i : ℝ) + k i) / n i) atTop (𝓝 r))
    {v : ℝ} (hσ : 0 < v)
    (hv : Tendsto (fun i => Var[f; R.opinion (n i) (x i)]) atTop (𝓝 v))
    (hl : Tendsto (fun i => R.prefixLoss f (n i) (x i) (k i)) atTop (𝓝 0))
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun i => lawQuantile (R.scaledHorizonLaw f (n i) (x i) (k i) : Measure ℝ) p)
      atTop (𝓝 (√(1 - r⁻¹) * √v * normalQuantile p)) := by
  have hr' : 0 < 1 - r⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hr)
  have hV : Tendsto (fun i => featureVariance (R.opinion (n i) (x i)) f) atTop (𝓝 v) :=
    hv.congr fun i => (featureVariance_eq_variance (memLp_two_of_abs_le hf hB)).symm
  refine tendsto_normal_lawQuantile (by positivity)
    (R.tendsto_horizon_scalar ha hf hB hn x (zero_lt_one.trans hr) hk hV hl ?_) hp
  rw [Real.coe_toNNReal _ (sq_nonneg _), mul_pow, Real.sq_sqrt hr'.le, Real.sq_sqrt hσ.le]

include ha in
theorem tendsto_horizon_quantile (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    {n k : ℕ → ℕ} (hn : Tendsto n atTop atTop) (x : ∀ i, Fin (n i) → E)
    {r : ℝ} (hr : 1 < r) (hk : Tendsto (fun i ↦ ((n i : ℝ) + k i) / n i) atTop (𝓝 r))
    {v : ℝ} (hσ : 0 < v)
    (hv : Tendsto (fun i ↦ Var[f; R.opinion (n i) (x i)]) atTop (𝓝 v))
    (hl : Tendsto (fun i ↦ R.futureLoss f (n i) (x i)) atTop (𝓝 0))
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun i ↦ lawQuantile (R.scaledHorizonLaw f (n i) (x i) (k i) : Measure ℝ) p)
      atTop (𝓝 (√(1 - r⁻¹) * √v * normalQuantile p)) := by
  have hL : Tendsto (fun i ↦ R.featureLoss f (n i) (x i)) atTop (𝓝 0) :=
    hl.congr fun i ↦ (R.featureLoss_real hf hB _ _).symm
  exact _root_.CovarianceLoss.PrintedSteps.tendsto_quantile_of_prefixLoss R ha hf hB hn x hr hk hσ hv
    (R.tendsto_prefixLoss_of_total ha hf.stronglyMeasurable hB hL) hp

include ha in
theorem conditional_prefixLoss_of_total (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    {P : Measure E} {k : ℕ → ℕ} (hl : ConvergesInProbability P (R.futureLoss f) 0) :
    ConvergesInProbability P (fun n x ↦ R.prefixLoss f n x (k n)) 0 := by
  refine (vanishesUnder_prefix P _).mp ?_
  have h := (vanishesUnder_prefix P _).mpr hl
  refine h.transfer h fun n _ ω hL _ ↦ ?_
  have hL' : Tendsto (fun i ↦ R.futureLoss f (n i) (samplePrefix (n i) (ω i))) atTop (𝓝 0) :=
    tendsto_abs_error_iff.mp hL
  have hF : Tendsto (fun i ↦ R.featureLoss f (n i) (samplePrefix (n i) (ω i))) atTop (𝓝 0) :=
    hL'.congr fun i ↦ (R.featureLoss_real hf hB _ _).symm
  exact tendsto_abs_error_iff.mpr (R.tendsto_prefixLoss_of_total ha hf.stronglyMeasurable hB
    (x := fun i ↦ samplePrefix (n i) (ω i)) (k := k ∘ n) hF)

end CovarianceLoss.GaussianInterval.HarmonicRule
