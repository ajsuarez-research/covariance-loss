import CovarianceLoss.HorizonProjection

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

variable {f : E → ℝ}

omit [StandardBorelSpace E] [Nonempty E] in
theorem prefixLoss_real (hf : Measurable f) (hb : ∀ z, |f z| ≤ B)
    (n : ℕ) (x : Fin n → E) (k : ℕ) :
    R.prefixLoss f n x k = n * ∑ j ∈ Finset.range k,
      (∫ ω, pathStepLoss (R.future n) (R.futureSmoothing n) f x j ω
        ∂continuation (R.future n) x) / ((a + n + j + 1) * (a + n + j + 2)) := by
  simp only [prefixLoss]
  apply congrArg ((n : ℝ) * ·)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_map (measurable_withStart x j).aemeasurable
    (R.stronglyMeasurable_stepDeficit hf.stronglyMeasurable n j).aestronglyMeasurable]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  unfold stepDeficit kernelLoss pathStepLoss
  exact integral_congr_ae (ae_of_all _ fun y ↦
    featureVariance_eq_variance (memLp_two_of_abs_le hf hb))

omit [StandardBorelSpace E] [Nonempty E] in
theorem scaledHorizonLaw_real (hf : Measurable f) (n : ℕ) (x : Fin n → E) (k : ℕ) :
    R.scaledHorizonLaw f n x k = ((continuation (R.future n) x).map (fun ω ↦ √(n : ℝ) *
      (pathMean (R.future n) f x k ω - ∫ y, f y ∂R.opinion n x))).toProbabilityMeasure := by
  have hm := (hf.stronglyMeasurable.integral_kernel (κ := R.future n k)).measurable
  have hF : Measurable (fun z : ℝ ↦ √n • (z - ∫ y, f y ∂R.opinion n x)) := by fun_prop
  apply ProbabilityMeasure.toMeasure_injective
  rw [scaledHorizonLaw, Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure,
    Measure.map_map (hF.comp hm) (measurable_withStart x k)]
  rfl

include ha in
theorem tendsto_horizon_scalar (hf : Measurable f) (hB : ∀ y, |f y| ≤ B)
    {n k : ℕ → ℕ} (hn : Tendsto n atTop atTop) (x : ∀ i, Fin (n i) → E)
    {r : ℝ} (hr : 0 < r)
    (hk : Tendsto (fun i ↦ ((n i : ℝ) + k i) / n i) atTop (𝓝 r))
    {v : ℝ} (hv : Tendsto (fun i ↦ featureVariance (R.opinion (n i) (x i)) f) atTop (𝓝 v))
    (hl : Tendsto (fun i ↦ R.prefixLoss f (n i) (x i) (k i)) atTop (𝓝 0))
    {u : ℝ≥0} (hu : (u : ℝ) = (1 - r⁻¹) * v) :
    Tendsto (fun i ↦ R.scaledHorizonLaw f (n i) (x i) (k i)) atTop
      (𝓝 (gaussianReal 0 u).toProbabilityMeasure) := by
  have hp (i : ℕ) := (R.harmonicSteps (n i)).harmonicPath (by positivity) hf hB (x i)
  simp_rw [R.future_zero] at hp
  simp_rw [R.scaledHorizonLaw_real hf]
  simp_rw [R.prefixLoss_real hf hB] at hl
  apply HarmonicPath.finite_row_limit ha hp hn hr hk _ hl hu
  simpa only [featureVariance, Real.norm_eq_abs, sq_abs] using hv

end CovarianceLoss.GaussianInterval.HarmonicRule
