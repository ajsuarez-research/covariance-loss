import CovarianceLoss.FixedKernel.ConditionalLimit
import CovarianceLoss.Intervention.WorkingLimit











namespace CovarianceLoss.FixedKernel

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open CovarianceLoss.GaussianInterval.HarmonicRule
open CovarianceLoss.ContinuationLimit
open scoped Topology

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] [TopologicalSpace E]
  [PolishSpace E] [BorelSpace E] {a : ℝ} {R : HarmonicRule E a} {K : Kernel E E} {f : E → ℝ} {B : ℝ}



theorem UsesKernel.ae_tendsto_smoothedVariance (h : UsesKernel R K) (ha : 0 < a)
    (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) :
    ∀ᵐ ω ∂R.workingLaw, Tendsto (fun n => smoothedVariance R f n (samplePrefix n ω)) atTop
      (𝓝 Var[cellMean K f; (R.occupation ω : Measure E)]) := by
  have := h.isMarkovKernel
  filter_upwards [ae_tendsto_variance R ha (measurable_cellMean (K := K) hf) (abs_cellMean_le hB)]
    with ω h1
  exact h1.congr fun n => (h.smoothedVariance_eq n _).symm




theorem UsesKernel.ae_tendsto_wassersteinTwo_terminalErrorKernel (h : UsesKernel R K) (ha : 0 < a)
    (hf : Measurable f) (hB : ∀ y, |f y| ≤ B) :
    ∀ᵐ ω ∂R.workingLaw, Tendsto (fun n => wassersteinTwo
      (terminalErrorKernel R f n (samplePrefix n ω))
      (gaussianReal 0 Var[cellMean K f; (R.occupation ω : Measure E)].toNNReal)) atTop (𝓝 0) := by
  filter_upwards [Intervention.ae_tendsto_wassersteinTwo_centredErrorLaw R ha hf hB
    (h.ae_tendsto_smoothedVariance ha hf hB)] with ω h1
  refine h1.congr fun n => ?_
  rw [terminalErrorKernel_apply R ha hf hB, centredErrorLaw_terminalLaw R ha hf hB]

end CovarianceLoss.FixedKernel
