import CovarianceLoss.QuantileRepresentation
import CovarianceLoss.CoupledTraceLimit

open MeasureTheory Filter Set Topology
open CovarianceLoss.GaussianInterval

namespace CovarianceLoss.HilbertCoupling

variable {E H : Type*} [MeasurableSpace E] [TopologicalSpace E] [PolishSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {Φ : E → H} {B : ℝ}

theorem traceNorm_limit_via_quantiles {P : ProbabilityMeasure E} {Q : ℕ → ProbabilityMeasure E}
    (h : Tendsto Q atTop (𝓝 P)) (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (hc : ∀ᵐ y ∂(P : Measure E), ContinuousAt Φ y) :
    Tendsto (fun n => traceNorm (featureCovariance (Q n : Measure E) Φ -
      featureCovariance (P : Measure E) Φ)) atTop (𝓝 0) := by
  let := TopologicalSpace.metrizableSpaceMetric E
  have hu : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := by
    constructor
    simp [Real.volume_Ioo]
  obtain ⟨X, hm, he, ht⟩ := exists_quantile_representation P
  exact traceNorm_limit_of_coupling (μ := volume.restrict (Ioo (0 : ℝ) 1))
    (X := fun n => X (Q n)) (Y := X P) (q := fun n => (Q n : Measure E)) (p := (P : Measure E))
    hΦ hB hc (fun _ => hm _) (hm P) (fun _ => he _) (he P) (ht h)

end CovarianceLoss.HilbertCoupling
