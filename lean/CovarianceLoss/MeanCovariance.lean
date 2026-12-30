import CovarianceLoss.HorizonVariance
import CovarianceLoss.FeatureCovariance

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace

namespace CovarianceLoss.HilbertCoupling

variable {Ω E H : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem featureVariance_map {f : Ω → E} (hf : Measurable f) {g : E → H}
    (hg : StronglyMeasurable g) :
    featureVariance (μ.map f) g = featureVariance μ (fun x ↦ g (f x)) := by
  have hs : StronglyMeasurable (fun z ↦ ‖g z‖ ^ 2) := hg.norm.pow 2
  unfold featureVariance
  rw [integral_map hf.aemeasurable hs.aestronglyMeasurable,
    integral_map hf.aemeasurable hg.aestronglyMeasurable]

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [IsProbabilityMeasure μ]
  {Q : Kernel Ω E} [IsMarkovKernel Q] {q : Measure E} {Φ : E → H}

theorem featureCovariance_mean_diagonal (hm : Q ∘ₘ μ = q) (hi : MemLp Φ 2 q) (u : H) :
    ⟪featureCovariance μ (fun z ↦ ∫ y, Φ y ∂Q z) u, u⟫ =
      featureVariance μ (fun z ↦ ∫ y, ⟪u, Φ y⟫ ∂Q z) := by
  have hi' : MemLp Φ 2 (Q ∘ₘ μ) := by rwa [hm]
  have he : (fun z ↦ ⟪u, ∫ y, Φ y ∂Q z⟫) =ᵐ[μ] fun z ↦ ∫ y, ⟪u, Φ y⟫ ∂Q z := by
    filter_upwards [Measure.ae_integrable_of_integrable_comp (hi'.integrable (by norm_num))]
      with z hz
    exact (integral_inner (𝕜 := ℝ) hz u).symm
  rw [featureCovariance_diagonal (memLp_feature_mean hi')]
  unfold featureVariance
  rw [integral_congr_ae he]
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with z hz
  exact congrArg (fun t ↦ ‖t‖ ^ 2) hz

end CovarianceLoss.HilbertCoupling
