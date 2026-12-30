import CovarianceLoss.FeatureCovariance
import CovarianceLoss.Intervention.CovarianceConsistency
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.Support


















open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

variable {E H : Type*} [MeasurableSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {ν : Measure E} [IsProbabilityMeasure ν] {Φ : E → H}

 
theorem comp_featureCovariance_eq_zero_of_ae_const (hΦ : MemLp Φ 2 ν) (A : H →L[ℝ] H) {κ : H}
    (h : ∀ᵐ y ∂ν, A (Φ y) = κ) : A ∘L featureCovariance ν Φ = 0 := by
  have hint : Integrable Φ ν := hΦ.integrable (by norm_num)
  have hmean : A (∫ y, Φ y ∂ν) = κ := by
    rw [← A.integral_comp_comm hint, integral_congr_ae h, integral_const, probReal_univ,
      one_smul]
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun z ↦ ?_
  change ⟪A (featureCovariance ν Φ x), z⟫ = ⟪(0 : H), z⟫
  have e₁ : (fun y ↦ ⟪Φ y, x⟫ * ⟪Φ y, ContinuousLinearMap.adjoint A z⟫) =ᵐ[ν]
      fun y ↦ ⟪Φ y, x⟫ * ⟪κ, z⟫ := by
    filter_upwards [h] with y hy
    rw [ContinuousLinearMap.adjoint_inner_right, hy]
  have e₂ : (∫ y, ⟪Φ y, x⟫ ∂ν) = ⟪∫ y, Φ y ∂ν, x⟫ := by
    rw [real_inner_comm x (∫ y, Φ y ∂ν), ← integral_inner hint x]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ real_inner_comm x (Φ y))
  rw [inner_zero_left, ← ContinuousLinearMap.adjoint_inner_right,
    Intervention.inner_featureCovariance hΦ, ContinuousLinearMap.adjoint_inner_right, hmean,
    integral_congr_ae e₁, integral_mul_const, e₂, sub_self]



theorem comp_featureCovariance_eq_zero_of_support (hΦ : MemLp Φ 2 ν) (A : H →L[ℝ] H)
    (h : ∀ y₀ ∈ (ν.map Φ).support, ∀ y₁ ∈ (ν.map Φ).support, A (y₁ - y₀) = 0) :
    A ∘L featureCovariance ν Φ = 0 := by
  have hN : ∀ᵐ y ∂ν, Φ y ∈ (ν.map Φ).support :=
    ae_of_ae_map hΦ.aestronglyMeasurable.aemeasurable Measure.support_mem_ae
  obtain ⟨y₀, hy₀⟩ := hN.exists
  refine comp_featureCovariance_eq_zero_of_ae_const hΦ A (κ := A (Φ y₀)) ?_
  filter_upwards [hN] with y hy
  have hd := h _ hy₀ _ hy
  rwa [map_sub, sub_eq_zero] at hd



theorem comp_kernelDeficit_eq_zero {q : Measure E} [IsProbabilityMeasure q] {K : Kernel E E}
    [IsMarkovKernel K] (hK : K ∘ₘ q = q) (hi : MemLp Φ 2 q) (A : H →L[ℝ] H)
    (h : ∀ᵐ x ∂q, A ∘L featureCovariance (K x) Φ = 0) : A ∘L kernelDeficit q K Φ = 0 := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun z ↦ ?_
  change ⟪A (kernelDeficit q K Φ u), z⟫ = ⟪(0 : H), z⟫
  rw [inner_zero_left, ← ContinuousLinearMap.adjoint_inner_right, kernelDeficit_inner hK hi]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h] with x hx
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪(A ∘L featureCovariance (K x) Φ) u, z⟫ = 0
  rw [hx]
  exact inner_zero_left z

end CovarianceLoss.TransportRegion
