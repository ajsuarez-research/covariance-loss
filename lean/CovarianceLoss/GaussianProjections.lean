import CovarianceLoss.HilbertProjections
import CovarianceLoss.FeatureCovariance
import Mathlib.Probability.Distributions.Gaussian.Fernique

open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open scoped RealInnerProductSpace NNReal

namespace CovarianceLoss.HilbertCoupling

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {E : Type*} [MeasurableSpace E] {p : Measure E} [IsProbabilityMeasure p]
  {Φ : E → H} {G : ProbabilityMeasure H}

theorem centered_of_inner_gaussian {v : H → ℝ≥0}
    (h : ∀ u : H, (G : Measure H).map (fun x ↦ ⟪u, x⟫) = gaussianReal 0 (v u)) :
    IsGaussian (G : Measure H) ∧ (∫ x, x ∂(G : Measure H)) = 0 ∧
      ∀ u : H, ⟪featureCovariance (G : Measure H) id u, u⟫ = (v u : ℝ) := by
  have hg : IsGaussian (G : Measure H) := by
    apply isGaussian_of_map_eq_gaussianReal
    intro L
    obtain ⟨u, rfl⟩ := (toDual ℝ H).surjective L
    exact ⟨0, v u, h u⟩
  have hm (u : H) : Measurable (fun x : H ↦ ⟪u, x⟫) := by fun_prop
  refine ⟨hg, ext_inner_left ℝ fun u ↦ ?_, fun u ↦ ?_⟩
  · have hi : Integrable (fun x : H ↦ x) (G : Measure H) := IsGaussian.integrable_id
    rw [inner_zero_right, ← integral_inner hi,
      ← integral_map (hm u).aemeasurable (f := fun r : ℝ ↦ r)
        measurable_id.aestronglyMeasurable, h, integral_id_gaussianReal]
  · rw [featureCovariance, Measure.map_id, continuousLinearMapOfBilin_apply,
      covarianceBilin_self IsGaussian.memLp_two_id]
    have hv := variance_id_gaussianReal (μ := 0) (v := v u)
    rw [← h u, variance_map measurable_id.aemeasurable (hm u).aemeasurable] at hv
    exact hv

theorem gaussian_feature_covariance (hp : MemLp Φ 2 p)
    (h : ∀ u : H, (G : Measure H).map (fun x ↦ ⟪u, x⟫) =
      gaussianReal 0 (featureVariance p (fun y ↦ ⟪u, Φ y⟫)).toNNReal) :
    IsGaussian (G : Measure H) ∧ (∫ x, x ∂(G : Measure H)) = 0 ∧
      featureCovariance (G : Measure H) id = featureCovariance p Φ := by
  obtain ⟨hg, hc, hd⟩ := centered_of_inner_gaussian h
  have he (u : H) : ⟪featureCovariance (G : Measure H) id u, u⟫ =
      ⟪featureCovariance p Φ u, u⟫ := by
    rw [hd, ← featureCovariance_diagonal hp, Real.coe_toNNReal _
      ((featureCovariance_positive p Φ).inner_nonneg_left u)]
  refine ⟨hg, hc, ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_⟩
  rw [real_polarize _ (featureCovariance_positive (G : Measure H) id) u v,
    real_polarize _ (featureCovariance_positive p Φ) u v, he, he, he]

theorem gaussian_limit_of_projections (hp : MemLp Φ 2 p) {μ : ℕ → ProbabilityMeasure H}
    (hi : ∀ i, MemLp id 2 (μ i : Measure H))
    (hV : Tendsto (fun i ↦ ∫ x, ‖x‖ ^ 2 ∂(μ i : Measure H)) atTop (𝓝 (featureVariance p Φ)))
    (hv : ∀ u : H, Tendsto (fun i ↦ ∫ x, ‖⟪u, x⟫‖ ^ 2 ∂(μ i : Measure H)) atTop
      (𝓝 (featureVariance p (fun y ↦ ⟪u, Φ y⟫))))
    (h : ∀ u : H, Tendsto (fun i ↦ (μ i).map (fun x ↦ ⟪u, x⟫)) atTop
      (𝓝 (gaussianReal 0 (featureVariance p (fun y ↦ ⟪u, Φ y⟫)).toNNReal).toProbabilityMeasure)) :
    ∃ G : ProbabilityMeasure H, IsGaussian (G : Measure H) ∧ (∫ x, x ∂(G : Measure H)) = 0 ∧
      featureCovariance (G : Measure H) id = featureCovariance p Φ ∧
      (∀ u : H, (G : Measure H).map (fun x ↦ ⟪u, x⟫) =
        gaussianReal 0 (featureVariance p (fun y ↦ ⟪u, Φ y⟫)).toNNReal) ∧
      Tendsto μ atTop (𝓝 G) := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℝ H
  let : Countable w := countable_orthonormal b.orthonormal
  have ht := tight_of_directional_seconds b.orthonormal hi (featureVariance_trace b hp)
    hV (fun j ↦ hv (b j))
  obtain ⟨Q, hQ, hlim⟩ := limit_of_tight_inner_laws ht h
  have hm (u : H) : (Q : Measure H).map (fun x ↦ ⟪u, x⟫) =
      gaussianReal 0 (featureVariance p (fun y ↦ ⟪u, Φ y⟫)).toNNReal := by
    rw [← ProbabilityMeasure.toMeasure_map, hQ, Measure.coe_toProbabilityMeasure]
  obtain ⟨hg, hc, he⟩ := gaussian_feature_covariance hp hm
  exact ⟨Q, hg, hc, he, hm, hlim⟩

end CovarianceLoss.HilbertCoupling
