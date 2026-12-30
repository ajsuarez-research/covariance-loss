import CovarianceLoss.BracketCLT
import CovarianceLoss.HorizonTightness
import CovarianceLoss.HorizonFourth
import CovarianceLoss.RawTargetMoments

open MeasureTheory InnerProductSpace ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology Real RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

include ha

theorem direct_horizon_limit (hΦ : StronglyMeasurable Φ) (hb : ∀ z, ‖Φ z‖ ≤ B)
    {n k : ℕ → ℕ} (hn : Tendsto n atTop atTop) (x : ∀ i, Fin (n i) → E)
    {r : ℝ} (hr : 1 ≤ r)
    (hk : Tendsto (fun i ↦ ((n i : ℝ) + k i) / n i) atTop (𝓝 r))
    {p : Measure E} [IsProbabilityMeasure p]
    (ht : Tendsto (fun i ↦ traceNorm (featureCovariance (R.opinion (n i) (x i)) Φ -
      featureCovariance p Φ)) atTop (𝓝 0))
    (hl : Tendsto (fun i ↦ R.prefixLoss Φ (n i) (x i) (k i)) atTop (𝓝 0)) :
    ∃ G : ProbabilityMeasure H, IsGaussian (G : Measure H) ∧ (∫ z, z ∂(G : Measure H)) = 0 ∧
      featureCovariance (G : Measure H) id = (1 - r⁻¹) • featureCovariance p Φ ∧
      Tendsto (fun i ↦ R.scaledHorizonLaw Φ (n i) (x i) (k i)) atTop (𝓝 G) ∧
      Tendsto (fun i ↦ wassersteinTwo (R.scaledHorizonLaw Φ (n i) (x i) (k i) : Measure H)
        (G : Measure H)) atTop (𝓝 0) := by
  let Ψ := fun y ↦ √(1 - r⁻¹) • Φ y
  let v := fun u : H ↦ (featureVariance p (fun y ↦ ⟪u, Ψ y⟫)).toNNReal
  obtain ⟨hi, hC, _, hU⟩ := horizon_gaussian_moments hΦ (memLp_two_of_norm_le hΦ hb p) hr
  have hv (u : H) : (v u : ℝ) = (1 - r⁻¹) * ⟪featureCovariance p Φ u, u⟫ := by
    have hd := featureCovariance_diagonal hi u
    have hpos := (featureCovariance_positive p Ψ).inner_nonneg_left u
    rw [show ⟪featureCovariance p Ψ u, u⟫ = _ from hd] at hpos
    unfold v
    rw [Real.coe_toNNReal _ hpos, featureCovariance_diagonal (memLp_two_of_norm_le hΦ hb p)]
    exact hU u
  obtain ⟨G, hg, hw⟩ := limit_of_tight_inner_laws
    (R.tight_horizon ha hΦ hb hn x k ht)
    (fun u ↦ R.horizon_projection_clt ha hΦ hb hn x hr hk ht hl u (hv u))
  have he (u : H) : (G : Measure H).map (fun z ↦ ⟪u, z⟫) = gaussianReal 0 (v u) := by
    simpa only [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure] using
      congrArg (fun P : ProbabilityMeasure ℝ ↦ (P : Measure ℝ)) (hg u)
  obtain ⟨hG, hc, hcov⟩ := gaussian_feature_covariance hi he
  exact ⟨G, hG, hc, hcov.trans hC, hw, R.horizon_wasserstein_of_weak ha hΦ hb x hw⟩

end CovarianceLoss.GaussianInterval.HarmonicRule
