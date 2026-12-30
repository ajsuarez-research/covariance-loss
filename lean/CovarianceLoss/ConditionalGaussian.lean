import CovarianceLoss.HilbertStickLimit
import CovarianceLoss.BoundedLipschitz
import CovarianceLoss.FeatureLawLimit

open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {Φ : E → H} {B : ℝ} {p : Measure E} [IsProbabilityMeasure p]
  {G : ProbabilityMeasure H} [IsGaussian (G : Measure H)]

theorem inner_feature_gaussian (hi : MemLp Φ 2 p)
    (hc : (∫ z, z ∂(G : Measure H)) = 0)
    (hG : featureCovariance (G : Measure H) id = featureCovariance p Φ) (u : H) :
    (G : Measure H).map (fun z ↦ ⟪u, z⟫) =
      gaussianReal 0 (featureVariance p (fun y ↦ ⟪u, Φ y⟫)).toNNReal := by
  have hm : Integrable (fun z : H ↦ z) (G : Measure H) := IsGaussian.integrable_id
  have hv : Var[fun z ↦ ⟪u, z⟫; (G : Measure H)] = featureVariance p (fun y ↦ ⟪u, Φ y⟫) := by
    rw [← featureCovariance_diagonal hi, ← hG, featureCovariance, Measure.map_id,
      continuousLinearMapOfBilin_apply, covarianceBilin_self IsGaussian.memLp_two_id]
  have h := IsGaussian.map_eq_gaussianReal (μ := (G : Measure H)) (toDual ℝ H u)
  change (G : Measure H).map (fun z ↦ ⟪u, z⟫) = gaussianReal (∫ z, ⟪u, z⟫ ∂(G : Measure H))
    (Var[fun z ↦ ⟪u, z⟫; (G : Measure H)]).toNNReal at h
  rwa [integral_inner hm, hc, inner_zero_right, hv] at h

variable [StandardBorelSpace E] [Nonempty E]

theorem gaussian_limit_iff_loss (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (x : ∀ i, Fin (n i) → E)
    (ht : Tendsto (fun i ↦ traceNorm (featureCovariance (R.opinion (n i) (x i)) Φ -
      featureCovariance p Φ)) atTop (𝓝 0))
    (hc : (∫ z, z ∂(G : Measure H)) = 0)
    (hG : featureCovariance (G : Measure H) id = featureCovariance p Φ) :
    let Z := fun i ↦ R.scaledFeatureLaw Φ (n i) (x i)
    let r := fun i ↦ R.featureLoss Φ (n i) (x i)
    (Tendsto Z atTop (𝓝 G) ↔ Tendsto r atTop (𝓝 0)) ∧
    (Tendsto (fun i ↦ boundedLipschitz (Z i : Measure H) (G : Measure H)) atTop (𝓝 0) ↔
      Tendsto r atTop (𝓝 0)) ∧
    (Tendsto (fun i ↦ wassersteinTwo (Z i : Measure H) (G : Measure H)) atTop (𝓝 0) ↔
      Tendsto r atTop (𝓝 0)) := by
  intro Z r
  have hl := R.tendsto_stick_trace ha hΦ hB hn x ht
    (inner_feature_gaussian (memLp_two_of_norm_le hΦ hB p) hc hG)
  obtain ⟨hw, ht'⟩ := R.common_limit_iff_loss ha hΦ hB n x hl
  refine ⟨hw, ⟨fun h ↦ hw.mp (tendsto_weak_of_boundedLipschitz h), fun h ↦ ?_⟩, ht'⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ht'.mpr h)
    (fun _ ↦ bot_le) (fun _ ↦ boundedLipschitz_le_wassersteinTwo _ _)

theorem ae_gaussian_limit_iff_loss (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) {S : Measure (ℕ → E)}
    (ht : ∀ᵐ ω ∂S, Tendsto (fun n ↦ traceNorm
      (featureCovariance (R.opinion n (samplePrefix n ω)) Φ - featureCovariance p Φ))
        atTop (𝓝 0))
    (hc : (∫ z, z ∂(G : Measure H)) = 0)
    (hG : featureCovariance (G : Measure H) id = featureCovariance p Φ) :
    ∀ᵐ ω ∂S,
      let Z := fun n ↦ R.scaledFeatureLaw Φ n (samplePrefix n ω)
      let r := fun n ↦ R.featureLoss Φ n (samplePrefix n ω)
      (Tendsto Z atTop (𝓝 G) ↔ Tendsto r atTop (𝓝 0)) ∧
      (Tendsto (fun n ↦ boundedLipschitz (Z n : Measure H) (G : Measure H))
        atTop (𝓝 0) ↔ Tendsto r atTop (𝓝 0)) ∧
      (Tendsto (fun n ↦ wassersteinTwo (Z n : Measure H) (G : Measure H))
        atTop (𝓝 0) ↔ Tendsto r atTop (𝓝 0)) := by
  filter_upwards [ht] with ω hω
  exact R.gaussian_limit_iff_loss ha hΦ hB (n := id) tendsto_id
    (fun n ↦ samplePrefix n ω) hω hc hG

end CovarianceLoss.GaussianInterval.HarmonicRule
