import CovarianceLoss.RawTargetMoments
import CovarianceLoss.RawWeak

open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

variable {p : Measure E} [IsProbabilityMeasure p]

include ha in
theorem horizon_gaussian_of_prefixLoss (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    {n k : ℕ → ℕ} (hn : Tendsto n atTop atTop) (x : ∀ i, Fin (n i) → E)
    {r : ℝ} (hr : 1 ≤ r)
    (hk : Tendsto (fun i ↦ ((n i : ℝ) + k i) / n i) atTop (𝓝 r))
    (ht : Tendsto (fun i ↦ traceNorm (featureCovariance (R.opinion (n i) (x i)) Φ -
      featureCovariance p Φ)) atTop (𝓝 0))
    (hl : Tendsto (fun i ↦ R.prefixLoss Φ (n i) (x i) (k i)) atTop (𝓝 0)) :
    ∃ G : ProbabilityMeasure H, IsGaussian (G : Measure H) ∧ (∫ z, z ∂(G : Measure H)) = 0 ∧
      featureCovariance (G : Measure H) id = (1 - r⁻¹) • featureCovariance p Φ ∧
      Tendsto (fun i ↦ R.scaledHorizonLaw Φ (n i) (x i) (k i)) atTop (𝓝 G) := by
  let Ψ := fun y ↦ Real.sqrt (1 - r⁻¹) • Φ y
  let Z := fun i ↦ R.scaledHorizonLaw Φ (n i) (x i) (k i)
  have hr' := zero_lt_one.trans_le hr
  have hi (i : ℕ) := memLp_two_of_norm_le hΦ hb (R.opinion (n i) (x i))
  have hp := memLp_two_of_norm_le hΦ hb p
  obtain ⟨hv, hvu⟩ := tendsto_featureVariance_of_trace hi hp ht
  obtain ⟨hΨ, hC, hV, hU⟩ := horizon_gaussian_moments hΦ hp hr
  have hz (i) : MemLp id 2 (Z i : Measure H) := R.memLp_scaledHorizonLaw ha _ _ hΦ (hi i) _
  have hm : Tendsto (fun i ↦ ∫ z, ‖z‖ ^ 2 ∂(Z i : Measure H)) atTop (𝓝 (featureVariance p Ψ)) := by
    rw [show featureVariance p Ψ = _ from hV]
    exact (R.horizon_second_limit_iff ha hΦ hn x hi hr' hk hv).mpr hl
  have hu (u : H) : Tendsto (fun i ↦ ∫ z, ‖⟪u, z⟫‖ ^ 2 ∂(Z i : Measure H)) atTop
      (𝓝 (featureVariance p (fun y ↦ ⟪u, Ψ y⟫))) := by
    have hf := stronglyMeasurable_inner_left hΦ u
    have hB : ∀ y, ‖⟪u, Φ y⟫‖ ≤ ‖u‖ * B := abs_inner_le_of_norm_le hb u
    have h := (R.horizon_second_limit_iff ha hf hn x
      (fun _ ↦ memLp_two_of_norm_le hf hB _) hr' hk (hvu u)).mpr
      (R.tendsto_prefixLoss_inner ha hΦ hb u hl)
    rw [show featureVariance p (fun y ↦ ⟪u, Ψ y⟫) = _ from hU u]
    refine h.congr fun i ↦ ?_
    rw [← R.map_inner_scaledHorizonLaw hΦ hb, ProbabilityMeasure.toMeasure_map,
      integral_map (by fun_prop) (by fun_prop)]
  have hproj (u : H) : Tendsto (fun i ↦ (Z i).map (fun z ↦ ⟪u, z⟫)) atTop
      (𝓝 (gaussianReal 0 (featureVariance p (fun y ↦ ⟪u, Ψ y⟫)).toNNReal).toProbabilityMeasure) := by
    have hf := stronglyMeasurable_inner_left hΦ u
    have hB : ∀ y, ‖⟪u, Ψ y⟫‖ ≤ ‖u‖ * (√(1 - r⁻¹) * B) :=
      abs_inner_le_of_norm_le (fun y ↦ by
        unfold Ψ
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hb y) (Real.sqrt_nonneg _)) u
    have hΨ' : StronglyMeasurable Ψ := hΦ.const_smul _
    have he := Real.coe_toNNReal _ (featureVariance_nonneg (stronglyMeasurable_inner_left hΨ' u) hB p)
    simp only [Z, R.map_inner_scaledHorizonLaw hΦ hb]
    exact R.tendsto_horizon_scalar ha hf.measurable (abs_inner_le_of_norm_le hb u)
      hn x hr' hk (hvu u) (R.tendsto_prefixLoss_inner ha hΦ hb u hl) (he.trans (hU u))
  obtain ⟨G, hg, hc, he, _, hw⟩ := gaussian_limit_of_projections hΨ hz hm hu hproj
  exact ⟨G, hg, hc, he.trans hC, hw⟩

include ha in
theorem horizon_gaussian_iff_prefixLoss (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    {n k : ℕ → ℕ} (hn : Tendsto n atTop atTop) (x : ∀ i, Fin (n i) → E)
    {r : ℝ} (hr : 1 ≤ r)
    (hk : Tendsto (fun i ↦ ((n i : ℝ) + k i) / n i) atTop (𝓝 r))
    (ht : Tendsto (fun i ↦ traceNorm (featureCovariance (R.opinion (n i) (x i)) Φ -
      featureCovariance p Φ)) atTop (𝓝 0))
    {G : ProbabilityMeasure H} [IsGaussian (G : Measure H)]
    (hc : (∫ z, z ∂(G : Measure H)) = 0)
    (hG : featureCovariance (G : Measure H) id = (1 - r⁻¹) • featureCovariance p Φ) :
    let Z := fun i ↦ R.scaledHorizonLaw Φ (n i) (x i) (k i)
    let L := fun i ↦ R.prefixLoss Φ (n i) (x i) (k i)
    (Tendsto Z atTop (𝓝 G) ↔ Tendsto L atTop (𝓝 0)) ∧
    (Tendsto (fun i ↦ wassersteinTwo (Z i : Measure H) (G : Measure H)) atTop (𝓝 0) ↔
      Tendsto L atTop (𝓝 0)) := by
  intro Z L
  have hp := memLp_two_of_norm_le hΦ hb p
  have hi (i : ℕ) := memLp_two_of_norm_le hΦ hb (R.opinion (n i) (x i))
  have hv := (tendsto_featureVariance_of_trace hi hp ht).1
  have hs := horizon_target_second hp IsGaussian.memLp_two_id hc hG
  have hu := R.horizon_weak_imp_loss ha hΦ hn x hi (zero_lt_one.trans_le hr)
    hk hv IsGaussian.memLp_two_id hs
  have hf (hl : Tendsto L atTop (𝓝 0)) : Tendsto Z atTop (𝓝 G) := by
    obtain ⟨Q, hq, h₀, hQ, ht'⟩ := R.horizon_gaussian_of_prefixLoss ha hΦ hb hn x hr hk ht hl
    obtain ⟨hΨ, hC, _, _⟩ := horizon_gaussian_moments hΦ hp hr
    have he : Q = G := by
      apply eq_of_inner_laws
      intro u
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
        inner_feature_gaussian hΨ h₀ (hQ.trans hC.symm),
        inner_feature_gaussian hΨ hc (hG.trans hC.symm)]
    exact he ▸ ht'
  exact ⟨⟨fun hw ↦ (hu hw).1, hf⟩, fun hw ↦ (hu (tendsto_weak_of_wassersteinTwo hw)).1,
    fun hl ↦ (hu (hf hl)).2⟩

end CovarianceLoss.GaussianInterval.HarmonicRule
