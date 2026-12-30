import CovarianceLoss.ScalarStickLimit
import CovarianceLoss.GaussianProjections
import CovarianceLoss.GaussianInterval.CellLimits

open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {Φ : E → H} {B : ℝ} {p : Measure E} [IsProbabilityMeasure p]

theorem tendsto_stick_second (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (x : ∀ i, Fin (n i) → E) {v : ℝ}
    (hv : Tendsto (fun i ↦ featureVariance (R.opinion (n i) (x i)) Φ) atTop (𝓝 v)) :
    Tendsto (fun i ↦ ∫ z, ‖z‖ ^ 2 ∂(R.scaledStickLaw ha Φ (n i) (x i) : Measure H))
      atTop (𝓝 v) := by
  have h := ((tendsto_nat_div_add ha).comp hn).mul hv
  rw [one_mul] at h
  exact h.congr fun i ↦ (R.scaledFeature_second ha _ _ hΦ
    (memLp_two_of_norm_le hΦ hB _)).2.symm

theorem exists_stick_limit (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (x : ∀ i, Fin (n i) → E)
    (hV : Tendsto (fun i ↦ featureVariance (R.opinion (n i) (x i)) Φ) atTop
      (𝓝 (featureVariance p Φ)))
    (hv : ∀ u : H, Tendsto
      (fun i ↦ featureVariance (R.opinion (n i) (x i)) (fun y ↦ ⟪u, Φ y⟫)) atTop
      (𝓝 (featureVariance p (fun y ↦ ⟪u, Φ y⟫)))) :
    ∃ G : ProbabilityMeasure H, IsGaussian (G : Measure H) ∧ (∫ z, z ∂(G : Measure H)) = 0 ∧
      featureCovariance (G : Measure H) id = featureCovariance p Φ ∧
      (∀ u : H, (G : Measure H).map (fun x ↦ ⟪u, x⟫) =
        gaussianReal 0 (featureVariance p (fun y ↦ ⟪u, Φ y⟫)).toNNReal) ∧
      Tendsto (fun i ↦ R.scaledStickLaw ha Φ (n i) (x i)) atTop (𝓝 G) := by
  refine gaussian_limit_of_projections (memLp_two_of_norm_le hΦ hB p)
    (fun i ↦ memLp_two_of_fourth (R.scaledFeature_fourth ha _ (x i) hΦ hB).2)
    (R.tendsto_stick_second ha hΦ hB hn x hV) ?_
    (fun u ↦ R.tendsto_stick_inner ha hΦ hB u hn x (hv u))
  intro u
  have hb : ∀ y, ‖⟪u, Φ y⟫‖ ≤ ‖u‖ * B := abs_inner_le_of_norm_le hB u
  have h := R.tendsto_stick_second ha (stronglyMeasurable_inner_left hΦ u) hb hn x (hv u)
  refine h.congr fun i ↦ ?_
  rw [← R.map_inner_scaledStickLaw ha hΦ hB, ProbabilityMeasure.toMeasure_map,
    integral_map (by fun_prop) (by fun_prop)]

theorem exists_feature_gaussian (p : Measure E) [IsProbabilityMeasure p]
    (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) :
    ∃ G : ProbabilityMeasure H, IsGaussian (G : Measure H) ∧ (∫ z, z ∂(G : Measure H)) = 0 ∧
      featureCovariance (G : Measure H) id = featureCovariance p Φ ∧
      ∀ u : H, (G : Measure H).map (fun x ↦ ⟪u, x⟫) =
        gaussianReal 0 (featureVariance p (fun y ↦ ⟪u, Φ y⟫)).toNNReal := by
  have hk : IsCellKernel p (Kernel.const E p) := by
    refine ⟨?_, fun _ ↦ Eventually.of_forall fun _ ↦ rfl⟩
    rw [Measure.const_comp, measure_univ, one_smul]
  let S := ofCellKernel (zero_lt_one : (0 : ℝ) < 1) hk
  let x := fun i : ℕ ↦ fun _ : Fin i ↦ Classical.choice ‹Nonempty E›
  have hq (i : ℕ) : S.opinion i (x i) = p := by
    have h : (Kernel.const E p) ∘ₘ S.opinion i (x i) = S.opinion i (x i) := S.invariant i (x i)
    rwa [Measure.const_comp, measure_univ, one_smul, eq_comm] at h
  obtain ⟨G, hg, hc, he, hd, _⟩ :=
    S.exists_stick_limit (p := p) zero_lt_one hΦ hB (n := id) tendsto_id x
      (by simp only [id, hq]; exact tendsto_const_nhds)
      (fun u ↦ by simp only [id, hq]; exact tendsto_const_nhds)
  exact ⟨G, hg, hc, he, hd⟩

theorem tendsto_stick_trace (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (x : ∀ i, Fin (n i) → E)
    (ht : Tendsto (fun i ↦ traceNorm (featureCovariance (R.opinion (n i) (x i)) Φ -
      featureCovariance p Φ)) atTop (𝓝 0))
    {G : ProbabilityMeasure H}
    (hG : ∀ u : H, (G : Measure H).map (fun z ↦ ⟪u, z⟫) =
      gaussianReal 0 (featureVariance p (fun y ↦ ⟪u, Φ y⟫)).toNNReal) :
    Tendsto (fun i ↦ R.scaledStickLaw ha Φ (n i) (x i)) atTop (𝓝 G) := by
  obtain ⟨hV, hv⟩ := tendsto_featureVariance_of_trace
    (fun _ ↦ memLp_two_of_norm_le hΦ hB _) (memLp_two_of_norm_le hΦ hB p) ht
  obtain ⟨Q, _, _, _, hQ, hlim⟩ := R.exists_stick_limit ha hΦ hB hn x hV hv
  have he : Q = G := by
    apply eq_of_inner_laws
    intro u
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, hQ, hG]
  exact he ▸ hlim

end CovarianceLoss.GaussianInterval.HarmonicRule
