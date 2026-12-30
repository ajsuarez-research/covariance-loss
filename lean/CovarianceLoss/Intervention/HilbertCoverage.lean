import CovarianceLoss.ExternalGaussian
import CovarianceLoss.Interior.BallCoverage
import CovarianceLoss.Intervention.Coverage
import CovarianceLoss.Intervention.HilbertCLT














namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling CovarianceLoss.JointPath
open CovarianceLoss.Interior
open scoped ENNReal NNReal Topology RealInnerProductSpace

universe u

 
theorem measurable_featureLoss {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    {a : ℝ} (R : HarmonicRule E a) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Φ : E → H} (hΦ : StronglyMeasurable Φ) (n : ℕ) : Measurable (R.featureLoss Φ n) := by
  have h (k : ℕ) : Measurable fun x : Fin n → E =>
      ∫ y, R.stepDeficit Φ n k (withStart x k y) ∂(continuation (R.future n) x) := by
    have h1 : Measurable fun p : (Fin n → E) × (ℕ → E) => withStart p.1 k p.2 :=
      measurable_fst.prodMk (Measurable.of_eval fun i =>
        (measurable_pi_apply i.val).comp measurable_snd)
    have h2 := (((R.stronglyMeasurable_stepDeficit hΦ n k).comp_measurable
      h1).integral_kernel_prod_right' (κ := continuationKernel (R.future n))).measurable
    simpa only [continuationKernel_apply, Function.comp_apply] using h2
  exact (Measurable.tsum fun k => (h k).div_const _).const_mul _

section Limits

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {P : Measure E} [IsProbabilityMeasure P]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

omit [IsProbabilityMeasure P] in
 
theorem ne_dirac_of_featureCovariance_ne_zero {G : Measure H}
    (hG : featureCovariance G id = featureCovariance P Φ) (h0 : featureCovariance P Φ ≠ 0) :
    G ≠ Measure.dirac 0 := by
  rintro rfl
  refine h0 ?_
  rw [← hG]
  refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
  rw [inner_featureCovariance IsGaussian.memLp_two_id]
  simp

variable {G : ProbabilityMeasure H} [IsGaussian (G : Measure H)]



theorem tendstoInDistribution_opinion_of_centering (R : HarmonicRule E a)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 P)
    (hc : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
        empiricalMean Φ n (samplePrefix n ω))) atTop 0)
    (h0 : ∫ z, z ∂(G : Measure H) = 0)
    (hG : featureCovariance (G : Measure H) id = featureCovariance P Φ) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) =>
      √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) - ∫ y, Φ y ∂P)) atTop id
        (fun _ => Measure.infinitePi fun _ : ℕ => P) (G : Measure H) :=
  R.tendstoInDistribution_of_centering hΦ hc
    (tendstoInDistribution_empiricalMean_hilbert hΦ hi
      (HarmonicRule.inner_feature_gaussian hi h0 hG))





theorem tendstoInDistribution_opinion_hilbert [StandardBorelSpace E] [Nonempty E]
    (R : HarmonicRule E a) (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (hvar : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P) (fun (n : ℕ) ω => (n : ℝ)⁻¹ *
      ∑ i ∈ range n, nextVariance P (R.displacement Φ) i (samplePrefix i ω)) atTop 0)
    (hmean : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P) (fun (n : ℕ) ω => (√n)⁻¹ *
      ‖∑ i ∈ range n, nextMean P (R.displacement Φ) i (samplePrefix i ω)‖) atTop 0)
    (h0 : ∫ z, z ∂(G : Measure H) = 0)
    (hG : featureCovariance (G : Measure H) id = featureCovariance P Φ) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) =>
      √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) - ∫ y, Φ y ∂P)) atTop id
        (fun _ => Measure.infinitePi fun _ : ℕ => P) (G : Measure H) :=
  tendstoInDistribution_opinion_of_centering R hΦ (memLp_two_of_norm_le hΦ hB P)
    (R.tendstoInMeasure_centering ha hΦ hB hvar hmean) h0 hG

variable [StandardBorelSpace E] [Nonempty E]






theorem ball_radius_and_coverage (R : HarmonicRule E a) (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B)
    (hC : VanishesInProbability P fun n x =>
      traceNorm (featureCovariance (R.opinion n x) Φ - featureCovariance P Φ))
    (hΩ : ConvergesInProbability P (R.featureLoss Φ) 0)
    (hc : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
        empiricalMean Φ n (samplePrefix n ω))) atTop 0)
    (hP : featureCovariance P Φ ≠ 0) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ G : ProbabilityMeasure H, IsGaussian (G : Measure H) ∧ ∫ z, z ∂(G : Measure H) = 0 ∧
      featureCovariance (G : Measure H) id = featureCovariance P Φ ∧
      TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
        (fun (n : ℕ) ω => √n * R.credibleRadius Φ α n (samplePrefix n ω)) atTop
        (fun _ => normQuantile (G : Measure H) α) ∧
      Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P)
        {ω | ∫ y, Φ y ∂P ∈ R.credibleBall Φ α n (samplePrefix n ω)}) atTop
        (𝓝 (ENNReal.ofReal (1 - α))) := by
  obtain ⟨G, hg, h0, hG, -⟩ := HarmonicRule.exists_feature_gaussian P hΦ hB
  have hW := (R.conditional_gaussian_iff_loss ha hΦ hB hC h0 hG).2.2
    (convergesInProbability_iff.1 hΩ)
  obtain ⟨h1, h2⟩ := credibleBall_coverage h0 (ne_dirac_of_featureCovariance_ne_zero hG hP) hΦ hα hW
    (tendstoInDistribution_opinion_of_centering R hΦ (memLp_two_of_norm_le hΦ hB P) hc h0 hG)
  exact ⟨G, hg, h0, hG, h1, (ENNReal.tendsto_ofReal h2).congr fun n => ofReal_measureReal⟩





structure Calibrated (R : HarmonicRule E a) (P : Measure E) [IsProbabilityMeasure P] (Φ : E → H) :
    Prop where
   
  centering : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
    (fun (n : ℕ) ω => √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
      empiricalMean Φ n (samplePrefix n ω))) atTop 0
   
  covariance : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n => traceNorm
    (featureCovariance (R.opinion n (samplePrefix n ω)) Φ - featureCovariance P Φ)) atTop (𝓝 0)
  

  gaussian : ∃ G : ProbabilityMeasure H, IsGaussian (G : Measure H) ∧
    ∫ z, z ∂(G : Measure H) = 0 ∧ featureCovariance (G : Measure H) id = featureCovariance P Φ ∧
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) =>
      √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) - ∫ y, Φ y ∂P)) atTop id
        (fun _ => Measure.infinitePi fun _ : ℕ => P) (G : Measure H) ∧
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n => wassersteinTwo
      (R.scaledFeatureLaw Φ n (samplePrefix n ω) : Measure H) (G : Measure H)) atTop (𝓝 0)
   
  ball : featureCovariance P Φ ≠ 0 → ∀ α ∈ Set.Ioo (0 : ℝ) 1,
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P)
      {ω | ∫ y, Φ y ∂P ∈ R.credibleBall Φ α n (samplePrefix n ω)}) atTop
      (𝓝 (ENNReal.ofReal (1 - α)))
   
  interval : ∀ ℓ : H, 0 < ⟪ℓ, featureCovariance P Φ ℓ⟫ → ∀ α ∈ Set.Ioo (0 : ℝ) 1,
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P)
      {ω | ⟪ℓ, ∫ y, Φ y ∂P⟫ ∈
        equalTailed (R.terminalLaw (fun y => ⟪ℓ, Φ y⟫) n (samplePrefix n ω)) α}) atTop
      (𝓝 (ENNReal.ofReal (1 - α)))



theorem calibrated_of_ae (R : HarmonicRule E a) (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B)
    (hC : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P), Tendsto (fun n => traceNorm
      (featureCovariance (R.opinion n (samplePrefix n ω)) Φ - featureCovariance P Φ)) atTop (𝓝 0))
    (hΩ : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n => R.featureLoss Φ n (samplePrefix n ω)) atTop (𝓝 0))
    (hc : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => P)
      (fun (n : ℕ) ω => √n • (∫ y, Φ y ∂(R.opinion n (samplePrefix n ω)) -
        empiricalMean Φ n (samplePrefix n ω))) atTop 0) : Calibrated R P Φ := by
  have hC' : VanishesInProbability P fun n x =>
      traceNorm (featureCovariance (R.opinion n x) Φ - featureCovariance P Φ) :=
    vanishesInProbability_of_ae (fun n => measurable_traceNorm_sub hΦ hB (R.opinion n) _) hC
  have hΩ' : ConvergesInProbability P (R.featureLoss Φ) 0 :=
    convergesInProbability_iff.2 (tendstoInMeasure_of_tendsto_ae (fun n =>
      ((measurable_featureLoss R hΦ n).comp (measurable_samplePrefix n)).aestronglyMeasurable) hΩ)
  obtain ⟨G, hg, h0, hG, -⟩ := HarmonicRule.exists_feature_gaussian P hΦ hB
  refine ⟨hc, hC, ⟨G, hg, h0, hG, tendstoInDistribution_opinion_of_centering R hΦ
    (memLp_two_of_norm_le hΦ hB P) hc h0 hG, ?_⟩, fun hP α hα => ?_, fun ℓ hℓ α hα =>
      R.tendsto_coverage_inner ha hΦ hB hC' hΩ' hc hℓ hα⟩
  · filter_upwards [R.ae_gaussian_limit_iff_loss ha hΦ hB hC h0 hG, hΩ] with ω h1 h2
    exact h1.2.2.2 h2
  · obtain ⟨_, _, _, _, _, h⟩ := ball_radius_and_coverage R ha hΦ hB hC' hΩ' hc hP hα
    exact h

end Limits

end CovarianceLoss.Intervention
