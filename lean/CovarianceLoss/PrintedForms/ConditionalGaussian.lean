import CovarianceLoss.ConditionalOccupation
import CovarianceLoss.HilbertStickLimit










namespace CovarianceLoss.PrintedForms

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling CovarianceLoss.Interior
open CovarianceLoss.JointPath
open scoped ENNReal Topology InnerProductSpace

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {Φ : E → H} {B a : ℝ}







theorem conditional_gaussian_limit (R : HarmonicRule E a) (ha : 0 < a) (hΦ : Measurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (S : Measure (ℕ → E)) :
    (TendstoInMeasure S (fun n ω => R.featureLoss Φ n (samplePrefix n ω)) atTop 0 ↔
      ∀ κ t : ℝ, 1 < κ → 0 < t → TendstoInMeasure S (fun n ω =>
        ∫ y, windowOccupation R Φ κ t n (joinedPath (samplePrefix n ω) y)
          ∂(continuation (R.future n) (samplePrefix n ω))) atTop 0) ∧
    ∀ (P : Measure E) [IsProbabilityMeasure P],
      VanishesUnder S (fun n ω => traceNorm
        (featureCovariance (R.opinion n (samplePrefix n ω)) Φ - featureCovariance P Φ)) →
      ∃ G : ProbabilityMeasure H, IsGaussian (G : Measure H) ∧ (∫ z, z ∂(G : Measure H)) = 0 ∧
        featureCovariance (G : Measure H) id = featureCovariance P Φ ∧
        (TendstoInMeasure S (fun n ω => R.featureLoss Φ n (samplePrefix n ω)) atTop 0 ↔
          VanishesUnder S (fun n ω => boundedLipschitz
            (R.scaledFeatureLaw Φ n (samplePrefix n ω) : Measure H) (G : Measure H))) ∧
        (TendstoInMeasure S (fun n ω => R.featureLoss Φ n (samplePrefix n ω)) atTop 0 ↔
          VanishesUnder S (fun n ω => wassersteinTwo
            (R.scaledFeatureLaw Φ n (samplePrefix n ω) : Measure H) (G : Measure H))) := by
  refine ⟨(featureLoss_tfae_occupation (R := R) ha.le hΦ.stronglyMeasurable hB S).out 1 2,
    fun P _ ht => ?_⟩
  obtain ⟨G, hG, hc, hC, -⟩ := HarmonicRule.exists_feature_gaussian P hΦ.stronglyMeasurable hB
  have := hG
  have h := R.conditional_gaussian_iff_loss ha hΦ.stronglyMeasurable hB ht hc hC
  exact ⟨G, hG, hc, hC, h.1.symm, h.2.symm⟩

end CovarianceLoss.PrintedForms
