import CovarianceLoss.ExternalGaussian
import CovarianceLoss.Interior.Occupation

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.HilbertCoupling CovarianceLoss.Interior CovarianceLoss.JointPath
open scoped ENNReal

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {Φ : E → H} {B : ℝ} {p : Measure E} [IsProbabilityMeasure p]
  {G : ProbabilityMeasure H} [IsGaussian (G : Measure H)]

theorem conditional_limit_equivalences (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) {S : Measure (ℕ → E)}
    (ht : VanishesUnder S (fun n ω ↦ traceNorm
      (featureCovariance (R.opinion n (samplePrefix n ω)) Φ - featureCovariance p Φ)))
    (hc : (∫ z, z ∂(G : Measure H)) = 0)
    (hG : featureCovariance (G : Measure H) id = featureCovariance p Φ) :
    let Z := fun n ω ↦ R.scaledFeatureLaw Φ n (samplePrefix n ω)
    List.TFAE [
      VanishesUnder S (fun n ω ↦ boundedLipschitz (Z n ω : Measure H) (G : Measure H)),
      VanishesUnder S (fun n ω ↦ wassersteinTwo (Z n ω : Measure H) (G : Measure H)),
      TendstoInMeasure S (fun n ω ↦ R.featureLoss Φ n (samplePrefix n ω)) atTop 0,
      ∀ κ t : ℝ, 1 < κ → 0 < t → TendstoInMeasure S (fun n ω ↦
        ∫ y, windowOccupation R Φ κ t n (joinedPath (samplePrefix n ω) y)
          ∂(continuation (R.future n) (samplePrefix n ω))) atTop 0,
      ∀ (κ : ℕ) (t : ℚ), 2 ≤ κ → 0 < t → TendstoInMeasure S (fun n ω ↦
        ∫ y, windowOccupation R Φ κ t n (joinedPath (samplePrefix n ω) y)
          ∂(continuation (R.future n) (samplePrefix n ω))) atTop 0] := by
  intro Z
  have hg := R.conditional_gaussian_iff_loss ha hΦ hB ht hc hG
  have ho := featureLoss_tfae_occupation (R := R) ha.le hΦ hB S
  tfae_have 1 ↔ 3 := hg.1
  tfae_have 2 ↔ 3 := hg.2
  tfae_have 3 ↔ 4 := ho.out 1 2
  tfae_have 4 ↔ 5 := ho.out 2 3
  tfae_finish

end CovarianceLoss.GaussianInterval.HarmonicRule
