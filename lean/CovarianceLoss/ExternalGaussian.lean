import CovarianceLoss.ConditionalGaussian
import CovarianceLoss.ExternalProbability

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.HilbertCoupling
open scoped ENNReal

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {Φ : E → H} {B : ℝ} {p : Measure E} [IsProbabilityMeasure p]
  {G : ProbabilityMeasure H} [IsGaussian (G : Measure H)]

theorem conditional_gaussian_iff_loss (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) {S : Measure (ℕ → E)}
    (ht : VanishesUnder S (fun n ω ↦ traceNorm
      (featureCovariance (R.opinion n (samplePrefix n ω)) Φ - featureCovariance p Φ)))
    (hc : (∫ z, z ∂(G : Measure H)) = 0)
    (hG : featureCovariance (G : Measure H) id = featureCovariance p Φ) :
    let Z := fun n ω ↦ R.scaledFeatureLaw Φ n (samplePrefix n ω)
    let r := fun n ω ↦ R.featureLoss Φ n (samplePrefix n ω)
    (VanishesUnder S (fun n ω ↦ boundedLipschitz (Z n ω : Measure H) (G : Measure H)) ↔
      TendstoInMeasure S r atTop 0) ∧
    (VanishesUnder S (fun n ω ↦ wassersteinTwo (Z n ω : Measure H) (G : Measure H)) ↔
      TendstoInMeasure S r atTop 0) := by
  intro Z r
  rw [← vanishesUnder_enorm]
  constructor
  · constructor
    · intro hb
      refine ht.transfer hb fun n hn ω ht' hb' ↦ tendsto_zero_iff_eNorm_tendsto_zero.mp ?_
      exact (R.gaussian_limit_iff_loss ha hΦ hB hn
        (fun i ↦ samplePrefix (n i) (ω i)) ht' hc hG).2.1.mp hb'
    · intro hr
      refine ht.transfer hr fun n hn ω ht' hr' ↦ ?_
      exact (R.gaussian_limit_iff_loss ha hΦ hB hn
        (fun i ↦ samplePrefix (n i) (ω i)) ht' hc hG).2.1.mpr
          (tendsto_zero_iff_eNorm_tendsto_zero.mpr hr')
  · constructor
    · intro hw
      refine ht.transfer hw fun n hn ω ht' hw' ↦ tendsto_zero_iff_eNorm_tendsto_zero.mp ?_
      exact (R.gaussian_limit_iff_loss ha hΦ hB hn
        (fun i ↦ samplePrefix (n i) (ω i)) ht' hc hG).2.2.mp hw'
    · intro hr
      refine ht.transfer hr fun n hn ω ht' hr' ↦ ?_
      exact (R.gaussian_limit_iff_loss ha hΦ hB hn
        (fun i ↦ samplePrefix (n i) (ω i)) ht' hc hG).2.2.mpr
          (tendsto_zero_iff_eNorm_tendsto_zero.mpr hr')

end CovarianceLoss.GaussianInterval.HarmonicRule
