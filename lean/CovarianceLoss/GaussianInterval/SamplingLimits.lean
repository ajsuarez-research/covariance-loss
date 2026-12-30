import CovarianceLoss.GaussianInterval.RareCollapse
import CovarianceLoss.GaussianInterval.RepeatTrigger
import CovarianceLoss.Intervention.HilbertCoverage










namespace CovarianceLoss.GaussianInterval.HarmonicRule

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.HilbertCoupling CovarianceLoss.Intervention
open scoped Topology

universe u

variable {a B : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {G : ProbabilityMeasure H}
  [IsGaussian (G : Measure H)] (h0 : ∫ z, z ∂(G : Measure H) = 0)

include h0



theorem tendstoInDistribution_repeatRule {E : Type u} [MeasurableSpace E] [StandardBorelSpace E]
    (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a) {P : Measure E} [IsProbabilityMeasure P]
    [NullSingletonClass P] {Φ : E → H} (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (hG : featureCovariance (G : Measure H) id = featureCovariance P Φ) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) =>
      √n • (∫ y, Φ y ∂((repeatRule Q₀ ha).opinion n (samplePrefix n ω)) - ∫ y, Φ y ∂P)) atTop id
        (fun _ => Measure.infinitePi fun _ : ℕ => P) (G : Measure H) :=
  tendstoInDistribution_opinion_of_centering _ hΦ (memLp_two_of_norm_le hΦ hB P)
    (tendstoInMeasure_centering_repeatRule Q₀ ha hΦ hB) h0 hG



theorem tendstoInDistribution_rareRule (Q₀ : Measure ℕ) [IsProbabilityMeasure Q₀] (ha : 0 < a)
    {P : Measure ℕ} [IsProbabilityMeasure P] {c₀ : ℝ}
    (hP : ∀ x : ℕ, P.real {x} = c₀ * ((x : ℝ) + 1) ^ (-(17 / 16) : ℝ)) {Φ : ℕ → H}
    (hB : ∀ y, ‖Φ y‖ ≤ B)
    (hG : featureCovariance (G : Measure H) id = featureCovariance P Φ) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → ℕ) =>
      √n • (∫ y, Φ y ∂((rareRule Q₀ ha).opinion n (samplePrefix n ω)) - ∫ y, Φ y ∂P)) atTop id
        (fun _ => Measure.infinitePi fun _ : ℕ => P) (G : Measure H) :=
  tendstoInDistribution_opinion_of_centering _ StronglyMeasurable.of_discrete
    (memLp_two_of_norm_le StronglyMeasurable.of_discrete hB P)
    (tendstoInMeasure_centering_rareRule Q₀ ha hP hB) h0 hG

end CovarianceLoss.GaussianInterval.HarmonicRule
