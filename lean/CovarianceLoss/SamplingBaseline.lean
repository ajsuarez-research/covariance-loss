import CovarianceLoss.HilbertStickLimit
import CovarianceLoss.Intervention.HilbertCLT

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling CovarianceLoss.Intervention
open scoped Topology RealInnerProductSpace

namespace CovarianceLoss.HilbertCoupling

variable {E H : Type*} [MeasurableSpace E] [StandardBorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {Φ : E → H} {B : ℝ}

theorem empiricalMean_gaussian_limit (P : Measure E) [IsProbabilityMeasure P]
    (hΦ : Measurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B) :
    ∃ G : ProbabilityMeasure H, IsGaussian (G : Measure H) ∧
      (∫ z, z ∂(G : Measure H)) = 0 ∧
      featureCovariance (G : Measure H) id = featureCovariance P Φ ∧
      TendstoInDistribution (fun (n : ℕ) (ω : ℕ → E) ↦
        √n • (empiricalMean Φ n (samplePrefix n ω) - ∫ y, Φ y ∂P)) atTop id
          (fun _ ↦ Measure.infinitePi fun _ : ℕ ↦ P) (G : Measure H) := by
  have := nonempty_of_isProbabilityMeasure P
  obtain ⟨G, hG, h0, hcov, hproj⟩ :=
    HarmonicRule.exists_feature_gaussian P hΦ.stronglyMeasurable hB
  exact ⟨G, hG, h0, hcov, tendstoInDistribution_empiricalMean_hilbert hΦ.stronglyMeasurable
    (memLp_two_of_norm_le hΦ.stronglyMeasurable hB P) hproj⟩

end CovarianceLoss.HilbertCoupling
