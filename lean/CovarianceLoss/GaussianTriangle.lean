import CovarianceLoss.ConditionalGaussian
import CovarianceLoss.TransportRegion.Triangle

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {Φ : E → H} {B : ℝ} {p : Measure E} [IsProbabilityMeasure p]
  {G : ProbabilityMeasure H} [IsGaussian (G : Measure H)]

theorem wassersteinTwo_scaled_le (ha : 0 < a) (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (ν : Measure H) :
    wassersteinTwo (R.scaledFeatureLaw Φ n x : Measure H) ν ≤
      ENNReal.ofReal (Real.sqrt (R.featureLoss Φ n x)) +
        wassersteinTwo (R.scaledStickLaw ha Φ n x : Measure H) ν := by
  have h := TransportRegion.quadraticTransportSq_triangle (R.scaledFeatureLaw Φ n x : Measure H)
    (R.scaledStickLaw ha Φ n x : Measure H) ν
  have hl : 0 ≤ R.featureLoss Φ n x :=
    (sq_nonneg _).trans (R.observed_transport ha n x hΦ hi).2.1
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hl (by norm_num)]
  simp only [wassersteinTwo, one_div]
  exact h.trans (add_le_add_left (ENNReal.rpow_le_rpow
    (R.scaled_transport_le_loss ha n x hΦ hi) (by positivity)) _)

theorem tendsto_wassersteinTwo_scaled_by_triangle (ha : 0 < a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (x : ∀ i, Fin (n i) → E)
    (ht : Tendsto (fun i => traceNorm (featureCovariance (R.opinion (n i) (x i)) Φ -
      featureCovariance p Φ)) atTop (𝓝 0))
    (hc : (∫ z, z ∂(G : Measure H)) = 0)
    (hG : featureCovariance (G : Measure H) id = featureCovariance p Φ)
    (hl : Tendsto (fun i => R.featureLoss Φ (n i) (x i)) atTop (𝓝 0)) :
    let Z := fun i => R.scaledFeatureLaw Φ (n i) (x i)
    let Y := fun i => R.scaledStickLaw ha Φ (n i) (x i)
    Tendsto (fun i => wassersteinTwo (Y i : Measure H) (G : Measure H)) atTop (𝓝 0) ∧
    Tendsto (fun i => wassersteinTwo (Z i : Measure H) (G : Measure H)) atTop (𝓝 0) := by
  intro Z Y
  have hy := R.tendsto_stick_trace ha hΦ hB hn x ht
    (inner_feature_gaussian (memLp_two_of_norm_le hΦ hB p) hc hG)
  have hY := tendsto_wassersteinTwo_of_fourth (K := ⟨3 * B ^ 4, by positivity⟩) hy
    fun i => (R.scaledFeature_fourth ha (n i) (x i) hΦ hB).2
  have hu := (ENNReal.tendsto_ofReal hl.sqrt).add hY
  rw [Real.sqrt_zero, ENNReal.ofReal_zero, zero_add] at hu
  exact ⟨hY, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => bot_le)
    fun i => R.wassersteinTwo_scaled_le ha (n i) (x i) hΦ (memLp_two_of_norm_le hΦ hB _) _⟩

end CovarianceLoss.GaussianInterval.HarmonicRule
