import CovarianceLoss.TruncationCost
import CovarianceLoss.GaussianInterval.EmpiricalCoverage

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

theorem finite_continuation_error (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) :
    let P := (continuation (R.future n) x).map (withStart x k)
    let U := ∫ z, featureVariance (R.future n k z) Φ ∂P
    let C := quadraticTransportSq (R.scaledFeatureLaw Φ n x : Measure H)
      (R.scaledHorizonLaw Φ n x k : Measure H)
    let μ := R.jointLaw ha n x
    let ℱ := observed (Fin n → E) E (ProbabilityMeasure E)
    let V := fun ω ↦ ∫ y, Φ y ∂latentMeasure n 0 ω
    let Θ := μ[V | ⨆ i, ℱ i]
    let X := fun ω ↦ ∫ y, Φ y ∂forecasts n (R.future n) (n + k) ω
    let D := n * ∫ ω, ‖Θ ω - X ω‖ ^ 2 ∂μ
    C ≠ ∞ ∧ C.toReal ≤ D ∧
      D = n / (a + n + k + 1) * U - R.suffixLoss Φ n x k ∧
      D ≤ n / (a + n + k + 1) * featureVariance (R.opinion n x) Φ := by
  intro P U C μ ℱ V Θ X D
  let F := fun u : H ↦ Real.sqrt n • (u - ∫ z, Φ z ∂R.opinion n x)
  have hF : Measurable F := (continuous_const.smul (continuous_id.sub continuous_const)).measurable
  obtain ⟨hZ, hT, he, hd⟩ := R.jointLaw_truncation_cost ha n x hΦ hi k
  have hz : (R.scaledFeatureLaw Φ n x : Measure H) = μ.map (F ∘ Θ) :=
    R.terminalFeature_map ha n x hΦ hi hF
  have ht : (R.scaledHorizonLaw Φ n x k : Measure H) = μ.map (F ∘ X) :=
    R.scaledHorizonLaw_map ha n x hΦ k
  unfold C
  rw [hz, ht]
  obtain ⟨hf, _, hb⟩ := quadraticTransportSq_bounds hZ hT
  exact ⟨hf, hb.trans_eq he, hd, hd.le.trans (R.horizon_variance_split ha n x hΦ hi k).2⟩

include ha in
theorem finite_continuation_bound (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B) (k : ℕ) :
    quadraticTransportSq (R.scaledFeatureLaw Φ n x : Measure H)
      (R.scaledHorizonLaw Φ n x k : Measure H) ≤
      ENNReal.ofReal (n / (a + n + k + 1) * B ^ 2) := by
  obtain ⟨hf, he, _, hd⟩ := R.finite_continuation_error ha n x hΦ (memLp_two_of_norm_le hΦ hb _) k
  refine (ENNReal.ofReal_toReal hf).symm.le.trans (ENNReal.ofReal_le_ofReal ?_)
  exact (he.trans hd).trans (mul_le_mul_of_nonneg_left (featureVariance_le hb _) (by positivity))

end CovarianceLoss.GaussianInterval.HarmonicRule
