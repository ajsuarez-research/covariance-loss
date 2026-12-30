import CovarianceLoss.HarmonicDegenerate
import CovarianceLoss.CompletionTail
import CovarianceLoss.TransportSymmetry

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [Nonempty E] in
theorem suffixLoss_zero_of_identity (n : ℕ) (x : Fin n → E) (k : ℕ)
    (h : ∀ i ≥ n + k, ∀ z y, R.smoothing i (z, y) = Measure.dirac y) :
    R.suffixLoss Φ n x k = 0 := by
  have he (j : ℕ) (z : History (Fin n → E) E (j + k)) : R.stepDeficit Φ n (j + k) z = 0 := by
    have hm (y : E) : (R.futureSmoothing n (j + k)).sectR z y = Measure.dirac y :=
      h (n + (j + k)) (by omega) (Fin.append z.1 z.2) y
    exact R.stepDeficit_eq_zero_of_dirac Φ n (j + k) z hm
  simp only [suffixLoss, he, integral_zero, zero_div, tsum_zero, mul_zero]

theorem completion_error_of_forecasts (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) :
    let μ := R.jointLaw ha n x
    let ℱ := observed (Fin n → E) E (ProbabilityMeasure E)
    let Y := fun i ω ↦ ∫ y, Φ y ∂latentMeasure n i ω
    let Θ := μ[Y 0 | ⨆ j, ℱ j]
    let C := quadraticTransportSq (R.scaledCompletionLaw ha Φ n x k : Measure H)
      (R.scaledFeatureLaw Φ n x : Measure H)
    let D := n * ∫ ω, ‖Y k ω - Θ ω‖ ^ 2 ∂μ
    (∀ j, k ≤ j → ∀ A, MeasurableSet A →
      (fun ω ↦ (forecasts n (R.future n) (n + j) ω A).toReal) =ᵐ[μ]
        μ[fun ω ↦ (latentMeasure n k ω A).toReal | ℱ j]) →
    C ≠ ∞ ∧ C.toReal ≤ D ∧ D = R.suffixLoss Φ n x k ∧
      ((∀ i ≥ n + k, ∀ z y, R.smoothing i (z, y) = Measure.dirac y) → D = 0 ∧ C = 0) := by
  intro μ ℱ Y Θ C D hset
  have hp := R.terminal_projection_of_forecasts ha n x hΦ hi k hset
  have he : D = R.suffixLoss Φ n x k := by
    unfold D
    simp_rw [norm_sub_rev (Y k _) (Θ _)]
    exact (R.completion_tail_cost_of_projection ha n x hΦ hi k hp).2.2.2.2.2
  obtain ⟨hf, hw, _⟩ := R.completion_tail_transport_of_projection ha n x hΦ hi k hp
  rw [Real.sq_sqrt ENNReal.toReal_nonneg, quadraticTransportSq_comm] at hw
  rw [quadraticTransportSq_comm] at hf
  refine ⟨hf, hw.trans_eq he.symm, he, fun h ↦ ?_⟩
  have hz : R.suffixLoss Φ n x k = 0 := R.suffixLoss_zero_of_identity n x k h
  exact ⟨he.trans hz, (ENNReal.ofReal_toReal hf).symm.trans
    (ENNReal.ofReal_eq_zero.mpr (hw.trans_eq hz))⟩

end CovarianceLoss.GaussianInterval.HarmonicRule
