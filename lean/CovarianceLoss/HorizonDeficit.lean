import CovarianceLoss.HorizonBalance
import CovarianceLoss.ExpectedDeficit

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}

attribute [local instance] probabilityMeasure_standardBorel law_nonempty

include ha in
theorem continuation_forecast_mixture (n : ℕ) (x : Fin n → E) (k : ℕ) :
    R.future n k ∘ₘ (continuation (R.future n) x).map (withStart x k) = R.opinion n x := by
  have he : (R.jointLaw ha n x).map (history k) =
      (continuation (R.future n) x).map (withStart x k) :=
    history_marginal (R.coupledStep_fst ha n) (R.coupledStep_snd ha n) x k
  rw [← he, ← R.jointLaw_forecast_mixture ha n x k]
  ext A hA
  rw [Measure.bind_apply hA (R.future n k).measurable.aemeasurable,
    Measure.bind_apply hA (forecasts n (R.future n) (n + k)).measurable.aemeasurable,
    lintegral_map ((R.future n k).measurable_coe hA) (measurable_history k)]
  simp only [forecasts_apply]

include ha in
omit [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] in
theorem continuation_forecast_memLp (n : ℕ) (x : Fin n → E) (k : ℕ)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) :
    ∀ᵐ z ∂(continuation (R.future n) x).map (withStart x k), MemLp Φ 2 (R.future n k z) := by
  have he : MemLp Φ 2 (R.future n k ∘ₘ (continuation (R.future n) x).map (withStart x k)) := by
    rwa [R.continuation_forecast_mixture ha]
  filter_upwards [Measure.ae_integrable_of_integrable_comp he.norm.integrable_sq] with z hz
  exact (memLp_two_iff_integrable_sq_norm hΦ.aestronglyMeasurable).2 hz

include ha in
omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem integrable_stepDeficit (n : ℕ) (x : Fin n → E) (k : ℕ)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) :
    Integrable (R.stepDeficit Φ n k) ((continuation (R.future n) x).map (withStart x k)) := by
  have hv := (mixture_featureVariance (R.continuation_forecast_mixture ha n x k) hi).2.1
  refine hv.mono' (R.stronglyMeasurable_stepDeficit hΦ n k).aestronglyMeasurable ?_
  filter_upwards [R.continuation_forecast_memLp ha n x k hΦ hi] with z hz
  obtain ⟨h0, h⟩ := (invariant_variance ((R.harmonicSteps n).invariant k z) hz).2.2.2
  unfold stepDeficit
  rw [Real.norm_of_nonneg h0]
  exact h

include ha in
theorem continuation_expected_deficit (n : ℕ) (x : Fin n → E) (k : ℕ)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) :
    let P := (continuation (R.future n) x).map (withStart x k)
    let D := fun z ↦ kernelDeficit (R.future n k z) ((R.futureSmoothing n k).sectR z) Φ
    ∃ A : H →L[ℝ] H, A.IsPositive ∧ TraceNormLE A (featureVariance (R.opinion n x) Φ) ∧
      (∀ u v, Integrable (fun z ↦ ⟪D z u, v⟫) P ∧ ⟪A u, v⟫ = ∫ z, ⟪D z u, v⟫ ∂P) ∧
      ∀ u, ⟪A u, u⟫ = ∫ z, R.stepDeficit (fun y ↦ ⟪u, Φ y⟫) n k z ∂P := by
  intro P D
  exact positive_expected_deficit (R := fun z ↦ (R.futureSmoothing n k).sectR z)
    (R.continuation_forecast_mixture ha n x k)
    ((R.harmonicSteps n).invariant k) hΦ hi fun u ↦
      R.integrable_stepDeficit ha n x k (stronglyMeasurable_const.inner hΦ)
        (hi.const_inner (𝕜 := ℝ) u)

end CovarianceLoss.GaussianInterval.HarmonicRule
