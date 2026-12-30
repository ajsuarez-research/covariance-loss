import CovarianceLoss.CompletionLaw

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem jointLaw_completion_moments (n : ℕ) (x : Fin n → E)
    (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) :
    let μ := R.jointLaw ha n x
    let Y := fun ω ↦ ∫ y, Φ y ∂latentMeasure n k ω
    let c := ∫ y, Φ y ∂R.opinion n x
    MemLp Y 2 μ ∧ (∫ ω, Y ω ∂μ) = c ∧
      (∫ ω, ‖Y ω - c‖ ^ 2 ∂μ) = featureVariance μ Y := by
  intro μ Y c
  obtain ⟨hY, _, hm, _⟩ := mixture_featureVariance (R.jointLaw_latent_mixture ha n x k) hi
  refine ⟨hY, hm, ?_⟩
  rw [featureVariance_eq hY, hm]

theorem jointLaw_completion_balance (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) :
    let μ := R.jointLaw ha n x
    let Y := fun i ω ↦ ∫ y, Φ y ∂latentMeasure n i ω
    let P := fun i ↦ (continuation (R.future n) x).map (withStart x i)
    let v := featureVariance (R.opinion n x) Φ
    featureVariance μ (Y k) = v / (a + n + 1) -
      ∑ i ∈ Finset.range k, (∫ z, R.stepDeficit Φ n i z ∂P i) /
        ((a + n + i + 1) * (a + n + i + 2)) := by
  intro μ Y P v
  rw [R.jointLaw_completion_variance ha n x hΦ hi k,
    R.continuation_horizon_balance ha n x hΦ hi k]
  unfold v P
  ring

theorem jointLaw_completion_error (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) :
    let μ := R.jointLaw ha n x
    let Y := fun i ω ↦ ∫ y, Φ y ∂latentMeasure n i ω
    let P := fun i ↦ (continuation (R.future n) x).map (withStart x i)
    (∫ ω, ‖Y 0 ω - Y k ω‖ ^ 2 ∂μ) =
      ∑ i ∈ Finset.range k, (∫ z, R.stepDeficit Φ n i z ∂P i) /
        ((a + n + i + 1) * (a + n + i + 2)) := by
  intro μ Y P
  obtain ⟨h₀, _, hv⟩ := R.jointLaw_completion_moments ha n x hi 0
  have he := R.jointLaw_completion_projection ha n x hΦ (hi.integrable (by norm_num)) k
  rw [orthogonality_cost (completionSpace_le n k) h₀ he (∫ y, Φ y ∂R.opinion n x),
    hv, (R.jointLaw_completion_moments ha n x hi k).2.2,
    R.jointLaw_completion_balance ha n x hΦ hi 0, R.jointLaw_completion_balance ha n x hΦ hi k,
    Finset.range_zero, Finset.sum_empty, sub_zero, sub_sub_cancel]

end CovarianceLoss.GaussianInterval.HarmonicRule
