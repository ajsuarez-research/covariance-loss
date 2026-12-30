import CovarianceLoss.CompletionProjection
import CovarianceLoss.CompletionVariance
import CovarianceLoss.HorizonIdentity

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

theorem jointLaw_latent_law (n : ℕ) (x : Fin n → E) (k : ℕ) :
    R.latentKernel ha n k ∘ₘ (continuation (R.future n) x).map (withStart x k) =
      (R.jointLaw ha n x).map (latent k) := by
  have hd := (path_induction (R.coupledStep_fst ha n) (R.coupledStep_snd ha n) x k).1
  have he : (R.jointLaw ha n x).map (history k) =
      (continuation (R.future n) x).map (withStart x k) :=
    history_marginal (R.coupledStep_fst ha n) (R.coupledStep_snd ha n) x k
  rw [← he, ← Measure.snd_compProd]
  exact (congrArg Measure.snd hd.map_eq.symm).trans
    (Measure.snd_map_prodMk (measurable_history k) (measurable_latent k))

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem jointLaw_completion_variance (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) :
    let P := (continuation (R.future n) x).map (withStart x k)
    let X := fun z ↦ ∫ y, Φ y ∂R.future n k z
    let Y := fun ω ↦ ∫ y, Φ y ∂latentMeasure n k ω
    featureVariance (R.jointLaw ha n x) Y =
      featureVariance (R.opinion n x) Φ / (a + n + k + 1) +
        (a + n + k) / (a + n + k + 1) * featureVariance P X := by
  intro P X Y
  let V := fun p : ProbabilityMeasure E ↦ ∫ y, Φ y ∂(p : Measure E)
  have hv : StronglyMeasurable V := by
    simpa only [evaluation_apply] using hΦ.integral_kernel (κ := evaluation E)
  have h := completion_variance (s := a + n + k) (by positivity)
    (R.continuation_forecast_mixture ha n x k) hΦ hi
  have he : stickKernel (a + n + k) (by positivity) (R.future n k) ∘ₘ P =
      (R.jointLaw ha n x).map (latent k) := R.jointLaw_latent_law ha n x k
  change featureVariance (stickKernel (a + n + k) (by positivity) (R.future n k) ∘ₘ P) V = _ at h
  rw [he, featureVariance_map (measurable_latent k) hv] at h
  exact h

end CovarianceLoss.GaussianInterval.HarmonicRule
