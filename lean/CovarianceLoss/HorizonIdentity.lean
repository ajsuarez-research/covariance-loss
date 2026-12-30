import CovarianceLoss.HorizonDeficit
import CovarianceLoss.MeanCovariance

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
theorem continuation_horizon_balance (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) :
    let P := fun i ↦ (continuation (R.future n) x).map (withStart x i)
    let X := fun z ↦ ∫ y, Φ y ∂R.future n k z
    let v := featureVariance (R.opinion n x) Φ
    (a + n + k) / (a + n + k + 1) * featureVariance (P k) X =
      v / (a + n + 1) - v / (a + n + k + 1) -
        ∑ i ∈ Finset.range k, (∫ z, R.stepDeficit Φ n i z ∂P i) /
          ((a + n + i + 1) * (a + n + i + 2)) := by
  intro P X v
  have he (i : ℕ) : P i = (R.jointLaw ha n x).map (history i) :=
    (history_marginal (R.coupledStep_fst ha n) (R.coupledStep_snd ha n) x i).symm
  have hv : StronglyMeasurable X := hΦ.integral_kernel
  have hb := R.jointLaw_horizon_balance ha n x hΦ hi k
  have hd (i : ℕ) : (∫ z, R.stepDeficit Φ n i z ∂P i) = ∫ ω,
      kernelLoss (forecasts n (R.future n) (n + i) ω) (R.pathSmoothing n (n + i) ω) Φ
        ∂R.jointLaw ha n x := by
    rw [he, integral_map (measurable_history i).aemeasurable
      (R.stronglyMeasurable_stepDeficit hΦ n i).aestronglyMeasurable]
    simp only [forecasts_apply, pathSmoothing_apply, stepDeficit]
  simp_rw [hd]
  refine Eq.trans ?_ hb
  congr 1
  rw [he, featureVariance_map (measurable_history k) hv]
  simp only [forecasts_apply, X]

include ha in
theorem continuation_horizon_diagonal (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) (u : H) :
    let P := fun i ↦ (continuation (R.future n) x).map (withStart x i)
    let X := fun z ↦ ∫ y, Φ y ∂R.future n k z
    let c := ⟪featureCovariance (R.opinion n x) Φ u, u⟫
    (a + n + k) / (a + n + k + 1) * ⟪featureCovariance (P k) X u, u⟫ =
      c / (a + n + 1) - c / (a + n + k + 1) -
        ∑ i ∈ Finset.range k, (∫ z, R.stepDeficit (fun y ↦ ⟪u, Φ y⟫) n i z ∂P i) /
          ((a + n + i + 1) * (a + n + i + 2)) := by
  intro P X c
  have hd (w : H) := R.continuation_horizon_balance ha n x
    (show StronglyMeasurable (fun y ↦ ⟪w, Φ y⟫) from stronglyMeasurable_const.inner hΦ)
    (hi.const_inner (𝕜 := ℝ) w) k
  have he : ⟪featureCovariance (P k) X u, u⟫ =
      featureVariance (P k) (fun z ↦ ∫ y, ⟪u, Φ y⟫ ∂R.future n k z) :=
    featureCovariance_mean_diagonal (Q := R.future n k) (μ := P k)
      (R.continuation_forecast_mixture ha n x k) hi u
  have hc : c = featureVariance (R.opinion n x) (fun y ↦ ⟪u, Φ y⟫) :=
    featureCovariance_diagonal hi u
  rw [he, hc]
  exact hd u

end CovarianceLoss.GaussianInterval.HarmonicRule
