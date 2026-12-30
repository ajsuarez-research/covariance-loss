import CovarianceLoss.BracketLimit

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.ContinuationLimit CovarianceLoss.GaussianInterval
open CovarianceLoss.TraceClass CovarianceLoss.TraceClass.Operator
open scoped ENNReal NNReal Topology Real RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

omit [StandardBorelSpace E] [Nonempty E] in
theorem bracket_step_diagonal (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hb : ∀ z, ‖Φ z‖ ≤ B) (j : ℕ) (u : H) (y : ℕ → E) :
    let f := fun z ↦ ⟪u, Φ z⟫
    coeff u u (pathCovariance R n x Φ j y - pathDeficit R n x Φ j y) =
      pathMean (R.future n) (fun z ↦ f z ^ 2) x j y - pathMean (R.future n) f x j y ^ 2 -
        pathStepLoss (R.future n) (R.futureSmoothing n) f x j y := by
  intro f
  have hi := memLp_two_of_norm_le hΦ hb (R.future n j (withStart x j y))
  have hf := (stronglyMeasurable_inner_left hΦ u).measurable
  have hu := abs_inner_le_of_norm_le hb u
  have hk := (R.harmonicSteps n).invariant j (withStart x j y)
  rw [map_sub, coeff_apply, coeff_apply, pathCovariance, pathDeficit,
    coe_covariance hi, coe_deficit hk hi, featureCovariance_diagonal hi,
    kernelDeficit_diagonal hk hi, featureVariance_eq_variance (memLp_two_of_abs_le hf hu),
    variance_eq_sub (memLp_two_of_abs_le hf hu)]
  refine congrArg₂ (· - ·) rfl ?_
  unfold kernelLoss pathStepLoss
  exact integral_congr_ae (ae_of_all _ fun _ ↦
    featureVariance_eq_variance (memLp_two_of_abs_le hf hu))

include ha

theorem sum_stepVariance_eq_bracket (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hb : ∀ z, ‖Φ z‖ ≤ B) (K : ℕ) (u : H) :
    let f := fun z ↦ ⟪u, Φ z⟫
    let μ := continuation (R.future n) x
    let v := HarmonicPath.stepVariance μ (futureFiltration E x) (pathMean (R.future n) f x)
      (∫ z, f z ∂R.opinion n x) n
    ∀ᵐ y ∂μ, ∑ j ∈ range K, v j y = coeff u u (R.horizonBracket Φ n x K y) := by
  intro f μ v
  have hp := (R.harmonicSteps n).harmonicPath (by positivity)
    (stronglyMeasurable_inner_left hΦ u).measurable (abs_inner_le_of_norm_le hb u) x
  simp_rw [R.future_zero] at hp
  filter_upwards [ae_all_iff.2 (hp.stepVariance_ae_eq n)] with y hy
  rw [horizonBracket, map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, R.bracket_step_diagonal n x hΦ hb j u y]
  exact hy j

end CovarianceLoss.GaussianInterval.HarmonicRule
