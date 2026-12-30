import CovarianceLoss.VarianceMaximum
import CovarianceLoss.HorizonProjection

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

variable {f : E → ℝ}

include ha in
theorem continuation_coordinate_bound (hf : Measurable f) (hb : ∀ y, |f y| ≤ B)
    (n : ℕ) (x : Fin n → E) :
    let g := ∑' j : ℕ, ((a + n + j + 1) ^ 2)⁻¹
    let μ := continuation (R.future n) x
    let m := ∫ y, f y ∂R.opinion n x
    (∫⁻ ω, ⨆ j, ENNReal.ofReal ((pathMean (R.future n) f x j ω - m) ^ 2) ∂μ) ≤
      ENNReal.ofReal (4 * B ^ 2 * g) ∧ 4 * B ^ 2 * g ≤ 4 * B ^ 2 / (a + n) := by
  have hp := (R.harmonicSteps n).harmonicPath (by positivity) hf hb x
  simp_rw [R.future_zero] at hp
  exact hp.lintegral_iSup_mean_sq_le (by positivity)

include ha in
theorem continuation_variance_maximal (hf : Measurable f) (hb : ∀ y, |f y| ≤ B)
    (n : ℕ) (x : Fin n → E) (K : ℕ) :
    let μ := continuation (R.future n) x
    let V := fun ω ↦ partialSups (fun j ↦ |Var[f; R.future n j (withStart x j ω)] -
      Var[f; R.opinion n x]|) K
    Integrable V μ ∧ (∫ ω, V ω ∂μ) ≤ 6 * B ^ 2 / √(a + n) := by
  have hp := (R.harmonicSteps n).harmonicPath (by positivity) hf hb x
  simp_rw [R.future_zero] at hp
  have he (q : Measure E) [IsProbabilityMeasure q] :
      Var[f; q] = (∫ y, f y ^ 2 ∂q) - (∫ y, f y ∂q) ^ 2 :=
    variance_eq_sub (memLp_two_of_abs_le hf hb)
  intro μ V
  unfold V
  simp_rw [he]
  exact hp.integral_partialSups_variance_le (by positivity) K

include ha in
theorem continuation_covariance_maximal (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    (n : ℕ) (x : Fin n → E) (K : ℕ) (u : H) :
    let μ := continuation (R.future n) x
    let V := fun ω ↦ partialSups (fun j ↦
      |⟪(featureCovariance (R.future n j (withStart x j ω)) Φ -
        featureCovariance (R.opinion n x) Φ) u, u⟫|) K
    Integrable V μ ∧ (∫ ω, V ω ∂μ) ≤ 6 * (‖u‖ * B) ^ 2 / √(a + n) := by
  have hf := (stronglyMeasurable_inner_left hΦ u).measurable
  have hB := abs_inner_le_of_norm_le hb u
  have he (q : Measure E) [IsProbabilityMeasure q] :
      ⟪featureCovariance q Φ u, u⟫ = Var[fun y ↦ ⟪u, Φ y⟫; q] := by
    rw [featureCovariance_diagonal (memLp_two_of_norm_le hΦ hb q),
      featureVariance_eq_variance (memLp_two_of_abs_le hf hB)]
  intro μ V
  unfold V
  have hs (A C : H →L[ℝ] H) : (A - C) u = A u - C u := rfl
  simp_rw [hs, inner_sub_left, he]
  exact R.continuation_variance_maximal ha hf hB n x K

end CovarianceLoss.GaussianInterval.HarmonicRule
