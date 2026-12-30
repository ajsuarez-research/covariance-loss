import CovarianceLoss.ObservedSeries
import CovarianceLoss.TraceClass.ExactLoss

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.ContinuationLimit CovarianceLoss.GaussianInterval
open CovarianceLoss.TraceClass CovarianceLoss.TraceClass.Operator
open scoped ENNReal Topology Real RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

noncomputable def horizonBracket (Φ : E → H) (n : ℕ) (x : Fin n → E) (K : ℕ)
    (y : ℕ → E) : Operator H :=
  ∑ j ∈ range K, ((n : ℝ) * ((a + n + j + 1) ^ 2)⁻¹) •
    (pathCovariance R n x Φ j y - pathDeficit R n x Φ j y)

include ha

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem scaledInnovation_covariance (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hb : ∀ z, ‖Φ z‖ ≤ B) (j : ℕ) :
    let μ := continuation (R.future n) x
    let D := R.scaledInnovation Φ n x
    μ[fun y ↦ tensor (D j y) (D j y) | futureFiltration E x j] =ᵐ[μ]
      fun y ↦ ((n : ℝ) * ((a + n + j + 1) ^ 2)⁻¹) •
        (pathCovariance R n x Φ j y - pathDeficit R n x Φ j y) := by
  intro μ D
  let T := fun y ↦ pathMeanOf R n x Φ (j + 1) y - pathMeanOf R n x Φ j y
  have he : (fun y ↦ tensor (D j y) (D j y)) =
      (n : ℝ) • (fun y ↦ tensor (T y) (T y)) := by
    funext y
    have h : D j y = √(n : ℝ) • T y := R.scaledInnovation_eq ha n x hΦ hb j y
    rw [h, map_smul, map_smul]
    change √(n : ℝ) • √(n : ℝ) • tensor (T y) (T y) = (n : ℝ) • tensor (T y) (T y)
    rw [smul_smul, Real.mul_self_sqrt (by positivity)]
  rw [he]
  refine (condExp_smul _ _ _).trans ?_
  filter_upwards [condExp_tensor_increment R ha n x hΦ
    (memLp_two_of_norm_le hΦ hb _) j] with y hy
  rw [Pi.smul_apply, show (μ[fun z ↦ tensor (T z) (T z) | futureFiltration E x j]) y = _ from hy,
    smul_smul, inv_pow]

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem horizonBracket_eq (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hb : ∀ z, ‖Φ z‖ ≤ B) (K : ℕ) :
    let μ := continuation (R.future n) x
    let D := R.scaledInnovation Φ n x
    (fun y ↦ ∑ j ∈ range K,
      (μ[fun z ↦ tensor (D j z) (D j z) | futureFiltration E x j]) y) =ᵐ[μ]
        R.horizonBracket Φ n x K := by
  intro μ D
  filter_upwards [ae_all_iff.2 (R.scaledInnovation_covariance ha n x hΦ hb)] with y hy
  exact sum_congr rfl fun j _ ↦ hy j

end CovarianceLoss.GaussianInterval.HarmonicRule
