import CovarianceLoss.HorizonBracket
import CovarianceLoss.ContinuationMaximal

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

include ha

theorem pathDeficit_norm_integral (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (j : ℕ) :
    let μ := continuation (R.future n) x
    (∫ y, ‖pathDeficit R n x Φ j y‖ ∂μ) =
      ∫ z, R.stepDeficit Φ n j z ∂μ.map (withStart x j) := by
  intro μ
  have hint := integrable_pathDeficit R ha n x hΦ hi j
  have hp := ae_deficit_isPositive R ha n x hΦ hi j
  rw [← norm_integral_of_isPositive hint hp, norm_eq_trace (integral_isPositive hint hp),
    trace_integral_pathDeficit R ha n x hΦ hi j,
    integral_map (measurable_withStart x j).aemeasurable
      (R.stronglyMeasurable_stepDeficit hΦ n j).aestronglyMeasurable]

theorem bracket_deficit_le (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (K : ℕ) :
    let μ := continuation (R.future n) x
    (∫ y, ∑ j ∈ range K, (n : ℝ) * ((a + n + j + 1) ^ 2)⁻¹ *
      ‖pathDeficit R n x Φ j y‖ ∂μ) ≤ 2 * R.prefixLoss Φ n x K := by
  intro μ
  have hint (j : ℕ) := (integrable_pathDeficit R ha n x hΦ hi j).norm
  rw [integral_finsetSum _ fun j _ ↦ (hint j).const_mul _, prefixLoss]
  dsimp only
  rw [← mul_assoc, mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  rw [integral_const_mul, ← R.pathDeficit_norm_integral ha n x hΦ hi j]
  have hd : 0 ≤ ∫ y, ‖pathDeficit R n x Φ j y‖ ∂μ := by positivity
  have he : ((a + n + j + 1) ^ 2)⁻¹ ≤ 2 / ((a + n + j + 1) * (a + n + j + 2)) := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) j]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (Nat.cast_nonneg n)) hd).trans_eq ?_
  ring

theorem bracket_deficit_trace (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (K : ℕ) :
    (∫ y, trace (∑ j ∈ range K, ((n : ℝ) * ((a + n + j + 1) ^ 2)⁻¹) •
      pathDeficit R n x Φ j y) ∂continuation (R.future n) x) ≤ 2 * R.prefixLoss Φ n x K := by
  refine le_of_eq_of_le (integral_congr_ae ?_) (R.bracket_deficit_le ha n x hΦ hi K)
  filter_upwards [ae_all_iff.2 (ae_deficit_isPositive R ha n x hΦ hi)] with y hy
  rw [map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, norm_eq_trace (hy j)]

end CovarianceLoss.GaussianInterval.HarmonicRule
