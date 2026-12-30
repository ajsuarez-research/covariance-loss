import CovarianceLoss.HorizonProjection
import CovarianceLoss.RawWeak
import CovarianceLoss.ProjectionTightness

open MeasureTheory InnerProductSpace ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology Real RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

include ha

theorem horizon_moment_bound (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hb : ∀ z, ‖Φ z‖ ≤ B) (k : ℕ) :
    (∫ z, ‖z‖ ^ 2 ∂(R.scaledHorizonLaw Φ n x k : Measure H)) ≤
      (n / (a + n + 1)) * featureVariance (R.opinion n x) Φ := by
  have hi := memLp_two_of_norm_le hΦ hb (R.opinion n x)
  have hc : 0 < (a + n + k) / (a + n + k + 1) := by positivity
  apply le_of_mul_le_mul_left _ hc
  rw [R.scaledHorizon_second ha n x hΦ hi k, ← mul_assoc]
  refine (sub_le_self _ ((R.prefixLoss_split ha n x hΦ hi).2 k).1).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (featureVariance_nonneg hΦ hb _)
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem horizon_coordinate_bound (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hb : ∀ z, ‖Φ z‖ ≤ B) (k : ℕ) (u : H) :
    (∫ z, ‖⟪u, z⟫‖ ^ 2 ∂(R.scaledHorizonLaw Φ n x k : Measure H)) ≤
      (n / (a + n + 1)) * featureVariance (R.opinion n x) (fun y ↦ ⟪u, Φ y⟫) := by
  have hf := stronglyMeasurable_inner_left hΦ u
  have hu : ∀ z, ‖⟪u, Φ z⟫‖ ≤ ‖u‖ * B := abs_inner_le_of_norm_le hb u
  have h := R.horizon_moment_bound ha n x hf hu k
  have hm : Measurable (fun z : H ↦ ⟪u, z⟫) := by fun_prop
  have hc : Continuous (fun t : ℝ ↦ ‖t‖ ^ 2) := by fun_prop
  rw [← R.map_inner_scaledHorizonLaw hΦ hb u, ProbabilityMeasure.toMeasure_map,
    integral_map hm.aemeasurable hc.aestronglyMeasurable] at h
  exact h

theorem horizon_tail_bound (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hb : ∀ z, ‖Φ z‖ ≤ B) (k : ℕ)
    {ι : Type*} (b : HilbertBasis ι ℝ H) (s : Finset ι) :
    (∫ z, ‖z - ∑ j ∈ s, ⟪b j, z⟫ • b j‖ ^ 2 ∂(R.scaledHorizonLaw Φ n x k : Measure H)) ≤
      (n / (a + n + 1)) * (featureVariance (R.opinion n x) Φ -
        ∑ j ∈ s, featureVariance (R.opinion n x) (fun y ↦ ⟪b j, Φ y⟫)) := by
  let : Countable ι := countable_orthonormal b.orthonormal
  have hi := memLp_two_of_norm_le hΦ hb (R.opinion n x)
  have hz := R.memLp_scaledHorizonLaw ha n x hΦ hi k
  rw [(projection_integral b.orthonormal s hz).2, mul_sub, mul_sum]
  have h := ((featureVariance_trace b hi).mul_left ((n : ℝ) / (a + n + 1))).sub
    (integral_parseval b hz)
  simp only [id_eq] at h
  have he := h.summable.sum_le_tsum s (fun j _ ↦
    sub_nonneg.mpr (R.horizon_coordinate_bound ha n x hΦ hb k (b j)))
  rw [h.tsum_eq, sum_sub_distrib] at he
  linarith only [he]

end CovarianceLoss.GaussianInterval.HarmonicRule
