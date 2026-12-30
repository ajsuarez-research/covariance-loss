import CovarianceLoss.CompletionTransport

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}

noncomputable def suffixLoss (Φ : E → H) (n : ℕ) (x : Fin n → E) (k : ℕ) : ℝ :=
  let P := fun i ↦ (continuation (R.future n) x).map (withStart x i)
  n * ∑' j : ℕ, (∫ z, R.stepDeficit Φ n (j + k) z ∂P (j + k)) /
    ((a + n + (j + k : ℕ) + 1) * (a + n + (j + k : ℕ) + 2))

include ha in
theorem prefixLoss_split (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) :
    let P := fun i ↦ (continuation (R.future n) x).map (withStart x i)
    let d := fun i ↦ (∫ z, R.stepDeficit Φ n i z ∂P i) /
      ((a + n + i + 1) * (a + n + i + 2))
    Summable d ∧ ∀ k, 0 ≤ R.prefixLoss Φ n x k ∧ 0 ≤ R.suffixLoss Φ n x k ∧
      R.prefixLoss Φ n x k + R.suffixLoss Φ n x k = R.featureLoss Φ n x := by
  intro P d
  have h0 (i : ℕ) : 0 ≤ d i := by
    refine div_nonneg (integral_nonneg_of_ae ?_) (by positivity)
    filter_upwards [R.continuation_forecast_memLp ha n x i hΦ hi] with z hz
    exact (invariant_variance ((R.harmonicSteps n).invariant i z) hz).2.2.2.1
  have hs : Summable d := by
    apply summable_of_sum_range_le (c := featureVariance (R.opinion n x) Φ / (a + n + 1)) h0
    intro i
    have he := R.jointLaw_completion_balance ha n x hΦ hi i
    have hv := (R.jointLaw_completion_moments ha n x hi i).2.2
    exact sub_nonneg.mp ((integral_nonneg fun _ ↦ sq_nonneg _).trans_eq (hv.trans he))
  have he : R.featureLoss Φ n x = n * ∑' i, d i := by
    unfold featureLoss pathLoss
    congr 1
    apply tsum_congr
    intro i
    unfold d P
    rw [integral_map (measurable_withStart x i).aemeasurable
      (R.stronglyMeasurable_stepDeficit hΦ n i).aestronglyMeasurable]
  refine ⟨hs, fun k ↦ ?_⟩
  change 0 ≤ n * ∑ i ∈ Finset.range k, d i ∧
    0 ≤ n * ∑' j, d (j + k) ∧
    n * ∑ i ∈ Finset.range k, d i + n * ∑' j, d (j + k) = _
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ h0 _),
    mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun _ ↦ h0 _), ?_⟩
  rw [← mul_add, hs.sum_add_tsum_nat_add k, he]

include ha in
theorem prefixLoss_le (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) :
    R.prefixLoss Φ n x k ≤ R.featureLoss Φ n x := by
  obtain ⟨_, hs, he⟩ := (R.prefixLoss_split ha n x hΦ hi).2 k
  exact (le_add_of_nonneg_right hs).trans_eq he

end CovarianceLoss.GaussianInterval.HarmonicRule
