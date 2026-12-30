import CovarianceLoss.Interior.VanishingDisplacement

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology

namespace CovarianceLoss.Interior

universe u

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {Φ : E → H} {B τ : ℝ}

noncomputable def scaledStep (Φ : E → H) (i : ℕ) (ω : ℕ → E) : H :=
  Φ (ω i) - ((i+1 : ℕ) : ℝ) • (∫ y, Φ y ∂R.opinion (i+1) (samplePrefix (i+1) ω)) +
    (i : ℝ) • (∫ y, Φ y ∂R.opinion i (samplePrefix i ω))

theorem scaledStep_eq (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (i : ℕ) (ω : ℕ → E) :
    scaledStep R Φ i ω = -R.displacement Φ i (samplePrefix i ω) (ω i) +
      a • ((∫ y, Φ y ∂R.opinion (i+1) (samplePrefix (i+1) ω)) -
        ∫ y, Φ y ∂R.opinion i (samplePrefix i ω)) := by
  have hi := R.smul_opinion_succ ha hΦ hB i ω
  rw [add_smul, add_smul] at hi
  unfold scaledStep HarmonicRule.displacement
  rw [smul_sub, eq_sub_iff_add_eq'.mpr hi]
  abel

theorem sum_scaledStep_error (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (n N : ℕ) (hn : n ≤ N) (ω : ℕ → E) :
    let m (i : ℕ) := ∫ y, Φ y ∂R.opinion i (samplePrefix i ω)
    (∑ i ∈ Ico n N, (scaledStep R Φ i ω +
      R.displacement Φ i (samplePrefix i ω) (ω i))) = a • (m N - m n) ∧
    ‖a • (m N - m n)‖ ≤ 2 * a * B := by
  intro m
  have hm (i : ℕ) : ‖m i‖ ≤ B := by
    have h := norm_integral_le_of_norm_le_const (μ := R.opinion i (samplePrefix i ω))
      (ae_of_all _ hB)
    rwa [probReal_univ, mul_one] at h
  constructor
  · simp_rw [scaledStep_eq R ha hΦ hB, neg_add_cancel_comm]
    rw [← smul_sum, sum_Ico_sub m hn]
  rw [norm_smul, Real.norm_of_nonneg ha]
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (hm N) (hm n))) ha).trans_eq (by ring)

end CovarianceLoss.Interior
