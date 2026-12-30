import CovarianceLoss.Interior.VanishingDisplacement

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology

namespace CovarianceLoss.Interior

universe u

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Φ : E → H} {B τ : ℝ}

variable [StandardBorelSpace E] [Nonempty E] (μ : Measure (ℕ → E)) [IsProbabilityMeasure μ]

theorem featureLoss_window_markov (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (hτ : 1 ≤ τ) {n : ℕ} (hn : 0 < n) :
    B ^ 2 / τ * μ.real {ω | 2 * B ^ 2 / τ < R.featureLoss Φ n (samplePrefix n ω)} ≤
      (n : ℝ)⁻¹ * ∑ j ∈ Ico n ⌊τ * n⌋₊, ∫ ω, meanDeficit R Φ n j (samplePrefix n ω) ∂μ := by
  have hi (j : ℕ) : Integrable (fun ω => meanDeficit R Φ n j (samplePrefix n ω)) μ :=
    Integrable.of_bound ((stronglyMeasurable_meanDeficit hΦ n j).comp_measurable
      (measurable_samplePrefix n)).aestronglyMeasurable (B ^ 2) (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (meanDeficit_nonneg hΦ hB _ _ _)]
        exact meanDeficit_le hΦ hB _ _ _)
  have hτ' : 0 < τ := zero_lt_one.trans_le hτ
  let W (ω : ℕ → E) := (n : ℝ)⁻¹ * ∑ j ∈ Ico n ⌊τ * n⌋₊, meanDeficit R Φ n j (samplePrefix n ω)
  have hW : Integrable W μ := (integrable_finsetSum _ fun j _ => hi j).const_mul _
  have hw (ω) : 0 ≤ W ω := mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => meanDeficit_nonneg hΦ hB _ _ _)
  have he : {ω | 2 * B ^ 2 / τ < R.featureLoss Φ n (samplePrefix n ω)} ⊆
      {ω | B ^ 2 / τ ≤ W ω} := by
    intro ω hω
    have h₁ : 2 * B ^ 2 / τ < W ω + B ^ 2 / τ :=
      lt_of_lt_of_le hω (featureLoss_le_window ha hΦ hB hτ hn _)
    rw [mul_div_assoc] at h₁
    exact (show B ^ 2 / τ ≤ W ω by linarith)
  refine (mul_le_mul_of_nonneg_left (measureReal_mono he (measure_ne_top _ _))
    (by positivity)).trans ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hw) hW _).trans_eq ?_)
  unfold W
  rw [integral_const_mul, integral_finsetSum _ fun j _ => hi j]

theorem tendsto_featureLoss_window_probability (ha : 0 ≤ a) (hΦ : StronglyMeasurable Φ)
    (hB : ∀ y, ‖Φ y‖ ≤ B) (hτ : 1 ≤ τ)
    (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ Ico n ⌊τ * n⌋₊,
      ∫ ω, meanDeficit R Φ n j (samplePrefix n ω) ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => μ.real {ω | 2 * B ^ 2 / τ < R.featureLoss Φ n (samplePrefix n ω)})
      atTop (𝓝 0) := by
  by_cases h0 : B = 0
  · have he (n : ℕ) : {ω | 2 * B ^ 2 / τ < R.featureLoss Φ n (samplePrefix n ω)} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      exact fun ω => not_lt.mpr ((featureLoss_le ha hΦ hB n (samplePrefix n ω)).trans
        (show B^2 ≤ 2 * B^2 / τ by simp [h0]))
    simp [he]
  have ht : 0 < τ := zero_lt_one.trans_le hτ
  have hb : 0 < B ^ 2 / τ := by positivity
  have h' := h.div_const (B ^ 2 / τ)
  rw [zero_div] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    h'
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [le_div_iff₀ hb, mul_comm]
  exact featureLoss_window_markov R μ ha hΦ hB hτ hn

end CovarianceLoss.Interior
