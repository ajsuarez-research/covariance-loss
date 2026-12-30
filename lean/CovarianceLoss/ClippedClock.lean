import CovarianceLoss.ClippedSeries

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  {S Y v A : ℕ → Ω → ℝ} {a g w : ℕ → ℝ} {b c s x G : ℝ}

theorem SignRow.tail_duration (h : SignRow μ ℱ S Y s x c) (j : ℕ) :
    HasSum (fun i => duration s (i+j)) (remaining s j) := by
  have ht := (hasSum_nat_add_iff' j).mpr h.sum_duration
  rwa [h.clock.sum_gain, sub_sub_cancel] at ht

theorem SignRow.score_series (h : SignRow μ ℱ S Y s x c) {L : Ω → ℝ}
    (hl : ∀ᵐ ω ∂μ, Tendsto (fun i => S i ω) atTop (𝓝 (L ω))) :
    ∀ᵐ ω ∂μ, Tendsto (fun j => ∑ i ∈ range j, (S (i+1) ω - S i ω)) atTop (𝓝 (L ω)) := by
  filter_upwards [h.start, hl] with ω hz ht
  simp_rw [sum_range_sub (fun i => S i ω), hz, sub_zero]
  exact ht

theorem SignRow.feedback_sum (h : SignRow μ ℱ S Y s x c) (j : ℕ) :
    ∀ᵐ ω ∂μ, (∑ i ∈ range j,
      slope c (remaining s i) (S i ω) * (S (i+1) ω - S i ω)) =
        √s * (opinion s x (Y j ω) - x) := by
  filter_upwards [ae_all_iff.2 h.update, h.tracked_start] with ω hu hz
  simp_rw [← hu]
  rw [sum_range_sub (fun i => Y i ω), hz, sub_zero, opinion, add_sub_cancel_left,
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr h.pos).ne']

variable [IsProbabilityMeasure μ]

theorem SignRow.mean_opinion (h : SignRow μ ℱ S Y s x c) (j : ℕ) :
    ∫ ω, opinion s x (Y j ω) ∂μ = x := by
  unfold opinion
  rw [integral_add (integrable_const _) (((h.controlled.process.memLp j 2).integrable
    one_le_two).div_const _), integral_const, probReal_univ, one_smul,
    integral_div, h.integral_zero, zero_div, add_zero]

theorem SignRow.feedback_energy (h : SignRow μ ℱ S Y s x c) (j : ℕ) :
    s * (∫ ω, (opinion s x (Y j ω) - x) ^ 2 ∂μ) =
      ∑ i ∈ range j, ∫ ω, slope c (remaining s i) (S i ω) ^ 2 *
        (S (i+1) ω - S i ω) ^ 2 ∂μ := by
  let e (i : ℕ) := ∫ ω, Y i ω ^ 2 ∂μ
  have hz : e 0 = 0 :=
    integral_eq_zero_of_ae (h.tracked_start.mono fun ω hω => by simp [hω])
  have hi (i : ℕ) : (∫ ω, slope c (remaining s i) (S i ω) ^ 2 *
      (S (i+1) ω - S i ω) ^ 2 ∂μ) = e (i+1) - e i := by
    have ht := h.controlled.process.second_moment_succ i
    simp only [Real.norm_eq_abs, sq_abs] at ht
    unfold e
    rw [ht, add_sub_cancel_left]
    apply integral_congr_ae
    filter_upwards [h.update i] with ω hu
    rw [hu, mul_pow]
  simp_rw [hi]
  rw [sum_range_sub, hz, sub_zero, ← integral_const_mul]
  unfold e
  apply integral_congr_ae
  filter_upwards with ω
  rw [opinion, add_sub_cancel_left, div_pow, Real.sq_sqrt h.pos.le,
    mul_div_cancel₀ _ h.pos.ne']

end CovarianceLoss.GaussianInterval.Clipped
