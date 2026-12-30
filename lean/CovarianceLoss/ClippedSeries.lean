import CovarianceLoss.ClippedHarmonic

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  {S Y v A : ℕ → Ω → ℝ} {a g w : ℕ → ℝ} {b c s x G : ℝ}

theorem remaining_tendsto_zero (s : ℝ) :
    Tendsto (remaining s) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ s tendsto_natCast_atTop_atTop)

theorem SignRow.sum_duration (h : SignRow μ ℱ S Y s x c) : HasSum (duration s) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => (duration_mem h.pos i).1)]
  simp_rw [h.clock.sum_gain]
  simpa only [sub_zero] using (remaining_tendsto_zero s).const_sub 1

theorem SignRow.summable_bracket (h : SignRow μ ℱ S Y s x c) :
    ∀ᵐ ω ∂μ, Summable (fun i => bracket s x Y i ω) ∧
      (∑' i, bracket s x Y i ω) ≤ 1 ∧
      Summable (fun i => duration s i - bracket s x Y i ω) := by
  filter_upwards [ae_all_iff.2 (fun i =>
    (h.clock.row (i+1)).variance_nonneg (Nat.lt_succ_self i)), ae_all_iff.2 h.clock.ceiling]
    with ω hp hle
  have hs := Summable.of_nonneg_of_le hp hle h.sum_duration.summable
  exact ⟨hs, (hs.tsum_le_tsum hle h.sum_duration.summable).trans_eq h.sum_duration.tsum_eq,
    h.sum_duration.summable.sub hs⟩

variable [IsProbabilityMeasure μ]

theorem SignRow.total_shortfall (h : SignRow μ ℱ S Y s x c) :
    Integrable (fun ω => ∑' i, (duration s i - bracket s x Y i ω)) μ ∧
    (∫ ω, ∑' i, (duration s i - bracket s x Y i ω) ∂μ) ∈ Set.Icc 0 (1 / s + x ^ 2) := by
  let F (i : ℕ) (ω : Ω) := duration s i - bracket s x Y i ω
  have hi (i : ℕ) : Integrable (F i) μ :=
    (integrable_const _).sub ((h.clock.row (i+1)).integrable_variance (Nat.lt_succ_self i))
  have hp (i : ℕ) (ω : Ω) : 0 ≤ F i ω := by
    have hs := h.pos
    unfold F
    rw [duration_sub_bracket hs]
    unfold scaleSq
    positivity
  have hsum := h.sum_duration.mul_right (1/s + x ^ 2)
  have hj : Summable fun i => ∫ ω, F i ω ∂μ :=
    Summable.of_nonneg_of_le (fun i => integral_nonneg (hp i)) h.step_shortfall hsum.summable
  have hn : Summable fun i => ∫ ω, ‖F i ω‖ ∂μ := by
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hp _ _)]
    exact hj
  refine ⟨?_, ?_⟩
  · refine (integrable_const (1:ℝ)).mono' (AEStronglyMeasurable.tsum (f := F)
      fun i => (hi i).aestronglyMeasurable) ?_
    filter_upwards [h.summable_bracket, ae_all_iff.2 (fun i =>
      (h.clock.row (i+1)).variance_nonneg (Nat.lt_succ_self i))] with ω hz hpos
    change ‖∑' i, F i ω‖ ≤ (1:ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun i => hp i ω)]
    exact (hz.2.2.tsum_le_tsum (fun i => sub_le_self _ (hpos i))
      h.sum_duration.summable).trans_eq h.sum_duration.tsum_eq
  · change (∫ ω, ∑' i, F i ω ∂μ) ∈ _
    rw [← integral_tsum_of_summable_integral_norm hi hn]
    refine ⟨tsum_nonneg fun i => integral_nonneg (hp i), ?_⟩
    exact (hj.tsum_le_tsum h.step_shortfall hsum.summable).trans_eq
      (hsum.tsum_eq.trans (one_mul _))

end CovarianceLoss.GaussianInterval.Clipped
