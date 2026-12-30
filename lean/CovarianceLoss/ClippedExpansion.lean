import CovarianceLoss.ClippedSeries

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}
  {S Y v A : ℕ → Ω → ℝ} {a g w : ℕ → ℝ} {b c s x G : ℝ}

noncomputable def taylorError (c s : ℝ) (S : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  heat c (remaining s (i+1)) (S (i+1) ω) - heat c (remaining s i) (S i ω) -
    slope c (remaining s i) (S i ω) * (S (i+1) ω - S i ω) -
    curvature c (remaining s i) (S i ω) * ((S (i+1) ω - S i ω) ^ 2 - duration s i) / 2

noncomputable def driftSum (s x c : ℝ) (S Y : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ range j, (duration s i - bracket s x Y i ω) * halfCurvature c (remaining s) S i ω

theorem SignRow.expansion (h : SignRow μ ℱ S Y s x c) (j : ℕ) :
    ∀ᵐ ω ∂μ, Y j ω - heat c (remaining s j) (S j ω) =
      -transform S (bracket s x Y) (halfCurvature c (remaining s) S) j ω +
      driftSum s x c S Y j ω - ∑ i ∈ range j, taylorError c s S i ω := by
  induction j with
  | zero =>
    filter_upwards [h.start, h.tracked_start] with ω hs hy
    simp [hs, hy, transform, driftSum, heat_zero]
  | succ i ih =>
    filter_upwards [ih, h.update i] with ω h₀ hu
    have ht := transform_step S (bracket s x Y) (halfCurvature c (remaining s) S) i ω
    rw [driftSum, sum_range_succ, sum_range_succ, taylorError]
    rw [driftSum] at h₀
    rw [halfCurvature] at ht ⊢
    linarith only [ht, hu, h₀]

theorem SignRow.driftSum_le (h : SignRow μ ℱ S Y s x c) {ε : ℝ} (he : 0 < ε)
    (j : ℕ) (hj : ε ≤ remaining s j) :
    ∀ᵐ ω ∂μ, |driftSum s x c S Y j ω| ≤
      (∑' i, (duration s i - bracket s x Y i ω)) * (1 / √ε / 2) := by
  filter_upwards [h.summable_bracket, ae_all_iff.2 h.clock.ceiling] with ω hs hb
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (hs.2.2.sum_le_tsum (range j) (fun i _ => sub_nonneg.mpr (hb i))) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hb i)), halfCurvature, abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by norm_num))
    (sub_nonneg.mpr (hb i))
  exact (abs_curvature_le c (h.clock.positive i) _).trans
    (one_div_le_one_div_of_le (Real.sqrt_pos.mpr he)
      (Real.sqrt_le_sqrt (hj.trans (h.clock.antitone (mem_range.mp hi).le))))

end CovarianceLoss.GaussianInterval.Clipped
