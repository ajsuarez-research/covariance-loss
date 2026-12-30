import CovarianceLoss.ClippedCLT

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

variable {c : ℝ}

theorem sub_clip_sq (hc : 0 ≤ c) (x : ℝ) :
    x ^ 2 - clip c x ^ 2 = max (x ^ 2 - c ^ 2) 0 := by
  rw [clip]
  rcases le_total x (-c) with h | h
  · rw [min_eq_left (by linarith : x ≤ c), max_eq_left h, neg_sq, max_eq_left]
    nlinarith
  rcases le_total x c with hx | hx
  · rw [min_eq_left hx, max_eq_right h, sub_self, max_eq_right]
    nlinarith
  rw [min_eq_right hx, max_eq_right (neg_le_self hc), max_eq_left]
  nlinarith

theorem integrable_clip_sq (hc : 0 ≤ c) :
    Integrable (fun x => clip c x ^ 2) (gaussianReal 0 1) := by
  refine Integrable.of_bound ((lipschitz_clip c).continuous.pow 2).aestronglyMeasurable
    (c ^ 2) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (clip_mem hc x)) 2

theorem clipped_loss (hc : 0 ≤ c) :
    1 - (∫ x, x ^ 2 ∂(clippedNormal c : Measure ℝ)) =
        (∫ z, max (z ^ 2 - c ^ 2) 0 ∂gaussianReal 0 1) ∧
    0 < (∫ z, max (z ^ 2 - c ^ 2) 0 ∂gaussianReal 0 1) := by
  have hi : Integrable (fun z => z ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have h₁ : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop)] at h
    simpa using h
  have h₂ : Integrable (fun z => max (z ^ 2 - c ^ 2) 0) (gaussianReal 0 1) :=
    (hi.sub (integrable_const _)).pos_part
  constructor
  · rw [clippedNormal, ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure,
      integral_map (lipschitz_clip c).continuous.measurable.aemeasurable (by fun_prop),
      ← h₁, ← integral_sub hi (integrable_clip_sq hc)]
    exact integral_congr_ae (ae_of_all _ (sub_clip_sq hc))
  apply (integral_pos_iff_support_of_nonneg (fun z => le_max_right _ _) h₂).2
  refine lt_of_lt_of_le (gaussianReal_Ioo_pos 0 one_ne_zero (show c < c+1 by linarith))
    (measure_mono ?_)
  intro z hz
  exact (lt_max_of_lt_left (show 0 < z ^ 2 - c ^ 2 by nlinarith [hz.1])).ne'

end CovarianceLoss.GaussianInterval.Clipped
