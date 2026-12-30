import CovarianceLoss.ClippedHeat

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

variable {c w g : ℝ}

theorem backward_call (hw : 0 < w) (hg : 0 ≤ g) (y : ℝ) :
    |callHeat w y - callHeat (w + g) y + heatDensity (w + g) y * g / 2| ≤
      7 * (g ^ 2 / (w * √w)) := by
  have h1 := abs_le.mp (abs_callHeat_add_sub_le hw hg y)
  have h2 := abs_le.mp (abs_callHeat_add_sub_le hw (add_nonneg hg hg) y)
  rw [← add_assoc] at h2
  have h3 := abs_le.mp ((abs_callHeat_add_sub_le (add_pos_of_pos_of_nonneg hw hg) hg y).trans
    (div_le_div_of_nonneg_left (sq_nonneg g) (by positivity)
      (mul_le_mul (le_add_of_nonneg_right hg) (Real.sqrt_le_sqrt (le_add_of_nonneg_right hg))
        (Real.sqrt_nonneg w) (by positivity) : w * √w ≤ (w + g) * √(w + g))))
  simp only [div_eq_mul_inv] at h1 h2 h3 ⊢
  exact abs_le.mpr ⟨by linarith only [h1.2, h2.1, h3.2], by linarith only [h1.1, h2.2, h3.1]⟩

theorem abs_call_heat_step (hw : 0 < w) (hg : 0 ≤ g) (y d : ℝ) :
    |callHeat w (y + d) - callHeat (w + g) y - stdCDF (y / √(w + g)) * d -
      heatDensity (w + g) y * (d ^ 2 - g) / 2| ≤
      1 / w * |d| ^ 3 + 1 / w * |d| * g / 2 + 7 * (g ^ 2 / (w * √w)) := by
  have hv := add_pos_of_pos_of_nonneg hw hg
  have hle := one_div_le_one_div_of_le hw (le_add_of_nonneg_right hg)
  have hs := abs_le.mp ((abs_taylor_two_le (hasDerivAt_callHeat hv)
    (hasDerivAt_stdCDF_div (w + g)) (by positivity) (abs_heatDensity_sub_le hv) y d).trans
      (mul_le_mul_of_nonneg_right hle (by positivity)))
  have hd := abs_heatDensity_sub_le hv (y + d) y
  rw [add_sub_cancel_left] at hd
  have hm := abs_le.mp (hd.trans (mul_le_mul_of_nonneg_right hle (abs_nonneg _)))
  have ht := abs_le.mp (backward_call hw hg (y + d))
  exact abs_le.mpr ⟨by linarith only [hs.1, ht.1, mul_le_mul_of_nonneg_right hm.2 hg],
    by linarith only [hs.2, ht.2, mul_le_mul_of_nonneg_right hm.1 hg]⟩

theorem abs_heat_step (c : ℝ) (hw : 0 < w) (hg : 0 ≤ g) (x d : ℝ) :
    |heat c w (x + d) - heat c (w + g) x - slope c (w + g) x * d -
      curvature c (w + g) x * (d ^ 2 - g) / 2| ≤
      2 * (1 / w * |d| ^ 3 + 1 / w * |d| * g / 2 + 7 * (g ^ 2 / (w * √w))) := by
  have hp := abs_le.mp (abs_call_heat_step hw hg (x + c) d)
  have hm := abs_le.mp (abs_call_heat_step hw hg (x - c) d)
  unfold heat slope curvature
  rw [add_right_comm x d c, show x + d - c = x - c + d by ring]
  exact abs_le.mpr ⟨by linarith only [hp.1, hm.2], by linarith only [hp.2, hm.1]⟩

end CovarianceLoss.GaussianInterval.Clipped
