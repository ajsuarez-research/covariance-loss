import CovarianceLoss.GaussianLocationCoverage
import CovarianceLoss.GaussianInterval.HarmonicPath
import CovarianceLoss.HorizonNumbers

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal Real

namespace CovarianceLoss.GaussianInterval.GaussianLocation

variable {n k : ℕ → ℕ} {r : ℝ}

theorem time_limit (hn : Tendsto n atTop atTop) (hr : 0 < r)
    (hk : Tendsto (fun i ↦ ((n i : ℝ) + k i) / n i) atTop (𝓝 r)) :
    Tendsto (fun i ↦ (n i : ℝ) * time (n i) (k i)) atTop (𝓝 (1 - r⁻¹)) := by
  have h := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hn).const_div_atTop 1
  have h₁ : Tendsto (fun i ↦ (n i : ℝ) / (n i + 1)) atTop (𝓝 1) := by
    have ht := ((tendsto_const_nhds (x := (1 : ℝ))).add h).inv₀ (by simp)
    rw [add_zero, inv_one] at ht
    refine ht.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    change (1 + 1 / (n i : ℝ))⁻¹ = _
    field_simp
  have h₂ : Tendsto (fun i ↦ (n i : ℝ) / (n i + (k i : ℝ) + 1)) atTop (𝓝 r⁻¹) := by
    have ht := hk.add h
    rw [add_zero] at ht
    refine (ht.inv₀ hr.ne').congr fun i ↦ ?_
    change (((n i : ℝ) + k i) / n i + 1 / n i)⁻¹ = _
    rw [← add_div, inv_div]
  have h₃ : Tendsto (fun i ↦ (n i : ℝ) / (n i + (k i : ℝ))) atTop (𝓝 r⁻¹) :=
    (hk.inv₀ hr.ne').congr fun _ ↦ inv_div _ _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (h₁.sub h₂) ((tendsto_const_nhds (x := (1 : ℝ))).sub h₃) ?_ ?_
  · filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    rw [time_real, div_eq_mul_inv, div_eq_mul_inv, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (le_sum_inv_sq (by positivity) _) (Nat.cast_nonneg _)
  · filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    have hx : (n i : ℝ) ≠ 0 := by positivity
    simpa only [time_real, mul_sub, mul_inv_cancel₀ hx, div_eq_mul_inv] using
      mul_le_mul_of_nonneg_left (sum_inv_sq_le (s := n i) (by positivity) (k i))
        (Nat.cast_nonneg (α := ℝ) (n i))

theorem coverage_limit (hn : Tendsto n atTop atTop) (hr : 1 < r)
    (hk : Tendsto (fun i ↦ ((n i : ℝ) + k i) / n i) atTop (𝓝 r))
    (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun i ↦ coverage (n i) (k i) μ v α)
      atTop (𝓝 (2 * stdCDF (normalQuantile (1 - α / 2) * √(1 - r⁻¹)) - 1)) := by
  have h := (time_limit hn (zero_lt_one.trans hr) hk).sqrt.const_mul (normalQuantile (1 - α / 2))
  refine (((continuous_stdCDF.continuousAt.tendsto.comp h).const_mul 2).sub_const 1).congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0), hk.eventually (lt_mem_nhds hr)]
    with i hi hki
  have hj : 0 < k i := by
    by_contra! hh
    have hn' : (n i : ℝ) ≠ 0 := by positivity
    simp [Nat.eq_zero_of_le_zero hh, div_self hn'] at hki
  exact (coverage_eq hi hj μ hv hα).symm

theorem doubling_coverage (hn : Tendsto n atTop atTop)
    (hk : Tendsto (fun i ↦ ((n i : ℝ) + k i) / n i) atTop (𝓝 2))
    (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    ∃ p ∈ Ioo (0.83415 : ℝ) 0.83425,
      Tendsto (fun i ↦ coverage (n i) (k i) μ v 0.05) atTop (𝓝 p) :=
  ⟨_, HarmonicRule.raw_horizon_coverage_95,
    coverage_limit hn (by norm_num : (1 : ℝ) < 2) hk μ hv (by norm_num)⟩

end CovarianceLoss.GaussianInterval.GaussianLocation
