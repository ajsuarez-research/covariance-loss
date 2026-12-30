import CovarianceLoss.SpectralCollapse.BenchmarkNumbers

open Set
open scoped Real

namespace CovarianceLoss.GaussianInterval.HarmonicRule

theorem raw_horizon_coverage_95 :
    2 * stdCDF (normalQuantile (1 - 0.05 / 2) * √(1 - (2 : ℝ)⁻¹)) - 1 ∈
      Ioo (0.83415 : ℝ) 0.83425 := by
  have h := CovarianceLoss.SpectralCollapse.StepWeights.three_quarters_limit
  rw [abs_lt] at h
  rw [show (1 - 0.05 / 2 : ℝ) = 1 - 1 / 20 / 2 by norm_num,
    show (1 - (2 : ℝ)⁻¹) = 2 * (3 / 4) - 1 by norm_num]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

end CovarianceLoss.GaussianInterval.HarmonicRule
