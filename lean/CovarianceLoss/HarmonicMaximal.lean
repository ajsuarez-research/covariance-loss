import CovarianceLoss.SpectralCollapse.MaximalNorm
import CovarianceLoss.SpectralCollapse.RadiusMoment
import CovarianceLoss.GaussianInterval.HarmonicLimit

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace CovarianceLoss.GaussianInterval.HarmonicPath

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {X Y D : ℕ → Ω → ℝ} {s B c w : ℝ}

theorem integral_sq_mean_step_le (h : HarmonicPath μ ℱ X Y D s B c w) (j : ℕ) :
    (∫ ω, (X (j + 1) ω - X j ω) ^ 2 ∂μ) ≤ B ^ 2 * ((s + j + 1) ^ 2)⁻¹ := by
  have he : (∫ _ : Ω, B ^ 2 * ((s + j + 1) ^ 2)⁻¹ ∂μ) =
      B ^ 2 * ((s + j + 1) ^ 2)⁻¹ := by simp
  rw [← integral_condExp (ℱ.le j), ← he]
  refine integral_mono_ae integrable_condExp (integrable_const _) ?_
  filter_upwards [h.variance j, h.square_bound j, h.loss_nonneg j] with ω hω hy hd
  rw [hω, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (X j ω)]) (by positivity)

theorem integral_sq_mean_le_gains (h : HarmonicPath μ ℱ X Y D s B c w) (K : ℕ) :
    (∫ ω, (X K ω - c) ^ 2 ∂μ) ≤ B ^ 2 * ∑ j ∈ range K, ((s + j + 1) ^ 2)⁻¹ := by
  induction K with
  | zero =>
    have he : (fun ω ↦ (X 0 ω - c) ^ 2) =ᵐ[μ] 0 := by
      filter_upwards [h.mean_start] with ω hω
      simp [hω]
    rw [integral_eq_zero_of_ae he]
    simp
  | succ K ih =>
    have hs := h.meanMartingale.second_moment_succ K
    simp only [sub_sub_sub_cancel_right, Real.norm_eq_abs, sq_abs] at hs
    rw [hs, sum_range_succ, mul_add]
    exact add_le_add ih (h.integral_sq_mean_step_le K)

theorem lintegral_iSup_mean_sq_le (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s) :
    let g := ∑' j : ℕ, ((s + j + 1) ^ 2)⁻¹
    (∫⁻ ω, ⨆ j, ENNReal.ofReal ((X j ω - c) ^ 2) ∂μ) ≤ ENNReal.ofReal (4 * B ^ 2 * g) ∧
      4 * B ^ 2 * g ≤ 4 * B ^ 2 / s := by
  intro g
  obtain ⟨hg, _, hu⟩ := SpectralCollapse.tsum_inv_sq_bounds hs
  refine ⟨?_, by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hu (by positivity)⟩
  have hM := h.meanMartingale.lintegral_iSup_norm_sq_le_of_moment_le
    (C := B ^ 2 * g) (fun K => by
      simpa only [Real.norm_eq_abs, sq_abs] using (h.integral_sq_mean_le_gains K).trans
        (mul_le_mul_of_nonneg_left (hg.sum_le_tsum _ (fun j _ => by positivity)) (sq_nonneg _)))
  simpa only [Real.norm_eq_abs, sq_abs, mul_assoc] using hM

end CovarianceLoss.GaussianInterval.HarmonicPath
