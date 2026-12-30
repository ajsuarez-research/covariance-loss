import CovarianceLoss.SpectralCollapse.StepSchedules










namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

universe u

namespace StepWeights

variable {E : Type u} [MeasurableSpace E] (Q₀ P : Measure E) [IsProbabilityMeasure Q₀]
  [IsProbabilityMeasure P] {f : E → ℝ} {B : ℝ} {w : StepWeights} {a g : ℝ}

theorem ratio_eq (n : ℕ) (hn : 0 < n) :
    n * w.tailFactor n / (n * w.sampleFactor n) = w.tailFactor n / w.sampleFactor n :=
  mul_div_mul_left _ _ (by exact_mod_cast hn.ne')

section Sparse

variable {u : ℕ → ℝ}



theorem sparse_coverage (ha : 0 < a) (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1)
    (hu : Tendsto (fun n : ℕ => (∑ i ∈ range n, u i) / n) atTop (𝓝 0)) (hf : Measurable f)
    (hB : ∀ z, |f z| ≤ B) (hσ : 0 < featureVariance P f) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (ofRefresh ha.le u h0 h1).coverage Q₀ P f α n) atTop (𝓝 (1 - α)) := by
  have h2 : Tendsto (fun n => (ofRefresh ha.le u h0 h1).tailFactor n /
      (ofRefresh ha.le u h0 h1).sampleFactor n) atTop (𝓝 1) := by
    have h3 := (tendsto_mul_tailFactor_one ha.le h0 h1 hu).div
      (tendsto_mul_sampleFactor_one ha.le h0 h1 ha hu) one_ne_zero
    rw [div_one] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact ratio_eq n hn
  have h3 := tendsto_coverage_of_ratio _ Q₀ P (sparse_isRegular ha h0 h1 hu)
    (sparse_isSamplingRegular ha h0 h1 hu) hf hB hσ hα h2
  rw [Real.sqrt_one, mul_one, stdCDF_normalQuantile (by linarith [hα.2]) (by linarith [hα.1])] at h3
  convert h3 using 2
  ring



theorem freeze_coverage (ha : 0 < a) (hf : Measurable f) (hB : ∀ z, |f z| ≤ B)
    (hσ : 0 < featureVariance P f) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => (ofRefresh ha.le freeze freeze_nonneg freeze_le_one).coverage Q₀ P f α n)
      atTop (𝓝 (1 - α)) :=
  sparse_coverage Q₀ P ha freeze_nonneg freeze_le_one tendsto_freezeCount_div hf hB hσ hα

end Sparse

section Gain

theorem tendsto_gain_ratio (ha : 0 < a) (hg : 1 / 2 < g) (hw : ∀ i, w i = g / (a + i + 1)) :
    Tendsto (fun n => w.tailFactor n / w.sampleFactor n) atTop (𝓝 (2 * g - 1)) := by
  have h1 : 0 < 2 * g - 1 := by linarith
  have h2 : 0 < g := by linarith
  have h3 := (tendsto_mul_tailFactor_gain ha.le hw).div (tendsto_mul_sampleFactor_gain ha hg hw)
    (div_pos (pow_pos h2 2) h1).ne'
  rw [div_div_cancel₀ (pow_pos h2 2).ne'] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact ratio_eq n hn



theorem gain_coverage (ha : 0 < a) (hg : 1 / 2 < g) (hw : ∀ i, w i = g / (a + i + 1))
    (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) (hσ : 0 < featureVariance P f) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => w.coverage Q₀ P f α n) atTop
      (𝓝 (2 * stdCDF (normalQuantile (1 - α / 2) * √(2 * g - 1)) - 1)) :=
  w.tendsto_coverage_of_ratio Q₀ P (gain_isRegular ha.le (by linarith) hw)
    (gain_isSamplingRegular ha hg hw) hf hB hσ hα (tendsto_gain_ratio ha hg hw)



theorem gain_sampling_limit (ha : 0 < a) (hg : 1 / 2 < g) (hw : ∀ i, w i = g / (a + i + 1))
    (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) {τ v : ℝ≥0} (hτ : (τ : ℝ) = g ^ 2 / (2 * g - 1))
    (hv : (v : ℝ) = featureVariance P f)
    [hi : ∀ n : ℕ, IsProbabilityMeasure (w.rescaledLaw Q₀ P √n f n)] :
    Tendsto (fun n : ℕ => (w.rescaledLaw Q₀ P √n f n).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 (τ * v)).toProbabilityMeasure) := by
  have h0 : 0 < g := by linarith
  set ρ := min g 1 with hρ
  have hρ1 : 1 / 2 < ρ := lt_min hg (by norm_num)
  refine tendsto_rescaledLaw Q₀ P (r := fun n : ℕ => √n)
    (m := fun n => 2 * g * (a + n + 1) ^ (-ρ)) (fun n => Real.sqrt_nonneg _)
    (gain_drawWeight_le ha.le h0.le hw (by linarith) (min_le_right _ _) (min_le_left _ _)) ?_
    (tendsto_sqrt_mul_biasFactor ha.le hg hw) ?_ hf hB hv
  · have h1 := (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_mul_rpow_neg ha.le (r := 2 * ρ) (by linarith))
    rw [Real.sqrt_zero] at h1
    have h2 := h1.const_mul (2 * g)
    rw [mul_zero] at h2
    refine h2.congr fun n => ?_
    have h3 : (0 : ℝ) < a + n + 1 := by positivity
    have h4 : (a + n + 1 : ℝ) ^ (-(2 * ρ)) = ((a + n + 1) ^ (-ρ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h3.le]
      congr 1
      push_cast
      ring
    rw [Function.comp_apply, h4, Real.sqrt_mul n.cast_nonneg, Real.sqrt_sq (by positivity)]
    ring
  · rw [hτ]
    exact (tendsto_mul_sampleFactor_gain ha hg hw).congr fun n => by
      rw [Real.sq_sqrt n.cast_nonneg]

 
theorem gain_second_moment (ha : 0 < a) (hg : 1 / 2 < g) (hw : ∀ i, w i = g / (a + i + 1))
    (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) :
    Tendsto (fun n : ℕ => n * ∫ ω, (w.sampleMean Q₀ f n ω - ∫ y, f y ∂P) ^ 2
      ∂(Measure.infinitePi fun _ : ℕ => P)) atTop
        (𝓝 (g ^ 2 / (2 * g - 1) * featureVariance P f)) := by
  have hi : MemLp f 2 P := memLp_of_bound hf hB
  have h0 : Integrable f Q₀ := (memLp_of_bound hf hB).integrable one_le_two
  have h1 := ((tendsto_sqrt_mul_biasFactor ha.le hg hw).pow 2).mul_const
    (‖∫ z, f z ∂Q₀ - ∫ y, f y ∂P‖ ^ 2)
  have h2 := h1.add ((tendsto_mul_sampleFactor_gain ha hg hw).mul_const (featureVariance P f))
  rw [zero_pow two_ne_zero, zero_mul, zero_add] at h2
  refine h2.congr fun n => ?_
  have h3 := w.integral_sampleMean_sub_sq Q₀ P hf.stronglyMeasurable h0 hi n
  simp only [Real.norm_eq_abs, sq_abs] at h3 ⊢
  rw [h3, mul_pow, Real.sq_sqrt n.cast_nonneg]
  ring

end Gain

section Critical

theorem tendsto_critical_ratio_zero (ha : 0 < a) (hw : ∀ i, w i = 1 / 2 / (a + i + 1)) :
    Tendsto (fun n => w.tailFactor n / w.sampleFactor n) atTop (𝓝 0) := by
  have h1 := (tendsto_critical_ratio ha hw).div_atTop tendsto_log_natCast
  refine h1.congr' ?_
  filter_upwards [tendsto_log_natCast.eventually_gt_atTop 0] with n hn
  exact mul_div_cancel_right₀ _ hn.ne'



theorem critical_coverage (ha : 0 < a) (hw : ∀ i, w i = 1 / 2 / (a + i + 1)) (hf : Measurable f)
    (hB : ∀ z, |f z| ≤ B) (hσ : 0 < featureVariance P f) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n => w.coverage Q₀ P f α n - w.benchmark α n) atTop (𝓝 0) ∧
      Tendsto (fun n => w.coverage Q₀ P f α n) atTop (𝓝 0) := by
  have hr := gain_isRegular ha.le (by norm_num) hw
  have hs := critical_isSamplingRegular ha hw
  refine ⟨w.tendsto_coverage_sub_benchmark Q₀ P hr hs hf hB hσ hα, ?_⟩
  have h1 := w.tendsto_coverage_of_ratio Q₀ P hr hs hf hB hσ hα (tendsto_critical_ratio_zero ha hw)
  rw [Real.sqrt_zero, mul_zero, stdCDF_zero] at h1
  convert h1 using 2
  norm_num



theorem critical_sampling_limit (ha : 0 < a) (hw : ∀ i, w i = 1 / 2 / (a + i + 1))
    (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) {τ v : ℝ≥0} (hτ : (τ : ℝ) = 1 / 4)
    (hv : (v : ℝ) = featureVariance P f)
    [hi : ∀ n : ℕ, IsProbabilityMeasure (w.rescaledLaw Q₀ P √(n / Real.log n) f n)] :
    Tendsto (fun n : ℕ => (w.rescaledLaw Q₀ P √(n / Real.log n) f n).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 (τ * v)).toProbabilityMeasure) := by
  have hlog : Tendsto (fun n : ℕ => √((Real.log n)⁻¹)) atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_inv_atTop_zero.comp tendsto_log_natCast)
    rwa [Real.sqrt_zero] at h1
  have hle (C : ℝ) (hC : 0 ≤ C) : Tendsto (fun n : ℕ => √(n / Real.log n) *
      (C * (a + n + 1) ^ (-(1 / 2 : ℝ)))) atTop (𝓝 0) := by
    have h1 := hlog.const_mul C
    rw [mul_zero] at h1
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) h1
    have h2 : (0 : ℝ) < a + n + 1 := by positivity
    have h3 : (a + n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) = √((a + n + 1)⁻¹) := by
      rw [Real.sqrt_eq_rpow, Real.inv_rpow h2.le, Real.rpow_neg h2.le]
    rw [h3, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [← Real.sqrt_mul (div_nonneg n.cast_nonneg (Real.log_natCast_nonneg n))]
    refine Real.sqrt_le_sqrt ?_
    rw [div_eq_mul_inv, mul_right_comm]
    refine mul_le_of_le_one_left (inv_nonneg.2 (Real.log_natCast_nonneg n)) ?_
    rw [← div_eq_mul_inv, div_le_one h2]
    linarith
  refine tendsto_rescaledLaw Q₀ P (r := fun n : ℕ => √(n / Real.log n))
    (m := fun n => 2 * (1 / 2) * (a + n + 1) ^ (-(1 / 2 : ℝ))) (fun n => Real.sqrt_nonneg _)
    (gain_drawWeight_le ha.le (by norm_num) hw (by norm_num) (by norm_num) le_rfl)
    (hle _ (by norm_num)) ?_ ?_ hf hB hv
  · refine squeeze_zero (fun n => mul_nonneg (Real.sqrt_nonneg _) (w.biasFactor_mem n).1)
      (fun n => mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      (hle ((a + 1) ^ (1 / 2 : ℝ)) (by positivity))
    refine (biasFactor_le_rpow ha.le (by norm_num) hw n).trans (le_of_eq ?_)
    rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity),
      div_eq_mul_inv]
  · rw [hτ]
    refine (tendsto_critical_sampleFactor ha hw).congr fun n => ?_
    rw [Real.sq_sqrt (div_nonneg n.cast_nonneg (Real.log_natCast_nonneg n))]
    ring

end Critical

end StepWeights

end CovarianceLoss.SpectralCollapse
