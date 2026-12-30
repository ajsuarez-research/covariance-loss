import CovarianceLoss.Intervention.GridExample
import CovarianceLoss.Intervention.PanelRange













namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped Topology

variable {γ : ℝ}

theorem abs_sin_sub_sin_le (y z : ℝ) : ‖Real.sin z - Real.sin y‖ ≤ 1 * |z - y| :=
  abs_sub_le_of_deriv_le Real.contDiff_sin abs_deriv_sin_le y z

 
theorem tendsto_panelRMS (hγ : 1 / 4 < γ) (hγ' : 0 ≤ γ) :
    Tendsto (fun n => √(panelMeanSquare hγ' n)) atTop (𝓝 0) := by
  have hp := powerLaw_powerSchedule hγ'
  have h1 := (refining_grid_calibration_of_smooth_ratio (Φ := Real.sin) (B := 1) (L := 1)
    (a := 2) two_pos volume_ac_gaussian (monotone_powerSchedule hγ') Real.abs_sin_le_one
    abs_sin_sub_sin_le (hp.tendsto_cellWidth (by linarith)) (hp.tendsto_sum_cellWidth_sq hγ)
    smoothRatio_gaussian.contDiff smoothRatio_gaussian.law smoothRatio_gaussian.integrable).2.2.1
  have h2 : Tendsto (panelMeanSquare hγ') atTop (𝓝 0) := by
    refine h1.congr fun n => ?_
    rw [panelMeanSquare]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [smul_eq_mul, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    rfl
  simpa using h2.sqrt

theorem tendsto_panelRMS_three_quarters :
    Tendsto (fun n => √(panelMeanSquare (γ := 3 / 4) (by norm_num) n)) atTop (𝓝 0) :=
  tendsto_panelRMS (by norm_num) _

theorem tendsto_panelRMS_one_third :
    Tendsto (fun n => √(panelMeanSquare (γ := 1 / 3) (by norm_num) n)) atTop (𝓝 0) :=
  tendsto_panelRMS (by norm_num) _

 
theorem variance_level_le (j : ℕ) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 2) :
    Var[fun y => smoothedSin j y - Real.sin y - ε * Real.sin y; gaussianReal (1 / 2) 1] ≤ 16 := by
  have h2 := variance_le_sq_of_bounded (μ := gaussianReal (1 / 2) 1) (a := -4) (b := 4)
    (X := fun y => smoothedSin j y - Real.sin y - ε * Real.sin y) (ae_of_all _ fun y => ?_)
    (((measurable_smoothedSin j).sub Real.measurable_sin).sub
      (Real.measurable_sin.const_mul ε)).aemeasurable
  · exact h2.trans (by norm_num)
  · refine abs_le.1 ((abs_sub _ _).trans ?_)
    have h3 := abs_sub (smoothedSin j y) (Real.sin y)
    have h4 := abs_smoothedSin_le j y
    have h5 := Real.abs_sin_le_one y
    rw [abs_mul, abs_of_nonneg h0]
    have h6 := mul_le_mul h1 h5 (abs_nonneg _) zero_le_two
    linarith



theorem panelMeanSquare_bounds (hγ : 0 ≤ γ) {n : ℕ} (hn : 0 < n) {d : ℝ}
    (hd : d = √n / (2 + n) * ∑ i ∈ range n, levelDrift (powerSchedule γ i)) (h5 : 5 ≤ |d|) :
    (|d| / 2) ^ 2 ≤ panelMeanSquare hγ n ∧ panelMeanSquare hγ n ≤ (2 * |d|) ^ 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hsn := Real.sq_sqrt hn0.le
  set s : ℝ := √n / (2 + n) with hs
  have hs0 : 0 ≤ s := by positivity
  have hs2 : s ^ 2 = n / (2 + n) ^ 2 := by rw [hs, div_pow, hsn]
  have hs1 : s ≤ 1 / 2 := by
    rw [hs, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (√(n : ℝ) - 1)]
  have hs3 : s ^ 2 * n ≤ 1 := by
    rw [hs2, div_mul_eq_mul_div, div_le_one (by positivity)]
    nlinarith
  set F := ∫ y, Real.sin y ∂(gaussianReal (1 / 2) 1) with hF
  have hF1 : |F| ≤ 1 := by
    have h := norm_integral_le_of_norm_le_const (μ := gaussianReal (1 / 2) 1) (f := Real.sin)
      (C := 1) (ae_of_all _ Real.abs_sin_le_one)
    rwa [probReal_univ, mul_one] at h
  set V := ∑ i ∈ range n, Var[fun y => smoothedSin (powerSchedule γ i) y - Real.sin y -
    2 / n * Real.sin y; gaussianReal (1 / 2) 1] with hV
  have hV0 : 0 ≤ V := sum_nonneg fun i _ => variance_nonneg _ _
  have hV1 : V ≤ n * 16 := by
    refine (sum_le_sum fun i _ => variance_level_le (powerSchedule γ i) (by positivity) ?_).trans ?_
    · rw [div_le_iff₀ hn0]
      linarith
    · rw [sum_const, card_range, nsmul_eq_mul]
  have h1 : panelMeanSquare hγ n = (d - s * (2 * F)) ^ 2 + s ^ 2 * V := by
    rw [panelMeanSquare_eq_sum hγ hn, ← hs2, hd]
    ring
  have h2 : |s * (2 * F)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hs0, abs_mul, abs_two]
    have := mul_le_mul hs1 (by linarith : 2 * |F| ≤ 2) (by positivity) (by norm_num)
    linarith
  have h3 : |d| - 1 ≤ |d - s * (2 * F)| := by
    have := abs_sub_abs_le_abs_sub d (s * (2 * F))
    linarith
  have h4 : |d - s * (2 * F)| ≤ |d| + 1 := (abs_sub _ _).trans (by linarith)
  have h6 : s ^ 2 * V ≤ 16 := by
    have := mul_le_mul_of_nonneg_left hV1 (sq_nonneg s)
    linarith
  have h7 : 0 ≤ s ^ 2 * V := by positivity
  rw [h1]
  constructor
  · rw [← sq_abs (d - s * (2 * F))]
    have := pow_le_pow_left₀ (by linarith : 0 ≤ |d| / 2) (by linarith : |d| / 2 ≤ |d| - 1) 2
    have := pow_le_pow_left₀ (by linarith : 0 ≤ |d| - 1) h3 2
    linarith
  · rw [← sq_abs (d - s * (2 * F))]
    have := pow_le_pow_left₀ (abs_nonneg _) h4 2
    nlinarith

 
theorem exists_panelRMS_bounds (h0 : 0 < γ) (h4 : γ < 1 / 4) :
    ∃ A₁ A₂ : ℝ, 0 < A₁ ∧ 0 < A₂ ∧ ∀ᶠ n : ℕ in atTop,
      A₁ * (n : ℝ) ^ (1 / 2 - 2 * γ) ≤ √(panelMeanSquare h0.le n) ∧
        √(panelMeanSquare h0.le n) ≤ A₂ * (n : ℝ) ^ (1 / 2 - 2 * γ) := by
  obtain ⟨A₁, A₂, hA1, hA2, h1⟩ := exists_gaussian_drift_bounds (a := 2)
    (monotone_powerSchedule h0.le) (powerLaw_powerSchedule h0.le) one_pos h0 h4.le
  have h2 : Tendsto (fun n : ℕ => A₁ * (n : ℝ) ^ (1 / 2 - 2 * γ)) atTop atTop :=
    ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop).const_mul_atTop hA1
  refine ⟨A₁ / 2, 2 * A₂, by positivity, by positivity, ?_⟩
  filter_upwards [h1, h2.eventually_ge_atTop 5, eventually_gt_atTop 0] with n hn h5 hn0
  set d := meanDrift (gaussianReal (1 / 2) 1)
    (dyadicGrid smoothRatio_gaussian.volume_ac (monotone_powerSchedule h0.le)).kernel Real.sin 2 n
    with hd
  have hneg : d < 0 := by linarith [hn.2]
  have habs : |d| = -d := abs_of_neg hneg
  obtain ⟨h6, h7⟩ := panelMeanSquare_bounds h0.le hn0 (d := d) rfl (by rw [habs]; linarith [hn.2])
  constructor
  · refine Real.le_sqrt_of_sq_le (le_trans ?_ h6)
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [habs]
    linarith [hn.2]
  · refine Real.sqrt_le_iff.2 ⟨by positivity, h7.trans ?_⟩
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [habs]
    linarith [hn.1]

 
theorem exists_panelRMS_bounds_fifth :
    ∃ A₁ A₂ : ℝ, 0 < A₁ ∧ 0 < A₂ ∧ ∀ᶠ n : ℕ in atTop,
      A₁ * (n : ℝ) ^ (1 / 10 : ℝ) ≤ √(panelMeanSquare fifth_nonneg n) ∧
        √(panelMeanSquare fifth_nonneg n) ≤ A₂ * (n : ℝ) ^ (1 / 10 : ℝ) := by
  have h := exists_panelRMS_bounds (γ := 1 / 5) (by norm_num) (by norm_num)
  rwa [show (1 / 2 - 2 * (1 / 5) : ℝ) = 1 / 10 by norm_num] at h

end CovarianceLoss.Intervention
