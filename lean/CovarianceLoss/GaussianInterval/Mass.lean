import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Probability.Window











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Real

 
noncomputable def stdPDF (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

 
noncomputable def stdCDF (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

theorem stdPDF_eq (x : ℝ) : stdPDF x = (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [stdPDF, gaussianPDFReal]

theorem stdPDF_pos (x : ℝ) : 0 < stdPDF x := gaussianPDFReal_pos 0 1 x one_ne_zero

theorem stdPDF_neg (x : ℝ) : stdPDF (-x) = stdPDF x := by simp [stdPDF_eq]

theorem continuous_stdPDF : Continuous stdPDF := by
  have h : stdPDF = fun x => (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) := funext stdPDF_eq
  rw [h]
  fun_prop

private theorem integrable_stdPDF : Integrable stdPDF := integrable_gaussianPDFReal 0 1

 
theorem stdPDF_lt_of_sq_lt {x y : ℝ} (h : x ^ 2 < y ^ 2) : stdPDF y < stdPDF x := by
  rw [stdPDF_eq, stdPDF_eq]
  have hc : (0 : ℝ) < (√(2 * π))⁻¹ := by positivity
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) hc

private theorem stdCDF_eq_integral (x : ℝ) : stdCDF x = ∫ t in Iic x, stdPDF t := by
  rw [stdCDF, cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal]
  · rfl
  · exact integral_nonneg fun t => (stdPDF_pos t).le

private theorem stdCDF_sub_stdCDF (x y : ℝ) : stdCDF y - stdCDF x = ∫ t in x..y, stdPDF t := by
  rw [stdCDF_eq_integral, stdCDF_eq_integral]
  exact intervalIntegral.integral_Iic_sub_Iic integrable_stdPDF.integrableOn
    integrable_stdPDF.integrableOn

 
theorem hasDerivAt_stdCDF (x : ℝ) : HasDerivAt stdCDF (stdPDF x) x := by
  have h := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := x) (f := stdPDF)
    (continuous_stdPDF.intervalIntegrable 0 x)
    (continuous_stdPDF.stronglyMeasurableAtFilter _ _) continuous_stdPDF.continuousAt
  have h2 : stdCDF = fun y => stdCDF 0 + ∫ t in (0 : ℝ)..y, stdPDF t := by
    funext y
    rw [← stdCDF_sub_stdCDF]
    ring
  rw [h2]
  exact h.const_add _

theorem continuous_stdCDF : Continuous stdCDF :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_stdCDF x).continuousAt

theorem strictMono_stdCDF : StrictMono stdCDF :=
  strictMono_of_deriv_pos fun x => by
    rw [(hasDerivAt_stdCDF x).deriv]
    exact stdPDF_pos x

 
private theorem gaussianReal_zero_one_real_Icc {s t : ℝ} (hst : s ≤ t) :
    (gaussianReal 0 1).real (Icc s t) = stdCDF t - stdCDF s := by
  rw [stdCDF_sub_stdCDF, intervalIntegral.integral_of_le hst, ← integral_Icc_eq_integral_Ioc,
    measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal]
  · rfl
  · exact integral_nonneg fun t => (stdPDF_pos t).le

 
theorem stdCDF_neg (x : ℝ) : stdCDF (-x) = 1 - stdCDF x := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y => stdCDF (-y) + stdCDF y) 0 y := fun y => by
    have h : HasDerivAt (fun y => stdCDF (-y) + stdCDF y) (stdPDF (-y) * -1 + stdPDF y) y :=
      ((hasDerivAt_stdCDF (-y)).comp y (hasDerivAt_neg y)).add (hasDerivAt_stdCDF y)
    convert h using 1
    rw [stdPDF_neg]
    ring
  have hconst : ∀ y : ℝ, stdCDF (-y) + stdCDF y = stdCDF (-x) + stdCDF x := fun y =>
    is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) y x
  have hlim : Tendsto (fun y => stdCDF (-y) + stdCDF y) atTop (𝓝 (0 + 1)) :=
    ((tendsto_cdf_atBot (gaussianReal 0 1)).comp tendsto_neg_atTop_atBot).add
      (tendsto_cdf_atTop (gaussianReal 0 1))
  have h1 : stdCDF (-x) + stdCDF x = 0 + 1 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun y => (hconst y).symm) hlim
  linarith

theorem stdCDF_zero : stdCDF 0 = 1 / 2 := by
  have h := stdCDF_neg 0
  rw [neg_zero] at h
  linarith

 
theorem gaussianReal_real_Icc (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal m v).real (Icc a b) = stdCDF ((b - m) / √v) - stdCDF ((a - m) / √v) := by
  have hv' : (0 : ℝ) < √v := Real.sqrt_pos.2 (by exact_mod_cast pos_iff_ne_zero.2 hv)
  have hmap : (gaussianReal 0 1).map (fun x => √v * x + m) = gaussianReal m v := by
    have h1 : (gaussianReal 0 1).map (fun x => √v * x + m)
        = ((gaussianReal 0 1).map (√v * ·)).map (· + m) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    rw [h1, gaussianReal_map_const_mul, gaussianReal_map_add_const]
    congr 1
    · simp
    · ext
      simp [Real.sq_sqrt]
  have hpre : (fun x => √v * x + m) ⁻¹' Icc a b = Icc ((a - m) / √v) ((b - m) / √v) := by
    ext x
    simp only [mem_preimage, mem_Icc]
    rw [div_le_iff₀ hv', le_div_iff₀ hv']
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [← hmap, measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Icc, hpre,
    ← measureReal_def, gaussianReal_zero_one_real_Icc]
  exact div_le_div_of_nonneg_right (by linarith) hv'.le

 
private theorem strictAntiOn_window {ρ : ℝ} (hρ : 0 < ρ) :
    StrictAntiOn (fun x => stdCDF (x + ρ) - stdCDF (x - ρ)) (Ici 0) := by
  exact Agreement.Probability.strictAntiOn_symmetric_window hasDerivAt_stdCDF stdPDF_lt_of_sq_lt hρ

private theorem window_neg (x ρ : ℝ) :
    stdCDF (-x + ρ) - stdCDF (-x - ρ) = stdCDF (x + ρ) - stdCDF (x - ρ) := by
  have h1 : -x + ρ = -(x - ρ) := by ring
  have h2 : -x - ρ = -(x + ρ) := by ring
  rw [h1, h2, stdCDF_neg, stdCDF_neg]
  ring

private theorem window_zero (ρ : ℝ) : stdCDF (0 + ρ) - stdCDF (0 - ρ) = 2 * stdCDF ρ - 1 := by
  rw [zero_add, zero_sub, stdCDF_neg]
  ring

private theorem window_lt_of_ne {x ρ : ℝ} (hρ : 0 < ρ) (hx : x ≠ 0) :
    stdCDF (x + ρ) - stdCDF (x - ρ) < 2 * stdCDF ρ - 1 := by
  rw [← window_zero]
  rcases lt_or_gt_of_ne hx with h | h
  · rw [← window_neg]
    exact strictAntiOn_window hρ (mem_Ici.2 le_rfl) (mem_Ici.2 (by linarith)) (by linarith)
  · exact strictAntiOn_window hρ (mem_Ici.2 le_rfl) (mem_Ici.2 h.le) h

 
theorem gaussianReal_real_Icc_centered (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    (gaussianReal m v).real (Icc (m - r) (m + r)) = 2 * stdCDF (r / √v) - 1 := by
  rw [gaussianReal_real_Icc m hv (by linarith), ← window_zero]
  congr 2 <;> ring

private theorem mass_eq_window (m c : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    (gaussianReal m v).real (Icc (c - r) (c + r))
      = stdCDF ((c - m) / √v + r / √v) - stdCDF ((c - m) / √v - r / √v) := by
  rw [gaussianReal_real_Icc m hv (by linarith)]
  congr 2 <;> ring



theorem gaussianReal_real_Icc_lt {m c : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r)
    (hc : c ≠ m) : (gaussianReal m v).real (Icc (c - r) (c + r)) < 2 * stdCDF (r / √v) - 1 := by
  have hv' : (0 : ℝ) < √v := Real.sqrt_pos.2 (by exact_mod_cast pos_iff_ne_zero.2 hv)
  rw [mass_eq_window m c hv hr.le]
  exact window_lt_of_ne (div_pos hr hv') (div_ne_zero (sub_ne_zero.2 hc) hv'.ne')



theorem gaussianReal_real_Icc_le (m c : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    (gaussianReal m v).real (Icc (c - r) (c + r)) ≤ 2 * stdCDF (r / √v) - 1 := by
  rcases hr.eq_or_lt with h | h
  · subst h
    rw [mass_eq_window m c hv le_rfl]
    simp [stdCDF_zero]
  · by_cases hc : c = m
    · subst hc
      exact (gaussianReal_real_Icc_centered c hv hr).le
    · exact (gaussianReal_real_Icc_lt hv h hc).le



theorem gaussianReal_real_Icc_eq_iff (m c : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    (gaussianReal m v).real (Icc (c - r) (c + r)) = 2 * stdCDF (r / √v) - 1 ↔ c = m ∨ r = 0 := by
  constructor
  · intro h
    by_contra hne
    rw [not_or] at hne
    exact (gaussianReal_real_Icc_lt hv (lt_of_le_of_ne hr (Ne.symm hne.2)) hne.1).ne h
  · rintro (h | h)
    · subst h
      exact gaussianReal_real_Icc_centered c hv hr
    · subst h
      rw [mass_eq_window m c hv le_rfl]
      simp [stdCDF_zero]

end CovarianceLoss.GaussianInterval
