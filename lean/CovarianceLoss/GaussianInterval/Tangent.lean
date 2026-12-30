import CovarianceLoss.GaussianInterval.Mass
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Real

 
noncomputable def coverageSq (b s : ℝ) : ℝ := 2 * stdCDF (√(s / b)) - 1

theorem hasDerivAt_coverageSq {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    HasDerivAt (coverageSq b) (stdPDF (√(s / b)) / (b * √(s / b))) s := by
  have hsb : 0 < s / b := div_pos hs hb
  have hsq : √(s / b) ≠ 0 := (Real.sqrt_pos.2 hsb).ne'
  have h1 : HasDerivAt (fun s => s / b) (1 / b) s := (hasDerivAt_id s).div_const b
  have h2 := h1.sqrt hsb.ne'
  have h3 := (hasDerivAt_stdCDF (√(s / b))).comp s h2
  have h4 := (h3.const_mul 2).sub_const 1
  convert h4 using 1
  · rfl
  · field_simp

 
theorem hasDerivAt_coverageSq_at {b q : ℝ} (hb : 0 < b) (hq : 0 < q) :
    HasDerivAt (coverageSq b) (stdPDF q / (b * q)) (b * q ^ 2) := by
  have h := hasDerivAt_coverageSq hb (show 0 < b * q ^ 2 by positivity)
  have hs : √(b * q ^ 2 / b) = q := by
    rw [mul_div_cancel_left₀ _ hb.ne', Real.sqrt_sq hq.le]
  rwa [hs] at h

theorem continuous_coverageSq (b : ℝ) : Continuous (coverageSq b) :=
  ((continuous_stdCDF.comp (by fun_prop)).const_mul 2).sub continuous_const

 
theorem strictConcaveOn_coverageSq {b : ℝ} (hb : 0 < b) :
    StrictConcaveOn ℝ (Ici 0) (coverageSq b) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0)
    (continuous_coverageSq b).continuousOn ?_
  rw [interior_Ici]
  intro s hs t ht hst
  rw [mem_Ioi] at hs ht
  rw [(hasDerivAt_coverageSq hb hs).deriv, (hasDerivAt_coverageSq hb ht).deriv]
  have h0 : 0 < √(s / b) := Real.sqrt_pos.2 (div_pos hs hb)
  have h : √(s / b) < √(t / b) :=
    Real.sqrt_lt_sqrt (div_pos hs hb).le (div_lt_div_of_pos_right hst hb)
  have hφ : stdPDF (√(t / b)) < stdPDF (√(s / b)) := stdPDF_lt_of_sq_lt (by nlinarith)
  exact div_lt_div₀ hφ (mul_le_mul_of_nonneg_left h.le hb.le) (stdPDF_pos _).le (by positivity)

theorem coverageSq_at {b q : ℝ} (hb : 0 < b) (hq : 0 ≤ q) :
    coverageSq b (b * q ^ 2) = 2 * stdCDF q - 1 := by
  rw [coverageSq, mul_div_cancel_left₀ _ hb.ne', Real.sqrt_sq hq]

 
theorem coverageSq_lt_tangent {b q s : ℝ} (hb : 0 < b) (hq : 0 < q) (hs : 0 ≤ s)
    (hne : s ≠ b * q ^ 2) :
    coverageSq b s < 2 * stdCDF q - 1 + stdPDF q / (b * q) * (s - b * q ^ 2) := by
  have hs0 : (0 : ℝ) ≤ b * q ^ 2 := by positivity
  have hd := hasDerivAt_coverageSq_at hb hq
  have hconc := strictConcaveOn_coverageSq hb
  rw [← coverageSq_at hb hq.le]
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 := hconc.lt_slope_of_hasDerivAt (mem_Ici.2 hs) (mem_Ici.2 hs0) h hd
    rw [slope_def_field, lt_div_iff₀ (by linarith)] at h1
    linarith
  · have h1 := hconc.slope_lt_of_hasDerivAt (mem_Ici.2 hs0) (mem_Ici.2 hs) h hd
    rw [slope_def_field, div_lt_iff₀ (by linarith)] at h1
    linarith

 
theorem coverageSq_le_tangent {b q s : ℝ} (hb : 0 < b) (hq : 0 < q) (hs : 0 ≤ s) :
    coverageSq b s ≤ 2 * stdCDF q - 1 + stdPDF q / (b * q) * (s - b * q ^ 2) := by
  by_cases h : s = b * q ^ 2
  · rw [h, coverageSq_at hb hq.le]
    simp
  · exact (coverageSq_lt_tangent hb hq hs h).le

private theorem coverageSq_sq {b : ℝ≥0} {r : ℝ} (hr : 0 ≤ r) :
    coverageSq b (r ^ 2) = 2 * stdCDF (r / √b) - 1 := by
  rw [coverageSq, Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr]

 
theorem mass_le_tangent (m c : ℝ) {b : ℝ≥0} (hb : b ≠ 0) {r q : ℝ} (hr : 0 ≤ r) (hq : 0 < q) :
    (gaussianReal m b).real (Icc (c - r) (c + r))
      ≤ 2 * stdCDF q - 1 + stdPDF q / (b * q) * (r ^ 2 - b * q ^ 2) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast pos_iff_ne_zero.2 hb
  refine (gaussianReal_real_Icc_le m c hb hr).trans ?_
  rw [← coverageSq_sq hr]
  exact coverageSq_le_tangent hb' hq (sq_nonneg r)

 
theorem mass_eq_tangent_iff (m c : ℝ) {b : ℝ≥0} (hb : b ≠ 0) {r q : ℝ} (hr : 0 ≤ r)
    (hq : 0 < q) :
    (gaussianReal m b).real (Icc (c - r) (c + r))
        = 2 * stdCDF q - 1 + stdPDF q / (b * q) * (r ^ 2 - b * q ^ 2)
      ↔ c = m ∧ r = √b * q := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast pos_iff_ne_zero.2 hb
  have hsb : (0 : ℝ) < √b := Real.sqrt_pos.2 hb'
  have h1 := gaussianReal_real_Icc_le m c hb hr
  have h2 := coverageSq_le_tangent hb' hq (sq_nonneg r)
  rw [coverageSq_sq hr] at h2
  have hsq : r ^ 2 = b * q ^ 2 ↔ r = √b * q := by
    rw [show (b : ℝ) * q ^ 2 = (√b * q) ^ 2 by rw [mul_pow, Real.sq_sqrt hb'.le]]
    exact pow_left_inj₀ hr (by positivity) two_ne_zero
  constructor
  · intro h
    have hr2 : r ^ 2 = b * q ^ 2 := by
      by_contra hne
      have h3 := coverageSq_lt_tangent hb' hq (sq_nonneg r) hne
      rw [coverageSq_sq hr] at h3
      linarith
    have hr3 := hsq.1 hr2
    refine ⟨?_, hr3⟩
    have h4 : (gaussianReal m b).real (Icc (c - r) (c + r)) = 2 * stdCDF (r / √b) - 1 :=
      le_antisymm h1 (by linarith)
    rcases (gaussianReal_real_Icc_eq_iff m c hb hr).1 h4 with h5 | h5
    · exact h5
    · exact absurd (hr3.symm.trans h5) (by positivity)
  · rintro ⟨rfl, h⟩
    rw [gaussianReal_real_Icc_centered c hb hr, ← coverageSq_sq hr, hsq.2 h,
      coverageSq_at hb' hq.le]
    simp



noncomputable def slack (b : ℝ≥0) (m c r q : ℝ) : ℝ :=
  r ^ 2 - b * q ^ 2
    - b * q / stdPDF q * ((gaussianReal m b).real (Icc (c - r) (c + r)) - (2 * stdCDF q - 1))

private theorem slack_eq (b : ℝ≥0) (hb : b ≠ 0) (m c r : ℝ) {q : ℝ} (hq : 0 < q) :
    slack b m c r q = b * q / stdPDF q *
      (2 * stdCDF q - 1 + stdPDF q / (b * q) * (r ^ 2 - b * q ^ 2)
        - (gaussianReal m b).real (Icc (c - r) (c + r))) := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hφ := (stdPDF_pos q).ne'
  have hq' := hq.ne'
  rw [slack]
  field_simp
  ring

 
theorem slack_nonneg (m c : ℝ) {b : ℝ≥0} (hb : b ≠ 0) {r q : ℝ} (hr : 0 ≤ r) (hq : 0 < q) :
    0 ≤ slack b m c r q := by
  have hφ := stdPDF_pos q
  rw [slack_eq b hb m c r hq]
  exact mul_nonneg (by positivity) (sub_nonneg.2 (mass_le_tangent m c hb hr hq))

 
theorem slack_eq_zero_iff (m c : ℝ) {b : ℝ≥0} (hb : b ≠ 0) {r q : ℝ} (hr : 0 ≤ r)
    (hq : 0 < q) : slack b m c r q = 0 ↔ c = m ∧ r = √b * q := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast pos_iff_ne_zero.2 hb
  have hφ := stdPDF_pos q
  have hk : (b : ℝ) * q / stdPDF q ≠ 0 := by positivity
  rw [slack_eq b hb m c r hq, mul_eq_zero, or_iff_right hk, sub_eq_zero, eq_comm]
  exact mass_eq_tangent_iff m c hb hr hq

end CovarianceLoss.GaussianInterval
