import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.Composition.MeasureCompProd











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

variable {Ω : Type*} [MeasurableSpace Ω]

 
noncomputable def shiftLaw (R₀ : Measure Ω) (T : Ω → ℝ) (h : ℝ) : Measure Ω :=
  R₀.withDensity fun ω => ENNReal.ofReal (Real.exp (h * T ω - h ^ 2 / 2))

 
noncomputable def shrink (v : ℝ≥0) : ℝ≥0 := v / (1 + v)

 
noncomputable def mixedLaw (R₀ : Measure Ω) (T : Ω → ℝ) (b : ℝ≥0) : Measure Ω :=
  R₀.withDensity fun ω => ENNReal.ofReal (√(1 - b) * Real.exp (b * T ω ^ 2 / 2))

theorem coe_shrink (v : ℝ≥0) : ((shrink v : ℝ≥0) : ℝ) = v / (1 + v) := by simp [shrink]

theorem one_sub_shrink (v : ℝ≥0) : 1 - ((shrink v : ℝ≥0) : ℝ) = 1 / (1 + v) := by
  have h : (0 : ℝ) < 1 + v := by positivity
  rw [coe_shrink]
  field_simp
  ring

theorem shrink_ne_zero {v : ℝ≥0} (hv : v ≠ 0) : shrink v ≠ 0 :=
  div_ne_zero hv (by positivity)

theorem shrink_pos {v : ℝ≥0} (hv : v ≠ 0) : (0 : ℝ) < shrink v := by
  exact_mod_cast pos_iff_ne_zero.2 (shrink_ne_zero hv)

theorem shrink_lt_one (v : ℝ≥0) : ((shrink v : ℝ≥0) : ℝ) < 1 := by
  have h : (0 : ℝ) < 1 / (1 + v) := by positivity
  rw [← one_sub_shrink] at h
  linarith

 
theorem gaussianPDFReal_mul_exp {v : ℝ≥0} (hv : v ≠ 0) (t h : ℝ) :
    gaussianPDFReal 0 v h * Real.exp (h * t - h ^ 2 / 2)
      = √(1 - shrink v) * Real.exp (shrink v * t ^ 2 / 2)
          * gaussianPDFReal (shrink v * t) (shrink v) h := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hc : (√(2 * π * v))⁻¹ = √(1 - shrink v) * (√(2 * π * shrink v))⁻¹ := by
    rw [one_sub_shrink, coe_shrink, ← Real.sqrt_inv, ← Real.sqrt_inv,
      ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have he : Real.exp (-(h - 0) ^ 2 / (2 * v)) * Real.exp (h * t - h ^ 2 / 2)
      = Real.exp (shrink v * t ^ 2 / 2)
          * Real.exp (-(h - shrink v * t) ^ 2 / (2 * shrink v)) := by
    rw [← Real.exp_add, ← Real.exp_add, coe_shrink]
    congr 1
    field_simp
    ring
  rw [gaussianPDFReal, gaussianPDFReal, hc]
  linear_combination (√(1 - shrink v) * (√(2 * π * shrink v))⁻¹) * he

private theorem measurable_shiftDensity {T : Ω → ℝ} (hT : Measurable T) :
    Measurable fun p : Ω × ℝ =>
      ENNReal.ofReal (Real.exp (p.2 * T p.1 - p.2 ^ 2 / 2)) := by
  fun_prop

private theorem measurable_mixedDensity {T : Ω → ℝ} (hT : Measurable T) (b : ℝ≥0) :
    Measurable fun ω => ENNReal.ofReal (√(1 - b) * Real.exp (b * T ω ^ 2 / 2)) := by
  fun_prop

theorem lintegral_shiftLaw (R₀ : Measure Ω) {T : Ω → ℝ} (hT : Measurable T) (h : ℝ)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂(shiftLaw R₀ T h)
      = ∫⁻ ω, ENNReal.ofReal (Real.exp (h * T ω - h ^ 2 / 2)) * f ω ∂R₀ := by
  rw [shiftLaw, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  rfl

theorem lintegral_mixedLaw (R₀ : Measure Ω) {T : Ω → ℝ} (hT : Measurable T) (b : ℝ≥0)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂(mixedLaw R₀ T b)
      = ∫⁻ ω, ENNReal.ofReal (√(1 - b) * Real.exp (b * T ω ^ 2 / 2)) * f ω ∂R₀ := by
  rw [mixedLaw, lintegral_withDensity_eq_lintegral_mul _ (measurable_mixedDensity hT b) hf]
  rfl

theorem lintegral_gaussianReal {v : ℝ≥0} (hv : v ≠ 0) (m : ℝ) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂(gaussianReal m v) = ∫⁻ x, ENNReal.ofReal (gaussianPDFReal m v x) * f x := by
  rw [gaussianReal_of_var_ne_zero _ hv,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF m v) hf]
  rfl



theorem lintegral_mixture (R₀ : Measure Ω) [SFinite R₀] {T : Ω → ℝ} (hT : Measurable T)
    {v : ℝ≥0} (hv : v ≠ 0) {F : Ω → ℝ → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    ∫⁻ h, ∫⁻ ω, F ω h ∂(shiftLaw R₀ T h) ∂(gaussianReal 0 v)
      = ∫⁻ ω, ∫⁻ h, F ω h ∂(gaussianReal (shrink v * T ω) (shrink v))
          ∂(mixedLaw R₀ T (shrink v)) := by
  have hF1 : ∀ h, Measurable fun ω => F ω h := fun h => hF.comp measurable_prodMk_right
  have hF2 : ∀ ω, Measurable (F ω) := fun ω => hF.comp measurable_prodMk_left
  have hG : Measurable fun p : Ω × ℝ =>
      ENNReal.ofReal (Real.exp (p.2 * T p.1 - p.2 ^ 2 / 2)) * F p.1 p.2 :=
    (measurable_shiftDensity hT).mul hF
  have hP : Measurable fun p : Ω × ℝ =>
      ENNReal.ofReal (gaussianPDFReal (shrink v * T p.1) (shrink v) p.2) * F p.1 p.2 := by
    refine Measurable.mul ?_ hF
    exact (measurable_uncurry_gaussianPDFReal.comp
      (f := fun p : Ω × ℝ => (shrink v * T p.1, shrink v, p.2)) (by fun_prop)).ennreal_ofReal
  have hinner : ∀ h, ∫⁻ ω, F ω h ∂(shiftLaw R₀ T h)
      = ∫⁻ ω, ENNReal.ofReal (Real.exp (h * T ω - h ^ 2 / 2)) * F ω h ∂R₀ :=
    fun h => lintegral_shiftLaw R₀ hT h (hF1 h)
  simp_rw [hinner]
  rw [lintegral_gaussianReal hv 0 hG.lintegral_prod_left']
  have hR : ∀ ω, ∫⁻ h, F ω h ∂(gaussianReal (shrink v * T ω) (shrink v))
      = ∫⁻ h, ENNReal.ofReal (gaussianPDFReal (shrink v * T ω) (shrink v) h) * F ω h :=
    fun ω => lintegral_gaussianReal (shrink_ne_zero hv) _ (hF2 ω)
  simp_rw [hR]
  rw [lintegral_mixedLaw R₀ hT _ hP.lintegral_prod_right']
  have hL : ∀ h, ENNReal.ofReal (gaussianPDFReal 0 v h)
        * ∫⁻ ω, ENNReal.ofReal (Real.exp (h * T ω - h ^ 2 / 2)) * F ω h ∂R₀
      = ∫⁻ ω, ENNReal.ofReal (gaussianPDFReal 0 v h)
        * (ENNReal.ofReal (Real.exp (h * T ω - h ^ 2 / 2)) * F ω h) ∂R₀ := fun h =>
    (lintegral_const_mul _ (hG.comp measurable_prodMk_right)).symm
  have hR2 : ∀ ω, ENNReal.ofReal (√(1 - shrink v) * Real.exp (shrink v * T ω ^ 2 / 2))
        * ∫⁻ h, ENNReal.ofReal (gaussianPDFReal (shrink v * T ω) (shrink v) h) * F ω h
      = ∫⁻ h, ENNReal.ofReal (√(1 - shrink v) * Real.exp (shrink v * T ω ^ 2 / 2))
        * (ENNReal.ofReal (gaussianPDFReal (shrink v * T ω) (shrink v) h) * F ω h) := fun ω =>
    (lintegral_const_mul _ (hP.comp measurable_prodMk_left)).symm
  simp_rw [hL, hR2]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun ω => lintegral_congr fun h => ?_
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_mul (by positivity), gaussianPDFReal_mul_exp hv]
  · have hS1 : Measurable fun p : ℝ × Ω => ENNReal.ofReal (gaussianPDFReal 0 v p.1) := by
      fun_prop
    have hS2 : Measurable fun p : ℝ × Ω =>
        ENNReal.ofReal (Real.exp (p.1 * T p.2 - p.1 ^ 2 / 2)) := by
      fun_prop
    have hS3 : Measurable fun p : ℝ × Ω => F p.2 p.1 := hF.comp measurable_swap
    exact (hS1.mul (hS2.mul hS3)).aemeasurable

 
theorem lintegral_le_mixedLaw (R₀ : Measure Ω) {T : Ω → ℝ} (hT : Measurable T) (b : ℝ≥0)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal √(1 - b) * ∫⁻ ω, f ω ∂R₀ ≤ ∫⁻ ω, f ω ∂(mixedLaw R₀ T b) := by
  rw [lintegral_mixedLaw R₀ hT b hf, ← lintegral_const_mul _ hf]
  refine lintegral_mono fun ω => mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h : 1 ≤ Real.exp (b * T ω ^ 2 / 2) := Real.one_le_exp (by positivity)
  nlinarith [Real.sqrt_nonneg (1 - (b : ℝ))]

private theorem exp_mul_gaussianPDFReal (h t : ℝ) :
    Real.exp (h * t - h ^ 2 / 2) * gaussianPDFReal 0 1 t = gaussianPDFReal h 1 t := by
  have he : Real.exp (h * t - h ^ 2 / 2) * Real.exp (-(t - 0) ^ 2 / (2 * (1 : ℝ≥0)))
      = Real.exp (-(t - h) ^ 2 / (2 * (1 : ℝ≥0))) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [gaussianPDFReal, gaussianPDFReal]
  linear_combination ((√(2 * π * (1 : ℝ≥0)))⁻¹) * he

 
theorem map_shiftLaw {R₀ : Measure Ω} {T : Ω → ℝ} (hT : Measurable T)
    (hlaw : R₀.map T = gaussianReal 0 1) (h : ℝ) :
    (shiftLaw R₀ T h).map T = gaussianReal h 1 := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hf' : Measurable fun t => ENNReal.ofReal (Real.exp (h * t - h ^ 2 / 2)) * f t :=
    Measurable.mul (by fun_prop) hf
  rw [lintegral_map hf hT, lintegral_shiftLaw R₀ hT h (f := fun ω => f (T ω)) (hf.comp hT),
    ← lintegral_map (f := fun t => ENNReal.ofReal (Real.exp (h * t - h ^ 2 / 2)) * f t) hf' hT,
    hlaw, lintegral_gaussianReal one_ne_zero 0 hf', lintegral_gaussianReal one_ne_zero h hf]
  refine lintegral_congr fun t => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    mul_comm (gaussianPDFReal 0 1 t), exp_mul_gaussianPDFReal]

theorem isProbabilityMeasure_shiftLaw {R₀ : Measure Ω} {T : Ω → ℝ} (hT : Measurable T)
    (hlaw : R₀.map T = gaussianReal 0 1) (h : ℝ) : IsProbabilityMeasure (shiftLaw R₀ T h) := by
  constructor
  have h1 : (shiftLaw R₀ T h).map T univ = 1 := by
    rw [map_shiftLaw hT hlaw]
    exact measure_univ
  rwa [Measure.map_apply hT MeasurableSet.univ, preimage_univ] at h1

theorem isProbabilityMeasure_mixedLaw {R₀ : Measure Ω} [SFinite R₀] {T : Ω → ℝ}
    (hT : Measurable T) (hlaw : R₀.map T = gaussianReal 0 1) {v : ℝ≥0} (hv : v ≠ 0) :
    IsProbabilityMeasure (mixedLaw R₀ T (shrink v)) := by
  constructor
  have h := lintegral_mixture R₀ hT hv (F := fun _ _ => 1) measurable_const
  have h1 : ∀ x, shiftLaw R₀ T x univ = 1 := fun x =>
    (isProbabilityMeasure_shiftLaw hT hlaw x).measure_univ
  simpa [h1] using h.symm

end CovarianceLoss.GaussianInterval
