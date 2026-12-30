import CovarianceLoss.MeanMoments.HjortOngaro
import CovarianceLoss.Intervention.ProjectionTail
import StatLean.MultipleTesting.ForMathlib.GaussianMoments
import Mathlib.Probability.Distributions.Gaussian.Multivariate







































open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology RealInnerProductSpace

namespace CovarianceLoss.Dirichlet

section Gaussian

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]



theorem integral_inner_pow_four_stdGaussian (y : V) :
    ∫ g, ⟪g, y⟫ ^ 4 ∂stdGaussian V = 3 * ‖y‖ ^ 4 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  set u : V := ‖y‖⁻¹ • y with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy']
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian V) (innerSL ℝ u)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm, hu1,
    one_pow, Real.toNNReal_one] at h
  have h1 : ∫ g, ⟪g, u⟫ ^ 4 ∂stdGaussian V = 3 := by
    rw [← StatLean.MultipleTesting.integral_pow_four_stdGaussian, ← h,
      integral_map (innerSL ℝ u).continuous.aemeasurable (by fun_prop)]
    simp only [innerSL_apply_apply, real_inner_comm]
  have e (g : V) : ⟪g, y⟫ ^ 4 = ‖y‖ ^ 4 * ⟪g, u⟫ ^ 4 := by
    rw [hu, inner_smul_right, mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hy', one_pow,
      one_mul]
  simp_rw [e]
  rw [integral_const_mul, h1, mul_comm]

 
theorem integrable_inner_pow_four_stdGaussian (y : V) :
    Integrable (fun g ↦ ⟪g, y⟫ ^ 4) (stdGaussian V) := by
  have h := (IsGaussian.memLp_dual (stdGaussian V) (innerSL ℝ y) 4
    (by norm_num)).integrable_norm_pow (p := 4) (by norm_num)
  refine h.congr (ae_of_all _ fun g ↦ ?_)
  simp only [innerSL_apply_apply, Real.norm_eq_abs]
  rw [Even.pow_abs (by decide), real_inner_comm]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
 
theorem inner_sq_mul_inner_sq_eq (g x y : V) : ⟪g, x⟫ ^ 2 * ⟪g, y⟫ ^ 2 =
    (⟪g, x + y⟫ ^ 4 + ⟪g, x - y⟫ ^ 4 - 2 * ⟪g, x⟫ ^ 4 - 2 * ⟪g, y⟫ ^ 4) / 12 := by
  rw [inner_add_right, inner_sub_right]
  ring

 
theorem integrable_inner_sq_mul_inner_sq_stdGaussian (x y : V) :
    Integrable (fun g ↦ ⟪g, x⟫ ^ 2 * ⟪g, y⟫ ^ 2) (stdGaussian V) := by
  simp_rw [inner_sq_mul_inner_sq_eq]
  exact ((((integrable_inner_pow_four_stdGaussian (x + y)).add
    (integrable_inner_pow_four_stdGaussian (x - y))).sub
    ((integrable_inner_pow_four_stdGaussian x).const_mul 2)).sub
    ((integrable_inner_pow_four_stdGaussian y).const_mul 2)).div_const 12



theorem integral_inner_sq_mul_inner_sq_stdGaussian (x y : V) :
    ∫ g, ⟪g, x⟫ ^ 2 * ⟪g, y⟫ ^ 2 ∂stdGaussian V = ‖x‖ ^ 2 * ‖y‖ ^ 2 + 2 * ⟪x, y⟫ ^ 2 := by
  have h1 := integrable_inner_pow_four_stdGaussian (x + y)
  have h2 := integrable_inner_pow_four_stdGaussian (x - y)
  have h3 := (integrable_inner_pow_four_stdGaussian x).const_mul 2
  have h4 := (integrable_inner_pow_four_stdGaussian y).const_mul 2
  have h12 : Integrable (fun g ↦ ⟪g, x + y⟫ ^ 4 + ⟪g, x - y⟫ ^ 4) (stdGaussian V) := h1.add h2
  have h123 : Integrable (fun g ↦ ⟪g, x + y⟫ ^ 4 + ⟪g, x - y⟫ ^ 4 - 2 * ⟪g, x⟫ ^ 4)
      (stdGaussian V) := h12.sub h3
  simp_rw [inner_sq_mul_inner_sq_eq]
  rw [integral_div, integral_sub h123 h4, integral_sub h12 h3, integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_inner_pow_four_stdGaussian,
    integral_inner_pow_four_stdGaussian, integral_inner_pow_four_stdGaussian,
    integral_inner_pow_four_stdGaussian]
  have e1 : ‖x + y‖ ^ 4 = (‖x + y‖ ^ 2) ^ 2 := by ring
  have e2 : ‖x - y‖ ^ 4 = (‖x - y‖ ^ 2) ^ 2 := by ring
  rw [e1, e2, norm_add_sq_real, norm_sub_sq_real]
  ring

end Gaussian

section Products

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Ω : Type*}
  [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν] {Z : Ω → H}

omit [SFinite ν] in
 
theorem integrable_inner_sq_prod (hZ : StronglyMeasurable Z)
    (h2 : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) ν) :
    Integrable (fun w : Ω × Ω ↦ ⟪Z w.1, Z w.2⟫ ^ 2) (ν.prod ν) := by
  refine (h2.mul_prod h2).mono' (((hZ.comp_measurable measurable_fst).inner
    (hZ.comp_measurable measurable_snd)).pow 2).aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

end Products

section Averages

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  [SFinite ν] {Z : Ω → V}

 
theorem integrable_prod_inner_pow_four (hZ : Measurable Z)
    (h4 : Integrable (fun ω ↦ ‖Z ω‖ ^ 4) ν) :
    Integrable (fun z : V × Ω ↦ ⟪z.1, Z z.2⟫ ^ 4) ((stdGaussian V).prod ν) := by
  have hm : Measurable fun z : V × Ω ↦ ⟪z.1, Z z.2⟫ ^ 4 :=
    (measurable_fst.inner (hZ.comp measurable_snd)).pow_const 4
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun ω ↦ integrable_inner_pow_four_stdGaussian (Z ω), ?_⟩
  have e (ω : Ω) : ∫ g, ‖⟪g, Z ω⟫ ^ 4‖ ∂stdGaussian V = 3 * ‖Z ω‖ ^ 4 := by
    rw [← integral_inner_pow_four_stdGaussian]
    exact integral_congr_ae (ae_of_all _ fun g ↦ Real.norm_of_nonneg (by positivity))
  simp_rw [e]
  exact h4.const_mul 3

 
theorem integral_integral_inner_pow_four (hZ : Measurable Z)
    (h4 : Integrable (fun ω ↦ ‖Z ω‖ ^ 4) ν) :
    ∫ g, ∫ ω, ⟪g, Z ω⟫ ^ 4 ∂ν ∂stdGaussian V = 3 * ∫ ω, ‖Z ω‖ ^ 4 ∂ν := by
  rw [integral_integral_swap (f := fun g ω ↦ ⟪g, Z ω⟫ ^ 4) (integrable_prod_inner_pow_four hZ h4),
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ integral_inner_pow_four_stdGaussian (Z ω))

 
theorem integrable_integral_inner_pow_four (hZ : Measurable Z)
    (h4 : Integrable (fun ω ↦ ‖Z ω‖ ^ 4) ν) :
    Integrable (fun g ↦ ∫ ω, ⟪g, Z ω⟫ ^ 4 ∂ν) (stdGaussian V) :=
  (integrable_prod_inner_pow_four hZ h4).integral_prod_left

 
theorem integrable_prod_inner_sq_mul (hZ : Measurable Z)
    (h2 : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) ν) :
    Integrable (fun z : V × Ω × Ω ↦ ⟪z.1, Z z.2.1⟫ ^ 2 * ⟪z.1, Z z.2.2⟫ ^ 2)
      ((stdGaussian V).prod (ν.prod ν)) := by
  have hm1 : Measurable fun z : V × Ω × Ω ↦ ⟪z.1, Z z.2.1⟫ :=
    measurable_fst.inner (hZ.comp (measurable_fst.comp measurable_snd))
  have hm2 : Measurable fun z : V × Ω × Ω ↦ ⟪z.1, Z z.2.2⟫ :=
    measurable_fst.inner (hZ.comp (measurable_snd.comp measurable_snd))
  have hm : Measurable fun z : V × Ω × Ω ↦ ⟪z.1, Z z.2.1⟫ ^ 2 * ⟪z.1, Z z.2.2⟫ ^ 2 :=
    (hm1.pow_const 2).mul (hm2.pow_const 2)
  have hp : Integrable (fun w : Ω × Ω ↦ 2 * ⟪Z w.1, Z w.2⟫ ^ 2) (ν.prod ν) :=
    (integrable_inner_sq_prod hZ.stronglyMeasurable h2).const_mul 2
  have hint : Integrable
      (fun w : Ω × Ω ↦ ‖Z w.1‖ ^ 2 * ‖Z w.2‖ ^ 2 + 2 * ⟪Z w.1, Z w.2⟫ ^ 2) (ν.prod ν) :=
    (h2.mul_prod h2).add hp
  have e (w : Ω × Ω) : ∫ g, ‖⟪g, Z w.1⟫ ^ 2 * ⟪g, Z w.2⟫ ^ 2‖ ∂stdGaussian V =
      ‖Z w.1‖ ^ 2 * ‖Z w.2‖ ^ 2 + 2 * ⟪Z w.1, Z w.2⟫ ^ 2 := by
    rw [← integral_inner_sq_mul_inner_sq_stdGaussian (Z w.1) (Z w.2)]
    exact integral_congr_ae (ae_of_all _ fun g ↦ Real.norm_of_nonneg (by positivity))
  have ha : ∀ᵐ w ∂ν.prod ν,
      Integrable (fun g : V ↦ ⟪g, Z w.1⟫ ^ 2 * ⟪g, Z w.2⟫ ^ 2) (stdGaussian V) :=
    ae_of_all _ fun w ↦ integrable_inner_sq_mul_inner_sq_stdGaussian (Z w.1) (Z w.2)
  have hb : Integrable
      (fun w : Ω × Ω ↦ ∫ g, ‖⟪g, Z w.1⟫ ^ 2 * ⟪g, Z w.2⟫ ^ 2‖ ∂stdGaussian V) (ν.prod ν) :=
    hint.congr (ae_of_all _ fun w ↦ (e w).symm)
  exact (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨ha, hb⟩




theorem integral_sq_integral_inner_sq (hZ : Measurable Z)
    (h2 : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) ν) :
    ∫ g, (∫ ω, ⟪g, Z ω⟫ ^ 2 ∂ν) ^ 2 ∂stdGaussian V =
      (∫ ω, ‖Z ω‖ ^ 2 ∂ν) ^ 2 + 2 * ∫ ω, ∫ ω', ⟪Z ω, Z ω'⟫ ^ 2 ∂ν ∂ν := by
  have h1 (g : V) : (∫ ω, ⟪g, Z ω⟫ ^ 2 ∂ν) ^ 2 =
      ∫ w : Ω × Ω, ⟪g, Z w.1⟫ ^ 2 * ⟪g, Z w.2⟫ ^ 2 ∂ν.prod ν := by
    rw [sq]
    exact (integral_prod_mul (fun ω ↦ ⟪g, Z ω⟫ ^ 2) (fun ω ↦ ⟪g, Z ω⟫ ^ 2)).symm
  have hp := integrable_inner_sq_prod hZ.stronglyMeasurable h2
  simp_rw [h1]
  rw [integral_integral_swap (f := fun g (w : Ω × Ω) ↦ ⟪g, Z w.1⟫ ^ 2 * ⟪g, Z w.2⟫ ^ 2)
    (integrable_prod_inner_sq_mul hZ h2)]
  simp_rw [integral_inner_sq_mul_inner_sq_stdGaussian]
  rw [integral_add (h2.mul_prod h2) (hp.const_mul 2),
    integral_prod_mul (fun ω ↦ ‖Z ω‖ ^ 2) (fun ω ↦ ‖Z ω‖ ^ 2), integral_const_mul,
    integral_prod _ hp, sq]

 
theorem integrable_sq_integral_inner_sq (hZ : Measurable Z)
    (h2 : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) ν) :
    Integrable (fun g ↦ (∫ ω, ⟪g, Z ω⟫ ^ 2 ∂ν) ^ 2) (stdGaussian V) := by
  refine (integrable_prod_inner_sq_mul hZ h2).integral_prod_left.congr (ae_of_all _ fun g ↦ ?_)
  change ∫ w : Ω × Ω, ⟪g, Z w.1⟫ ^ 2 * ⟪g, Z w.2⟫ ^ 2 ∂ν.prod ν = (∫ ω, ⟪g, Z ω⟫ ^ 2 ∂ν) ^ 2
  rw [sq]
  exact integral_prod_mul (fun ω ↦ ⟪g, Z ω⟫ ^ 2) (fun ω ↦ ⟪g, Z ω⟫ ^ 2)

end Averages

section FiniteDimensional

variable {E : Type*} [MeasurableSpace E] {q : Measure E} [IsProbabilityMeasure q] {s : ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {X : E → V}



theorem integral_inner_featureCovariance_sq (hm : Measurable X) (hi : MemLp X 2 q)
    (hc : ∫ x, X x ∂q = 0) :
    ∫ g, ⟪featureCovariance q X g, g⟫ ^ 2 ∂stdGaussian V =
      (∫ x, ‖X x‖ ^ 2 ∂q) ^ 2 + 2 * ∫ x, ∫ y, ⟪X x, X y⟫ ^ 2 ∂q ∂q := by
  have hi2 : MemLp X ((2 : ℕ) : ℝ≥0∞) q := by exact_mod_cast hi
  rw [← integral_sq_integral_inner_sq hm (hi2.integrable_norm_pow (by norm_num))]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  change ⟪featureCovariance q X g, g⟫ ^ 2 = (∫ x, ⟪g, X x⟫ ^ 2 ∂q) ^ 2
  rw [Intervention.inner_featureCovariance hi, hc, inner_zero_left, mul_zero, sub_zero]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change ⟪X x, g⟫ * ⟪X x, g⟫ = ⟪g, X x⟫ ^ 2
  rw [real_inner_comm, sq]





theorem stick_centered_fourth_of_finiteDimensional (hs : 0 < s) (hm : Measurable X)
    (hi : MemLp X 4 q) (hc : ∫ x, X x ∂q = 0) :
    (s + 1) * (s + 2) * (s + 3) *
        (∫ p, ‖∫ x, X x ∂(p : Measure E)‖ ^ 4 ∂stickLaw s hs q) =
      s * ((∫ x, ‖X x‖ ^ 2 ∂q) ^ 2 + 2 * ∫ x, ∫ y, ⟪X x, X y⟫ ^ 2 ∂q ∂q) +
        6 * ∫ x, ‖X x‖ ^ 4 ∂q := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let Y (p : ProbabilityMeasure E) : V := ∫ x, X x ∂(p : Measure E)
  have hY : Measurable Y := (hm.stronglyMeasurable.integral_kernel (κ := evaluation E)).measurable
  have hi4 : MemLp X ((4 : ℕ) : ℝ≥0∞) q := by exact_mod_cast hi
  have hi2 : MemLp X ((2 : ℕ) : ℝ≥0∞) q := hi4.mono_exponent (by norm_num)
  have hX1 : Integrable X q := hi.integrable (by norm_num)
  have hX4 : Integrable (fun x ↦ ‖X x‖ ^ 4) q := hi4.integrable_norm_pow (by norm_num)
  have hX2 : Integrable (fun x ↦ ‖X x‖ ^ 2) q := hi2.integrable_norm_pow (by norm_num)
  have hY4 : Integrable (fun p ↦ ‖Y p‖ ^ 4) (stickLaw s hs q) := by
    have h : MemLp Y ((4 : ℕ) : ℝ≥0∞) (stickLaw s hs q) :=
      memLp_stickMean hs (by norm_num) (by norm_num) hi4
    exact h.integrable_norm_pow (by norm_num)
  have key (g : V) : (s + 1) * (s + 2) * (s + 3) * ∫ p, ⟪g, Y p⟫ ^ 4 ∂stickLaw s hs q =
      3 * s * (∫ x, ⟪g, X x⟫ ^ 2 ∂q) ^ 2 + 6 * ∫ x, ⟪g, X x⟫ ^ 4 ∂q := by
    have h0 : ∫ x, ⟪g, X x⟫ ∂q = 0 := by rw [integral_inner hX1, hc, inner_zero_right]
    rw [← stickMean_centered_fourth hs (measurable_const.inner hm) (hi.const_inner g) h0]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_integrable_stickLaw_of_integrable hs hX1] with p hp
    rw [integral_inner hp]
  have h3 : (s + 1) * (s + 2) * (s + 3) * (3 * ∫ p, ‖Y p‖ ^ 4 ∂stickLaw s hs q) =
      3 * s * ((∫ x, ‖X x‖ ^ 2 ∂q) ^ 2 + 2 * ∫ x, ∫ y, ⟪X x, X y⟫ ^ 2 ∂q ∂q) +
        6 * (3 * ∫ x, ‖X x‖ ^ 4 ∂q) := by
    rw [← integral_integral_inner_pow_four hY hY4, ← integral_sq_integral_inner_sq hm hX2,
      ← integral_integral_inner_pow_four hm hX4, ← integral_const_mul, ← integral_const_mul,
      ← integral_const_mul, ← integral_add ((integrable_sq_integral_inner_sq hm hX2).const_mul _)
        ((integrable_integral_inner_pow_four hm hX4).const_mul _)]
    exact integral_congr_ae (ae_of_all _ key)
  linear_combination (1 / 3 : ℝ) * h3

end FiniteDimensional

section Projections

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Ω : Type*}
  [MeasurableSpace Ω] {ν : Measure Ω} {Z : Ω → H} (U : ℕ → Submodule ℝ H)
  [∀ n, (U n).HasOrthogonalProjection]



theorem tendsto_integral_norm_starProjection_pow
    (hU : ∀ x, Tendsto (fun n ↦ (U n).starProjection x) atTop (𝓝 x))
    (hZ : StronglyMeasurable Z) (k : ℕ) (hk : Integrable (fun ω ↦ ‖Z ω‖ ^ k) ν) :
    Tendsto (fun n ↦ ∫ ω, ‖(U n).starProjection (Z ω)‖ ^ k ∂ν) atTop
      (𝓝 (∫ ω, ‖Z ω‖ ^ k ∂ν)) := by
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖Z ω‖ ^ k) (fun n ↦ ?_) hk
    (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ((hU (Z ω)).norm).pow k)
  · exact (((U n).starProjection.continuous.comp_stronglyMeasurable hZ).norm.pow
      k).aestronglyMeasurable
  · rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) ((U n).norm_starProjection_apply_le _) k



theorem tendsto_integral_inner_starProjection_sq [SFinite ν]
    (hU : ∀ x, Tendsto (fun n ↦ (U n).starProjection x) atTop (𝓝 x))
    (hZ : StronglyMeasurable Z) (h2 : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) ν) :
    Tendsto (fun n ↦ ∫ w : Ω × Ω,
        ⟪(U n).starProjection (Z w.1), (U n).starProjection (Z w.2)⟫ ^ 2 ∂ν.prod ν) atTop
      (𝓝 (∫ w : Ω × Ω, ⟪Z w.1, Z w.2⟫ ^ 2 ∂ν.prod ν)) := by
  refine tendsto_integral_of_dominated_convergence (fun w : Ω × Ω ↦ ‖Z w.1‖ ^ 2 * ‖Z w.2‖ ^ 2)
    (fun n ↦ ?_) (h2.mul_prod h2) (fun n ↦ ae_of_all _ fun w ↦ ?_) (ae_of_all _ fun w ↦
      (((hU (Z w.1)).inner (hU (Z w.2))).pow 2))
  · have h (i : Ω × Ω → Ω) (hi : Measurable i) :
        StronglyMeasurable fun w ↦ (U n).starProjection (Z (i w)) :=
      (U n).starProjection.continuous.comp_stronglyMeasurable (hZ.comp_measurable hi)
    exact (((h _ measurable_fst).inner (h _ measurable_snd)).pow 2).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow, ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans ?_) 2
    exact mul_le_mul ((U n).norm_starProjection_apply_le _)
      ((U n).norm_starProjection_apply_le _) (norm_nonneg _) (norm_nonneg _)

end Projections

section Separable

variable {E : Type*} [MeasurableSpace E] {q : Measure E} [IsProbabilityMeasure q] {s : ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] {X : E → H}







theorem stick_centered_fourth_of_secondCountable (hs : 0 < s) (hm : StronglyMeasurable X)
    (hi : MemLp X 4 q) (hc : ∫ x, X x ∂q = 0) :
    (s + 1) * (s + 2) * (s + 3) *
        (∫ p, ‖∫ x, X x ∂(p : Measure E)‖ ^ 4 ∂stickLaw s hs q) =
      s * ((∫ x, ‖X x‖ ^ 2 ∂q) ^ 2 + 2 * ∫ x, ∫ y, ⟪X x, X y⟫ ^ 2 ∂q ∂q) +
        6 * ∫ x, ‖X x‖ ^ 4 ∂q := by
  borelize H
  obtain ⟨U, -, hfin, hU⟩ := Intervention.exists_projections H
  let Y (p : ProbabilityMeasure E) : H := ∫ x, X x ∂(p : Measure E)
  have hY : StronglyMeasurable Y := hm.integral_kernel (κ := evaluation E)
  have hi4 : MemLp X ((4 : ℕ) : ℝ≥0∞) q := by exact_mod_cast hi
  have hi2 : MemLp X ((2 : ℕ) : ℝ≥0∞) q := hi4.mono_exponent (by norm_num)
  have hX1 : Integrable X q := hi.integrable (by norm_num)
  have hX4 : Integrable (fun x ↦ ‖X x‖ ^ 4) q := hi4.integrable_norm_pow (by norm_num)
  have hX2 : Integrable (fun x ↦ ‖X x‖ ^ 2) q := hi2.integrable_norm_pow (by norm_num)
  have hY4 : Integrable (fun p ↦ ‖Y p‖ ^ 4) (stickLaw s hs q) := by
    have h : MemLp Y ((4 : ℕ) : ℝ≥0∞) (stickLaw s hs q) :=
      memLp_stickMean hs (by norm_num) (by norm_num) hi4
    exact h.integrable_norm_pow (by norm_num)
  have hn (n : ℕ) : (s + 1) * (s + 2) * (s + 3) *
        (∫ p, ‖(U n).starProjection (Y p)‖ ^ 4 ∂stickLaw s hs q) =
      s * ((∫ x, ‖(U n).starProjection (X x)‖ ^ 2 ∂q) ^ 2 + 2 * ∫ w : E × E,
        ⟪(U n).starProjection (X w.1), (U n).starProjection (X w.2)⟫ ^ 2 ∂q.prod q) +
        6 * ∫ x, ‖(U n).starProjection (X x)‖ ^ 4 ∂q := by
    have : CompleteSpace (U n) := FiniteDimensional.completeSpace ℝ (U n)
    let P : H →L[ℝ] U n := (U n).orthogonalProjectionOnto
    have hPm : Measurable fun x ↦ P (X x) := P.continuous.measurable.comp hm.measurable
    have hPi : MemLp (fun x ↦ P (X x)) 4 q := P.comp_memLp' hi
    have hPc : ∫ x, P (X x) ∂q = 0 := by rw [P.integral_comp_comm hX1, hc, map_zero]
    have h := stick_centered_fourth_of_finiteDimensional hs hPm hPi hPc
    have e1 (x : E) : ‖P (X x)‖ = ‖(U n).starProjection (X x)‖ := by
      rw [Submodule.starProjection_apply, Submodule.norm_coe]
    have e2 (x y : E) : ⟪P (X x), P (X y)⟫ =
        ⟪(U n).starProjection (X x), (U n).starProjection (X y)⟫ := by
      rw [Submodule.starProjection_apply, Submodule.starProjection_apply, Submodule.coe_inner]
    have e3 : ∫ p, ‖∫ x, P (X x) ∂(p : Measure E)‖ ^ 4 ∂stickLaw s hs q =
        ∫ p, ‖(U n).starProjection (Y p)‖ ^ 4 ∂stickLaw s hs q := by
      refine integral_congr_ae ?_
      filter_upwards [ae_integrable_stickLaw_of_integrable hs hX1] with p hp
      rw [P.integral_comp_comm hp, Submodule.starProjection_apply, Submodule.norm_coe]
    have hp2 : Integrable (fun x ↦ ‖(U n).starProjection (X x)‖ ^ 2) q := by
      refine hX2.mono' (((U n).starProjection.continuous.comp_stronglyMeasurable
        hm).norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      rw [norm_pow, norm_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) ((U n).norm_starProjection_apply_le _) 2
    simp only [e1, e2] at h
    rw [e3] at h
    rw [h, integral_prod _ (integrable_inner_sq_prod
      ((U n).starProjection.continuous.comp_stronglyMeasurable hm) hp2)]
  have hL := (tendsto_integral_norm_starProjection_pow U hU hY 4 hY4).const_mul
    ((s + 1) * (s + 2) * (s + 3))
  have hR := ((((tendsto_integral_norm_starProjection_pow U hU hm 2 hX2).pow 2).add
    ((tendsto_integral_inner_starProjection_sq U hU hm hX2).const_mul 2)).const_mul s).add
    ((tendsto_integral_norm_starProjection_pow U hU hm 4 hX4).const_mul 6)
  have h := tendsto_nhds_unique hL (hR.congr fun n ↦ (hn n).symm)
  rw [h, integral_prod _ (integrable_inner_sq_prod hm hX2)]

end Separable

section Hilbert

variable {E : Type*} [MeasurableSpace E] {q : Measure E} [IsProbabilityMeasure q] {s : ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {X : E → H}






theorem stick_centered_fourth_of_memLp (hs : 0 < s) (hm : StronglyMeasurable X)
    (hi : MemLp X 4 q) (hc : ∫ x, X x ∂q = 0) :
    (s + 1) * (s + 2) * (s + 3) *
        (∫ p, ‖∫ x, X x ∂(p : Measure E)‖ ^ 4 ∂stickLaw s hs q) =
      s * ((∫ x, ‖X x‖ ^ 2 ∂q) ^ 2 + 2 * ∫ x, ∫ y, ⟪X x, X y⟫ ^ 2 ∂q ∂q) +
        6 * ∫ x, ‖X x‖ ^ 4 ∂q := by
  borelize H
  let K : Submodule ℝ H := (Submodule.span ℝ (Set.range X)).topologicalClosure
  have hK : TopologicalSpace.IsSeparable (K : Set H) := by
    rw [Submodule.topologicalClosure_coe]
    exact hm.isSeparable_range.span.closure
  have : SecondCountableTopology K := hK.secondCountableTopology
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).isComplete.completeSpace_coe
  have hX (x : E) : X x ∈ K :=
    (Submodule.span ℝ (Set.range X)).le_topologicalClosure (Submodule.subset_span ⟨x, rfl⟩)
  let X' : E → K := fun x ↦ ⟨X x, hX x⟩
  have hm' : StronglyMeasurable X' := hm.measurable.subtype_mk.stronglyMeasurable
  have hi' : MemLp X' 4 q := hi.congr_norm hm'.aestronglyMeasurable (ae_of_all _ fun _ ↦ rfl)
  have hX1 : Integrable X q := hi.integrable (by norm_num)
  have hint (μ : Measure E) (h : Integrable X μ) :
      ∫ x, X x ∂μ = K.subtypeL (∫ x, X' x ∂μ) := by
    have h' : Integrable X' μ := h.mono hm'.aestronglyMeasurable (ae_of_all _ fun _ ↦ le_rfl)
    exact K.subtypeL.integral_comp_comm h'
  have hc' : ∫ x, X' x ∂q = 0 := by
    have h := hint q hX1
    rw [hc] at h
    exact Subtype.ext h.symm
  have h := stick_centered_fourth_of_secondCountable hs hm' hi' hc'
  have e1 (x : E) : ‖X' x‖ = ‖X x‖ := rfl
  have e2 (x y : E) : ⟪X' x, X' y⟫ = ⟪X x, X y⟫ := rfl
  have e3 : ∫ p, ‖∫ x, X' x ∂(p : Measure E)‖ ^ 4 ∂stickLaw s hs q =
      ∫ p, ‖∫ x, X x ∂(p : Measure E)‖ ^ 4 ∂stickLaw s hs q := by
    refine integral_congr_ae ?_
    filter_upwards [ae_integrable_stickLaw_of_integrable hs hX1] with p hp
    rw [hint _ hp, Submodule.subtypeL_apply, Submodule.norm_coe]
  simp only [e1, e2] at h
  rw [e3] at h
  exact h




theorem stick_centered_fourth_of_directions (hs : 0 < s) (hm : StronglyMeasurable X) {B : ℝ}
    (hb : ∀ x, ‖X x‖ ≤ B) (hc : ∫ x, X x ∂q = 0) :
    (s + 1) * (s + 2) * (s + 3) *
        (∫ p, ‖∫ x, X x ∂(p : Measure E)‖ ^ 4 ∂stickLaw s hs q) =
      s * ((∫ x, ‖X x‖ ^ 2 ∂q) ^ 2 + 2 * ∫ x, ∫ y, ⟪X x, X y⟫ ^ 2 ∂q ∂q) +
        6 * ∫ x, ‖X x‖ ^ 4 ∂q :=
  stick_centered_fourth_of_memLp hs hm (MemLp.of_bound hm.aestronglyMeasurable B (ae_of_all _ hb))
    hc

end Hilbert

end CovarianceLoss.Dirichlet
