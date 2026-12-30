import CovarianceLoss.ParametricLimit.Posterior


















namespace CovarianceLoss.ParametricLimit

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.MartingaleArray
open scoped ENNReal NNReal Topology RealInnerProductSpace

universe u



theorem exists_quadratic_majorant {F : Type*} [NormedAddCommGroup F] {f : F → ℝ} {Θ : Set F}
    {x₀ : F} {D : ℝ} (hf : ContinuousWithinAt f Θ x₀) (hD0 : 0 ≤ D)
    (hD : ∀ x ∈ Θ, |f x| ≤ D * (1 + ‖x‖ ^ 2)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, 0 ≤ K ∧ ∀ x ∈ Θ, |f x - f x₀| ≤ ε + K * ‖x - x₀‖ ^ 2 := by
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousWithinAt_iff.1 hf ε hε
  set L : ℝ := D * (1 + 2 * ‖x₀‖ ^ 2) + |f x₀| with hL
  have hL0 : 0 ≤ L := by positivity
  refine ⟨L / δ ^ 2 + 2 * D, by positivity, fun x hx => ?_⟩
  rcases lt_or_ge ‖x - x₀‖ δ with h2 | h2
  · have h3 := h1 hx (by rwa [dist_eq_norm])
    rw [Real.dist_eq] at h3
    exact h3.le.trans (le_add_of_nonneg_right (by positivity))
  · have h3 : ‖x‖ ^ 2 ≤ 2 * ‖x - x₀‖ ^ 2 + 2 * ‖x₀‖ ^ 2 := by
      have h4 : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (x - x₀) x₀
      nlinarith [norm_nonneg x, sq_nonneg (‖x - x₀‖ - ‖x₀‖)]
    have h4 : L ≤ L / δ ^ 2 * ‖x - x₀‖ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le h2 2) hL0
    have h5 : D * (1 + ‖x‖ ^ 2) ≤ D * (1 + 2 * ‖x₀‖ ^ 2) + 2 * D * ‖x - x₀‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h3 hD0]
    calc |f x - f x₀| ≤ |f x| + |f x₀| := abs_sub _ _
      _ ≤ L + 2 * D * ‖x - x₀‖ ^ 2 := by linarith [hD x hx]
      _ ≤ ε + (L / δ ^ 2 + 2 * D) * ‖x - x₀‖ ^ 2 := by
        rw [add_mul]
        linarith

namespace GradientModel

variable {F E : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
  [MeasurableSpace E] [BorelSpace F] [FiniteDimensional ℝ F] {M : GradientModel F E} {Θ : Set F}
  {B C S R ε K b A : ℝ} {a : ℕ → ℝ} {t θ θs : F}

namespace IsRegular

 
theorem form_le (h : M.IsRegular Θ B C) (t : F) {x : F} (hx : x ∈ Θ) :
    M.form t x ≤ ‖t‖ ^ 2 * (1 + B + C) * (1 + ‖x‖ ^ 2) := by
  have h0 := h.nonneg_left
  have h0' := h.nonneg_right
  set l : ℝ := 1 + ‖x‖ ^ 2 with hl
  have hl0 : 0 < l := by positivity
  have hZ := aestronglyMeasurable_gradient (M := M) x
  have i4 := integrable_norm_pow_four hZ (h.fourth_moment x hx)
  have h1 (y : E) : ⟪t, M.gradient (x, y)⟫ ^ 2 ≤
      ‖t‖ ^ 2 * l + ‖t‖ ^ 2 * l⁻¹ * ‖M.gradient (x, y)‖ ^ 4 := by
    have h2 : ⟪t, M.gradient (x, y)⟫ ^ 2 ≤ ‖t‖ ^ 2 * ‖M.gradient (x, y)‖ ^ 2 := by
      rw [← mul_pow]
      exact sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm _ _)) (real_inner_le_norm _ _)
    have h3 : ‖M.gradient (x, y)‖ ^ 2 ≤ l + l⁻¹ * ‖M.gradient (x, y)‖ ^ 4 := by
      have h4 : l⁻¹ * l = 1 := inv_mul_cancel₀ hl0.ne'
      have h5 : 0 ≤ l⁻¹ * (‖M.gradient (x, y)‖ ^ 2 - l) ^ 2 := by positivity
      have h6 : l⁻¹ * (‖M.gradient (x, y)‖ ^ 2 - l) ^ 2 = l⁻¹ * ‖M.gradient (x, y)‖ ^ 4 -
          2 * (l⁻¹ * l) * ‖M.gradient (x, y)‖ ^ 2 + (l⁻¹ * l) * l := by ring
      rw [h6, h4] at h5
      nlinarith [sq_nonneg ‖M.gradient (x, y)‖]
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖t‖)]
  have i5 : Integrable (fun y => ‖t‖ ^ 2 * l + ‖t‖ ^ 2 * l⁻¹ * ‖M.gradient (x, y)‖ ^ 4) (M.law x) :=
    (integrable_const _).add (i4.const_mul _)
  have i6 : Integrable (fun y => ⟪t, M.gradient (x, y)⟫ ^ 2) (M.law x) :=
    ((h.memLp_gradient hx).const_inner t).integrable_sq
  refine (integral_mono i6 i5 h1).trans ?_
  rw [integral_add (integrable_const _) (i4.const_mul _), integral_const, probReal_univ, one_smul,
    integral_const_mul]
  have h7 := integral_norm_pow_four_le hZ (h.bound_nonneg x) (h.fourth_moment x hx)
  have h8 : B + C * ‖x‖ ^ 4 ≤ (B + C) * l * l := by
    have h9 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
    have h10 : ‖x‖ ^ 4 = ‖x‖ ^ 2 * ‖x‖ ^ 2 := by ring
    rw [hl, h10]
    nlinarith [mul_nonneg h0 h9, mul_nonneg h0' h9, mul_nonneg h0 (mul_nonneg h9 h9)]
  have h11 : l⁻¹ * ∫ y, ‖M.gradient (x, y)‖ ^ 4 ∂(M.law x) ≤ (B + C) * l := by
    rw [inv_mul_le_iff₀ hl0]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h11 (sq_nonneg ‖t‖)]

theorem abs_form_le (h : M.IsRegular Θ B C) (t : F) {x : F} (hx : x ∈ Θ) :
    |M.form t x| ≤ ‖t‖ ^ 2 * (1 + B + C) * (1 + ‖x‖ ^ 2) := by
  rw [abs_of_nonneg (M.form_nonneg t x)]
  exact h.form_le t hx

 
theorem exists_form_majorant (h : M.IsRegular Θ B C)
    (hc : ContinuousWithinAt (M.form t) Θ θs) (hε : 0 < ε) :
    ∃ K, 0 ≤ K ∧ ∀ x ∈ Θ, |M.form t x - M.form t θs| ≤ ε + K * ‖x - θs‖ ^ 2 := by
  have h0 := h.nonneg_left
  have h0' := h.nonneg_right
  exact exists_quadratic_majorant hc (by positivity) (fun x hx => h.abs_form_le t hx) hε

variable [StandardBorelSpace E] [Nonempty E]

 
theorem ae_summable_predVar (h : M.IsRegular Θ B C) (hs : M.Stays Θ a) (hθ : θ ∈ Θ)
    (ha : ∀ k, ∑ j ∈ Finset.range k, a j ^ 2 ≤ S) (b : ℝ) (t : F) :
    ∀ᵐ y ∂(M.resampling a θ),
      Summable fun k => b ^ 2 * a k ^ 2 * M.form t (M.path a θ k y) := by
  have h0 := h.nonneg_left
  have h0' := h.nonneg_right
  have hsum : Summable fun j => a j ^ 2 := summable_of_sum_range_le (fun j => sq_nonneg _) ha
  filter_upwards [h.ae_tendsto_path hs hθ ha, ae_all_iff.2 (h.ae_path_mem hs hθ)] with y h1 h2
  obtain ⟨r, hr⟩ := h1.norm.bddAbove_range
  have h3 (k : ℕ) : ‖M.path a θ k y‖ ≤ r := hr ⟨k, rfl⟩
  refine .of_nonneg_of_le (fun k => mul_nonneg (by positivity) (M.form_nonneg _ _)) (fun k => ?_)
    (hsum.mul_left (b ^ 2 * (‖t‖ ^ 2 * (1 + B + C) * (1 + r ^ 2))))
  have h4 : M.form t (M.path a θ k y) ≤ ‖t‖ ^ 2 * (1 + B + C) * (1 + r ^ 2) := by
    refine (h.form_le t (h2 k)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) (h3 k) 2) 1
  calc b ^ 2 * a k ^ 2 * M.form t (M.path a θ k y)
      ≤ b ^ 2 * a k ^ 2 * (‖t‖ ^ 2 * (1 + B + C) * (1 + r ^ 2)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring



theorem lintegral_predVar_sub_le (h : M.IsRegular Θ B C) (hs : M.Stays Θ a) (hθ : θ ∈ Θ)
    (hR : ‖θ‖ ≤ R) (ha : ∀ k, ∑ j ∈ Finset.range k, a j ^ 2 ≤ S) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hm : ∀ x ∈ Θ, |M.form t x - M.form t θs| ≤ ε + K * ‖x - θs‖ ^ 2) (b : ℝ) :
    ∫⁻ y, ‖∑' k, b ^ 2 * a k ^ 2 * M.form t (M.path a θ k y) -
        b ^ 2 * (∑' k, a k ^ 2) * M.form t θs‖ₑ ∂(M.resampling a θ) ≤
      ENNReal.ofReal (b ^ 2 * (∑' k, a k ^ 2) * (ε + 2 * K * ‖θ - θs‖ ^ 2 +
        2 * K * ((1 + gradientBound B C S R) * ∑' k, a k ^ 2))) := by
  have hG : 0 ≤ 1 + gradientBound B C S R := add_nonneg zero_le_one (h.gradientBound_nonneg S R)
  have hsum : Summable fun j => a j ^ 2 := summable_of_sum_range_le (fun j => sq_nonneg _) ha
  have h1 : ∀ᵐ y ∂(M.resampling a θ), ‖∑' k, b ^ 2 * a k ^ 2 * M.form t (M.path a θ k y) -
      b ^ 2 * (∑' k, a k ^ 2) * M.form t θs‖ₑ ≤
        ∑' k, ENNReal.ofReal (b ^ 2 * a k ^ 2) * (ENNReal.ofReal (ε + 2 * K * ‖θ - θs‖ ^ 2) +
          ENNReal.ofReal (2 * K) * ‖M.path a θ k y - θ‖ₑ ^ 2) := by
    filter_upwards [h.ae_summable_predVar hs hθ ha b t, ae_all_iff.2 (h.ae_path_mem hs hθ)]
      with y h2 h3
    have h4 : Summable fun k => b ^ 2 * a k ^ 2 * M.form t θs :=
      (hsum.mul_left (b ^ 2)).mul_right _
    rw [show b ^ 2 * (∑' k, a k ^ 2) * M.form t θs = ∑' k, b ^ 2 * a k ^ 2 * M.form t θs by
      rw [tsum_mul_right, tsum_mul_left], ← h2.tsum_sub h4]
    refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun k => ?_)
    have h5 : ‖M.path a θ k y - θs‖ ^ 2 ≤ 2 * ‖M.path a θ k y - θ‖ ^ 2 + 2 * ‖θ - θs‖ ^ 2 := by
      have h6 : ‖M.path a θ k y - θs‖ ≤ ‖M.path a θ k y - θ‖ + ‖θ - θs‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      nlinarith [norm_nonneg (M.path a θ k y - θs),
        sq_nonneg (‖M.path a θ k y - θ‖ - ‖θ - θs‖)]
    have h7 : |M.form t (M.path a θ k y) - M.form t θs| ≤
        (ε + 2 * K * ‖θ - θs‖ ^ 2) + 2 * K * ‖M.path a θ k y - θ‖ ^ 2 := by
      have h8 := hm _ (h3 k)
      nlinarith [mul_le_mul_of_nonneg_left h5 hK]
    rw [← mul_sub, ← ofReal_norm, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs,
      ENNReal.ofReal_mul (by positivity), enorm_pow_eq_ofReal,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * K),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal h7) _
  refine (lintegral_mono_ae h1).trans ?_
  have hpm (k : ℕ) : Measurable fun y => ‖M.path a θ k y - θ‖ₑ ^ 2 :=
    ((M.measurable_path a θ k).sub_const θ).eNorm.pow_const 2
  rw [lintegral_tsum fun k => (((hpm k).const_mul _).const_add _ |>.const_mul _).aemeasurable]
  have h9 (k : ℕ) : ∫⁻ y, ENNReal.ofReal (b ^ 2 * a k ^ 2) *
      (ENNReal.ofReal (ε + 2 * K * ‖θ - θs‖ ^ 2) +
        ENNReal.ofReal (2 * K) * ‖M.path a θ k y - θ‖ₑ ^ 2) ∂(M.resampling a θ) ≤
      ENNReal.ofReal (b ^ 2 * (ε + 2 * K * ‖θ - θs‖ ^ 2 +
        2 * K * ((1 + gradientBound B C S R) * ∑' k, a k ^ 2)) * a k ^ 2) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
      lintegral_const, measure_univ, mul_one, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (add_le_add_right (mul_le_mul_right
      ((h.lintegral_path_sub_sq_le hs hθ hR ha k).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ fun j _ => sq_nonneg _) hG))) _) _) _).trans
          (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  refine (tsum_le_tsum h9).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (hsum.mul_left _), tsum_mul_left]
  congr 1
  ring

 
theorem lindebergSum_le (h : M.IsRegular Θ B C) (hs : M.Stays Θ a) (hθ : θ ∈ Θ)
    (hR : ‖θ‖ ≤ R) (ha : ∀ k, ∑ j ∈ Finset.range k, a j ^ 2 ≤ S) (hA : ∀ k, |a k| ≤ A)
    (hε : 0 < ε) (b : ℝ) (t : F) :
    ∑' k, ∫⁻ y in {y | ε ≤ |b * a k * ⟪t, M.gradient (M.path a θ k y, y k)⟫|},
        ENNReal.ofReal ((b * a k * ⟪t, M.gradient (M.path a θ k y, y k)⟫) ^ 2) ∂(M.resampling a θ) ≤
      ENNReal.ofReal ((ε ^ 2)⁻¹ * ‖t‖ ^ 4 * gradientBound B C S R * (|b| * A) ^ 2 *
        (b ^ 2 * ∑' k, a k ^ 2)) := by
  have hG := h.gradientBound_nonneg S R
  have hsum : Summable fun j => a j ^ 2 := summable_of_sum_range_le (fun j => sq_nonneg _) ha
  have h1 (k : ℕ) : ∫⁻ y in {y | ε ≤ |b * a k * ⟪t, M.gradient (M.path a θ k y, y k)⟫|},
      ENNReal.ofReal ((b * a k * ⟪t, M.gradient (M.path a θ k y, y k)⟫) ^ 2) ∂(M.resampling a θ) ≤
        ENNReal.ofReal ((ε ^ 2)⁻¹ * ‖t‖ ^ 4 * gradientBound B C S R * (|b| * A) ^ 2 * b ^ 2 *
          a k ^ 2) := by
    set Z : (ℕ → E) → F := fun y => M.gradient (M.path a θ k y, y k) with hZ
    set d : ℝ := (ε ^ 2)⁻¹ * ‖t‖ ^ 4 * (|b| * A) ^ 2 * b ^ 2 * a k ^ 2 with hd
    have hd0 : 0 ≤ d := by positivity
    have hm : MeasurableSet {y | ε ≤ |b * a k * ⟪t, Z y⟫|} :=
      measurableSet_le measurable_const (continuous_abs.measurable.comp
        (((M.measurable_inner_gradient t).comp (M.measurable_path_next a θ k)).const_mul _))
    have h2 : ∀ y ∈ {y | ε ≤ |b * a k * ⟪t, Z y⟫|},
        ENNReal.ofReal ((b * a k * ⟪t, Z y⟫) ^ 2) ≤ ENNReal.ofReal d * ‖Z y‖ₑ ^ 4 := by
      intro y hy
      rw [enorm_pow_eq_ofReal, ← ENNReal.ofReal_mul hd0]
      refine ENNReal.ofReal_le_ofReal ?_
      set u : ℝ := b * a k * ⟪t, Z y⟫ with hu
      have h3 : ε ^ 2 ≤ u ^ 2 := by
        rw [← sq_abs u]
        exact pow_le_pow_left₀ hε.le hy 2
      have h4 : u ^ 2 ≤ (ε ^ 2)⁻¹ * (u ^ 2) ^ 2 := by
        rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg u]
      have h5 : ⟪t, Z y⟫ ^ 2 ≤ ‖t‖ ^ 2 * ‖Z y‖ ^ 2 := by
        rw [← mul_pow]
        exact sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm _ _)) (real_inner_le_norm _ _)
      have h6 : (b * a k) ^ 2 ≤ (|b| * A) ^ 2 := by
        rw [← sq_abs (b * a k), abs_mul]
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hA k) (abs_nonneg b)) 2
      have h7 : (⟪t, Z y⟫ ^ 2) ^ 2 ≤ (‖t‖ ^ 2 * ‖Z y‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h5 2
      have h8 : (u ^ 2) ^ 2 ≤ (|b| * A) ^ 2 * (b ^ 2 * a k ^ 2) * (‖t‖ ^ 2 * ‖Z y‖ ^ 2) ^ 2 := by
        have h9 : (u ^ 2) ^ 2 = (b * a k) ^ 2 * (b ^ 2 * a k ^ 2) * (⟪t, Z y⟫ ^ 2) ^ 2 := by
          rw [hu]
          ring
        rw [h9]
        exact mul_le_mul (mul_le_mul_of_nonneg_right h6 (by positivity)) h7 (by positivity)
          (by positivity)
      refine h4.trans ((mul_le_mul_of_nonneg_left h8 (by positivity)).trans (le_of_eq ?_))
      rw [hd]
      ring
    refine (setLIntegral_mono' hm h2).trans ((setLIntegral_le_lintegral _ _).trans ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (h.lintegral_gradient_le hs hθ hR ha k) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul hd0, hd]
    congr 1
    ring
  refine (tsum_le_tsum h1).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (hsum.mul_left _), tsum_mul_left]
  congr 1
  ring

end IsRegular

end GradientModel

end CovarianceLoss.ParametricLimit
