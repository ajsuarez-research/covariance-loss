import CovarianceLoss.GaussianInterval.ExponentialWeights
import CovarianceLoss.GaussianInterval.MomentConvergence
import CovarianceLoss.GaussianInterval.RowSumCLT









namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

 
theorem lintegral_sq_gaussianReal (v : ℝ≥0) :
    ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(gaussianReal 0 v) = v := by
  have h1 : ∫ x, x ^ 2 ∂(gaussianReal 0 v) = v := by
    have h2 := variance_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral (by fun_prop)] at h2
    simpa using h2
  have hi : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 2).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => sq_nonneg x), h1,
    ENNReal.ofReal_coe_nnreal]

theorem memLp_three_expMeasure : MemLp (fun x : ℝ => x) 3 (expMeasure 1) := by
  have hm : AEStronglyMeasurable (fun x : ℝ => x) (expMeasure 1) :=
    measurable_id.aestronglyMeasurable
  refine (integrable_norm_rpow_iff hm (by norm_num) (by norm_num)).mp ?_
  refine (integrable_pow_expMeasure 3).congr ?_
  filter_upwards [ae_pos_expMeasure] with x hx
  rw [Real.norm_eq_abs, abs_of_pos hx, ENNReal.toReal_ofNat, ← Real.rpow_natCast]
  norm_num

theorem integral_sub_one_expMeasure : ∫ x, (x - 1) ∂(expMeasure 1) = 0 := by
  rw [integral_sub (memLp_two_expMeasure.integrable (by norm_num)) (integrable_const _),
    integral_expMeasure]
  simp

theorem integral_sq_sub_one_expMeasure : ∫ x, (x - 1) ^ 2 ∂(expMeasure 1) = 1 := by
  have h := variance_expMeasure
  rwa [variance_eq_integral (by fun_prop), integral_expMeasure] at h

 
theorem lintegral_sq_centered {n : ℕ} (a : Fin n → ℝ) :
    ∫⁻ e, ENNReal.ofReal ((∑ j, a j * e j - ∑ j, a j) ^ 2) ∂(unitExponentials n) =
      ENNReal.ofReal (∑ j, a j ^ 2) := by
  have hL := memLp_two_linear a
  have hv : Var[fun e : Fin n → ℝ => ∑ j, a j * e j; unitExponentials n] = ∑ j, a j ^ 2 := by
    rw [variance_eq_sub hL, integral_linear]
    simp only [Pi.pow_apply]
    rw [integral_sq_linear]
    ring
  rw [variance_eq_integral hL.aemeasurable, integral_linear] at hv
  have hi : Integrable (fun e : Fin n → ℝ => (∑ j, a j * e j - ∑ j, a j) ^ 2)
      (unitExponentials n) := (hL.sub (memLp_const _)).integrable_sq
  rw [← hv, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun e => sq_nonneg _)]

 
theorem lintegral_abs_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) :
    ∫⁻ ω, ENNReal.ofReal |X ω * Y ω| ∂μ ≤
      (∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂μ) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun ω => ENNReal.ofReal |X ω|) (g := fun ω => ENNReal.ofReal |Y ω|)
    (continuous_abs.measurable.comp hX).ennreal_ofReal.aemeasurable
    (continuous_abs.measurable.comp hY).ennreal_ofReal.aemeasurable
  have hs : ∀ x : ℝ, ENNReal.ofReal |x| ^ (2 : ℝ) = ENNReal.ofReal (x ^ 2) := fun x => by
    rw [ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  simp only [hs, Pi.mul_apply] at h
  refine (lintegral_congr fun ω => ?_).trans_le h
  rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]

section Array

 
noncomputable def scaledAverage {n : ℕ} (b e : Fin n → ℝ) : ℝ :=
  √n * ((∑ j, b j * e j) / ∑ j, e j)

 
noncomputable def scaledSum {n : ℕ} (b e : Fin n → ℝ) : ℝ :=
  ∑ j, (√n)⁻¹ * b j * (e j - 1)

theorem measurable_scaledAverage {n : ℕ} (b : Fin n → ℝ) : Measurable (scaledAverage b) :=
  (measurable_weighted b).const_mul _

theorem measurable_scaledSum {n : ℕ} (b : Fin n → ℝ) : Measurable (scaledSum b) :=
  Finset.measurable_fun_sum _ fun j _ => ((measurable_pi_apply j).sub_const 1).const_mul _

variable {a : ∀ n, Fin n → ℝ} {C : ℝ} {v : ℝ≥0}

private theorem inv_sqrt_sq (n : ℕ) : ((√(n : ℝ))⁻¹) ^ 2 = (n : ℝ)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

 
theorem tendsto_scaled_sum (hC : ∀ n j, |a n j| ≤ C)
    (hv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j, a n j ^ 2) atTop (𝓝 (v : ℝ))) :
    Tendsto (fun n => ((unitExponentials n).map (scaledSum (a n))).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 v).toProbabilityMeasure) := by
  set m₃ : ℝ := ∫ x, |x - 1| ^ 3 ∂(expMeasure 1) with hm₃
  have hm₃0 : 0 ≤ m₃ := integral_nonneg fun x => by positivity
  have hsecond : ∀ n (j : Fin n), ∫ x, ((√n)⁻¹ * a n j * (x - 1)) ^ 2 ∂(expMeasure 1) =
      (n : ℝ)⁻¹ * a n j ^ 2 := fun n j => by
    have h1 : ∀ x : ℝ, ((√n)⁻¹ * a n j * (x - 1)) ^ 2 =
        ((√n)⁻¹ ^ 2 * a n j ^ 2) * (x - 1) ^ 2 := fun x => by ring
    simp only [h1]
    rw [integral_const_mul, integral_sq_sub_one_expMeasure, mul_one, inv_sqrt_sq]
  have hC2 : ∀ n (j : Fin n), a n j ^ 2 ≤ C ^ 2 := fun n j => by
    rw [← sq_abs (a n j)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC n j) 2
  have hc : Tendsto (fun n : ℕ => C ^ 2 * (n : ℝ)⁻¹ + |C| * m₃ * (√n)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C ^ 2)).add
      (h1.const_mul (|C| * m₃))
  refine tendsto_rowSum_gaussianReal (Q := fun n (_ : Fin n) => expMeasure 1)
    (Z := fun n j x => (√n)⁻¹ * a n j * (x - 1)) (fun n j => by fun_prop)
    (fun n j => (memLp_three_expMeasure.sub (memLp_const 1)).const_mul _) hc
    (Eventually.of_forall fun n j => ?_) (Eventually.of_forall fun n j => ?_)
    (Eventually.of_forall fun n j => ?_) ?_
  · rw [integral_const_mul, integral_sub_one_expMeasure, mul_zero]
  · rw [hsecond]
    have h1 : (n : ℝ)⁻¹ * a n j ^ 2 ≤ C ^ 2 * (n : ℝ)⁻¹ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hC2 n j) (by positivity)
    have h2 : 0 ≤ |C| * m₃ * (√(n : ℝ))⁻¹ := by positivity
    linarith
  · rw [hsecond]
    have h1 : ∀ x : ℝ, |(√n)⁻¹ * a n j * (x - 1)| ^ 3 =
        ((√n)⁻¹ ^ 3 * |a n j| ^ 3) * |x - 1| ^ 3 := fun x => by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (√n)⁻¹)]
      ring
    simp only [h1]
    rw [integral_const_mul]
    have h2 : (√(n : ℝ))⁻¹ ^ 3 * |a n j| ^ 3 * m₃ =
        |a n j| * m₃ * (√n)⁻¹ * ((n : ℝ)⁻¹ * a n j ^ 2) := by
      rw [← inv_sqrt_sq, ← sq_abs (a n j)]
      ring
    rw [h2]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h3 : |a n j| * m₃ * (√(n : ℝ))⁻¹ ≤ |C| * m₃ * (√n)⁻¹ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((hC n j).trans (le_abs_self C)) hm₃0) (by positivity)
    have h4 : 0 ≤ C ^ 2 * (n : ℝ)⁻¹ := by positivity
    linarith
  · simp only [hsecond, ← Finset.mul_sum]
    exact hv

 
theorem lintegral_sq_scaled_weighted {n : ℕ} (hn : 0 < n) {b : Fin n → ℝ} (h0 : ∑ j, b j = 0) :
    ∫⁻ e, ENNReal.ofReal (scaledAverage b e ^ 2) ∂(unitExponentials n) =
      ENNReal.ofReal ((n : ℝ) / (n + 1) * ((n : ℝ)⁻¹ * ∑ j, b j ^ 2)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∀ e : Fin n → ℝ, ENNReal.ofReal (scaledAverage b e ^ 2) =
      ENNReal.ofReal n * ENNReal.ofReal (((∑ j, b j * e j) / ∑ j, e j) ^ 2) := fun e => by
    rw [scaledAverage, mul_pow, Real.sq_sqrt hn0.le, ENNReal.ofReal_mul hn0.le]
  simp only [h1]
  rw [lintegral_const_mul _ ((measurable_weighted b).pow_const 2).ennreal_ofReal,
    lintegral_sq_weighted hn, ← ENNReal.ofReal_mul hn0.le, h0]
  congr 1
  field_simp
  ring

private theorem mean_sq_le (hC : ∀ n j, |a n j| ≤ C) (n : ℕ) :
    (n : ℝ)⁻¹ * ∑ j, a n j ^ 2 ≤ C ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sq_nonneg]
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h2 : ∑ j : Fin n, a n j ^ 2 ≤ ∑ _j : Fin n, C ^ 2 := Finset.sum_le_sum fun j _ => by
      rw [← sq_abs (a n j)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC n j) 2
    rw [inv_mul_le_iff₀ hn0]
    simpa using h2

 
private theorem scaled_sub_eq {n : ℕ} (hn : 0 < n) {b e : Fin n → ℝ} (h0 : ∑ j, b j = 0)
    (he : 0 < ∑ j, e j) :
    |scaledAverage b e - scaledSum b e| =
      |scaledAverage b e * (∑ j, (n : ℝ)⁻¹ * e j - ∑ _j : Fin n, (n : ℝ)⁻¹)| := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
  have hone : ∑ _j : Fin n, (n : ℝ)⁻¹ = 1 := by
    simp [hn0.ne']
  have h2 : scaledSum b e = (√n)⁻¹ * ∑ j, b j * e j := by
    rw [scaledSum]
    have h3 : ∀ j, (√n)⁻¹ * b j * (e j - 1) = (√n)⁻¹ * (b j * e j) - (√n)⁻¹ * b j :=
      fun j => by ring
    simp only [h3]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h0, mul_zero, sub_zero]
  have h5 : scaledAverage b e * ((n : ℝ)⁻¹ * ∑ j, e j) = (√n)⁻¹ * ∑ j, b j * e j := by
    rw [scaledAverage, ← inv_sqrt_sq]
    field_simp
  rw [h2, hone, ← Finset.mul_sum, mul_sub, h5, mul_one, abs_sub_comm]

 
theorem tendsto_lintegral_abs_scaled_sub (hC : ∀ n j, |a n j| ≤ C)
    (h0 : ∀ n, ∑ j, a n j = 0) :
    Tendsto (fun n => ∫⁻ e, ENNReal.ofReal |scaledAverage (a n) e - scaledSum (a n) e|
      ∂(unitExponentials n)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (C ^ 2) ^ (1 / 2 : ℝ) *
      ENNReal.ofReal (n : ℝ)⁻¹ ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h2 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp h1
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h2
    have h3 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (C ^ 2) ^ (1 / 2 : ℝ)) h2
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))
    rwa [mul_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h1 : ∫⁻ e, ENNReal.ofReal |scaledAverage (a n) e - scaledSum (a n) e|
      ∂(unitExponentials n) = ∫⁻ e, ENNReal.ofReal |scaledAverage (a n) e *
        (∑ j, (n : ℝ)⁻¹ * e j - ∑ _j : Fin n, (n : ℝ)⁻¹)| ∂(unitExponentials n) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_sum_pos hn] with e he
    rw [scaled_sub_eq hn (h0 n) he]
  rw [h1]
  refine (lintegral_abs_mul_le (measurable_scaledAverage (a n)) (by fun_prop)).trans ?_
  rw [lintegral_sq_scaled_weighted hn (h0 n), lintegral_sq_centered]
  refine mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by norm_num))
    (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) (by norm_num))
  · refine le_trans (mul_le_of_le_one_left ?_ ?_) (mean_sq_le hC n)
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => sq_nonneg _)
    · rw [div_le_one (by positivity)]
      linarith
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

 
theorem tendsto_wassersteinTwo_weighted (hC : ∀ n j, |a n j| ≤ C) (h0 : ∀ n, ∑ j, a n j = 0)
    (hv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j, a n j ^ 2) atTop (𝓝 (v : ℝ))) :
    Tendsto (fun n => wassersteinTwo ((unitExponentials n).map (scaledAverage (a n)))
      (gaussianReal 0 v)) atTop (𝓝 0) := by
  have hweak := tendsto_map_of_lintegral_abs_sub (fun n => measurable_scaledAverage (a n))
    (fun n => measurable_scaledSum (a n)) (tendsto_scaled_sum hC hv)
    (tendsto_lintegral_abs_scaled_sub hC h0)
  have hsecond : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (x ^ 2)
      ∂(((unitExponentials n).map (scaledAverage (a n))).toProbabilityMeasure : Measure ℝ)) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (x ^ 2)
        ∂((gaussianReal 0 v).toProbabilityMeasure : Measure ℝ))) := by
    simp only [Measure.coe_toProbabilityMeasure]
    rw [lintegral_sq_gaussianReal]
    have hfac : Tendsto (fun n : ℕ => (n : ℝ) / (n + 1)) atTop (𝓝 1) :=
      tendsto_natCast_div_add_atTop 1
    have h2 := ENNReal.tendsto_ofReal (hfac.mul hv)
    rw [one_mul, ENNReal.ofReal_coe_nnreal] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [lintegral_map (by fun_prop) (measurable_scaledAverage (a n)),
      lintegral_sq_scaled_weighted hn (h0 n)]
  have hfin : ∫⁻ x, ENNReal.ofReal (x ^ 2)
      ∂((gaussianReal 0 v).toProbabilityMeasure : Measure ℝ) ≠ ∞ := by
    rw [Measure.coe_toProbabilityMeasure, lintegral_sq_gaussianReal]
    exact ENNReal.coe_ne_top
  have h := tendsto_wassersteinTwo_of_second_moment hweak hsecond hfin
  simp only [Measure.coe_toProbabilityMeasure] at h
  exact h

end Array

end CovarianceLoss.GaussianInterval
