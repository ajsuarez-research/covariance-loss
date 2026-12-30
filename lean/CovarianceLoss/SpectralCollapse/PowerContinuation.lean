import CovarianceLoss.SpectralCollapse.StoppedContinuation










namespace CovarianceLoss.SpectralCollapse

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.HilbertCoupling CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

universe u

namespace StepWeights

 
theorem sampleFactor_ratio_succ (w : StepWeights) {i : ℕ} (h0 : 0 < w i) (h1 : 0 < w (i + 1)) :
    w.sampleFactor (i + 1) / w (i + 1) - 1 / 2 =
      (1 - w i) ^ 2 * (w i / w (i + 1)) * (w.sampleFactor i / w i - 1 / 2) +
        (w i - w (i + 1) + w i ^ 3) / (2 * w (i + 1)) := by
  rw [sampleFactor_succ]
  field_simp
  ring

 
theorem step_forcing_eq (w : StepWeights) (i : ℕ) :
    (1 - w i) ^ 2 * w i + 2 * w i ^ 2 - w (i + 1) = w i - w (i + 1) + w i ^ 3 := by
  ring

 
theorem tsum_fourth_le (w : StepWeights) {n : ℕ} (hs : Summable fun k => w (n + k) ^ 2)
    (hanti : ∀ k, w (n + k) ≤ w n) :
    ∑' k, w (n + k) ^ 4 ≤ w n ^ 2 * w.tailSum n ∧
      w n ^ 2 * w.tailSum n ≤ w.tailSum n ^ 2 := by
  have h1 (k : ℕ) : w (n + k) ^ 4 ≤ w n ^ 2 * w (n + k) ^ 2 := by
    calc w (n + k) ^ 4 = w (n + k) ^ 2 * w (n + k) ^ 2 := by ring
      _ ≤ w n ^ 2 * w (n + k) ^ 2 := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (w.nonneg _) (hanti k) 2) (sq_nonneg _)
  have h2 : Summable fun k => w (n + k) ^ 4 :=
    Summable.of_nonneg_of_le (fun k => by positivity) h1 (hs.mul_left _)
  constructor
  · rw [tailSum, ← tsum_mul_left]
    exact h2.tsum_le_tsum h1 (hs.mul_left _)
  · have h3 : w n ^ 2 ≤ w.tailSum n := by
      have h4 := hs.le_tsum 0 fun _ _ => sq_nonneg _
      rwa [add_zero] at h4
    rw [sq (w.tailSum n)]
    exact mul_le_mul_of_nonneg_right h3 (w.tailSum_nonneg n)

section Power

variable {w : StepWeights} {a ζ : ℝ} (ha : 0 ≤ a) (h1 : 1 / 2 < ζ) (h2 : ζ < 1)
  (hw : ∀ i, w i = (a + i + 1) ^ (-ζ))
include ha h1 hw

theorem power_antitone (n k : ℕ) : w (n + k) ≤ w n := by
  rw [hw, hw]
  push_cast
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)



theorem tendsto_power_omitted_tail :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (2 * ζ - 1) * (w.tailSum (n ^ 2) / w.tailSum n)) atTop
      (𝓝 1) := by
  have hp : 0 < 2 * ζ - 1 := by linarith
  have h3 := tendsto_power_tailSum ha h1 hw
  have h4 := h3.comp (tendsto_pow_atTop (α := ℕ) two_ne_zero)
  have h5 := h4.div h3 (one_div_pos.2 hp).ne'
  rw [div_self (one_div_pos.2 hp).ne'] at h5
  refine h5.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h8 := (power_tailSum_pos ha h1 hw hn).ne'
  have h9 : (0 : ℝ) < (n : ℝ) ^ (2 * ζ - 1) := by positivity
  simp only [Function.comp_apply, Pi.div_apply]
  push_cast
  rw [← Real.rpow_natCast_mul hn'.le, mul_comm ((2 : ℕ) : ℝ), Real.rpow_mul_natCast hn'.le]
  field_simp

variable {E : Type u} [MeasurableSpace E] (Q₀ : Measure E) [IsProbabilityMeasure Q₀] {f : E → ℝ}
  {B : ℝ}



theorem power_increment_le (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) {n : ℕ} (hn : 0 < n)
    (x : Fin n → E) :
    ∀ᵐ y ∂(w.continuationLaw Q₀ n x), ∀ k : ℕ, |(√(w.tailSum n))⁻¹ *
      (w.meanPath Q₀ f n x (k + 1) y - w.meanPath Q₀ f n x k y)| ≤
        2 * B * √((2 * ζ - 1) / (a + n + 1)) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (abs_integral_le_of_bound (q := Q₀) hB)
  have hr : 0 < √(w.tailSum n) := Real.sqrt_pos.2 (power_tailSum_pos ha h1 hw hn)
  have h3 : (√(w.tailSum n))⁻¹ * w n ≤ √((2 * ζ - 1) / (a + n + 1)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, inv_pow, Real.sq_sqrt (w.tailSum_nonneg n), ← div_eq_inv_mul]
    exact power_sq_div_tailSum_le ha h1 hw hn
  have h4 : ∀ᵐ y ∂(w.continuationLaw Q₀ n x), ∀ k, w.meanPath Q₀ f n x (k + 1) y =
      w.meanPath Q₀ f n x k y + w (n + k) • (f (y k) - w.meanPath Q₀ f n x k y) :=
    ae_all_iff.2 fun k => w.meanPath_succ Q₀ n x hf.stronglyMeasurable (memLp_of_bound hf hB) k
  filter_upwards [h4] with y hy k
  rw [hy k, add_sub_cancel_left, abs_mul, abs_of_pos (inv_pos.2 hr), smul_eq_mul, abs_mul,
    abs_of_nonneg (w.nonneg _)]
  have h5 : |f (y k) - w.meanPath Q₀ f n x k y| ≤ 2 * B := by
    linarith [abs_sub (f (y k)) (w.meanPath Q₀ f n x k y), hB (y k), w.abs_meanPath_le Q₀ n x hB k y]
  calc (√(w.tailSum n))⁻¹ * (w (n + k) * |f (y k) - w.meanPath Q₀ f n x k y|)
      ≤ (√(w.tailSum n))⁻¹ * (w n * (2 * B)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (power_antitone ha h1 hw n k) h5 (abs_nonneg _)
          (w.nonneg _)) (inv_pos.2 hr).le
    _ = (√(w.tailSum n))⁻¹ * w n * (2 * B) := by ring
    _ ≤ √((2 * ζ - 1) / (a + n + 1)) * (2 * B) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by ring



theorem power_omitted_tail_le (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) {n : ℕ} (hn : 0 < n)
    (x : Fin n → E) :
    (w.tailSum n)⁻¹ * ∫ y, (pathTerminal (w.future Q₀ n) f x y -
        w.meanPath Q₀ f n x (n ^ 2 - n) y) ^ 2 ∂(w.continuationLaw Q₀ n x) ≤
      B ^ 2 * (w.tailSum (n ^ 2) / w.tailSum n) := by
  have hT := power_tailSum_pos ha h1 hw hn
  have h3 := (w.integral_terminal_sub_meanPath_sq_le Q₀ n x (power_tailSum_bounds ha h1 hw hn).1 hf
    hB (n ^ 2 - n)).2
  rw [Nat.add_sub_cancel' (Nat.le_self_pow two_ne_zero n)] at h3
  calc _ ≤ (w.tailSum n)⁻¹ * (B ^ 2 * w.tailSum (n ^ 2)) :=
        mul_le_mul_of_nonneg_left h3 (inv_pos.2 hT).le
    _ = _ := by ring

section Histories

variable {N : ℕ → ℕ}

theorem tendsto_power_horizon (hN : Tendsto N atTop atTop) :
    Tendsto (fun i => w.tailSum (N i + (N i ^ 2 - N i)) / w.tailSum (N i)) atTop (𝓝 0) :=
  ((tendsto_power_tailSum_sq ha h1 hw).comp hN).congr fun i => by
    rw [Function.comp_apply, Nat.add_sub_cancel' (Nat.le_self_pow two_ne_zero (N i))]



theorem power_variation (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) (hN : Tendsto N atTop atTop)
    (x : ∀ i, Fin (N i) → E) {v : ℝ≥0}
    (hv : Tendsto (fun i => featureVariance (w.opinion Q₀ (N i) (x i)) f) atTop (𝓝 v)) :
    Tendsto (fun i => ∫ y, |(w.tailSum (N i))⁻¹ * ∑ j ∈ range (N i ^ 2 - N i),
        w (N i + j) ^ 2 * w.varPath Q₀ f (N i) (x i) j y - v|
          ∂(w.continuationLaw Q₀ (N i) (x i))) atTop (𝓝 0) :=
  w.tendsto_integral_abs_variation_sub Q₀ (isRegular_power ha h1 hw) hf hB hN x hv
    (tendsto_power_horizon ha h1 hw hN)



theorem power_stopped_limit (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) (hN : Tendsto N atTop atTop)
    (x : ∀ i, Fin (N i) → E) {v : ℝ≥0}
    (hv : Tendsto (fun i => featureVariance (w.opinion Q₀ (N i) (x i)) f) atTop (𝓝 v)) :
    Tendsto (fun i => (w.stoppedLaw Q₀ f (N i) (x i) (N i ^ 2 - N i)).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 v).toProbabilityMeasure) :=
  w.tendsto_stoppedLaw Q₀ (isRegular_power ha h1 hw) hf hB hN x hv
    (tendsto_power_horizon ha h1 hw hN)

end Histories

include h2

section Sampling

variable {P : Measure E} [IsProbabilityMeasure P]

theorem tendsto_power_factors :
    Tendsto w.biasFactor atTop (𝓝 0) ∧ Tendsto w.sampleFactor atTop (𝓝 0) := by
  have hr := isRegular_power ha h1 hw
  have hT := w.tendsto_tailSum
  constructor
  · have h3 := (Real.continuous_sqrt.tendsto _).comp ((tendsto_power_bias_zero ha h1 h2 hw).mul hT)
    rw [mul_zero, Real.sqrt_zero] at h3
    refine h3.congr fun n => ?_
    rw [Function.comp_apply, div_mul_cancel₀ _ (hr.pos n).ne', Real.sqrt_sq (w.biasFactor_mem n).1]
  · have h3 := (tendsto_power_ratio_zero ha h1 h2 hw).mul hT
    rw [mul_zero] at h3
    exact h3.congr fun n => div_mul_cancel₀ _ (hr.pos n).ne'

 
theorem power_mean_square_error (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) :
    Tendsto (fun n => (∫ ω, (w.sampleMean Q₀ f n ω - ∫ y, f y ∂P) ^ 2
      ∂(Measure.infinitePi fun _ : ℕ => P)) / w.tailSum n) atTop (𝓝 0) := by
  have h3 := ((tendsto_power_bias_zero ha h1 h2 hw).mul_const
    (‖∫ z, f z ∂Q₀ - ∫ y, f y ∂P‖ ^ 2)).add
      ((tendsto_power_ratio_zero ha h1 h2 hw).mul_const (featureVariance P f))
  rw [zero_mul, zero_mul, add_zero] at h3
  refine h3.congr fun n => ?_
  have h4 := w.integral_sampleMean_sub_sq Q₀ P hf.stronglyMeasurable
    ((memLp_of_bound hf hB).integrable one_le_two) (memLp_of_bound hf hB) n
  simp only [Real.norm_eq_abs, sq_abs] at h4 ⊢
  rw [h4]
  ring

 
theorem power_scaled_error (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) :
    VanishesInProbability P fun n x => ENNReal.ofReal
      |(√(w.tailSum n))⁻¹ * (∫ z, f z ∂(w.opinion Q₀ n x) - ∫ y, f y ∂P)| :=
  w.vanishes_scaled_error Q₀ hf hB (tendsto_power_bias_zero ha h1 h2 hw)
    (tendsto_power_ratio_zero ha h1 h2 hw)

 
theorem power_variance_consistent (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) :
    ConvergesInProbability P (fun n x => featureVariance (w.opinion Q₀ n x) f)
      (featureVariance P f) :=
  w.converges_featureVariance Q₀ hf hB (tendsto_power_factors ha h1 h2 hw).1
    (tendsto_power_factors ha h1 h2 hw).2

 
theorem power_scaled_terminal_variance (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) :
    ConvergesInProbability P (fun n x => featureVariance (w.continuationLaw Q₀ n x)
      (pathTerminal (w.future Q₀ n) f x) / w.tailSum n) (featureVariance P f) :=
  w.converges_scaled_terminal_variance Q₀ (isRegular_power ha h1 hw) hf hB
    (tendsto_power_factors ha h1 h2 hw).1 (tendsto_power_factors ha h1 h2 hw).2



theorem power_conditional_limit (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) {v : ℝ≥0}
    (hv : (v : ℝ) = featureVariance P f) {U : Set (ProbabilityMeasure ℝ)}
    (hU : U ∈ 𝓝 (gaussianReal 0 v).toProbabilityMeasure) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P)
      {ω | (w.scaledLaw Q₀ f n (samplePrefix n ω)).toProbabilityMeasure ∉ U}) atTop (𝓝 0) := by
  refine w.tendsto_measure_scaledLaw_notMem Q₀ P (isRegular_power ha h1 hw) hf hB ?_ hU
  rw [hv]
  exact power_variance_consistent ha h1 h2 hw Q₀ hf hB



theorem power_scaled_endpoints (hf : Measurable f) (hB : ∀ z, |f z| ≤ B) {v : ℝ≥0} (hv0 : v ≠ 0)
    (hv : (v : ℝ) = featureVariance P f) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ConvergesInProbability P (fun n x => (√(w.tailSum n))⁻¹ *
        (lawQuantile (w.terminalLaw Q₀ f n x) (α / 2) - ∫ z, f z ∂(w.opinion Q₀ n x)))
          (-(√v * normalQuantile (1 - α / 2))) ∧
      ConvergesInProbability P (fun n x => (√(w.tailSum n))⁻¹ *
        (lawQuantile (w.terminalLaw Q₀ f n x) (1 - α / 2) - ∫ z, f z ∂(w.opinion Q₀ n x)))
          (√v * normalQuantile (1 - α / 2)) := by
  have hp1 : α / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hp2 : 1 - α / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hcons := power_variance_consistent ha h1 h2 hw Q₀ (P := P) hf hB
  rw [← hv] at hcons
  constructor
  · have h3 := w.converges_scaled_quantile Q₀ (isRegular_power ha h1 hw) hf hB hv0 hcons hp1
    have h4 : normalQuantile (α / 2) = -normalQuantile (1 - α / 2) := by
      rw [normalQuantile_one_sub hp1.1 hp1.2, neg_neg]
    rwa [h4, mul_neg] at h3
  · exact w.converges_scaled_quantile Q₀ (isRegular_power ha h1 hw) hf hB hv0 hcons hp2

end Sampling

end Power

end StepWeights

end CovarianceLoss.SpectralCollapse
