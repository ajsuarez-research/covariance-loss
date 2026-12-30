import CovarianceLoss.GaussianInterval.PrintedKernelRoute
import CovarianceLoss.GeneralGains.AdaptedTails


















namespace CovarianceLoss.MeasureValuedUrn

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open CovarianceLoss.FixedKernel (StableLimit normalKernel)
open scoped ENNReal NNReal Topology

section Real



theorem tendsto_ofReal_tail {x : ℕ → ℝ} {v : ℝ} (h0 : ∀ k, 0 ≤ x k) (h1 : Summable x)
    (h2 : Tendsto (fun n : ℕ => (n : ℝ) * ∑' j, x (n + j)) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1) * ∑' j, ENNReal.ofReal (x (n + j))) atTop
      (𝓝 (ENNReal.ofReal v)) := by
  have h3 : Tendsto (fun n : ℕ => ∑' j, x (n + j)) atTop (𝓝 0) :=
    (tendsto_sum_nat_add x).congr fun n => tsum_congr fun j => by rw [add_comm]
  have h4 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * ∑' j, x (n + j)) atTop (𝓝 v) := by
    have h5 := h2.add h3
    rw [add_zero] at h5
    exact h5.congr fun n => by ring
  refine ((ENNReal.continuous_ofReal.tendsto _).comp h4).congr fun n => ?_
  have h6 : Summable fun j => x (n + j) :=
    ((summable_nat_add_iff n).2 h1).congr fun j => by rw [add_comm j n]
  rw [Function.comp_apply, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_tsum_of_nonneg (fun _ => h0 _) h6,
    ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]

theorem summable_div_succ_sq {b : ℕ → ℝ} {C : ℝ} (h0 : ∀ k, 0 ≤ b k) (h1 : ∀ k, b k ≤ C) :
    Summable fun k : ℕ => b k / ((k : ℝ) + 1) ^ 2 :=
  Summable.of_nonneg_of_le (fun k => div_nonneg (h0 k) (sq_nonneg _))
    (fun k => (div_le_div_of_nonneg_right (h1 k) (sq_nonneg _)).trans_eq (mul_one_div _ _).symm)
      (FixedKernel.summable_one_div_succ_sq.mul_left C)

theorem le_add_pow_four_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : a ≤ b + a ^ 4 / b ^ 3 := by
  rcases le_total a b with h | h
  · have h1 : 0 ≤ a ^ 4 / b ^ 3 := by positivity
    linarith
  · have h1 : a ≤ a ^ 4 / b ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      calc a * b ^ 3 ≤ a * a ^ 3 := by gcongr
        _ = a ^ 4 := by ring
    linarith

theorem add_pow_four_le (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h9 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  have h10 := pow_le_pow_left₀ (sq_nonneg _) h9 2
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]

end Real

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m₀}
  {X : ℕ → Ω → ℝ} {U V Z : Ω → ℝ}



theorem ae_tendsto_tail_and_average_sq [IsProbabilityMeasure μ] {D : ℕ → Ω → ℝ} {W : Ω → ℝ}
    {b : ℕ → ℝ} {C : ℝ} (hD : ∀ k, StronglyMeasurable[𝒢 (k + 1)] (D k))
    (hb : ∀ᵐ ω ∂μ, ∀ k, |D k ω| ≤ b k) (hC : ∀ k, ∫ ω, D k ω ^ 4 ∂μ ≤ C)
    (hW : ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[fun ω' => D n ω' ^ 2 | 𝒢 n]) ω) atTop (𝓝 (W ω))) :
    ∀ᵐ ω ∂μ, (Summable fun k : ℕ => D k ω ^ 2 / ((k : ℝ) + 1) ^ 2) ∧
      Tendsto (fun K : ℕ => (K : ℝ) * ∑' k : ℕ, D (K + k) ω ^ 2 / (((K + k : ℕ) : ℝ) + 1) ^ 2)
        atTop (𝓝 (W ω)) ∧
      Tendsto (fun K : ℕ => (K : ℝ)⁻¹ * ∑ k ∈ range K, D k ω ^ 2) atTop (𝓝 (W ω)) := by
  have h1 (k : ℕ) : StronglyMeasurable[𝒢 (k + 1)] fun ω => D k ω ^ 2 := (hD k).pow 2
  have h2 (k : ℕ) : MemLp (fun ω => D k ω ^ 2) 2 μ := by
    refine MemLp.of_bound ((h1 k).mono (𝒢.le _)).aestronglyMeasurable (b k ^ 2) ?_
    filter_upwards [hb] with ω hω
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hω k) 2
  have h3 (k : ℕ) : ∫ ω, (D k ω ^ 2) ^ 2 ∂μ ≤ C := by
    simp only [← pow_mul]
    exact hC k
  exact GeneralGains.ae_tendsto_tail_and_average_succ h1 h2
    (summable_div_succ_sq (fun k => integral_nonneg fun ω => sq_nonneg _) h3) hW

 
noncomputable def scaledStep (μ : Measure Ω) (𝒢 : Filtration ℕ m₀) (X : ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  ((n : ℝ) + 1) * (predictedMean μ 𝒢 X n ω - predictedMean μ 𝒢 X (n + 1) ω)




structure FourthMomentSteps (μ : Measure Ω) (𝒢 : Filtration ℕ m₀) (X : ℕ → Ω → ℝ) (U V : Ω → ℝ) :
    Prop where
  adapted : ∀ n, StronglyMeasurable[𝒢 (n + 1)] (X n)
  bounded : ∃ B : ℝ, ∀ n ω, |X n ω| ≤ B
  martingale : ∀ n, μ[predictedMean μ 𝒢 X (n + 1) | 𝒢 n] =ᵐ[μ] predictedMean μ 𝒢 X n
  fourth : ∃ C : ℝ, ∀ n, ∫ ω, scaledStep μ 𝒢 X n ω ^ 4 ∂μ ≤ C
  tendsto_step : ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[fun ω' => scaledStep μ 𝒢 X n ω' ^ 2 | 𝒢 n]) ω)
    atTop (𝓝 (V ω))
  tendsto_error : ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[fun ω' => (X n ω' - predictedMean μ 𝒢 X n ω' +
    scaledStep μ 𝒢 X n ω') ^ 2 | 𝒢 n]) ω) atTop (𝓝 (U ω))

theorem stronglyMeasurable_scaledStep (n : ℕ) :
    StronglyMeasurable[𝒢 (n + 1)] (scaledStep μ 𝒢 X n) :=
  (((stronglyAdapted_predictedMean n).mono (𝒢.mono n.le_succ)).sub
    (stronglyAdapted_predictedMean (n + 1))).const_mul _

namespace FourthMomentSteps

variable [IsProbabilityMeasure μ]

theorem exists_bounds (h : FourthMomentSteps μ 𝒢 X U V) : ∃ B : ℝ, 0 ≤ B ∧
    (∀ n ω, |X n ω| ≤ B) ∧ (∀ᵐ ω ∂μ, ∀ n, |predictedMean μ 𝒢 X n ω| ≤ B) ∧
      ∀ᵐ ω ∂μ, ∀ n, |scaledStep μ 𝒢 X n ω| ≤ ((n : ℝ) + 1) * (2 * B) := by
  obtain ⟨B, hB⟩ := h.bounded
  have hB0 : 0 ≤ B := by
    obtain ⟨ω, -⟩ := (inferInstance : (ae μ).NeBot).nonempty_of_mem univ_mem
    exact (abs_nonneg _).trans (hB 0 ω)
  have h1 : ∀ᵐ ω ∂μ, ∀ n, |predictedMean μ 𝒢 X n ω| ≤ B :=
    FixedKernel.ae_abs_condExp_le (ℱ := 𝒢) hB
  refine ⟨B, hB0, hB, h1, ?_⟩
  filter_upwards [h1] with ω hω n
  rw [scaledStep, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (by positivity)
  linarith [hω n, hω (n + 1)]

omit [IsProbabilityMeasure μ] in
theorem aestronglyMeasurable_scaledStep (n : ℕ) :
    AEStronglyMeasurable (scaledStep μ 𝒢 X n) μ :=
  ((stronglyMeasurable_scaledStep n).mono (𝒢.le _)).aestronglyMeasurable

theorem integrable_fourth (h : FourthMomentSteps μ 𝒢 X U V) (n : ℕ) :
    Integrable (fun ω => scaledStep μ 𝒢 X n ω ^ 4) μ := by
  obtain ⟨B, hB0, -, -, h1⟩ := h.exists_bounds
  refine Integrable.of_bound ((aestronglyMeasurable_scaledStep n).pow 4)
    ((((n : ℝ) + 1) * (2 * B)) ^ 4) ?_
  filter_upwards [h1] with ω hω
  rw [norm_pow, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hω n) 4

 
theorem smallDrift (h : FourthMomentSteps μ 𝒢 X U V) : SmallDrift μ 𝒢 X where
  adapted := h.adapted
  squares := by
    obtain ⟨B, hB⟩ := h.bounded
    exact uniformIntegrable_of_abs_le one_le_two ENNReal.ofNat_ne_top
      (fun n => ((h.adapted n).mono (𝒢.le _)).aestronglyMeasurable) hB
  drift := by
    have h1 (n : ℕ) : ∫ ω, ((μ[predictedMean μ 𝒢 X (n + 1) | 𝒢 n]) ω -
        predictedMean μ 𝒢 X n ω) ^ 2 ∂μ = 0 := by
      rw [← integral_zero Ω ℝ (μ := μ)]
      refine integral_congr_ae ?_
      filter_upwards [h.martingale n] with ω h2
      rw [h2, sub_self, zero_pow two_ne_zero]
    simp only [h1, mul_zero]
    exact tendsto_const_nhds

omit [IsProbabilityMeasure μ] in
 
theorem weighted_drift_ne_top (h : FourthMomentSteps μ 𝒢 X U V) :
    ∑' k : ℕ, ENNReal.ofReal √((k : ℝ) + 1) * ∫⁻ ω, ENNReal.ofReal
      |(μ[predictedMean μ 𝒢 X (k + 1) | 𝒢 k]) ω - predictedMean μ 𝒢 X k ω| ∂μ ≠ ∞ := by
  have h2 (k : ℕ) : ∫⁻ ω, ENNReal.ofReal
      |(μ[predictedMean μ 𝒢 X (k + 1) | 𝒢 k]) ω - predictedMean μ 𝒢 X k ω| ∂μ = 0 := by
    rw [← lintegral_zero (μ := μ)]
    refine lintegral_congr_ae ?_
    filter_upwards [h.martingale k] with ω h2
    rw [h2, sub_self, abs_zero, ENNReal.ofReal_zero]
  simp only [h2, mul_zero, tsum_zero]
  exact ENNReal.zero_ne_top

 
theorem lintegral_fourth_le (h : FourthMomentSteps μ 𝒢 X U V) {C : ℝ}
    (hC : ∀ n, ∫ ω, scaledStep μ 𝒢 X n ω ^ 4 ∂μ ≤ C) {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (scaledStep μ 𝒢 X n ω ^ 4 * c) ∂μ ≤ ENNReal.ofReal (C * c) := by
  rw [← ofReal_integral_eq_lintegral_ofReal ((h.integrable_fourth n).mul_const c)
    (ae_of_all _ fun ω => by positivity), integral_mul_const]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hC n) hc)

 
theorem lintegral_sup_ne_top (h : FourthMomentSteps μ 𝒢 X U V) :
    ∫⁻ ω, ⨆ k : ℕ, ENNReal.ofReal (√((k : ℝ) + 1) *
      |predictedMean μ 𝒢 X k ω - predictedMean μ 𝒢 X (k + 1) ω|) ∂μ ≠ ∞ := by
  obtain ⟨C, hC⟩ := h.fourth
  have h1 (k : ℕ) (ω : Ω) : √((k : ℝ) + 1) *
      |predictedMean μ 𝒢 X k ω - predictedMean μ 𝒢 X (k + 1) ω| ≤
        1 + scaledStep μ 𝒢 X k ω ^ 4 * (1 / ((k : ℝ) + 1) ^ 2) := by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h2 := le_add_pow_four_div (a := √((k : ℝ) + 1) *
      |predictedMean μ 𝒢 X k ω - predictedMean μ 𝒢 X (k + 1) ω|) (by positivity) one_pos
    have h3 : √((k : ℝ) + 1) ^ 4 = ((k : ℝ) + 1) ^ 2 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hk.le]
    have h4 (x : ℝ) : |x| ^ 4 = x ^ 4 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
    refine h2.trans (le_of_eq ?_)
    rw [mul_pow, h3, h4, scaledStep]
    field_simp
  have h5 (ω : Ω) : ⨆ k : ℕ, ENNReal.ofReal (√((k : ℝ) + 1) *
      |predictedMean μ 𝒢 X k ω - predictedMean μ 𝒢 X (k + 1) ω|) ≤
        1 + ∑' k : ℕ, ENNReal.ofReal (scaledStep μ 𝒢 X k ω ^ 4 * (1 / ((k : ℝ) + 1) ^ 2)) := by
    refine iSup_le fun k => (ENNReal.ofReal_le_ofReal (h1 k ω)).trans ?_
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
    gcongr
    exact le_tsum (f := fun k : ℕ =>
      ENNReal.ofReal (scaledStep μ 𝒢 X k ω ^ 4 * (1 / ((k : ℝ) + 1) ^ 2))) k
  refine ne_top_of_le_ne_top ?_ (lintegral_mono h5)
  have h6 (k : ℕ) : AEMeasurable (fun ω =>
      ENNReal.ofReal (scaledStep μ 𝒢 X k ω ^ 4 * (1 / ((k : ℝ) + 1) ^ 2))) μ :=
    ((h.integrable_fourth k).mul_const _).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum h6]
  refine ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ?_⟩
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun k =>
    h.lintegral_fourth_le hC (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) ^ 2) k)
  exact (FixedKernel.summable_one_div_succ_sq.mul_left C).tsum_ofReal_ne_top



theorem tendsto_largest (h : FourthMomentSteps μ 𝒢 X U V) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (√(n : ℝ))⁻¹ * ∫⁻ ω, ⨆ k ∈ range n,
      ENNReal.ofReal (((k : ℝ) + 1) *
        |predictedMean μ 𝒢 X k ω - predictedMean μ 𝒢 X (k + 1) ω|) ∂μ) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := h.fourth
  have hC0 : 0 ≤ C := (integral_nonneg fun ω => by positivity).trans (hC 0)
  have hsq : Tendsto (fun n : ℕ => √√(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 + C) * (√√(n : ℝ))⁻¹)) atTop (𝓝 0) := by
    have h2 := (ENNReal.continuous_ofReal.tendsto _).comp (hsq.inv_tendsto_atTop.const_mul (1 + C))
    rw [mul_zero, ENNReal.ofReal_zero] at h2
    exact h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨l, hl⟩ : ∃ l, l = √√(n : ℝ) := ⟨_, rfl⟩
  have hl0 : 0 < l := hl ▸ Real.sqrt_pos.2 (Real.sqrt_pos.2 hn')
  have hl2 : l ^ 2 = √(n : ℝ) := hl ▸ Real.sq_sqrt (Real.sqrt_nonneg _)
  have hl4 : l ^ 4 = n := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, hl2, Real.sq_sqrt hn'.le]
  have h3 (ω : Ω) : ⨆ k ∈ range n, ENNReal.ofReal (((k : ℝ) + 1) *
      |predictedMean μ 𝒢 X k ω - predictedMean μ 𝒢 X (k + 1) ω|) ≤ ENNReal.ofReal l +
        ∑ k ∈ range n, ENNReal.ofReal (scaledStep μ 𝒢 X k ω ^ 4 * (1 / l ^ 3)) := by
    refine iSup₂_le fun k hk => ?_
    have h4 : ((k : ℝ) + 1) * |predictedMean μ 𝒢 X k ω - predictedMean μ 𝒢 X (k + 1) ω| =
        |scaledStep μ 𝒢 X k ω| := by
      rw [scaledStep, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
    have h5 := le_add_pow_four_div (abs_nonneg (scaledStep μ 𝒢 X k ω)) hl0
    have h6 : |scaledStep μ 𝒢 X k ω| ^ 4 / l ^ 3 = scaledStep μ 𝒢 X k ω ^ 4 * (1 / l ^ 3) := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul, mul_one_div]
    rw [h4]
    refine (ENNReal.ofReal_le_ofReal h5).trans ?_
    rw [h6, ENNReal.ofReal_add hl0.le (by positivity)]
    gcongr
    exact single_le_sum (f := fun k =>
      ENNReal.ofReal (scaledStep μ 𝒢 X k ω ^ 4 * (1 / l ^ 3))) (fun _ _ => zero_le) hk
  have h7 (k : ℕ) : AEMeasurable (fun ω =>
      ENNReal.ofReal (scaledStep μ 𝒢 X k ω ^ 4 * (1 / l ^ 3))) μ :=
    ((h.integrable_fourth k).mul_const _).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have h8 : ∫⁻ ω, ⨆ k ∈ range n, ENNReal.ofReal (((k : ℝ) + 1) *
      |predictedMean μ 𝒢 X k ω - predictedMean μ 𝒢 X (k + 1) ω|) ∂μ ≤
        ENNReal.ofReal (l + n * (C * (1 / l ^ 3))) := by
    refine (lintegral_mono h3).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_finsetSum' _ fun k _ => h7 k, ENNReal.ofReal_add hl0.le (by positivity)]
    gcongr
    refine (sum_le_sum fun k _ => h.lintegral_fourth_le hC
      (by positivity : (0 : ℝ) ≤ 1 / l ^ 3) k).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul, ENNReal.ofReal_mul hn'.le, ENNReal.ofReal_natCast]
  refine (mul_le_mul_right h8 _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← hl, ← hl2, ← hl4]
  congr 1
  field_simp



theorem ae_tendsto_realized (h : FourthMomentSteps μ 𝒢 X U V) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1) * ∑' j, ENNReal.ofReal
      ((predictedMean μ 𝒢 X (n + j) ω - predictedMean μ 𝒢 X (n + j + 1) ω) ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (V ω))) := by
  obtain ⟨C, hC⟩ := h.fourth
  obtain ⟨B, -, -, -, hb⟩ := h.exists_bounds
  filter_upwards [ae_tendsto_tail_and_average_sq stronglyMeasurable_scaledStep hb hC
    h.tendsto_step] with ω ⟨h2, h3, _⟩
  have h4 (k : ℕ) : scaledStep μ 𝒢 X k ω ^ 2 / ((k : ℝ) + 1) ^ 2 =
      (predictedMean μ 𝒢 X k ω - predictedMean μ 𝒢 X (k + 1) ω) ^ 2 := by
    rw [scaledStep, mul_pow, mul_div_cancel_left₀ _ (by positivity)]
  simp only [h4] at h2 h3
  exact tendsto_ofReal_tail (x := fun k =>
    (predictedMean μ 𝒢 X k ω - predictedMean μ 𝒢 X (k + 1) ω) ^ 2) (fun _ => sq_nonneg _) h2 h3

 
theorem ae_tendsto_average (h : FourthMomentSteps μ 𝒢 X U V) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ k ∈ range n,
      (X k ω - predictedMean μ 𝒢 X k ω + scaledStep μ 𝒢 X k ω) ^ 2) atTop (𝓝 (U ω)) := by
  obtain ⟨C, hC⟩ := h.fourth
  obtain ⟨B, hB0, hB, hZ, hb⟩ := h.exists_bounds
  have hd : ∀ᵐ ω ∂μ, ∀ k, |X k ω - predictedMean μ 𝒢 X k ω| ≤ 2 * B := by
    filter_upwards [hZ] with ω hω k
    refine (abs_sub _ _).trans ?_
    linarith [hB k ω, hω k]
  have hm (k : ℕ) : StronglyMeasurable[𝒢 (k + 1)] fun ω =>
      X k ω - predictedMean μ 𝒢 X k ω + scaledStep μ 𝒢 X k ω :=
    ((h.adapted k).sub ((stronglyAdapted_predictedMean k).mono (𝒢.mono k.le_succ))).add
      (stronglyMeasurable_scaledStep k)
  have h1 : ∀ᵐ ω ∂μ, ∀ k, |X k ω - predictedMean μ 𝒢 X k ω + scaledStep μ 𝒢 X k ω| ≤
      2 * B + ((k : ℝ) + 1) * (2 * B) := by
    filter_upwards [hb, hd] with ω h2 h3 k
    exact (abs_add_le _ _).trans (add_le_add (h3 k) (h2 k))
  have h2 (k : ℕ) : ∫ ω, (X k ω - predictedMean μ 𝒢 X k ω + scaledStep μ 𝒢 X k ω) ^ 4 ∂μ ≤
      8 * ((2 * B) ^ 4 + C) := by
    have h5 : ∫ ω, (X k ω - predictedMean μ 𝒢 X k ω + scaledStep μ 𝒢 X k ω) ^ 4 ∂μ ≤
        ∫ ω, 8 * ((2 * B) ^ 4 + scaledStep μ 𝒢 X k ω ^ 4) ∂μ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun ω => by positivity)
        (((integrable_const _).add (h.integrable_fourth k)).const_mul 8) ?_
      filter_upwards [hd] with ω hω
      have h6 : (X k ω - predictedMean μ 𝒢 X k ω) ^ 4 ≤ (2 * B) ^ 4 := by
        have h7 := pow_le_pow_left₀ (abs_nonneg _) (hω k) 4
        rwa [show 4 = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul] at h7
      refine (add_pow_four_le _ _).trans ?_
      gcongr
    rw [integral_const_mul, integral_add (integrable_const _) (h.integrable_fourth k),
      integral_const, probReal_univ, one_smul] at h5
    refine h5.trans ?_
    gcongr
    exact hC k
  exact (ae_tendsto_tail_and_average_sq hm h1 h2 h.tendsto_error).mono fun ω hω => hω.2.2

omit [IsProbabilityMeasure μ] in
 
theorem ae_nonneg_step (h : FourthMomentSteps μ 𝒢 X U V) : ∀ᵐ ω ∂μ, 0 ≤ V ω := by
  have h1 (n : ℕ) : 0 ≤ᵐ[μ] μ[fun ω => scaledStep μ 𝒢 X n ω ^ 2 | 𝒢 n] :=
    condExp_nonneg (ae_of_all _ fun ω => sq_nonneg _)
  filter_upwards [h.tendsto_step, ae_all_iff.2 h1] with ω h2 h3
  exact ge_of_tendsto' h2 h3

omit [IsProbabilityMeasure μ] in
 
theorem ae_nonneg_error (h : FourthMomentSteps μ 𝒢 X U V) : ∀ᵐ ω ∂μ, 0 ≤ U ω := by
  have h1 (n : ℕ) : 0 ≤ᵐ[μ] μ[fun ω => (X n ω - predictedMean μ 𝒢 X n ω +
      scaledStep μ 𝒢 X n ω) ^ 2 | 𝒢 n] := condExp_nonneg (ae_of_all _ fun ω => sq_nonneg _)
  filter_upwards [h.tendsto_error, ae_all_iff.2 h1] with ω h2 h3
  exact ge_of_tendsto' h2 h3



theorem convergesConditionally (h : FourthMomentSteps μ 𝒢 X U V)
    (hZ : ∀ᵐ ω ∂μ, Tendsto (fun n => predictedMean μ 𝒢 X n ω) atTop (𝓝 (Z ω)))
    (hV : Measurable V) :
    ConvergesConditionally μ (fun n => 𝒢 n) (limitError μ 𝒢 X Z) (randomNormal 0 V) :=
  convergesConditionally_limitError h.smallDrift.uniformIntegrable_predictedMean
    h.weighted_drift_ne_top h.lintegral_sup_ne_top hZ hV h.ae_nonneg_step h.ae_tendsto_realized



theorem stableLimit_average (h : FourthMomentSteps μ 𝒢 X U V) (hU : Measurable U) :
    StableLimit μ (averageError μ 𝒢 X) (normalKernel hU) := by
  refine h.smallDrift.stableLimit_averageError h.tendsto_largest hU
    (tendstoInMeasure_of_tendsto_ae (fun n => ?_) h.ae_tendsto_average)
  exact ((Finset.measurable_fun_sum _ fun k _ =>
    ((((h.adapted k).mono (𝒢.le _)).measurable.sub (measurable_predictedMean k)).add
      ((stronglyMeasurable_scaledStep k).mono (𝒢.le _)).measurable).pow_const 2).const_mul
        _).aestronglyMeasurable

 
theorem vectorStableLimit (h : FourthMomentSteps μ 𝒢 X U V)
    (hZ : ∀ᵐ ω ∂μ, Tendsto (fun n => predictedMean μ 𝒢 X n ω) atTop (𝓝 (Z ω)))
    (hU : Measurable U) (hV : Measurable V) :
    GeneralGains.VectorStableLimit μ
      (fun n ω => (averageError μ 𝒢 X n ω, limitError μ 𝒢 X Z n ω))
        (normalKernel hU ×ₖ normalKernel hV) :=
  h.smallDrift.vectorStableLimit_errors_of hZ (h.stableLimit_average hU)
    ((h.convergesConditionally hZ hV).stronglyStableLimit_limitError hV
      (aemeasurable_of_tendsto_metrizable_ae _
        (fun n => (measurable_predictedMean n).aemeasurable) hZ))

 
theorem stableLimit_total (h : FourthMomentSteps μ 𝒢 X U V)
    (hZ : ∀ᵐ ω ∂μ, Tendsto (fun n => predictedMean μ 𝒢 X n ω) atTop (𝓝 (Z ω)))
    (hU : Measurable U) (hV : Measurable V) :
    StableLimit μ (fun n ω => √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ j ∈ range n, X j ω - Z ω))
      (normalKernel (hU.add hV)) := by
  simpa only [averageError_add_limitError] using stableLimit_add_normal
    (h.vectorStableLimit hZ hU hV) h.ae_nonneg_error h.ae_nonneg_step

end FourthMomentSteps

end CovarianceLoss.MeasureValuedUrn
