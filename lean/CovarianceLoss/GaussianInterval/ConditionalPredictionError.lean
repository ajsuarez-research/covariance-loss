import CovarianceLoss.GaussianInterval.PredictionErrorLimits













namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.FixedKernel
open scoped ENNReal NNReal Topology BoundedContinuousFunction

section Real

variable {d z : ℕ → ℝ}

 
theorem tsum_ofReal_sqrt_mul_le (d : ℕ → ℝ) (n : ℕ) : ∑' j, ENNReal.ofReal |√(n : ℝ) * d (n + j)| ≤
    ∑' k : ℕ, ENNReal.ofReal (√(((k + n : ℕ) : ℝ) + 1) * |d (k + n)|) := by
  refine tsum_le_tsum fun j => ?_
  rw [add_comm j n, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_)
    (abs_nonneg _))
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) j]

theorem tsum_ofReal_abs_le_weighted (d : ℕ → ℝ) : ∑' j, ENNReal.ofReal |d j| ≤
    ∑' k : ℕ, ENNReal.ofReal (√((k : ℝ) + 1) * |d k|) := by
  refine tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (abs_nonneg _) ?_)
  exact Real.one_le_sqrt.2 (by linarith [Nat.cast_nonneg (α := ℝ) j])

 
theorem tendsto_sqrt_mul_sum_sub (hd : ∑' k : ℕ, ENNReal.ofReal (√((k : ℝ) + 1) * |d k|) ≠ ∞) :
    Tendsto (fun n : ℕ => √(n : ℝ) * (∑ k ∈ range n, d k - ∑' k, d k)) atTop (𝓝 0) := by
  have h1 : ∑' j, ENNReal.ofReal |d j| ≠ ∞ := ne_top_of_le_ne_top hd (tsum_ofReal_abs_le_weighted d)
  have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal |√(n : ℝ) *
      (∑ k ∈ range n, d k - ∑' k, d k)|) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_sum_nat_add _ hd) (fun _ => zero_le)
      fun n => le_trans ?_ (tsum_ofReal_sqrt_mul_le d n)
    beta_reduce
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine (mul_le_mul_right (ofReal_abs_sum_sub_tsum_le h1 n) _).trans (le_of_eq ?_)
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
  refine (tendsto_zero_iff_abs_tendsto_zero _).2 (h3.congr fun n => ?_)
  exact ENNReal.toReal_ofReal (abs_nonneg _)

 
theorem tendsto_natCast_mul_of_succ {x : ℕ → ℝ≥0∞} {v : ℝ≥0∞}
    (h : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1) * x n) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ => (n : ℝ≥0∞) * x n) atTop (𝓝 v) := by
  have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ) / (n + 1))) atTop (𝓝 1) := by
    have h2 := (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_natCast_div_add_atTop (1 : ℝ))
    rw [ENNReal.ofReal_one] at h2
    exact h2
  have h2 := ENNReal.Tendsto.mul h1 (Or.inl one_ne_zero) h (Or.inr ENNReal.one_ne_top)
  rw [one_mul] at h2
  refine h2.congr fun n => ?_
  have h3 : (n : ℝ≥0∞) + 1 = ENNReal.ofReal ((n : ℝ) + 1) := by
    rw [ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one]
  rw [← mul_assoc, h3, ← ENNReal.ofReal_mul (by positivity),
    div_mul_cancel₀ _ (by positivity : (n : ℝ) + 1 ≠ 0), ENNReal.ofReal_natCast]

 
theorem tendsto_mul_tsum_sq_of_weighted (hd : ∑' k : ℕ, ENNReal.ofReal (√((k : ℝ) + 1) * |d k|) ≠ ∞)
    {v : ℝ≥0∞} (hz : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1) *
      ∑' j, ENNReal.ofReal ((z (n + j) - z (n + j + 1)) ^ 2)) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ => (n : ℝ≥0∞) *
      ∑' j, ENNReal.ofReal ((z (n + j) - z (n + j + 1) + d (n + j)) ^ 2)) atTop (𝓝 v) := by
  have h5 := tendsto_tsum_sq_add
    (a := fun (n : ℕ) j => √(n : ℝ) * (z (n + j) - z (n + j + 1)))
    (b := fun (n : ℕ) j => √(n : ℝ) * d (n + j)) (v := v) ?_ ?_
  · refine h5.congr fun n => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [← mul_add, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
      ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  · refine (tendsto_natCast_mul_of_succ hz).congr fun n => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), ENNReal.ofReal_mul (Nat.cast_nonneg n),
      ENNReal.ofReal_natCast]
  · have h6 := ENNReal.Tendsto.pow (n := 2) (ENNReal.tendsto_sum_nat_add _ hd)
    rw [zero_pow two_ne_zero] at h6
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h6 (fun _ => zero_le)
      fun n => (tsum_ofReal_sq_le_sq _).trans (pow_le_pow_left (tsum_ofReal_sqrt_mul_le d n) 2)

 
theorem iSup_ofReal_sqrt_mul_add_le (d z : ℕ → ℝ) :
    ⨆ k : ℕ, ENNReal.ofReal (√(k : ℝ) * |z k - z (k + 1) + d k|) ≤
      (⨆ k : ℕ, ENNReal.ofReal (√((k : ℝ) + 1) * |z k - z (k + 1)|)) +
        ∑' k : ℕ, ENNReal.ofReal (√((k : ℝ) + 1) * |d k|) := by
  refine iSup_le fun k => ?_
  have h3 : √(k : ℝ) * |z k - z (k + 1) + d k| ≤
      √((k : ℝ) + 1) * |z k - z (k + 1)| + √((k : ℝ) + 1) * |d k| := by
    rw [← mul_add]
    exact mul_le_mul (Real.sqrt_le_sqrt (by linarith)) (abs_add_le _ _) (abs_nonneg _)
      (Real.sqrt_nonneg _)
  refine (ENNReal.ofReal_le_ofReal h3).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (le_iSup (fun k : ℕ => ENNReal.ofReal (√((k : ℝ) + 1) * |z k - z (k + 1)|)) k)
    (le_tsum (fun k : ℕ => ENNReal.ofReal (√((k : ℝ) + 1) * |d k|)) k)

end Real

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒢 : Filtration ℕ m₀} {Z : ℕ → Ω → ℝ}



theorem convergesConditionally_of_drift (hZa : StronglyAdapted 𝒢 Z) (hZ : UniformIntegrable Z 1 μ)
    (hδ : ∑' k : ℕ, ENNReal.ofReal √((k : ℝ) + 1) *
      ∫⁻ ω, ENNReal.ofReal |condDrift μ 𝒢 Z k ω| ∂μ ≠ ∞)
    (hsup : ∫⁻ ω, ⨆ k : ℕ, ENNReal.ofReal (√((k : ℝ) + 1) * |Z k ω - Z (k + 1) ω|) ∂μ ≠ ∞)
    {Z' : Ω → ℝ} (hZ' : ∀ᵐ ω ∂μ, Tendsto (fun n => Z n ω) atTop (𝓝 (Z' ω))) {V : Ω → ℝ}
    (hV : Measurable V) (hV0 : ∀ᵐ ω ∂μ, 0 ≤ V ω)
    (hsq : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1) *
      ∑' j, ENNReal.ofReal ((Z (n + j) ω - Z (n + j + 1) ω) ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (V ω)))) :
    ConvergesConditionally μ (fun n => 𝒢 n) (fun (n : ℕ) ω => √(n : ℝ) * (Z n ω - Z' ω))
      (randomNormal 0 V) := by
  have hZi (n : ℕ) : Integrable (Z n) μ := memLp_one_iff_integrable.1 (hZ.memLp one_ne_zero n)
  have hZm (n : ℕ) : Measurable (Z n) := ((hZa n).mono (𝒢.le n)).measurable
  have hwm (k : ℕ) : Measurable fun ω => ENNReal.ofReal (√((k : ℝ) + 1) * |condDrift μ 𝒢 Z k ω|) :=
    ((measurable_condDrift k).norm.const_mul _).ennreal_ofReal
  have hW : Measurable fun ω => ∑' k : ℕ,
      ENNReal.ofReal (√((k : ℝ) + 1) * |condDrift μ 𝒢 Z k ω|) := Measurable.tsum hwm
  have hδ' : ∫⁻ ω, ∑' k : ℕ, ENNReal.ofReal (√((k : ℝ) + 1) * |condDrift μ 𝒢 Z k ω|) ∂μ ≠ ∞ := by
    rw [lintegral_tsum fun k => (hwm k).aemeasurable]
    refine ne_of_eq_of_ne (tsum_congr fun k => ?_) hδ
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun ω => ENNReal.ofReal_mul (Real.sqrt_nonneg _)
  have hδ0 : ∫⁻ ω, tailDrift μ 𝒢 Z 0 ω ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top hδ' (lintegral_mono fun ω => ?_)
    simp only [tailDrift, zero_add]
    exact tsum_ofReal_abs_le_weighted fun k => condDrift μ 𝒢 Z k ω
  have hae : ∀ᵐ ω ∂μ, ∑' k : ℕ, ENNReal.ofReal (√((k : ℝ) + 1) * |condDrift μ 𝒢 Z k ω|) ≠ ∞ := by
    filter_upwards [ae_lt_top hW hδ'] with ω hω using hω.ne
  obtain ⟨hZ'i, -, h2⟩ := tendsto_eLpNorm_of_drift hZ hδ0 hZ'
  have hTm := (aestronglyMeasurable_totalDrift hδ0).aemeasurable
  have hSm (n : ℕ) : Measurable fun ω => ∑ k ∈ range n, condDrift μ 𝒢 Z k ω :=
    Finset.measurable_fun_sum _ fun k _ => measurable_condDrift k
  have hLm (n : ℕ) : Measurable (martingalePart Z 𝒢 μ n) := by
    have h6 : martingalePart Z 𝒢 μ n = fun ω => Z n ω - ∑ k ∈ range n, condDrift μ 𝒢 Z k ω :=
      funext fun ω => martingalePart_apply n ω
    rw [h6]
    exact (hZm n).sub (hSm n)
  have hR : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => √(n : ℝ) *
      (∑ k ∈ range n, condDrift μ 𝒢 Z k ω - totalDrift μ 𝒢 Z ω)) atTop (𝓝 0) := by
    filter_upwards [hae] with ω hω using tendsto_sqrt_mul_sum_sub hω
  have hmain := crimaldi_martingale (μ := μ) (𝒢 := 𝒢) (U := V)
    (martingale_martingalePart hZa hZi) (hZ'i.sub (integrable_totalDrift hδ0)) h2 ?_ hV0 ?_
  · have h3 := hmain.add_negligible (fun n => 𝒢.le n) (asymptoticField_iSup 𝒢) (iSup_le 𝒢.le)
      (measurable_randomNormal measurable_const hV) (fun n => ((hLm n).aemeasurable.sub
        (hZ'i.aestronglyMeasurable.aemeasurable.sub hTm)).const_mul √(n : ℝ))
      (fun n => ((hSm n).aemeasurable.sub hTm).const_mul √(n : ℝ)) hR
    have h4 : (fun (n : ℕ) ω => √(n : ℝ) * (Z n ω - Z' ω)) = fun (n : ℕ) ω => √(n : ℝ) *
        (martingalePart Z 𝒢 μ n ω - (Z' - totalDrift μ 𝒢 Z) ω) +
        √(n : ℝ) * (∑ k ∈ range n, condDrift μ 𝒢 Z k ω - totalDrift μ 𝒢 Z ω) := by
      funext n ω
      rw [martingalePart_apply, Pi.sub_apply]
      ring
    rw [h4]
    exact h3
  · refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hsup, hδ'⟩) ?_
    rw [← lintegral_add_right _ hW]
    refine lintegral_mono fun ω => ?_
    simp only [martingalePart_sub_succ]
    exact iSup_ofReal_sqrt_mul_add_le (fun k => condDrift μ 𝒢 Z k ω) fun k => Z k ω
  · filter_upwards [hsq, hae] with ω h3 h4
    simp only [martingalePart_sub_succ]
    exact tendsto_mul_tsum_sq_of_weighted (d := fun k => condDrift μ 𝒢 Z k ω)
      (z := fun k => Z k ω) h4 h3

variable {X : ℕ → Ω → ℝ} {Z' V : Ω → ℝ}



theorem convergesConditionally_limitError (hZ : UniformIntegrable (predictedMean μ 𝒢 X) 1 μ)
    (hδ : ∑' k : ℕ, ENNReal.ofReal √((k : ℝ) + 1) * ∫⁻ ω, ENNReal.ofReal
      |(μ[predictedMean μ 𝒢 X (k + 1) | 𝒢 k]) ω - predictedMean μ 𝒢 X k ω| ∂μ ≠ ∞)
    (hsup : ∫⁻ ω, ⨆ k : ℕ, ENNReal.ofReal (√((k : ℝ) + 1) *
      |predictedMean μ 𝒢 X k ω - predictedMean μ 𝒢 X (k + 1) ω|) ∂μ ≠ ∞)
    (hZ' : ∀ᵐ ω ∂μ, Tendsto (fun n => predictedMean μ 𝒢 X n ω) atTop (𝓝 (Z' ω)))
    (hV : Measurable V) (hV0 : ∀ᵐ ω ∂μ, 0 ≤ V ω)
    (hsq : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1) * ∑' j, ENNReal.ofReal
      ((predictedMean μ 𝒢 X (n + j) ω - predictedMean μ 𝒢 X (n + j + 1) ω) ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (V ω)))) :
    ConvergesConditionally μ (fun n => 𝒢 n) (limitError μ 𝒢 X Z') (randomNormal 0 V) := by
  refine convergesConditionally_of_drift stronglyAdapted_predictedMean hZ ?_ hsup hZ' hV hV0 hsq
  refine ne_of_eq_of_ne (tsum_congr fun k => ?_) hδ
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [condDrift_ae_eq (μ := μ) (𝒢 := 𝒢) stronglyAdapted_predictedMean
    (fun n => SmallDrift.integrable_predictedMean (X := X) n) k] with ω hω
  rw [hω, Pi.sub_apply]



theorem ConvergesConditionally.tendsto_condExp_limitError (hV : Measurable V)
    (h : ConvergesConditionally μ (fun n => 𝒢 n) (limitError μ 𝒢 X Z') (randomNormal 0 V))
    (hZ'm : AEMeasurable Z' μ) (φ : ℝ →ᵇ ℝ) : ∀ᵐ ω ∂μ,
      Tendsto (fun n => (μ[fun ω' => φ (limitError μ 𝒢 X Z' n ω') | 𝒢 n]) ω) atTop
        (𝓝 (∫ z, φ z ∂normalKernel hV ω)) :=
  h.tendsto_condExp_comp (fun n => 𝒢.le n)
    (fun n => ((measurable_predictedMean n).aemeasurable.sub hZ'm).const_mul √(n : ℝ)) φ

 
theorem ConvergesConditionally.stronglyStableLimit_limitError (hV : Measurable V)
    (h : ConvergesConditionally μ (fun n => 𝒢 n) (limitError μ 𝒢 X Z') (randomNormal 0 V))
    (hZ'm : AEMeasurable Z' μ) :
    StronglyStableLimit μ (fun n => 𝒢 n) (limitError μ 𝒢 X Z') (normalKernel hV) :=
  h.stronglyStableLimit_normal hV (fun n => 𝒢.le n)
    fun n => ((measurable_predictedMean n).aemeasurable.sub hZ'm).const_mul √(n : ℝ)

end CovarianceLoss.GaussianInterval
