import CovarianceLoss.GaussianInterval.CallComparison











namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

namespace HarmonicPath



noncomputable def callError (B s q τ δ : ℝ) : ℝ :=
  2 * B ^ 3 / (q * √s) + τ ^ 2 / (s * (q * √q)) + (δ + 5 * B ^ 2 / √s) / √q

 
noncomputable def stepGain (s τ : ℝ) (n k : ℕ) : ℝ := τ * (n * ((s + k + 1) ^ 2)⁻¹)

 
noncomputable def stepExcess (X Y : ℕ → Ω → ℝ) (s B c w τ : ℝ) (n k : ℕ) (ω : Ω) : ℝ :=
  n * ((s + k + 1) ^ 2)⁻¹ * (max (w - c ^ 2 - τ) 0 + (|Y k ω - w| + 2 * B * |X k ω - c|))

theorem stepGain_nonneg {s τ : ℝ} (hτ : 0 ≤ τ) (n k : ℕ) : 0 ≤ stepGain s τ n k := by
  rw [stepGain]
  positivity

theorem stepGain_le {s τ : ℝ} (hs : 0 < s) (hτ : 0 ≤ τ) {n : ℕ} (hn : (n : ℝ) ≤ s) (k : ℕ) :
    stepGain s τ n k ≤ τ / s := by
  rw [stepGain, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ hτ
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) hs]
  have h5 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [mul_le_mul_of_nonneg_right hn hs.le, mul_nonneg h5 hs.le, sq_nonneg (k : ℝ)]

theorem sum_stepGain_le {s τ : ℝ} (hs : 0 < s) (hτ : 0 ≤ τ) {n : ℕ} (hn : (n : ℝ) ≤ s) (K : ℕ) :
    ∑ k ∈ range K, stepGain s τ n k ≤ τ := by
  simp only [stepGain]
  rw [← mul_sum]
  exact mul_le_of_le_one_right hτ (sum_scaled_gain_le hs hn K)

variable [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀} {X Y D : ℕ → Ω → ℝ} {s B c w : ℝ}
  {Θ : Ω → ℝ}

 
theorem tendsto_integral_comp (h : HarmonicPath μ ℱ X Y D s B c w)
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (Θ ω))) {F : ℝ → ℝ} (hF : Continuous F) :
    Tendsto (fun K => ∫ ω, F (X K ω) ∂μ) atTop (𝓝 (∫ ω, F (Θ ω) ∂μ)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn hF.continuousOn
  refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun K =>
    hF.comp_aestronglyMeasurable ((h.mean_adapted K).mono (ℱ.le K)).aestronglyMeasurable)
      (integrable_const C) (fun K => ?_) ?_
  · filter_upwards [h.mean_bound K] with ω hω
    exact hC _ (abs_le.1 hω)
  · filter_upwards [hΘ] with ω hω
    exact (hF.tendsto _).comp hω

 
theorem sum_integral_stepVariance (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s) {n : ℕ}
    (hn : (n : ℝ) ≤ s) (K : ℕ) :
    ∑ k ∈ range K, ∫ ω, stepVariance μ ℱ X c n k ω ∂μ = ∫ ω, (√n * (X K ω - c)) ^ 2 ∂μ := by
  have h1 (j : ℕ) : ∫ ω, (√n * (X j ω - c)) ^ 2 ∂μ = n * ∫ ω, ‖X j ω - c‖ ^ 2 ∂μ := by
    simp_rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Real.norm_eq_abs, sq_abs,
      integral_const_mul]
  induction K with
  | zero =>
    rw [h1, range_zero, sum_empty, integral_eq_zero_of_ae, mul_zero]
    filter_upwards [h.meanMartingale.start] with ω hω
    simp [hω]
  | succ K ih =>
    have h2 := (h.martingaleRow h.bound_nonneg hs hn (K + 1)).integral_variance K.lt_succ_self
    rw [sum_range_succ, ih, h1 K, h1 (K + 1), h.meanMartingale.second_moment_succ K, ← h2]
    simp_rw [← mul_sub, sub_sub_sub_cancel_right, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
      Real.norm_eq_abs, sq_abs, integral_const_mul]
    ring

omit [IsProbabilityMeasure μ] in
theorem stepExcess_nonneg (hB : 0 ≤ B) (τ : ℝ) (n k : ℕ) (ω : Ω) :
    0 ≤ stepExcess X Y s B c w τ n k ω := by
  rw [stepExcess]
  positivity

 
theorem stepVariance_le_gain_add (h : HarmonicPath μ ℱ X Y D s B c w) (τ : ℝ) (n k : ℕ) :
    ∀ᵐ ω ∂μ, stepVariance μ ℱ X c n k ω ≤ stepGain s τ n k + stepExcess X Y s B c w τ n k ω := by
  filter_upwards [h.stepVariance_ae_eq n k, h.mean_bound k, h.loss_nonneg k] with ω h1 h2 h3
  have h4 : 0 ≤ (n : ℝ) * ((s + k + 1) ^ 2)⁻¹ := by positivity
  have h5 : c ^ 2 - X k ω ^ 2 ≤ 2 * B * |X k ω - c| := by
    have h6 : c ^ 2 - X k ω ^ 2 ≤ |(X k ω + c) * (X k ω - c)| := by
      rw [← abs_neg]
      exact (le_of_eq (by ring)).trans (le_abs_self _)
    rw [abs_mul] at h6
    refine h6.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    linarith [abs_add_le (X k ω) c, h.abs_center_le]
  have h6 : Y k ω - X k ω ^ 2 - D k ω ≤
      τ + (max (w - c ^ 2 - τ) 0 + (|Y k ω - w| + 2 * B * |X k ω - c|)) := by
    linarith [le_abs_self (Y k ω - w), le_max_left (w - c ^ 2 - τ) 0]
  rw [h1, stepGain, stepExcess]
  linarith [mul_le_mul_of_nonneg_left h6 h4]

private theorem integrable_deviation (h : HarmonicPath μ ℱ X Y D s B c w) (k : ℕ) :
    Integrable (fun ω => |Y k ω - w|) μ ∧ Integrable (fun ω => 2 * B * |X k ω - c|) μ :=
  ⟨((h.integrable_square k).sub (integrable_const w)).abs,
    (((h.memLp_mean k 1).integrable le_rfl).sub (integrable_const c)).abs.const_mul _⟩

theorem integrable_stepExcess (h : HarmonicPath μ ℱ X Y D s B c w) (τ : ℝ) (n k : ℕ) :
    Integrable (stepExcess X Y s B c w τ n k) μ := by
  obtain ⟨h1, h2⟩ := h.integrable_deviation k
  exact ((integrable_const _).add (h1.add h2)).const_mul _



theorem sum_integral_stepExcess_le (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s) {n : ℕ}
    (hn : (n : ℝ) ≤ s) (τ : ℝ) (K : ℕ) :
    ∑ k ∈ range K, ∫ ω, stepExcess X Y s B c w τ n k ω ∂μ ≤
      max (w - c ^ 2 - τ) 0 + 5 * B ^ 2 / √s := by
  have hB := h.bound_nonneg
  have h1 : ∀ k ∈ range K, ∫ ω, stepExcess X Y s B c w τ n k ω ∂μ ≤
      (n : ℝ) * ((s + k + 1) ^ 2)⁻¹ * (max (w - c ^ 2 - τ) 0 + 5 * B ^ 2 / √s) := fun k _ => by
    obtain ⟨h2, h3⟩ := h.integrable_deviation k
    have h23 : Integrable (fun ω => |Y k ω - w| + 2 * B * |X k ω - c|) μ := h2.add h3
    simp only [stepExcess]
    rw [integral_const_mul, integral_add (integrable_const _) h23, integral_add h2 h3,
      integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left (h.integral_abs_mean_sub_le hs k)
      (by positivity : 0 ≤ 2 * B)
    calc ∫ ω, |Y k ω - w| ∂μ + 2 * B * ∫ ω, |X k ω - c| ∂μ
        ≤ B ^ 2 / √s + 2 * B * (2 * B / √s) := add_le_add (h.integral_abs_square_sub_le hs k) h4
      _ = 5 * B ^ 2 / √s := by ring
  refine (sum_le_sum h1).trans ?_
  rw [← sum_mul]
  exact mul_le_of_le_one_left (by positivity) (sum_scaled_gain_le hs hn K)

 
theorem sum_error_le (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s) {n : ℕ}
    (hn : (n : ℝ) ≤ s) {q τ : ℝ} (hq : 0 < q) (hτ : 0 ≤ τ) (K : ℕ) :
    ∑ k ∈ range K, (2 * B / √s / q * ∫ ω, stepVariance μ ℱ X c n k ω ∂μ +
        stepGain s τ n k ^ 2 / (q * √q)) +
      1 / √q * ∑ k ∈ range K, ∫ ω, stepExcess X Y s B c w τ n k ω ∂μ ≤
        callError B s q τ (max (w - c ^ 2 - τ) 0) := by
  have hB := h.bound_nonneg
  have h1 : ∑ k ∈ range K, ∫ ω, stepVariance μ ℱ X c n k ω ∂μ ≤ B ^ 2 := by
    have hi (k : ℕ) : Integrable (stepVariance μ ℱ X c n k) μ := integrable_condExp
    rw [← integral_finsetSum _ fun k _ => hi k]
    refine (integral_mono_ae (integrable_finsetSum _ fun k _ => hi k)
      (integrable_const (B ^ 2)) (h.sum_stepVariance_le hs hn K)).trans (le_of_eq ?_)
    simp
  have h2 : ∑ k ∈ range K, stepGain s τ n k ^ 2 ≤ τ ^ 2 / s := by
    have h3 : ∀ k ∈ range K, stepGain s τ n k ^ 2 ≤ τ / s * stepGain s τ n k := fun k _ => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (stepGain_le hs hτ hn k) (stepGain_nonneg hτ n k)
    refine (sum_le_sum h3).trans ?_
    rw [← mul_sum]
    calc τ / s * ∑ k ∈ range K, stepGain s τ n k ≤ τ / s * τ :=
          mul_le_mul_of_nonneg_left (sum_stepGain_le hs hτ hn K) (by positivity)
      _ = τ ^ 2 / s := by ring
  have h3 := h.sum_integral_stepExcess_le hs hn τ K
  rw [sum_add_distrib, ← mul_sum, ← sum_div, callError]
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * B / √s / q)
  have h5 := div_le_div_of_nonneg_right h2 (by positivity : 0 ≤ q * √q)
  have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1 / √q)
  have h7 : 2 * B / √s / q * B ^ 2 = 2 * B ^ 3 / (q * √s) := by
    rw [div_div, div_mul_eq_mul_div, mul_comm q]
    ring
  have h8 : τ ^ 2 / s / (q * √q) = τ ^ 2 / (s * (q * √q)) := div_div _ _ _
  have h9 : 1 / √q * (max (w - c ^ 2 - τ) 0 + 5 * B ^ 2 / √s) =
      (max (w - c ^ 2 - τ) 0 + 5 * B ^ 2 / √s) / √q := by ring
  rw [h7] at h4
  rw [h8] at h5
  rw [h9] at h6
  linarith

 
theorem integral_sq_sub_le (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s) {n : ℕ}
    (hn : (n : ℝ) ≤ s) (x : ℝ) (k : ℕ) :
    ∫ ω, (√n * (X k ω - c) - x) ^ 2 ∂μ ≤ 8 * B ^ 2 + 2 * x ^ 2 := by
  have h7 : Integrable (fun ω => (√n * (X k ω - c)) ^ 2) μ := by
    have h8 := ((h.meanMartingale.memLp k 2).integrable_sq).const_mul (n : ℝ)
    refine h8.congr (ae_of_all _ fun ω => ?_)
    simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have h8 : ∫ ω, (√n * (X k ω - c)) ^ 2 ∂μ ≤ 4 * B ^ 2 := by
    have h9 := (h.meanMartingale.second_moment_le k).trans (sum_sq_bound_le hs _ k)
    simp only [Real.norm_eq_abs, sq_abs] at h9
    simp_rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), integral_const_mul]
    calc (n : ℝ) * ∫ ω, (X k ω - c) ^ 2 ∂μ ≤ s * (2 * B / √s) ^ 2 :=
          mul_le_mul hn h9 (integral_nonneg fun ω => sq_nonneg _) hs.le
      _ = 4 * B ^ 2 := by
          rw [div_pow, Real.sq_sqrt hs.le]
          field_simp
          ring
  calc ∫ ω, (√n * (X k ω - c) - x) ^ 2 ∂μ
      ≤ ∫ ω, (2 * (√n * (X k ω - c)) ^ 2 + 2 * x ^ 2) ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _)
          ((h7.const_mul 2).add (integrable_const _)) (ae_of_all _ fun ω => ?_)
        change (√n * (X k ω - c) - x) ^ 2 ≤ 2 * (√n * (X k ω - c)) ^ 2 + 2 * x ^ 2
        nlinarith [sq_nonneg (√n * (X k ω - c) + x)]
    _ = 2 * ∫ ω, (√n * (X k ω - c)) ^ 2 ∂μ + 2 * x ^ 2 := by
        rw [integral_add (h7.const_mul 2) (integrable_const _), integral_const_mul]
        simp
    _ ≤ 8 * B ^ 2 + 2 * x ^ 2 := by linarith

theorem tendsto_integral_callHeat (h : HarmonicPath μ ℱ X Y D s B c w)
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (Θ ω))) (n : ℕ) {q : ℝ} (hq : 0 < q) (x : ℝ) :
    Tendsto (fun K => ∫ ω, callHeat q (√n * (X K ω - c) - x) ∂μ) atTop
      (𝓝 (∫ ω, callHeat q (√n * (Θ ω - c) - x) ∂μ)) := by
  have hc : Continuous fun y : ℝ => callHeat q (√n * (y - c) - x) :=
    (continuous_callHeat hq).comp (by fun_prop)
  exact h.tendsto_integral_comp hΘ (F := fun y => callHeat q (√n * (y - c) - x)) hc

theorem tendsto_integral_sq (h : HarmonicPath μ ℱ X Y D s B c w)
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (Θ ω))) (n : ℕ) :
    Tendsto (fun K => ∫ ω, (√n * (X K ω - c)) ^ 2 ∂μ) atTop
      (𝓝 (∫ ω, (√n * (Θ ω - c)) ^ 2 ∂μ)) := by
  have hc : Continuous fun y : ℝ => (√n * (y - c)) ^ 2 := by fun_prop
  exact h.tendsto_integral_comp hΘ (F := fun y => (√n * (y - c)) ^ 2) hc



theorem integral_callHeat_terminal_le (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s)
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (Θ ω))) {n : ℕ} (hn : (n : ℝ) ≤ s) {q τ : ℝ}
    (hq : 0 < q) (hτ : 0 ≤ τ) (x : ℝ) :
    ∫ ω, callHeat q (√n * (Θ ω - c) - x) ∂μ ≤
      callHeat (q + τ) (-x) + callError B s q τ (max (w - c ^ 2 - τ) 0) := by
  refine le_of_tendsto' (h.tendsto_integral_callHeat hΘ n hq x) fun K => ?_
  have h1 := (h.martingaleRow h.bound_nonneg hs hn K).integral_callHeat_terminal_le
    (div_nonneg (mul_nonneg zero_le_two h.bound_nonneg) (Real.sqrt_nonneg s)) hq
      (stepGain_nonneg hτ n) (fun k _ => h.integrable_stepExcess τ n k)
        (fun k _ => ae_of_all _ (stepExcess_nonneg h.bound_nonneg τ n k))
          (fun k _ => h.stepVariance_le_gain_add τ n k) x
  have h2 := h.sum_error_le hs hn hq hτ K
  have h3 := sum_stepGain_le hs hτ hn K
  have h4 : 0 ≤ ∑ k ∈ range K, stepGain s τ n k := sum_nonneg fun k _ => stepGain_nonneg hτ n k
  have h5 := (callHeat_add_mem (w := q + ∑ k ∈ range K, stepGain s τ n k) (by linarith)
    (sub_nonneg.2 h3) (-x)).1
  rw [add_assoc, add_sub_cancel] at h5
  linarith




theorem variance_shortfall_le (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s)
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (Θ ω))) {n : ℕ} (hn : (n : ℝ) ≤ s) {q τ : ℝ}
    (hq : 0 < q) (hτ : 0 ≤ τ) (x : ℝ) {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    τ * (n * (s + 1)⁻¹) - ∫ ω, (√n * (Θ ω - c)) ^ 2 ∂μ ≤
      2 * (√(q + τ) / stdPDF (A / √δ)) * (callHeat (q + τ) (-x) -
        ∫ ω, callHeat q (√n * (Θ ω - c) - x) ∂μ + callError B s q τ (max (w - c ^ 2 - τ) 0)) +
          (8 * B ^ 2 + 2 * x ^ 2) / A ^ 2 * τ + (δ + τ / s) := by
  have hB := h.bound_nonneg
  have hinv : Tendsto (fun K : ℕ => (s + K + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
      (tendsto_atTop_add_const_left _ s tendsto_natCast_atTop_atTop))
  have hleft : Tendsto (fun K : ℕ => τ * (n * ((s + 1)⁻¹ - (s + K + 1)⁻¹)) -
      ∫ ω, (√n * (X K ω - c)) ^ 2 ∂μ) atTop
        (𝓝 (τ * (n * (s + 1)⁻¹) - ∫ ω, (√n * (Θ ω - c)) ^ 2 ∂μ)) := by
    have h1 := ((hinv.const_sub ((s + 1)⁻¹)).const_mul (n : ℝ)).const_mul τ
    rw [sub_zero] at h1
    exact h1.sub (h.tendsto_integral_sq hΘ n)
  have hright := (((((h.tendsto_integral_callHeat hΘ n hq x).const_sub
    (callHeat (q + τ) (-x))).add_const
    (callError B s q τ (max (w - c ^ 2 - τ) 0))).const_mul
      (2 * (√(q + τ) / stdPDF (A / √δ)))).add_const
        ((8 * B ^ 2 + 2 * x ^ 2) / A ^ 2 * τ)).add_const (δ + τ / s)
  refine le_of_tendsto_of_tendsto' hleft hright fun K => ?_
  have h1 := (h.martingaleRow hB hs hn K).sum_gain_sub_variance_le
    (div_nonneg (mul_nonneg zero_le_two hB) (Real.sqrt_nonneg s)) hq (stepGain_nonneg hτ n)
      (stepGain_le hs hτ hn) (fun k _ => h.integrable_stepExcess τ n k)
        (fun k _ => ae_of_all _ (stepExcess_nonneg hB τ n k))
          (fun k _ => h.stepVariance_le_gain_add τ n k) x hA hδ
            (add_le_add le_rfl (sum_stepGain_le hs hτ hn K))
              (fun k _ => h.integral_sq_sub_le hs hn x k)
  rw [sum_sub_distrib, h.sum_integral_stepVariance hs hn K] at h1
  have h2 := h.sum_error_le hs hn hq hτ K
  have h3 := sum_stepGain_le hs hτ hn K
  have h4 : 0 ≤ ∑ k ∈ range K, stepGain s τ n k := sum_nonneg fun k _ => stepGain_nonneg hτ n k
  have h5 := (callHeat_add_mem (w := q + ∑ k ∈ range K, stepGain s τ n k) (by linarith)
    (sub_nonneg.2 h3) (-x)).1
  rw [add_assoc, add_sub_cancel] at h5
  have h6 : τ * (n * ((s + 1)⁻¹ - (s + K + 1)⁻¹)) ≤ ∑ k ∈ range K, stepGain s τ n k := by
    simp only [stepGain]
    rw [← mul_sum, ← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_sum_inv_sq hs K) (Nat.cast_nonneg n)) hτ
  have h7 : 0 ≤ 2 * (√(q + τ) / stdPDF (A / √δ)) :=
    mul_nonneg zero_le_two (div_nonneg (Real.sqrt_nonneg _) (stdPDF_pos _).le)
  have h8 := mul_le_mul_of_nonneg_left (add_le_add (sub_le_sub_right h5
    (∫ ω, callHeat q (√n * (X K ω - c) - x) ∂μ)) h2) h7
  have h9 := mul_le_mul_of_nonneg_left h3
    (div_nonneg (by positivity) (sq_nonneg A) : 0 ≤ (8 * B ^ 2 + 2 * x ^ 2) / A ^ 2)
  rw [← add_assoc] at h8
  linarith

end HarmonicPath

end CovarianceLoss.GaussianInterval
