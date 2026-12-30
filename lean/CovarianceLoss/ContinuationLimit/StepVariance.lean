import CovarianceLoss.GaussianInterval.HarmonicLimit












namespace CovarianceLoss.ContinuationLimit

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval CovarianceLoss.GaussianInterval.HarmonicPath
open scoped Topology ENNReal

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {X Y D : ℕ → Ω → ℝ} {s B c w v η : ℝ} {Θ : Ω → ℝ}

theorem integrable_pathVariance (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s) (k : ℕ) :
    Integrable (fun ω => Y k ω - X k ω ^ 2 - D k ω) μ :=
  ((h.integrable_square k).sub (h.memLp_mean k 2).integrable_sq).sub (h.integrable_loss hs k)

omit [IsProbabilityMeasure μ] in
 
theorem pathVariance_mem (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s) (k : ℕ) :
    ∀ᵐ ω ∂μ, 0 ≤ Y k ω - X k ω ^ 2 - D k ω ∧ Y k ω - X k ω ^ 2 - D k ω ≤ B ^ 2 := by
  filter_upwards [h.loss_le hs k, h.loss_nonneg k, h.square_bound k] with ω h1 h2 h3
  constructor <;> linarith [sq_nonneg (X k ω)]



theorem integral_abs_sum_stepVariance_sub_le (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s)
    {n : ℕ} (hn : (n : ℝ) ≤ s) (hv : 0 ≤ v) (hvB : v ≤ B ^ 2)
    (hη : ∀ k, ∫ ω, |Y k ω - X k ω ^ 2 - D k ω - v| ∂μ ≤ η) (K : ℕ) :
    ∫ ω, |∑ k ∈ range K, stepVariance μ ℱ X c n k ω - v| ∂μ ≤
      η + B ^ 2 * (1 - n * ((s + 1)⁻¹ - (s + K + 1)⁻¹)) := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun k : ℕ => (n : ℝ) * ((s + k + 1) ^ 2)⁻¹ := ⟨_, rfl⟩
  have hg0 (k : ℕ) : 0 ≤ g k := by
    rw [hg]
    positivity
  have hG1 : ∑ k ∈ range K, g k ≤ 1 := by
    rw [hg]
    exact sum_scaled_gain_le hs hn K
  have hG2 : (n : ℝ) * ((s + 1)⁻¹ - (s + K + 1)⁻¹) ≤ ∑ k ∈ range K, g k := by
    rw [hg, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (le_sum_inv_sq hs K) (Nat.cast_nonneg n)
  have hη0 : 0 ≤ η := (integral_nonneg fun ω => abs_nonneg _).trans (hη 0)
  have hi (k : ℕ) : Integrable (fun ω => g k * |Y k ω - X k ω ^ 2 - D k ω - v|) μ :=
    ((integrable_pathVariance h hs k).sub (integrable_const v)).abs.const_mul _
  have h1 : ∀ᵐ ω ∂μ, |∑ k ∈ range K, stepVariance μ ℱ X c n k ω - v| ≤
      ∑ k ∈ range K, g k * |Y k ω - X k ω ^ 2 - D k ω - v| +
        B ^ 2 * (1 - n * ((s + 1)⁻¹ - (s + K + 1)⁻¹)) := by
    filter_upwards [ae_all_iff.2 (h.stepVariance_ae_eq n)] with ω hω
    have h2 : ∑ k ∈ range K, stepVariance μ ℱ X c n k ω - v =
        ∑ k ∈ range K, g k * (Y k ω - X k ω ^ 2 - D k ω - v) +
          v * (∑ k ∈ range K, g k - 1) := by
      have h3 : ∑ k ∈ range K, stepVariance μ ℱ X c n k ω =
          ∑ k ∈ range K, g k * (Y k ω - X k ω ^ 2 - D k ω - v) + v * ∑ k ∈ range K, g k := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun k _ => by rw [hω k, hg]; ring
      rw [h3]
      ring
    rw [h2]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun k _ => ?_))
      rw [abs_mul, abs_of_nonneg (hg0 k)]
    · rw [abs_mul, abs_of_nonneg hv, abs_of_nonpos (by linarith)]
      exact mul_le_mul hvB (by linarith) (by linarith) (sq_nonneg _)
  have h4 : Integrable (fun ω => |∑ k ∈ range K, stepVariance μ ℱ X c n k ω - v|) μ :=
    ((integrable_finsetSum _ fun k _ => integrable_condExp).sub (integrable_const v)).abs
  have h5 : Integrable (fun ω => ∑ k ∈ range K, g k * |Y k ω - X k ω ^ 2 - D k ω - v|) μ :=
    integrable_finsetSum _ fun k _ => hi k
  refine (integral_mono_ae h4 (h5.add (integrable_const _)) h1).trans ?_
  have h6 := integral_add h5 (integrable_const (μ := μ)
    (B ^ 2 * (1 - n * ((s + 1)⁻¹ - (s + K + 1)⁻¹))))
  simp only [integral_const, probReal_univ, one_smul] at h6
  refine h6.le.trans (add_le_add ?_ le_rfl)
  rw [integral_finsetSum _ fun k _ => hi k]
  simp_rw [integral_const_mul]
  calc ∑ k ∈ range K, g k * ∫ ω, |Y k ω - X k ω ^ 2 - D k ω - v| ∂μ
      ≤ ∑ k ∈ range K, g k * η :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hη k) (hg0 k)
    _ = (∑ k ∈ range K, g k) * η := (sum_mul _ _ _).symm
    _ ≤ 1 * η := mul_le_mul_of_nonneg_right hG1 hη0
    _ = η := one_mul η



theorem norm_integral_cexp_terminal_sub_le (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s)
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (Θ ω))) {n : ℕ} (hn : (n : ℝ) ≤ s)
    (hv : 0 ≤ v) (hvB : v ≤ B ^ 2)
    (hη : ∀ k, ∫ ω, |Y k ω - X k ω ^ 2 - D k ω - v| ∂μ ≤ η) (t : ℝ) :
    ‖∫ ω, Complex.exp ((t * (√n * (Θ ω - c)) : ℝ) * Complex.I) ∂μ -
        (Real.exp (-(t ^ 2 / 2 * v)) : ℂ)‖ ≤ gaussianError t B s 0 η n := by
  have hB := h.bound_nonneg
  have h1 : Tendsto (fun K : ℕ => ∫ ω, Complex.exp ((t * (√n * (X K ω - c)) : ℝ) * Complex.I) ∂μ)
      atTop (𝓝 (∫ ω, Complex.exp ((t * (√n * (Θ ω - c)) : ℝ) * Complex.I) ∂μ)) := by
    have hc : Continuous fun x : ℝ => Complex.exp ((t * (√n * (x - c)) : ℝ) * Complex.I) := by
      fun_prop
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun K => ?_)
      (integrable_const 1) (fun K => Eventually.of_forall fun ω => ?_) ?_
    · exact hc.comp_aestronglyMeasurable ((h.mean_adapted K).mono (ℱ.le K)).aestronglyMeasurable
    · rw [Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hΘ] with ω hω
      exact (hc.tendsto _).comp hω
  have h2 : Tendsto (fun K : ℕ => (s + K + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
      (tendsto_atTop_add_const_left _ s tendsto_natCast_atTop_atTop))
  have h3 : Tendsto (fun K : ℕ => Real.exp (t ^ 2 / 2 * B ^ 2) *
      ((4 * |t| ^ 3 * (2 * B / √s) + t ^ 4 * (2 * B / √s) ^ 2 / 4) * B ^ 2 +
        t ^ 2 / 2 * (5 * B ^ 2 / √s + 2 * 0 +
          (B ^ 2 * (1 - n * ((s + 1)⁻¹ - (s + K + 1)⁻¹)) + η)))) atTop
      (𝓝 (gaussianError t B s 0 η n)) := by
    have h4 := (((((((h2.const_sub ((s + 1)⁻¹)).const_mul (n : ℝ)).const_sub 1).const_mul
      (B ^ 2)).add_const η).const_add
        (5 * B ^ 2 / √s + 2 * 0)).const_mul (t ^ 2 / 2)).const_add
          ((4 * |t| ^ 3 * (2 * B / √s) + t ^ 4 * (2 * B / √s) ^ 2 / 4) * B ^ 2)
    have h5 := h4.const_mul (Real.exp (t ^ 2 / 2 * B ^ 2))
    rwa [sub_zero] at h5
  refine le_of_tendsto_of_tendsto' (h1.sub_const _).norm h3 fun K => ?_
  have h4 := (h.martingaleRow hB hs hn K).norm_integral_cexp_sub_le (by positivity)
    (h.sum_stepVariance_le hs hn K) hv hvB t
  refine h4.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (Real.exp_pos _).le)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h5 := integral_abs_sum_stepVariance_sub_le h hs hn hv hvB hη K
  have h6 : 0 ≤ 5 * B ^ 2 / √s := by positivity
  linarith

end CovarianceLoss.ContinuationLimit
