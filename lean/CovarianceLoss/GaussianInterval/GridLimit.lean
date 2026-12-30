import CovarianceLoss.GaussianInterval.PathOscillation
import CovarianceLoss.GaussianInterval.WeightedRows
import Mathlib.MeasureTheory.Measure.LevyConvergence












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset unitInterval

open scoped Topology ENNReal NNReal BoundedContinuousFunction RealInnerProductSpace

section Error



noncomputable def combinationError (B Λ v q L δ : ℝ) : ℝ :=
  Real.exp (1 / 2 * (Λ ^ 2 * (B ^ 2 + v))) *
    ((4 * (Λ * (2 * B * q)) + (Λ * (2 * B * q)) ^ 2 / 4) * (Λ ^ 2 * (B ^ 2 + v)) +
      1 / 2 * (Λ ^ 2 * (5 * B ^ 2 * q + 2 * L + δ)))

theorem tendsto_combinationError (B Λ v : ℝ) {q L δ : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 0))
    (hL : Tendsto L atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun j => combinationError B Λ v (q j) (L j) (δ j)) atTop (𝓝 0) := by
  have hc : Continuous fun p : ℝ × ℝ × ℝ => combinationError B Λ v p.1 p.2.1 p.2.2 := by
    unfold combinationError
    fun_prop
  have h := (hc.tendsto (0, 0, 0)).comp (hq.prodMk_nhds (hL.prodMk_nhds hδ))
  have h0 : combinationError B Λ v 0 0 0 = 0 := by simp [combinationError]
  rw [h0] at h
  exact h

end Error

namespace HarmonicPath

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {X Y D : ℕ → Ω → ℝ} {s B c w : ℝ} {Θ : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem ae_stepVariance_nonneg (n r : ℕ) : ∀ᵐ ω ∂μ, 0 ≤ stepVariance μ ℱ X c n r ω :=
  condExp_nonneg (ae_of_all _ fun _ => sq_nonneg _)

omit [IsProbabilityMeasure μ] in
theorem sum_weighted_gain_mem (hs : 0 < s) {n : ℕ} (hn : (n : ℝ) ≤ s) (K : ℕ) {β : ℕ → ℝ}
    {Λ : ℝ} (hβ : ∀ r, β r ^ 2 ≤ Λ ^ 2) :
    0 ≤ ∑ r ∈ range K, β r ^ 2 * (n * ((s + r + 1) ^ 2)⁻¹) ∧
      ∑ r ∈ range K, β r ^ 2 * (n * ((s + r + 1) ^ 2)⁻¹) ≤ Λ ^ 2 := by
  refine ⟨sum_nonneg fun r _ => by positivity, ?_⟩
  calc ∑ r ∈ range K, β r ^ 2 * (n * ((s + r + 1) ^ 2)⁻¹)
      ≤ ∑ r ∈ range K, Λ ^ 2 * (n * ((s + r + 1) ^ 2)⁻¹) :=
        sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hβ r) (by positivity)
    _ = Λ ^ 2 * ∑ r ∈ range K, (n : ℝ) * ((s + r + 1) ^ 2)⁻¹ := (mul_sum _ _ _).symm
    _ ≤ Λ ^ 2 * 1 := mul_le_mul_of_nonneg_left (sum_scaled_gain_le hs hn K) (sq_nonneg _)
    _ = Λ ^ 2 := mul_one _

omit [IsProbabilityMeasure μ] in
theorem sum_weighted_variance_le (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s) {n : ℕ}
    (hn : (n : ℝ) ≤ s) (K : ℕ) {β : ℕ → ℝ} {Λ : ℝ} (hβ : ∀ r, β r ^ 2 ≤ Λ ^ 2) {v : ℝ}
    (hv : 0 ≤ v) :
    ∀ᵐ ω ∂μ, ∑ r ∈ range K, β r ^ 2 * stepVariance μ ℱ X c n r ω ≤ Λ ^ 2 * (B ^ 2 + v) := by
  filter_upwards [h.sum_stepVariance_le hs hn K,
    ae_all_iff.2 fun r => ae_stepVariance_nonneg (μ := μ) (ℱ := ℱ) (X := X) (c := c) n r]
    with ω h1 h2
  calc ∑ r ∈ range K, β r ^ 2 * stepVariance μ ℱ X c n r ω
      ≤ ∑ r ∈ range K, Λ ^ 2 * stepVariance μ ℱ X c n r ω :=
        sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hβ r) (h2 r)
    _ = Λ ^ 2 * ∑ r ∈ range K, stepVariance μ ℱ X c n r ω := (mul_sum _ _ _).symm
    _ ≤ Λ ^ 2 * (B ^ 2 + v) :=
        mul_le_mul_of_nonneg_left (h1.trans (le_add_of_nonneg_right hv)) (sq_nonneg _)

 
theorem norm_integral_cexp_weighted_sub_le (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s)
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (Θ ω))) {n : ℕ} (hn : (n : ℝ) ≤ s) {v : ℝ}
    (hv : 0 ≤ v) (K : ℕ) {β : ℕ → ℝ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hβ : ∀ r, |β r| ≤ Λ) :
    ‖∫ ω, Complex.exp ((∑ r ∈ range K, β r *
          (√n * (X (r + 1) ω - c) - √n * (X r ω - c)) : ℝ) * Complex.I) ∂μ -
        (Real.exp (-(1 / 2 * (v * ∑ r ∈ range K, β r ^ 2 * (n * ((s + r + 1) ^ 2)⁻¹)))) : ℂ)‖ ≤
      combinationError B Λ v (√s)⁻¹ (pathLoss μ D s n) |w - c ^ 2 - v| := by
  have hB := h.bound_nonneg
  have hβ2 (r : ℕ) : β r ^ 2 ≤ Λ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hβ r) 2
  have hG := sum_weighted_gain_mem hs hn K hβ2
  have hwM : v * ∑ r ∈ range K, β r ^ 2 * (n * ((s + r + 1) ^ 2)⁻¹) ≤ Λ ^ 2 * (B ^ 2 + v) := by
    nlinarith [mul_le_mul_of_nonneg_left hG.2 hv, sq_nonneg (Λ * B)]
  have hb : 0 ≤ Λ * (2 * B / √s) := by positivity
  have h1 := ((h.martingaleRow hB hs hn K).weighted hβ).norm_integral_cexp_sub_le hb
    (h.sum_weighted_variance_le hs hn K hβ2 hv) (mul_nonneg hv hG.1) hwM 1
  have h2 := h.integral_abs_weighted_variance_sub_le hs hΘ hn K v (fun r => sq_nonneg (β r)) hβ2
  simp only [one_pow, abs_one, mul_one, one_mul] at h1
  refine h1.trans ?_
  rw [combinationError, ← div_eq_mul_inv, ← div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  linarith [mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)]

 
theorem norm_integral_cexp_combination_sub_le (h : HarmonicPath μ ℱ X Y D s B c w) (hs : 0 < s)
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (Θ ω))) {n : ℕ} (hn : (n : ℝ) ≤ s) {v : ℝ}
    (hv : 0 ≤ v) {k : ℕ} (θ : Fin k → ℝ) (a : Fin k → ℕ) :
    ‖∫ ω, Complex.exp ((∑ j, θ j * (√n * (X (a j) ω - c)) : ℝ) * Complex.I) ∂μ -
        (Real.exp (-(1 / 2 * (v * ∑ i, ∑ j, θ i * θ j *
          ∑ r ∈ range (min (a i) (a j)), (n : ℝ) * ((s + r + 1) ^ 2)⁻¹))) : ℂ)‖ ≤
      combinationError B (∑ j, |θ j|) v (√s)⁻¹ (pathLoss μ D s n) |w - c ^ 2 - v| := by
  have hK (j : Fin k) : a j ≤ ∑ j, a j :=
    single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have h3 : ∫ ω, Complex.exp ((∑ j, θ j * (√n * (X (a j) ω - c)) : ℝ) * Complex.I) ∂μ =
      ∫ ω, Complex.exp ((∑ r ∈ range (∑ j, a j), stepWeight θ a r *
        (√n * (X (r + 1) ω - c) - √n * (X r ω - c)) : ℝ) * Complex.I) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [h.mean_start] with ω hω
    rw [sum_stepWeight_mul θ hK fun r => √n * (X r ω - c), hω, sub_self, mul_zero]
    simp only [sub_zero]
  rw [h3, ← sum_stepWeight_sq_mul θ hK]
  exact h.norm_integral_cexp_weighted_sub_le hs hΘ hn hv _
    (sum_nonneg fun _ _ => abs_nonneg _) (abs_stepWeight_le θ a)

end HarmonicPath

end CovarianceLoss.GaussianInterval
