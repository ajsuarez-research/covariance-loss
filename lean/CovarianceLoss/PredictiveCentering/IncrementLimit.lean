import CovarianceLoss.GaussianInterval.NestedRowLimit
import CovarianceLoss.PredictiveCentering.LargestIncrement
import CovarianceLoss.SequenceTransfer.StableLimits













namespace CovarianceLoss.PredictiveCentering

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.FixedKernel CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒢 : Filtration ℕ m₀} {ψ : ℕ → Ω → ℝ}

section Moments

variable (hψ : ∀ j, StronglyMeasurable[𝒢 (j + 1)] (ψ j)) (h2 : ∀ j, MemLp (ψ j) 2 μ)
  (hc : ∀ j, μ[ψ j | 𝒢 j] =ᵐ[μ] 0)
include hψ h2 hc

 
theorem integral_sq_sum (n : ℕ) :
    ∫ ω, (∑ j ∈ range n, ψ j ω) ^ 2 ∂μ = ∑ j ∈ range n, ∫ ω, ψ j ω ^ 2 ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨S, hS⟩ : ∃ S : Ω → ℝ, S = fun ω => ∑ j ∈ range n, ψ j ω := ⟨_, rfl⟩
    have hSm : StronglyMeasurable[𝒢 n] S := by
      rw [hS]
      exact Finset.stronglyMeasurable_fun_sum _ fun j hj =>
        (hψ j).mono (𝒢.mono (Nat.succ_le_of_lt (mem_range.1 hj)))
    have hS2 : MemLp S 2 μ := by
      rw [hS]
      exact memLp_finsetSum _ fun j _ => h2 j
    have hSψ : Integrable (S * ψ n) μ := hS2.integrable_mul (h2 n)
    have h0 : ∫ ω, S ω * ψ n ω ∂μ = 0 := by
      have h1 := condExp_mul_of_stronglyMeasurable_left hSm hSψ ((h2 n).integrable one_le_two)
      have h3 : ∫ ω, (μ[S * ψ n | 𝒢 n]) ω ∂μ = ∫ ω, S ω * ψ n ω ∂μ := integral_condExp (𝒢.le n)
      rw [← h3]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h1, hc n] with ω h4 h5
      rw [h4, Pi.mul_apply, h5]
      exact mul_zero _
    have h1 (ω : Ω) : (∑ j ∈ range (n + 1), ψ j ω) ^ 2 = S ω ^ 2 + 2 * (S ω * ψ n ω) +
        ψ n ω ^ 2 := by
      rw [sum_range_succ, hS]
      ring
    have h3 : Integrable (fun ω => 2 * (S ω * ψ n ω)) μ := hSψ.const_mul 2
    have h4 : Integrable (fun ω => S ω ^ 2 + 2 * (S ω * ψ n ω)) μ := hS2.integrable_sq.add h3
    simp only [h1]
    rw [sum_range_succ, ← ih, integral_add h4 (h2 n).integrable_sq,
      integral_add hS2.integrable_sq h3, integral_const_mul, h0, mul_zero, add_zero, hS]



theorem lintegral_sum_sq_le {C : ℝ≥0}
    (hC : ∀ n : ℕ, ∫ ω, ((√(n : ℝ))⁻¹ * ∑ j ∈ range n, ψ j ω) ^ 2 ∂μ ≤ C) (n : ℕ) :
    ∫⁻ ω, ∑ j ∈ range n, ENNReal.ofReal (((√(n : ℝ))⁻¹ * ψ j ω) ^ 2) ∂μ ≤ C := by
  have hi (j : ℕ) : Integrable (fun ω => ((√(n : ℝ))⁻¹ * ψ j ω) ^ 2) μ :=
    ((h2 j).const_mul (√(n : ℝ))⁻¹).integrable_sq
  have h1 (ω : Ω) : ∑ j ∈ range n, ENNReal.ofReal (((√(n : ℝ))⁻¹ * ψ j ω) ^ 2) =
      ENNReal.ofReal (∑ j ∈ range n, ((√(n : ℝ))⁻¹ * ψ j ω) ^ 2) :=
    (ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg _).symm
  simp only [h1]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun j _ => hi j)
    (ae_of_all _ fun ω => sum_nonneg fun j _ => sq_nonneg _), ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (hC n))
  rw [integral_finsetSum _ fun j _ => hi j]
  simp only [mul_pow, integral_const_mul]
  rw [← mul_sum, integral_sq_sum hψ h2 hc]

end Moments

omit [IsProbabilityMeasure μ] in
 
theorem ae_nonneg_of_average_squares {U : Ω → ℝ}
    (h : TendstoInMeasure μ (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ j ∈ range n, ψ j ω ^ 2) atTop U) :
    ∀ᵐ ω ∂μ, 0 ≤ U ω := by
  obtain ⟨ns, -, h1⟩ := h.exists_seq_tendsto_ae
  filter_upwards [h1] with ω hω
  exact ge_of_tendsto' hω fun i => mul_nonneg (by positivity) (sum_nonneg fun j _ => sq_nonneg _)

omit [IsProbabilityMeasure μ] in
 
theorem normalKernel_max {U : Ω → ℝ} (hU : Measurable U) :
    normalKernel (hU.max measurable_const : Measurable fun ω => max (U ω) 0) = normalKernel hU := by
  ext1 ω
  rw [normalKernel_apply, normalKernel_apply]
  congr 1
  ext
  rw [Real.coe_toNNReal', Real.coe_toNNReal', max_assoc, max_self]




theorem stableLimit_of_average_squares (hψ : ∀ j, StronglyMeasurable[𝒢 (j + 1)] (ψ j))
    (h2 : ∀ j, MemLp (ψ j) 2 μ) (hc : ∀ j, μ[ψ j | 𝒢 j] =ᵐ[μ] 0) {C : ℝ≥0}
    (hC : ∀ n : ℕ, ∫ ω, ((√(n : ℝ))⁻¹ * ∑ j ∈ range n, ψ j ω) ^ 2 ∂μ ≤ C) {U : Ω → ℝ}
    (hU : Measurable U)
    (h : TendstoInMeasure μ (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ j ∈ range n, ψ j ω ^ 2) atTop U) :
    StableLimit μ (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * ∑ j ∈ range n, ψ j ω) (normalKernel hU) := by
  have hmax := tendsto_lintegral_iSup_abs (fun j => ((hψ j).mono (𝒢.le _)).measurable)
    hU.aemeasurable h (lintegral_sum_sq_le hψ h2 hc hC)
  have hsq : TendstoInMeasure μ
      (fun (n : ℕ) ω => ∑ j ∈ range n, ((√(n : ℝ))⁻¹ * ψ j ω) ^ 2) atTop
        fun ω => max (U ω) 0 := by
    refine h.congr (fun n => ae_of_all _ fun ω => ?_) ?_
    · beta_reduce
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    · filter_upwards [ae_nonneg_of_average_squares h] with ω hω
      exact (max_eq_left hω).symm
  have h1 := stableLimit_nested_finite (𝒢 := 𝒢) (k := fun n => n)
    (ψ := fun (n : ℕ) j ω => (√(n : ℝ))⁻¹ * ψ j ω) (fun n j => (hψ j).const_mul _)
    (fun n j => ((h2 j).integrable one_le_two).const_mul _) (fun n j => ?_)
    (hU.max measurable_const) (fun ω => le_max_right _ _) hmax hsq
  · rw [normalKernel_max hU] at h1
    simpa only [← mul_sum] using h1
  · have h3 := condExp_smul (μ := μ) (√(n : ℝ))⁻¹ (ψ j) (𝒢 j)
    filter_upwards [h3, hc j] with ω h4 h5
    have h6 : (μ[fun ω => (√(n : ℝ))⁻¹ * ψ j ω | 𝒢 j]) ω =
        (μ[(√(n : ℝ))⁻¹ • ψ j | 𝒢 j]) ω := rfl
    rw [h6, h4, Pi.smul_apply, h5, Pi.zero_apply, smul_zero]

 
theorem tendstoInMeasure_zero_of_average_squares
    (hψ : ∀ j, StronglyMeasurable[𝒢 (j + 1)] (ψ j)) (h2 : ∀ j, MemLp (ψ j) 2 μ)
    (hc : ∀ j, μ[ψ j | 𝒢 j] =ᵐ[μ] 0) {C : ℝ≥0}
    (hC : ∀ n : ℕ, ∫ ω, ((√(n : ℝ))⁻¹ * ∑ j ∈ range n, ψ j ω) ^ 2 ∂μ ≤ C)
    (h : TendstoInMeasure μ (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ j ∈ range n, ψ j ω ^ 2) atTop
      fun _ => 0) :
    TendstoInMeasure μ (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * ∑ j ∈ range n, ψ j ω) atTop fun _ => 0 := by
  have h1 := stableLimit_of_average_squares hψ h2 hc hC (measurable_const (a := (0 : ℝ))) h
  have h3 : normalKernel (measurable_const : Measurable fun _ : Ω => (0 : ℝ)) =
      Kernel.const Ω (Measure.dirac 0) := by
    ext1 ω
    rw [normalKernel_apply, Kernel.const_apply, Real.toNNReal_zero, gaussianReal_zero_var]
  rw [h3] at h1
  exact (SequenceTransfer.stableLimit_dirac_zero_iff fun n =>
    (Finset.measurable_fun_sum _ fun j _ => ((hψ j).mono (𝒢.le _)).measurable).const_mul _).1 h1

end CovarianceLoss.PredictiveCentering
