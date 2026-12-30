import CovarianceLoss.GaussianInterval.ErrorSplits
import CovarianceLoss.GaussianInterval.LargestErrors
import CovarianceLoss.GaussianInterval.PredictionErrors
import CovarianceLoss.GaussianInterval.StableProduct





















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.FixedKernel
open CovarianceLoss.GeneralGains (VectorStableLimit)
open scoped ENNReal NNReal Topology

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {𝒢 : Filtration ℕ m₀}
  {X : ℕ → Ω → ℝ}



noncomputable def averageError (μ : Measure Ω) (𝒢 : Filtration ℕ m₀) (X : ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ j ∈ range n, X j ω - predictedMean μ 𝒢 X n ω)

 
noncomputable def limitError (μ : Measure Ω) (𝒢 : Filtration ℕ m₀) (X : ℕ → Ω → ℝ) (Z : Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  √(n : ℝ) * (predictedMean μ 𝒢 X n ω - Z ω)

theorem averageError_add_limitError (Z : Ω → ℝ) (n : ℕ) (ω : Ω) :
    averageError μ 𝒢 X n ω + limitError μ 𝒢 X Z n ω =
      √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ j ∈ range n, X j ω - Z ω) := by
  rw [averageError, limitError]
  ring

 
theorem ae_nonneg_of_tendstoInMeasure {Y : ℕ → Ω → ℝ} {U : Ω → ℝ} (hY : ∀ n ω, 0 ≤ Y n ω)
    (h : TendstoInMeasure μ Y atTop U) : ∀ᵐ ω ∂μ, 0 ≤ U ω := by
  obtain ⟨ks, -, h1⟩ := h.exists_seq_tendsto_ae
  filter_upwards [h1] with ω hω
  exact ge_of_tendsto' hω fun i => hY _ _

namespace SmallDrift

variable [IsProbabilityMeasure μ] {Z U V : Ω → ℝ}

 
theorem exists_limit (h : SmallDrift μ 𝒢 X) : ∃ Z : Ω → ℝ, Measurable[⨆ n, 𝒢 n] Z ∧
    Integrable Z μ ∧ (∀ᵐ ω ∂μ, Tendsto (fun n => predictedMean μ 𝒢 X n ω) atTop (𝓝 (Z ω))) ∧
      Tendsto (fun n => eLpNorm (predictedMean μ 𝒢 X n - Z) 1 μ) atTop (𝓝 0) := by
  obtain ⟨Z, hZm, hZ⟩ := exists_limit_of_drift stronglyAdapted_predictedMean
    h.uniformIntegrable_predictedMean h.lintegral_tailDrift_ne_top
  obtain ⟨h1, h2, -⟩ := tendsto_eLpNorm_of_drift h.uniformIntegrable_predictedMean
    h.lintegral_tailDrift_ne_top hZ
  exact ⟨Z, hZm, h1, hZ, h2⟩

 
theorem stableLimit_averageError (h : SmallDrift μ 𝒢 X)
    (ha : Tendsto (fun n : ℕ => ENNReal.ofReal (√(n : ℝ))⁻¹ * ∫⁻ ω, ⨆ k ∈ range n,
      ENNReal.ofReal (((k : ℝ) + 1) *
        |predictedMean μ 𝒢 X k ω - predictedMean μ 𝒢 X (k + 1) ω|) ∂μ) atTop (𝓝 0))
    (hU : Measurable U)
    (hb : TendstoInMeasure μ (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ k ∈ range n,
      (X k ω - predictedMean μ 𝒢 X k ω +
        ((k : ℝ) + 1) * (predictedMean μ 𝒢 X k ω - predictedMean μ 𝒢 X (k + 1) ω)) ^ 2) atTop U) :
    StableLimit μ (averageError μ 𝒢 X) (normalKernel hU) := by
  have hU' : Measurable fun ω => max (U ω) 0 := hU.max measurable_const
  have h1 : U =ᵐ[μ] fun ω => max (U ω) 0 := by
    filter_upwards [ae_nonneg_of_tendstoInMeasure (fun n ω => mul_nonneg (inv_nonneg.2
      (Nat.cast_nonneg n)) (sum_nonneg fun k _ => sq_nonneg _)) hb] with ω hω
    rw [max_eq_left hω]
  rw [← normalKernel_max_zero hU hU']
  exact stableLimit_of_split (𝒢 := 𝒢) (δ := condDrift μ 𝒢 (predictedMean μ 𝒢 X)) h.adapted
    h.integrable stronglyAdapted_predictedMean (fun n => integrable_predictedMean n)
    (fun _ => EventuallyEq.rfl)
    (martingale_martingalePart stronglyAdapted_predictedMean fun n => integrable_predictedMean n)
    (fun k => measurable_condDrift k) (fun k ω => martingalePart_sub_succ k ω)
    (tendsto_lintegral_iSup_error h.squares fun n => 𝒢.le n) ha
    h.tendsto_lintegral_weighted_drift hU' (fun ω => le_max_right _ _) (hb.congr_right h1)



theorem stronglyStableLimit_limitError (h : SmallDrift μ 𝒢 X)
    (hZ : ∀ᵐ ω ∂μ, Tendsto (fun n => predictedMean μ 𝒢 X n ω) atTop (𝓝 (Z ω)))
    (hc : Tendsto (fun n : ℕ => ENNReal.ofReal √((n : ℝ) + 1) * ∫⁻ ω, ⨆ j,
      ENNReal.ofReal |predictedMean μ 𝒢 X (n + j) ω - predictedMean μ 𝒢 X (n + j + 1) ω| ∂μ) atTop
        (𝓝 0)) (hV : Measurable V)
    (hd : TendstoInMeasure μ (fun (n : ℕ) ω => ((n : ℝ≥0∞) + 1) * ∑' j, ENNReal.ofReal
      ((predictedMean μ 𝒢 X (n + j) ω - predictedMean μ 𝒢 X (n + j + 1) ω) ^ 2)) atTop
        fun ω => ENNReal.ofReal (V ω)) :
    StronglyStableLimit μ (fun n => 𝒢 n) (limitError μ 𝒢 X Z) (normalKernel hV) := by
  have hV' : Measurable fun ω => max (V ω) 0 := hV.max measurable_const
  have h1 : (fun ω => ENNReal.ofReal (max (V ω) 0)) = fun ω => ENNReal.ofReal (V ω) :=
    funext fun ω => by rw [ENNReal.ofReal, toNNReal_max_zero, ENNReal.ofReal]
  rw [← normalKernel_max_zero hV hV']
  refine stronglyStableLimit_of_drift stronglyAdapted_predictedMean
    h.uniformIntegrable_predictedMean h.lintegral_tailDrift_ne_top h.tendsto_sqrt_mul_tailDrift hZ
      hV' (fun ω => le_max_right _ _) hc ?_
  rw [h1]
  exact hd

omit [IsProbabilityMeasure μ] in
 
theorem measurable_averageError (h : SmallDrift μ 𝒢 X) (n : ℕ) :
    Measurable[𝒢 n] (averageError μ 𝒢 X n) :=
  (((Finset.measurable_fun_sum (range n) fun j hj => ((h.adapted j).mono
    (𝒢.mono (Nat.succ_le_of_lt (mem_range.1 hj)))).measurable).const_mul (n : ℝ)⁻¹).sub
      (stronglyAdapted_predictedMean n).measurable).const_mul √(n : ℝ)



theorem vectorStableLimit_errors_of (h : SmallDrift μ 𝒢 X)
    (hZ : ∀ᵐ ω ∂μ, Tendsto (fun n => predictedMean μ 𝒢 X n ω) atTop (𝓝 (Z ω)))
    {K N : Kernel Ω ℝ} [IsMarkovKernel K] [IsMarkovKernel N]
    (hC : StableLimit μ (averageError μ 𝒢 X) K)
    (hD : StronglyStableLimit μ (fun n => 𝒢 n) (limitError μ 𝒢 X Z) N) :
    VectorStableLimit μ (fun n ω => (averageError μ 𝒢 X n ω, limitError μ 𝒢 X Z n ω)) (K ×ₖ N) := by
  have hZm (n : ℕ) : Measurable[⨆ n, 𝒢 n] (predictedMean μ 𝒢 X n) :=
    ((stronglyAdapted_predictedMean (μ := μ) (X := X) n).mono
      (le_iSup (fun n => 𝒢 n) n)).measurable
  obtain ⟨Z', hZ'm, hZ'⟩ := exists_measurable_limit_version (𝒰 := ⨆ n, 𝒢 n) hZm hZ
  have h1 (n : ℕ) : limitError μ 𝒢 X Z n =ᵐ[μ] limitError μ 𝒢 X Z' n := by
    filter_upwards [hZ'] with ω hω
    rw [limitError, limitError, hω]
  have h2 := vectorStableLimit_prodMk (𝒢 := 𝒢) (D := limitError μ 𝒢 X Z') h.measurable_averageError
    (fun n => ((hZm n).sub hZ'm).const_mul √(n : ℝ)) hC (hD.congr h1)
  refine vectorStableLimit_congr h2 fun n => ?_
  filter_upwards [h1 n] with ω hω
  rw [hω]



theorem vectorStableLimit_errors (h : SmallDrift μ 𝒢 X)
    (hZ : ∀ᵐ ω ∂μ, Tendsto (fun n => predictedMean μ 𝒢 X n ω) atTop (𝓝 (Z ω)))
    (ha : Tendsto (fun n : ℕ => ENNReal.ofReal (√(n : ℝ))⁻¹ * ∫⁻ ω, ⨆ k ∈ range n,
      ENNReal.ofReal (((k : ℝ) + 1) *
        |predictedMean μ 𝒢 X k ω - predictedMean μ 𝒢 X (k + 1) ω|) ∂μ) atTop (𝓝 0))
    (hU : Measurable U)
    (hb : TendstoInMeasure μ (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ k ∈ range n,
      (X k ω - predictedMean μ 𝒢 X k ω +
        ((k : ℝ) + 1) * (predictedMean μ 𝒢 X k ω - predictedMean μ 𝒢 X (k + 1) ω)) ^ 2) atTop U)
    (hc : Tendsto (fun n : ℕ => ENNReal.ofReal √((n : ℝ) + 1) * ∫⁻ ω, ⨆ j,
      ENNReal.ofReal |predictedMean μ 𝒢 X (n + j) ω - predictedMean μ 𝒢 X (n + j + 1) ω| ∂μ) atTop
        (𝓝 0)) (hV : Measurable V)
    (hd : TendstoInMeasure μ (fun (n : ℕ) ω => ((n : ℝ≥0∞) + 1) * ∑' j, ENNReal.ofReal
      ((predictedMean μ 𝒢 X (n + j) ω - predictedMean μ 𝒢 X (n + j + 1) ω) ^ 2)) atTop
        fun ω => ENNReal.ofReal (V ω)) :
    VectorStableLimit μ (fun n ω => (averageError μ 𝒢 X n ω, limitError μ 𝒢 X Z n ω))
      (normalKernel hU ×ₖ normalKernel hV) :=
  h.vectorStableLimit_errors_of hZ (h.stableLimit_averageError ha hU hb)
    (h.stronglyStableLimit_limitError hZ hc hV hd)



theorem stableLimit_totalError (h : SmallDrift μ 𝒢 X)
    (hZ : ∀ᵐ ω ∂μ, Tendsto (fun n => predictedMean μ 𝒢 X n ω) atTop (𝓝 (Z ω)))
    (ha : Tendsto (fun n : ℕ => ENNReal.ofReal (√(n : ℝ))⁻¹ * ∫⁻ ω, ⨆ k ∈ range n,
      ENNReal.ofReal (((k : ℝ) + 1) *
        |predictedMean μ 𝒢 X k ω - predictedMean μ 𝒢 X (k + 1) ω|) ∂μ) atTop (𝓝 0))
    (hU : Measurable U)
    (hb : TendstoInMeasure μ (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ k ∈ range n,
      (X k ω - predictedMean μ 𝒢 X k ω +
        ((k : ℝ) + 1) * (predictedMean μ 𝒢 X k ω - predictedMean μ 𝒢 X (k + 1) ω)) ^ 2) atTop U)
    (hc : Tendsto (fun n : ℕ => ENNReal.ofReal √((n : ℝ) + 1) * ∫⁻ ω, ⨆ j,
      ENNReal.ofReal |predictedMean μ 𝒢 X (n + j) ω - predictedMean μ 𝒢 X (n + j + 1) ω| ∂μ) atTop
        (𝓝 0)) (hV : Measurable V) (hV0 : ∀ᵐ ω ∂μ, 0 ≤ V ω)
    (hd : TendstoInMeasure μ (fun (n : ℕ) ω => ((n : ℝ≥0∞) + 1) * ∑' j, ENNReal.ofReal
      ((predictedMean μ 𝒢 X (n + j) ω - predictedMean μ 𝒢 X (n + j + 1) ω) ^ 2)) atTop
        fun ω => ENNReal.ofReal (V ω)) :
    StableLimit μ (fun n ω => √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ j ∈ range n, X j ω - Z ω))
      (normalKernel (hU.add hV)) := by
  have h1 := stableLimit_add_normal (h.vectorStableLimit_errors hZ ha hU hb hc hV hd)
    (ae_nonneg_of_tendstoInMeasure (fun n ω => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))
      (sum_nonneg fun k _ => sq_nonneg _)) hb) hV0
  simpa only [averageError_add_limitError] using h1

end SmallDrift

end CovarianceLoss.GaussianInterval
