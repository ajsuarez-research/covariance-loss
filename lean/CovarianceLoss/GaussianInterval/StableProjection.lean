import CovarianceLoss.FixedKernel.StableLimit
import CovarianceLoss.GaussianInterval.CrimaldiTheorem









namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.FixedKernel
open scoped ENNReal NNReal Topology

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

section Projection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

 
theorem ae_norm_condExp_le_of_bound [IsProbabilityMeasure μ] [CompleteSpace E]
    {𝒰 : MeasurableSpace Ω} (h𝒰 : 𝒰 ≤ m₀) {Y : Ω → E} (hY : AEStronglyMeasurable[m₀] Y μ) {C : ℝ}
    (hb : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ C) : ∀ᵐ ω ∂μ, ‖(μ[Y | 𝒰]) ω‖ ≤ C := by
  have h1 : Integrable (fun ω => ‖Y ω‖) μ := (Integrable.of_bound hY C hb).norm
  have h2 := condExp_mono (m := 𝒰) h1 (integrable_const C) hb
  rw [condExp_const h𝒰] at h2
  filter_upwards [norm_condExp_le (μ := μ) (m := 𝒰) Y, h2] with ω h3 h4 using h3.trans h4



theorem tendsto_integral_smul_of_condExp [IsProbabilityMeasure μ] [CompleteSpace E]
    {𝒢 : Filtration ℕ m₀} {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {Y : ℕ → Ω → E} {Y' : Ω → E}
    {C : ℝ} (hY : ∀ i, StronglyMeasurable[⨆ n, 𝒢 n] (Y i)) (hb : ∀ i ω, ‖Y i ω‖ ≤ C)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun i => (μ[Y i | 𝒢 (m i)]) ω) atTop (𝓝 (Y' ω))) {Z : Ω → ℝ}
    (hZ : Integrable Z μ) :
    Tendsto (fun i => ∫ ω, Z ω • Y i ω ∂μ) atTop (𝓝 (∫ ω, Z ω • Y' ω ∂μ)) := by
  have h𝒰 : (⨆ n, 𝒢 n) ≤ m₀ := iSup_le 𝒢.le
  have hYm (i : ℕ) : AEStronglyMeasurable (Y i) μ := ((hY i).mono h𝒰).aestronglyMeasurable
  have hYi (i : ℕ) : Integrable (Y i) μ := Integrable.of_bound (hYm i) C (ae_of_all _ (hb i))
  have hC : ∀ i, ∀ᵐ ω ∂μ, ‖(μ[Y i | 𝒢 (m i)]) ω‖ ≤ C := fun i =>
    ae_norm_condExp_le_of_bound (𝒢.le _) (hYm i) (ae_of_all _ (hb i))
  have hprod {V : Ω → ℝ} {F : Ω → E} (hV : Integrable V μ) (hF : AEStronglyMeasurable F μ)
      (hFb : ∀ᵐ ω ∂μ, ‖F ω‖ ≤ C) : Integrable (V • F) μ := by
    refine (hV.norm.mul_const C).mono' (hV.aestronglyMeasurable.smul hF) ?_
    filter_upwards [hFb] with ω hω
    rw [Pi.smul_apply', norm_smul]
    exact mul_le_mul_of_nonneg_left hω (norm_nonneg _)
  have h1 (i : ℕ) : ∫ ω, Z ω • Y i ω ∂μ =
      ∫ ω, (μ[Z | ⨆ n, 𝒢 n] - μ[Z | 𝒢 (m i)]) ω • Y i ω ∂μ +
        ∫ ω, Z ω • (μ[Y i | 𝒢 (m i)]) ω ∂μ := by
    have h2 : ∫ ω, Z ω • Y i ω ∂μ = ∫ ω, (μ[Z | ⨆ n, 𝒢 n]) ω • Y i ω ∂μ := by
      have h := condExp_smul_of_aestronglyMeasurable_right (m := ⨆ n, 𝒢 n) hZ
        (hprod hZ (hYm i) (ae_of_all _ (hb i))) (hY i).aestronglyMeasurable
      exact (integral_condExp (μ := μ) h𝒰 (f := Z • Y i)).symm.trans (integral_congr_ae h)
    have h3 : ∫ ω, (μ[Z | 𝒢 (m i)]) ω • Y i ω ∂μ = ∫ ω, Z ω • (μ[Y i | 𝒢 (m i)]) ω ∂μ := by
      have h4 := condExp_smul_of_aestronglyMeasurable_left (m := 𝒢 (m i)) (g := Y i)
        (stronglyMeasurable_condExp (μ := μ) (f := Z)).aestronglyMeasurable
        (hprod integrable_condExp (hYm i) (ae_of_all _ (hb i))) (hYi i)
      have h5 := condExp_smul_of_aestronglyMeasurable_right (m := 𝒢 (m i)) hZ
        (hprod hZ integrable_condExp.aestronglyMeasurable (hC i))
        (stronglyMeasurable_condExp (μ := μ) (f := Y i)).aestronglyMeasurable
      have h6 := (integral_condExp (μ := μ) (𝒢.le (m i))
        (f := μ[Z | 𝒢 (m i)] • Y i)).symm.trans (integral_congr_ae (h4.trans h5.symm))
      rw [integral_condExp (𝒢.le (m i))] at h6
      exact h6
    rw [h2, ← h3, ← integral_add]
    · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      beta_reduce
      rw [Pi.sub_apply, sub_smul, sub_add_cancel]
    · exact hprod (integrable_condExp.sub integrable_condExp) (hYm i) (ae_of_all _ (hb i))
    · exact hprod integrable_condExp (hYm i) (ae_of_all _ (hb i))
  have h2 : Tendsto (fun i => ∫ ω, (μ[Z | ⨆ n, 𝒢 n] - μ[Z | 𝒢 (m i)]) ω • Y i ω ∂μ) atTop
      (𝓝 0) := by
    have h3 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      ((tendsto_eLpNorm_condExp (μ := μ) (ℱ := 𝒢) Z).comp hm)).mul_const C
    rw [ENNReal.toReal_zero, zero_mul] at h3
    refine squeeze_zero_norm (fun i => ?_) h3
    have h4 : Integrable (μ[Z | ⨆ n, 𝒢 n] - μ[Z | 𝒢 (m i)]) μ :=
      integrable_condExp.sub integrable_condExp
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [Function.comp_apply, Function.comp_apply, eLpNorm_sub_comm,
      eLpNorm_one_eq_lintegral_eNorm h4.aestronglyMeasurable, ← integral_norm_eq_lintegral_eNorm
        h4.aestronglyMeasurable, ← integral_mul_const]
    refine integral_mono (hprod h4 (hYm i) (ae_of_all _ (hb i))).norm (h4.norm.mul_const C)
      fun ω => ?_
    beta_reduce
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hb i ω) (norm_nonneg _)
  have h3 : Tendsto (fun i => ∫ ω, Z ω • (μ[Y i | 𝒢 (m i)]) ω ∂μ) atTop
      (𝓝 (∫ ω, Z ω • Y' ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => ‖Z ω‖ * C)
      (fun i => (hprod hZ integrable_condExp.aestronglyMeasurable (hC i)).aestronglyMeasurable)
      (hZ.norm.mul_const C) (fun i => ?_) ?_
    · filter_upwards [hC i] with ω hω
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left hω (norm_nonneg _)
    · filter_upwards [hlim] with ω hω using hω.const_smul (Z ω)
  have h4 := h2.add h3
  rw [zero_add] at h4
  exact h4.congr fun i => (h1 i).symm

end Projection

 
theorem charFun_normalKernel {U : Ω → ℝ} (hU : Measurable U) {ω : Ω} (h : 0 ≤ U ω) (t : ℝ) :
    charFun (normalKernel hU ω) t = ((Real.exp (-(t ^ 2 * U ω) / 2) : ℝ) : ℂ) := by
  have h1 := charFun_randomNormal (Z := 0) h t
  rw [Pi.zero_apply, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at h1
  exact h1

end CovarianceLoss.GaussianInterval
