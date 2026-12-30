import CovarianceLoss.StickFourthMoment

























open MeasureTheory ProbabilityTheory
open CovarianceLoss.HilbertCoupling
open scoped ENNReal

namespace CovarianceLoss.Dirichlet

section Kernel

variable {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω}
  {M : Kernel Ω E} [IsMarkovKernel M] [NormedAddCommGroup F] [NormedSpace ℝ F] {Φ : E → F}

omit [NormedSpace ℝ F] in


theorem rpow_lintegral_enorm_le {ν : Measure E} [IsProbabilityMeasure ν]
    (hΦ : AEStronglyMeasurable Φ ν) {r : ℝ} (hr : 1 ≤ r) :
    (∫⁻ x, ‖Φ x‖ₑ ∂ν) ^ r ≤ ∫⁻ x, ‖Φ x‖ₑ ^ r ∂ν := by
  have h0 : 0 < r := zero_lt_one.trans_le hr
  have hp : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hr
  have h1 : eLpNorm Φ 1 ν ≤ eLpNorm Φ (ENNReal.ofReal r) ν :=
    eLpNorm_le_eLpNorm_of_exponent_le hp
  rw [eLpNorm_one_eq_lintegral_eNorm hΦ,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le hp).ne' ENNReal.ofReal_ne_top hΦ,
    ENNReal.toReal_ofReal h0.le] at h1
  calc (∫⁻ x, ‖Φ x‖ₑ ∂ν) ^ r ≤ ((∫⁻ x, ‖Φ x‖ₑ ^ r ∂ν) ^ (1 / r)) ^ r :=
        ENNReal.rpow_le_rpow h1 h0.le
    _ = ∫⁻ x, ‖Φ x‖ₑ ^ r ∂ν := by
        rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ h0.ne', ENNReal.rpow_one]

omit [IsMarkovKernel M] in


theorem aestronglyMeasurable_kernelMean (hΦ : AEStronglyMeasurable Φ (M ∘ₘ μ)) :
    AEStronglyMeasurable (fun ω ↦ ∫ x, Φ x ∂M ω) μ := by
  refine ⟨fun ω ↦ ∫ x, hΦ.mk Φ x ∂M ω, hΦ.stronglyMeasurable_mk.integral_kernel (κ := M), ?_⟩
  filter_upwards [Measure.ae_ae_of_ae_comp hΦ.ae_eq_mk] with ω hω
  exact integral_congr_ae hω

 
theorem lintegral_enorm_kernelMean_rpow_le (hΦ : AEStronglyMeasurable Φ (M ∘ₘ μ)) {r : ℝ}
    (hr : 1 ≤ r) :
    ∫⁻ ω, ‖∫ x, Φ x ∂M ω‖ₑ ^ r ∂μ ≤ ∫⁻ x, ‖Φ x‖ₑ ^ r ∂(M ∘ₘ μ) := by
  rw [Measure.lintegral_bind M.aemeasurable (hΦ.eNorm.pow_const r)]
  refine lintegral_mono_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_comp hΦ.ae_eq_mk] with ω hω
  have h : AEStronglyMeasurable Φ (M ω) := ⟨hΦ.mk Φ, hΦ.stronglyMeasurable_mk, hω⟩
  exact (ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) (zero_le_one.trans hr)).trans
    (rpow_lintegral_enorm_le h hr)

 
theorem eLpNorm_kernelMean_le (hΦ : AEStronglyMeasurable Φ (M ∘ₘ μ)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p ≠ ∞) : eLpNorm (fun ω ↦ ∫ x, Φ x ∂M ω) p μ ≤ eLpNorm Φ p (M ∘ₘ μ) := by
  have h0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp').2 hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 hp' (aestronglyMeasurable_kernelMean hΦ),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 hp' hΦ]
  exact ENNReal.rpow_le_rpow (lintegral_enorm_kernelMean_rpow_le hΦ hr) (by positivity)



theorem memLp_kernelMean {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) (h : MemLp Φ p (M ∘ₘ μ)) :
    MemLp (fun ω ↦ ∫ x, Φ x ∂M ω) p μ := by
  have h0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hm := h.aestronglyMeasurable
  rw [memLp_iff_eLpNorm_of_ne_zero h0] at h ⊢
  exact (eLpNorm_kernelMean_le hm hp hp').trans_lt h

end Kernel

section Stick

variable {E F : Type*} [MeasurableSpace E] {q : Measure E} [IsProbabilityMeasure q] {s : ℝ}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Φ : E → F}



theorem lintegral_enorm_stickMean_rpow_le (hs : 0 < s) (hΦ : AEStronglyMeasurable Φ q) {r : ℝ}
    (hr : 1 ≤ r) :
    ∫⁻ p, ‖∫ x, Φ x ∂(p : Measure E)‖ₑ ^ r ∂stickLaw s hs q ≤ ∫⁻ x, ‖Φ x‖ₑ ^ r ∂q := by
  have he : evaluation E ∘ₘ stickLaw s hs q = q :=
    mixture_eq_of_mean q fun _ hA ↦ cell_mean hs q hA
  have hΦ' : AEStronglyMeasurable Φ (evaluation E ∘ₘ stickLaw s hs q) := by rwa [he]
  have h := lintegral_enorm_kernelMean_rpow_le (μ := stickLaw s hs q) (M := evaluation E) hΦ' hr
  rwa [he] at h

 
theorem memLp_stickMean (hs : 0 < s) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) (h : MemLp Φ p q) :
    MemLp (fun m : ProbabilityMeasure E ↦ ∫ x, Φ x ∂(m : Measure E)) p (stickLaw s hs q) := by
  have he : evaluation E ∘ₘ stickLaw s hs q = q :=
    mixture_eq_of_mean q fun _ hA ↦ cell_mean hs q hA
  have h' : MemLp Φ p (evaluation E ∘ₘ stickLaw s hs q) := by rwa [he]
  exact memLp_kernelMean (μ := stickLaw s hs q) (M := evaluation E) hp hp' h'



theorem integral_norm_stickMean_rpow_le (hs : 0 < s) (hΦ : AEStronglyMeasurable Φ q) {r : ℝ}
    (hr : 1 ≤ r) (hi : Integrable (fun x ↦ ‖Φ x‖ ^ r) q) :
    ∫ p, ‖∫ x, Φ x ∂(p : Measure E)‖ ^ r ∂stickLaw s hs q ≤ ∫ x, ‖Φ x‖ ^ r ∂q := by
  have h0 : 0 ≤ r := zero_le_one.trans hr
  have he : evaluation E ∘ₘ stickLaw s hs q = q :=
    mixture_eq_of_mean q fun _ hA ↦ cell_mean hs q hA
  have hΦ' : AEStronglyMeasurable Φ (evaluation E ∘ₘ stickLaw s hs q) := by rwa [he]
  have hY : AEStronglyMeasurable (fun p : ProbabilityMeasure E ↦ ∫ x, Φ x ∂(p : Measure E))
      (stickLaw s hs q) := aestronglyMeasurable_kernelMean (M := evaluation E) hΦ'
  have e (y : F) : ENNReal.ofReal (‖y‖ ^ r) = ‖y‖ₑ ^ r := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg y) h0, ofReal_norm]
  have hfin : ∫⁻ x, ‖Φ x‖ₑ ^ r ∂q ≠ ∞ := by
    have h := hi.2
    rw [hasFiniteIntegral_iff_eNorm] at h
    refine ne_top_of_le_ne_top h.ne (lintegral_mono fun x ↦ ?_)
    rw [← e, Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) r)]
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun p ↦ Real.rpow_nonneg (norm_nonneg _) r)
      (hY.norm.aemeasurable.pow_const r).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg _) r)
      hi.1]
  simp only [e]
  exact ENNReal.toReal_mono hfin (lintegral_enorm_stickMean_rpow_le hs hΦ hr)

omit [NormedSpace ℝ F] in


theorem ae_integrable_stickLaw_of_integrable (hs : 0 < s) (hi : Integrable Φ q) :
    ∀ᵐ p : ProbabilityMeasure E ∂stickLaw s hs q, Integrable Φ (p : Measure E) := by
  have he : evaluation E ∘ₘ stickLaw s hs q = q :=
    mixture_eq_of_mean q fun _ hA ↦ cell_mean hs q hA
  have h : Integrable Φ (evaluation E ∘ₘ stickLaw s hs q) := by rwa [he]
  exact Measure.ae_integrable_of_integrable_comp h

end Stick

end CovarianceLoss.Dirichlet
