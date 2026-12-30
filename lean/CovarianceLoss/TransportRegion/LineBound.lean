import CovarianceLoss.QuadraticTransport















open MeasureTheory Filter
open CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {e₀ e₁ : H}

 
theorem inner_pair_left (h₀ : ‖e₀‖ = 1) (h₀₁ : ⟪e₀, e₁⟫ = 0) (s t : ℝ) :
    ⟪s • e₀ + t • e₁, e₀⟫ = s := by
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    h₀, real_inner_comm, h₀₁]
  ring

 
theorem inner_pair_right (h₁ : ‖e₁‖ = 1) (h₀₁ : ⟪e₀, e₁⟫ = 0) (s t : ℝ) :
    ⟪s • e₀ + t • e₁, e₁⟫ = t := by
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    h₁, h₀₁]
  ring

 
theorem norm_pair_sq (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1) (h₀₁ : ⟪e₀, e₁⟫ = 0) (s t : ℝ) :
    ‖s • e₀ + t • e₁‖ ^ 2 = s ^ 2 + t ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, inner_pair_left h₀ h₀₁, inner_pair_right h₁ h₀₁]
  ring

 
theorem inner_sq_add_inner_sq_le (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1) (h₀₁ : ⟪e₀, e₁⟫ = 0)
    (w : H) : ⟪w, e₀⟫ ^ 2 + ⟪w, e₁⟫ ^ 2 ≤ ‖w‖ ^ 2 := by
  have h : ‖w - (⟪w, e₀⟫ • e₀ + ⟪w, e₁⟫ • e₁)‖ ^ 2 =
      ‖w‖ ^ 2 - (⟪w, e₀⟫ ^ 2 + ⟪w, e₁⟫ ^ 2) := by
    rw [norm_sub_sq_real, norm_pair_sq h₀ h₁ h₀₁, inner_add_right, real_inner_smul_right,
      real_inner_smul_right]
    ring
  nlinarith [sq_nonneg ‖w - (⟪w, e₀⟫ • e₀ + ⟪w, e₁⟫ • e₁)‖]

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

 
theorem toReal_eLpNorm_two {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal = Real.sqrt (∫ ω, f ω ^ 2 ∂μ) := by
  have h := integral_sq_eq hf
  simp only [Real.norm_eq_abs, sq_abs] at h
  rw [h, Real.sqrt_sq ENNReal.toReal_nonneg]

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {U V : Ω → H}

omit [InnerProductSpace ℝ H] [SecondCountableTopology H] in


theorem integral_fst_coupling {π : Measure (H × H)} (h : π.map Prod.fst = μ.map U)
    (hU : AEMeasurable U μ) {φ : H → ℝ} (hφ : Continuous φ) :
    ∫ z, φ z.1 ∂π = ∫ ω, φ (U ω) ∂μ := by
  rw [← integral_map hU hφ.aestronglyMeasurable, ← h,
    integral_map measurable_fst.aemeasurable hφ.aestronglyMeasurable]

omit [InnerProductSpace ℝ H] [SecondCountableTopology H] in


theorem integral_snd_coupling {π : Measure (H × H)} (h : π.map Prod.snd = μ.map V)
    (hV : AEMeasurable V μ) {φ : H → ℝ} (hφ : Continuous φ) :
    ∫ z, φ z.2 ∂π = ∫ ω, φ (V ω) ∂μ := by
  rw [← integral_map hV hφ.aestronglyMeasurable, ← h,
    integral_map measurable_snd.aemeasurable hφ.aestronglyMeasurable]




theorem line_lower (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1) (h₀₁ : ⟪e₀, e₁⟫ = 0)
    (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) (hz : ∀ᵐ ω ∂μ, ⟪U ω, e₁⟫ = 0) :
    ENNReal.ofReal ((Real.sqrt (∫ ω, ⟪V ω, e₀⟫ ^ 2 ∂μ) -
        Real.sqrt (∫ ω, ⟪U ω, e₀⟫ ^ 2 ∂μ)) ^ 2 + ∫ ω, ⟪V ω, e₁⟫ ^ 2 ∂μ) ≤
      quadraticTransportSq (μ.map U) (μ.map V) := by
  refine le_iInf fun π ↦ le_iInf fun hπ ↦ le_iInf fun hπ₁ ↦ le_iInf fun hπ₂ ↦ ?_
  have hId (ν : Measure H) : AEStronglyMeasurable (id : H → H) ν :=
    measurable_id.stronglyMeasurable.aestronglyMeasurable
  have ha := hU.aestronglyMeasurable.aemeasurable
  have hb := hV.aestronglyMeasurable.aemeasurable
  have hf : MemLp Prod.fst 2 π := by
    have h : MemLp id 2 (π.map Prod.fst) := by
      rw [hπ₁, memLp_map_measure_iff (hId _) ha]
      exact hU
    exact h.comp_of_map measurable_fst.aemeasurable
  have hg : MemLp Prod.snd 2 π := by
    have h : MemLp id 2 (π.map Prod.snd) := by
      rw [hπ₂, memLp_map_measure_iff (hId _) hb]
      exact hV
    exact h.comp_of_map measurable_snd.aemeasurable
  have hc (e : H) : Continuous fun u : H ↦ ⟪u, e⟫ ^ 2 :=
    (continuous_id.inner continuous_const).pow 2
  have hp₀ : MemLp (fun z : H × H ↦ ⟪z.1, e₀⟫) 2 π := hf.inner_const e₀
  have hr₀ : MemLp (fun z : H × H ↦ ⟪z.2, e₀⟫) 2 π := hg.inner_const e₀
  have hp₁ : MemLp (fun z : H × H ↦ ⟪z.1, e₁⟫) 2 π := hf.inner_const e₁
  have hr₁ : MemLp (fun z : H × H ↦ ⟪z.2, e₁⟫) 2 π := hg.inner_const e₁
  have t₀ := reverse_triangle_sq hp₀ hr₀
  have t₁ := reverse_triangle_sq hp₁ hr₁
  have hzero : (∫ ω, ⟪U ω, e₁⟫ ^ 2 ∂μ) = 0 := by
    rw [integral_congr_ae (hz.mono fun ω hω ↦ by rw [hω]), zero_pow two_ne_zero,
      integral_zero]
  rw [toReal_eLpNorm_two hp₀, toReal_eLpNorm_two hr₀, integral_fst_coupling hπ₁ ha (hc e₀),
    integral_snd_coupling hπ₂ hb (hc e₀)] at t₀
  rw [toReal_eLpNorm_two hp₁, toReal_eLpNorm_two hr₁, integral_fst_coupling hπ₁ ha (hc e₁),
    integral_snd_coupling hπ₂ hb (hc e₁), hzero, Real.sqrt_zero, sub_zero,
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at t₁
  have i₀ := (hp₀.sub hr₀).norm.integrable_sq
  have i₁ := (hp₁.sub hr₁).norm.integrable_sq
  have i₂ := (hf.sub hg).norm.integrable_sq
  simp only [Pi.sub_apply] at i₀ i₁ i₂ t₀ t₁
  rw [squared_cost_integral hf hg]
  refine ENNReal.ofReal_le_ofReal ((add_le_add t₀ t₁).trans ?_)
  rw [← integral_add i₀ i₁]
  refine integral_mono (i₀.add i₁) i₂ fun z ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs, ← inner_sub_left]
  exact inner_sq_add_inner_sq_le h₀ h₁ h₀₁ _




theorem line_cost [IsProbabilityMeasure μ] (h₀ : ‖e₀‖ = 1) (h₁ : ‖e₁‖ = 1)
    (h₀₁ : ⟪e₀, e₁⟫ = 0) {t r : Ω → ℝ} (ht : MemLp t 2 μ) (hr : MemLp r 2 μ) {c : ℝ}
    (hc : 0 ≤ c) :
    quadraticTransportSq (μ.map fun ω ↦ (c * t ω) • e₀) (μ.map fun ω ↦ t ω • e₀ + r ω • e₁) =
      ENNReal.ofReal ((1 - c) ^ 2 * ∫ ω, t ω ^ 2 ∂μ + ∫ ω, r ω ^ 2 ∂μ) := by
  have hU : MemLp (fun ω ↦ (c * t ω) • e₀) 2 μ :=
    (ContinuousLinearMap.toSpanSingleton ℝ e₀).comp_memLp' (ht.const_mul c)
  have hV : MemLp (fun ω ↦ t ω • e₀ + r ω • e₁) 2 μ :=
    ((ContinuousLinearMap.toSpanSingleton ℝ e₀).comp_memLp' ht).add
      ((ContinuousLinearMap.toSpanSingleton ℝ e₁).comp_memLp' hr)
  have hti : Integrable (fun ω ↦ t ω ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using ht.norm.integrable_sq
  have hri : Integrable (fun ω ↦ r ω ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hr.norm.integrable_sq
  have hI : 0 ≤ ∫ ω, t ω ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  refine le_antisymm ((quadraticTransportSq_upper hU hV).trans_eq ?_) ?_
  · congr 1
    rw [← integral_const_mul, ← integral_add (hti.const_mul _) hri]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    have h : (c * t ω) • e₀ - (t ω • e₀ + r ω • e₁) =
        ((c - 1) * t ω) • e₀ + (-r ω) • e₁ := by module
    simp only [h, norm_pair_sq h₀ h₁ h₀₁]
    ring
  · have hl := line_lower h₀ h₁ h₀₁ hU hV (Eventually.of_forall fun ω ↦ by
      rw [real_inner_smul_left, h₀₁, mul_zero])
    refine le_of_eq_of_le (congrArg ENNReal.ofReal ?_) hl
    have e₁' (ω : Ω) : ⟪(c * t ω) • e₀, e₀⟫ = c * t ω := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, h₀]
      ring
    simp only [inner_pair_left h₀ h₀₁, inner_pair_right h₁ h₀₁, e₁', mul_pow]
    rw [integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
    have hs := Real.sq_sqrt hI
    linear_combination (1 - c) ^ 2 * hs.symm

end CovarianceLoss.TransportRegion
