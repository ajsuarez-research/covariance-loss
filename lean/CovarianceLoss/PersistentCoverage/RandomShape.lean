import CovarianceLoss.Interior.BallTransfer
import Mathlib.Analysis.Normed.Module.FiniteDimension














namespace CovarianceLoss.PersistentCoverage

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.Interior
open scoped ENNReal NNReal Topology

section Transport

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [SecondCountableTopology F] [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G]
  [BorelSpace G]



theorem quadraticTransportSq_map_le [SecondCountableTopology G] (T T' : F →L[ℝ] G) {μ ν : Measure F}
    {c : ℝ≥0∞} (h : quadraticTransportSq μ ν < c) :
    quadraticTransportSq (μ.map T) (ν.map T') ≤
      2 * (‖T‖ₑ ^ 2 * c + ‖T - T'‖ₑ ^ 2 * ∫⁻ y, ‖y‖ₑ ^ 2 ∂ν) := by
  simp only [quadraticTransportSq, iInf_lt_iff] at h
  obtain ⟨π, hπ, h1, h2, h3⟩ := h
  have hT : Measurable T := T.continuous.measurable
  have hT' : Measurable T' := T'.continuous.measurable
  have hm : Measurable (Prod.map T T') := hT.prodMap hT'
  have hπ' : IsProbabilityMeasure (π.map (Prod.map T T')) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hπ
  have hfst : (π.map (Prod.map T T')).map Prod.fst = μ.map T := by
    rw [Measure.map_map measurable_fst hm, ← h1, Measure.map_map hT measurable_fst]
    rfl
  have hsnd : (π.map (Prod.map T T')).map Prod.snd = ν.map T' := by
    rw [Measure.map_map measurable_snd hm, ← h2, Measure.map_map hT' measurable_snd]
    rfl
  have hpt (z : F × F) : edist (T z.1) (T' z.2) ^ 2 ≤
      2 * (‖T‖ₑ ^ 2 * edist z.1 z.2 ^ 2 + ‖T - T'‖ₑ ^ 2 * ‖z.2‖ₑ ^ 2) := by
    have h4 : edist (T z.1) (T' z.2) ≤ ‖T‖ₑ * edist z.1 z.2 + ‖T - T'‖ₑ * ‖z.2‖ₑ := by
      have h5 : T z.1 - T' z.2 = T (z.1 - z.2) + (T - T') z.2 := by
        rw [map_sub, sub_apply]
        abel
      rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, h5]
      exact (eNorm_add_le _ _).trans (add_le_add (T.le_opENorm _) ((T - T').le_opENorm _))
    have h6 := ENNReal.rpow_add_le_mul_rpow_add_rpow (‖T‖ₑ * edist z.1 z.2) (‖T - T'‖ₑ * ‖z.2‖ₑ)
      (p := 2) (by norm_num)
    rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at h6
    simp only [ENNReal.rpow_ofNat, mul_pow] at h6
    exact (pow_le_pow_left h4 2).trans h6
  calc quadraticTransportSq (μ.map T) (ν.map T')
      ≤ ∫⁻ z, edist z.1 z.2 ^ 2 ∂(π.map (Prod.map T T')) :=
        iInf_le_of_le _ (iInf_le_of_le hπ' (iInf_le_of_le hfst (iInf_le_of_le hsnd le_rfl)))
    _ = ∫⁻ z, edist (T z.1) (T' z.2) ^ 2 ∂π := by
        rw [lintegral_map (measurable_edist.pow_const 2) hm]
        rfl
    _ ≤ ∫⁻ z, 2 * (‖T‖ₑ ^ 2 * edist z.1 z.2 ^ 2 + ‖T - T'‖ₑ ^ 2 * ‖z.2‖ₑ ^ 2) ∂π :=
        lintegral_mono hpt
    _ = 2 * (‖T‖ₑ ^ 2 * ∫⁻ z, edist z.1 z.2 ^ 2 ∂π + ‖T - T'‖ₑ ^ 2 * ∫⁻ z, ‖z.2‖ₑ ^ 2 ∂π) := by
        have h7 : Measurable fun z : F × F => edist z.1 z.2 ^ 2 := measurable_edist.pow_const 2
        have h8 : Measurable fun z : F × F => ‖z.2‖ₑ ^ 2 := measurable_snd.eNorm.pow_const 2
        have h9 : Measurable fun z : F × F => ‖T‖ₑ ^ 2 * edist z.1 z.2 ^ 2 := h7.const_mul _
        have h10 : Measurable fun z : F × F => ‖T - T'‖ₑ ^ 2 * ‖z.2‖ₑ ^ 2 := h8.const_mul _
        have h11 : Measurable fun z : F × F =>
          ‖T‖ₑ ^ 2 * edist z.1 z.2 ^ 2 + ‖T - T'‖ₑ ^ 2 * ‖z.2‖ₑ ^ 2 := h9.add h10
        rw [lintegral_const_mul _ h11, lintegral_add_left h9, lintegral_const_mul _ h7,
          lintegral_const_mul _ h8]
    _ ≤ 2 * (‖T‖ₑ ^ 2 * c + ‖T - T'‖ₑ ^ 2 * ∫⁻ y, ‖y‖ₑ ^ 2 ∂ν) := by
        have h9 : ∫⁻ z, ‖z.2‖ₑ ^ 2 ∂π = ∫⁻ y, ‖y‖ₑ ^ 2 ∂ν := by
          rw [← h2, lintegral_map (measurable_eNorm.pow_const 2) measurable_snd]
        rw [h9]
        gcongr

variable {Ω : Type*} {m : MeasurableSpace Ω} {S : Measure Ω} {L : ℕ → Ω → Measure F} {γ : Measure F}
  {T : ℕ → Ω → F →L[ℝ] G} {T₀ : F →L[ℝ] G}



theorem tendsto_measure_wassersteinTwo_map [SecondCountableTopology G]
    (h2 : ∫⁻ y, ‖y‖ₑ ^ 2 ∂γ ≠ ∞)
    (hL : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n => S {ω | ε ≤ wassersteinTwo (L n ω) γ}) atTop (𝓝 0))
    (hT : TendstoInMeasure S T atTop fun _ => T₀) (ε : ℝ≥0∞) (hε : 0 < ε) :
    Tendsto (fun n => S {ω | ε ≤ wassersteinTwo ((L n ω).map (T n ω)) (γ.map T₀)}) atTop
      (𝓝 0) := by
  set C : ℝ≥0∞ := 2 * ((‖T₀‖ₑ + 1) ^ 2 + ∫⁻ y, ‖y‖ₑ ^ 2 ∂γ) with hC
  have hCt : C ≠ ∞ := ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2
    ⟨ENNReal.pow_ne_top (ENNReal.add_ne_top.2 ⟨eNorm_ne_top, ENNReal.one_ne_top⟩), h2⟩)
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ : ℝ≥0∞, 0 < δ ∧ δ ≤ 1 ∧ C * δ ^ 2 < ε ^ 2 := by
    have h3 : Tendsto (fun δ : ℝ≥0∞ => C * δ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h4 : Tendsto (fun δ : ℝ≥0∞ => δ ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) :=
        (ENNReal.continuous_pow 2).tendsto 0
      have h5 := ENNReal.Tendsto.const_mul h4 (Or.inr hCt)
      rw [zero_pow two_ne_zero, mul_zero] at h5
      exact h5.mono_left nhdsWithin_le_nhds
    have h6 : (0 : ℝ≥0∞) < ε ^ 2 := by positivity
    have h7 : ∀ᶠ δ : ℝ≥0∞ in 𝓝[>] 0, δ ≤ 1 :=
      nhdsWithin_le_nhds (Iic_mem_nhds one_pos)
    obtain ⟨δ, h8, h9, h10⟩ :=
      ((h3.eventually_lt_const h6).and (h7.and self_mem_nhdsWithin)).exists
    exact ⟨δ, h10, h9, h8⟩
  have h3 := (hL δ hδ0).add (hT δ hδ0)
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hcon hω
  obtain ⟨h4, h5⟩ := hcon
  have h6 : quadraticTransportSq (L n ω) γ < δ ^ 2 := by
    rw [← wassersteinTwo_sq_eq_quadraticTransportSq]
    exact ENNReal.pow_lt_pow_left two_ne_zero h4
  rw [eDist_eq_eNorm_sub] at h5
  have h7 : ‖T n ω‖ₑ ≤ ‖T₀‖ₑ + 1 := by
    calc ‖T n ω‖ₑ = ‖T₀ + (T n ω - T₀)‖ₑ := by rw [add_sub_cancel]
      _ ≤ ‖T₀‖ₑ + ‖T n ω - T₀‖ₑ := eNorm_add_le T₀ (T n ω - T₀)
      _ ≤ ‖T₀‖ₑ + 1 := by gcongr; exact h5.le.trans hδ1
  have h8 : wassersteinTwo ((L n ω).map (T n ω)) (γ.map T₀) ^ 2 ≤ C * δ ^ 2 := by
    rw [wassersteinTwo_sq_eq_quadraticTransportSq]
    refine (quadraticTransportSq_map_le (T n ω) T₀ h6).trans ?_
    calc 2 * (‖T n ω‖ₑ ^ 2 * δ ^ 2 + ‖T n ω - T₀‖ₑ ^ 2 * ∫⁻ y, ‖y‖ₑ ^ 2 ∂γ)
        ≤ 2 * ((‖T₀‖ₑ + 1) ^ 2 * δ ^ 2 + δ ^ 2 * ∫⁻ y, ‖y‖ₑ ^ 2 ∂γ) := by gcongr
      _ = C * δ ^ 2 := by rw [hC]; ring
  exact absurd (pow_le_pow_left hω 2) (not_le.2 (h8.trans_lt hδ))

end Transport

section Content

variable {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] {γ : Measure H}
  [IsGaussian γ] {α : ℝ} {Ω : Type*} {m : MeasurableSpace Ω} {S : Measure Ω}
  {L : ℕ → Ω → Measure H}




theorem tendstoInMeasure_content [∀ n ω, IsProbabilityMeasure (L n ω)] (hγ : ∫ x, x ∂γ = 0)
    (hγ0 : γ ≠ Measure.dirac 0) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hL : ∀ t, TendstoInMeasure S (fun n ω => normCDF (L n ω) t) atTop fun _ => normCDF γ t) :
    (∀ n ω, 1 - α ≤ normCDF (L n ω) (normQuantile (L n ω) α)) ∧
      TendstoInMeasure S (fun n ω => normCDF (L n ω) (normQuantile (L n ω) α)) atTop
        fun _ => 1 - α := by
  have h1 (n : ℕ) (ω : Ω) : 1 - α ≤ normCDF (L n ω) (normQuantile (L n ω) α) :=
    (normQuantile_le_iff hα _).1 le_rfl
  refine ⟨h1, ?_⟩
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  set r := normQuantile γ α with hr
  obtain ⟨δ, hδ, hF⟩ := Metric.tendsto_nhds_nhds.1 ((continuous_normCDF hγ hγ0).tendsto r) (ε / 2)
    (half_pos hε)
  have h2 := hF (x := r + δ / 2) (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ)
  rw [hr, normCDF_normQuantile hγ hγ0 hα, ← hr, Real.dist_eq, abs_lt] at h2
  have h3 := (tendstoInMeasure_iff_norm.1 (tendstoInMeasure_normQuantile hγ hγ0 hα hL) (δ / 2)
    (half_pos hδ)).add (tendstoInMeasure_iff_norm.1 (hL (r + δ / 2)) (ε / 2) (half_pos hε))
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, Real.norm_eq_abs] at hcon hω
  rw [abs_of_nonneg (sub_nonneg.2 (h1 n ω))] at hω
  obtain ⟨h4, h5⟩ := hcon
  rw [abs_lt] at h4 h5
  have h6 : normCDF (L n ω) (normQuantile (L n ω) α) ≤ normCDF (L n ω) (r + δ / 2) :=
    monotone_normCDF (by linarith [h4.2])
  linarith [h5.2, h2.2]

end Content

section Coverage

variable {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {γ γ' : Measure F} [IsGaussian γ] [IsGaussian γ']
  {α : ℝ} {Ω : Type*} {m : MeasurableSpace Ω} {S : Measure Ω} [IsProbabilityMeasure S]
  {L : ℕ → Ω → Measure F} {Z : ℕ → Ω → F} {T : ℕ → Ω → F →L[ℝ] F} {T₀ : F →L[ℝ] F}








theorem coverage_of_random_shape [∀ n ω, IsProbabilityMeasure (L n ω)] (hγ : ∫ x, x ∂γ = 0)
    (hγ' : ∫ x, x ∂γ' = 0) (h0 : γ.map T₀ ≠ Measure.dirac 0) (h0' : γ'.map T₀ ≠ Measure.dirac 0)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hL : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n => S {ω | ε ≤ wassersteinTwo (L n ω) γ}) atTop (𝓝 0))
    (hZ : TendstoInDistribution Z atTop id (fun _ => S) γ')
    (hT : TendstoInMeasure S T atTop fun _ => T₀) (hTm : ∀ n, AEMeasurable (T n) S) :
    TendstoInMeasure S (fun n ω => normQuantile ((L n ω).map (T n ω)) α) atTop
        (fun _ => normQuantile (γ.map T₀) α) ∧
      Tendsto (fun n => S.real {ω | ‖T n ω (Z n ω)‖ ≤ normQuantile ((L n ω).map (T n ω)) α}) atTop
        (𝓝 (normCDF (γ'.map T₀) (normQuantile (γ.map T₀) α))) ∧
      (∀ n ω, 1 - α ≤ normCDF ((L n ω).map (T n ω)) (normQuantile ((L n ω).map (T n ω)) α)) ∧
      TendstoInMeasure S (fun n ω => normCDF ((L n ω).map (T n ω))
        (normQuantile ((L n ω).map (T n ω)) α)) atTop fun _ => 1 - α := by
  have hc (ν : Measure F) [IsGaussian ν] (hν : ∫ x, x ∂ν = 0) : ∫ x, x ∂(ν.map T₀) = 0 := by
    rw [ContinuousLinearMap.integral_id_map IsGaussian.integrable_id, hν, map_zero]
  have hprob (n : ℕ) (ω : Ω) : IsProbabilityMeasure ((L n ω).map (T n ω)) :=
    (Measure.isProbabilityMeasure_map_iff (T n ω).continuous.aemeasurable).2 inferInstance
  have h2 : ∫⁻ y, ‖y‖ₑ ^ 2 ∂γ ≠ ∞ := by
    have h3 := (IsGaussian.memLp_two_id (μ := γ)).eLpNorm_lt_top
    have h4 := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      aestronglyMeasurable_id).1 h3
    simpa using h4.ne
  have hW := tendsto_measure_wassersteinTwo_map (G := F) h2 hL hT
  have hcdf (t : ℝ) := tendstoInMeasure_normCDF_of_wasserstein (hc γ hγ) h0 hW t
  have hq := tendstoInMeasure_normQuantile (hc γ hγ) h0 hα hcdf
  have hZ' : TendstoInDistribution (fun n ω => T n ω (Z n ω)) atTop id (fun _ => S)
      (γ'.map T₀) := by
    have h5 := hZ.continuous_comp_prodMk_of_tendstoInMeasure_const
      (g := fun z : F × (F →L[ℝ] F) => z.2 z.1) (by fun_prop) hT hTm
    refine ⟨h5.forall_aemeasurable, aemeasurable_id, ?_⟩
    have h6 := h5.tendsto
    simp only [id_eq] at h6
    simp only [Measure.map_id]
    exact h6
  obtain ⟨h7, h8⟩ := tendstoInMeasure_content (hc γ hγ) h0 hα hcdf
  exact ⟨hq, tendsto_measure_norm_le_radius (hc γ' hγ') h0' hZ' hq, h7, h8⟩

end Coverage

end CovarianceLoss.PersistentCoverage
