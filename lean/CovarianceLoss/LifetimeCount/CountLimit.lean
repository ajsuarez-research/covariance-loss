import CovarianceLoss.ExceedanceLimit.AdaptiveLimit
import CovarianceLoss.LifetimeCount.ContinuousPath
























namespace CovarianceLoss.ExceedanceLimit

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling CovarianceLoss.Intervention
open CovarianceLoss.ExceedanceCounts CovarianceLoss.BergerCorollary
open scoped Topology ENNReal NNReal RealInnerProductSpace

section Count

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {e : ℕ → Ω → ℝ}

omit m₀ in
 
theorem exceedances_eq_count (e : ℕ → Ω → ℝ) (ε : ℝ) (ω : Ω) :
    exceedances e ε ω = Measure.count {n : ℕ | ε < e n ω} := by
  rw [← lintegral_indicator_one (MeasurableSet.of_discrete (s := {n : ℕ | ε < e n ω})),
    lintegral_count]
  rfl

omit m₀ in
theorem exceedances_anti (e : ℕ → Ω → ℝ) {δ ε : ℝ} (h : δ ≤ ε) (ω : Ω) :
    exceedances e ε ω ≤ exceedances e δ ω :=
  tsum_le_tsum fun _ => Set.indicator_le_indicator_of_subset
    (fun _ hω => lt_of_le_of_lt h hω) (fun _ => zero_le) ω

omit m₀ in
 
theorem abs_exceedances_sub_ncard_le (e : ℕ → Ω → ℝ) (ε : ℝ) (ω : Ω) :
    |(exceedances e ε ω).toReal -
      ({n : ℕ | 1 ≤ n ∧ 0 / ε ^ 2 ≤ (n : ℝ) ∧ ε < e n ω}.ncard : ℝ)| ≤ 1 := by
  have h1 : {n : ℕ | 1 ≤ n ∧ 0 / ε ^ 2 ≤ (n : ℝ) ∧ ε < e n ω} = {n : ℕ | ε < e n ω} \ {0} := by
    ext n
    simp only [Set.mem_ofPred_eq, zero_div, Nat.cast_nonneg, true_and, Set.mem_sdiff,
      Set.mem_singleton_iff]
    rw [Nat.one_le_iff_ne_zero, and_comm]
  rw [h1, exceedances_eq_count, ← measureReal_def, measureReal_count_eq_ncard]
  set s := {n : ℕ | ε < e n ω} with hs
  rcases s.finite_or_infinite with h | h
  · by_cases h0 : 0 ∈ s
    · rw [← Set.ncard_sdiff_singleton_add_one h0 h, Nat.cast_add, Nat.cast_one,
        add_sub_cancel_left, abs_one]
    · rw [Set.sdiff_singleton_eq_self h0, sub_self, abs_zero]
      exact zero_le_one
  · rw [h.ncard, (h.sdiff (Set.finite_singleton 0)).ncard, sub_self, abs_zero]
    exact zero_le_one



theorem ae_exceedances_lt_top (he : ∀ n, Measurable (e n)) {τ : ℝ≥0∞} (hτ : τ ≠ ∞)
    (h : Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ 2) * ∫⁻ ω, exceedances e ε ω ∂μ) (𝓝[>] 0)
      (𝓝 τ)) : ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → exceedances e ε ω < ∞ := by
  have h1 (k : ℕ) : ∃ ε : ℝ, ε < 1 / (k + 1) ∧ ∫⁻ ω, exceedances e ε ω ∂μ < ∞ := by
    have h2 := h.eventually (gt_mem_nhds hτ.lt_top)
    have h3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 / ((k : ℝ) + 1) :=
      nhdsWithin_le_nhds (gt_mem_nhds (by positivity))
    obtain ⟨ε, h4, h5, h6⟩ := (h2.and (h3.and self_mem_nhdsWithin)).exists
    exact ⟨ε, h5, ENNReal.lt_top_of_mul_ne_top_right h4.ne
      (ENNReal.ofReal_pos.2 (sq_pos_of_pos h6)).ne'⟩
  choose ε hk hi using h1
  have h2 : ∀ᵐ ω ∂μ, ∀ k, exceedances e (ε k) ω < ∞ :=
    ae_all_iff.2 fun k => ae_lt_top (measurable_exceedances he _) (hi k).ne
  filter_upwards [h2] with ω hω δ hδ
  obtain ⟨k, hk'⟩ := exists_nat_one_div_lt hδ
  exact (exceedances_anti e ((hk k).trans hk').le ω).trans_lt (hω k)

end Count

section Limit

variable {Ω Ω' : Type*} {m₀ : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]





structure HasCountLimit (μ : Measure Ω) [IsProbabilityMeasure μ] (err : ℕ → Ω → H)
    (ν : Measure Ω') [IsProbabilityMeasure ν] (B : ℝ≥0 → Ω' → H) (τ : ℝ) : Prop where
  finite : ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → exceedances (fun n ω => ‖err n ω‖) ε ω < ∞
  law : TendstoInDistribution
    (fun (ε : ℝ) ω => ε ^ 2 * (exceedances (fun n ω => ‖err n ω‖) ε ω).toReal) (𝓝[>] 0)
    (timeOutside (normSeminorm ℝ H) B 0) (fun _ => μ) ν
  mean : Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ 2) *
    ∫⁻ ω, exceedances (fun n ω => ‖err n ω‖) ε ω ∂μ) (𝓝[>] 0) (𝓝 (ENNReal.ofReal τ))
  mean_limit : ∫⁻ ω, ENNReal.ofReal (timeOutside (normSeminorm ℝ H) B 0 ω) ∂ν = ENNReal.ofReal τ

variable [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ω'} [IsProbabilityMeasure ν]
  {B : ℝ≥0 → Ω' → H}

omit [CompleteSpace H] [SecondCountableTopology H] [IsProbabilityMeasure ν] in
 
theorem timeOutside_norm_eq_integral {S : H →L[ℝ] H} (hB : IsBrownianPath ν S B) (ω : Ω') :
    timeOutside (normSeminorm ℝ H) B 0 ω =
      ∫ t in Set.Ioi (0 : ℝ), {t : ℝ | t < ‖B t.toNNReal ω‖}.indicator 1 t := by
  have h1 : MeasurableSet {t : ℝ | t < ‖B t.toNNReal ω‖} :=
    measurableSet_lt measurable_id (hB.measurable.comp
      (measurable_real_toNNReal.prodMk measurable_const)).norm
  rw [integral_indicator_one h1, measureReal_restrict_apply h1, Set.inter_comm]
  rfl

omit [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] in
 
theorem tendstoInDistribution_exceedances {err : ℕ → Ω → H} (hm : ∀ n, Measurable (err n))
    {Z : Ω' → ℝ}
    (h : TendstoInDistribution (fun (ε : ℝ) ω => ε ^ 2 *
      ({n : ℕ | 1 ≤ n ∧ 0 / ε ^ 2 ≤ (n : ℝ) ∧ ε < ‖err n ω‖}.ncard : ℝ)) (𝓝[>] 0) Z
        (fun _ => μ) ν) :
    TendstoInDistribution
      (fun (ε : ℝ) ω => ε ^ 2 * (exceedances (fun n ω => ‖err n ω‖) ε ω).toReal) (𝓝[>] 0) Z
        (fun _ => μ) ν := by
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ h ?_ fun ε =>
    ((measurable_exceedances (fun n => (hm n).norm) ε).ennreal_toReal.const_mul _).aemeasurable
  refine tendstoInMeasure_iff_norm.2 fun δ hδ => tendsto_const_nhds.congr' ?_
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ^ 2 < δ :=
    (tendsto_sq_nhdsGT_zero.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hδ)
  filter_upwards [h1] with ε h2
  have h3 : {ω : Ω | δ ≤ ‖((fun (ε : ℝ) ω =>
      ε ^ 2 * (exceedances (fun n ω => ‖err n ω‖) ε ω).toReal) - fun (ε : ℝ) ω => ε ^ 2 *
        ({n : ℕ | 1 ≤ n ∧ 0 / ε ^ 2 ≤ (n : ℝ) ∧ ε < ‖err n ω‖}.ncard : ℝ)) ε ω -
          (0 : ℝ → Ω → ℝ) ε ω‖} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun ω hω => ?_
    simp only [Set.mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero, Real.norm_eq_abs,
      ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg ε)] at hω
    exact not_lt.2 hω ((mul_le_of_le_one_right (sq_nonneg ε)
      (abs_exceedances_sub_ncard_le (fun n ω => ‖err n ω‖) ε ω)).trans_lt h2)
  exact (measure_empty.symm.trans (congrArg μ h3.symm))



theorem hasCountLimit_of_tendsto {E : Type*} [MeasurableSpace E] {P : Measure E}
    [IsProbabilityMeasure P] {Φ : E → H} (hB : IsBrownianPath ν (featureCovariance P Φ) B)
    (hi : MemLp Φ 2 P) {err : ℕ → Ω → H} (hm : ∀ n, Measurable (err n))
    (h : TendstoInDistribution (fun (ε : ℝ) ω => ε ^ 2 *
      ({n : ℕ | 1 ≤ n ∧ 0 / ε ^ 2 ≤ (n : ℝ) ∧ ε < ‖err n ω‖}.ncard : ℝ)) (𝓝[>] 0)
        (timeOutside (normSeminorm ℝ H) B 0) (fun _ => μ) ν)
    (hN : Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ 2) *
      ∫⁻ ω, exceedances (fun n ω => ‖err n ω‖) ε ω ∂μ) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (featureVariance P Φ)))) :
    HasCountLimit μ err ν B (featureVariance P Φ) where
  finite := ae_exceedances_lt_top (fun n => (hm n).norm) ENNReal.ofReal_ne_top hN
  law := tendstoInDistribution_exceedances hm h
  mean := hN
  mean_limit := lintegral_timeOutside_zero hB hi (ContinuousLinearMap.id ℝ H)

end Limit

section Rules

universe u v

variable {E : Type u} [MeasurableSpace E] {a₀ : ℝ} {P : Measure E} [IsProbabilityMeasure P]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {Ω' : Type*} {m' : MeasurableSpace Ω'}
  {ν : Measure Ω'} [IsProbabilityMeasure ν] {B : ℝ≥0 → Ω' → H} {C₀ : ℝ}



theorem hasCountLimit_sampleError (hB : IsBrownianPath ν (featureCovariance P Φ) B)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 P) :
    HasCountLimit (Measure.infinitePi fun _ : ℕ => P) (sampleError P Φ) ν B
      (featureVariance P Φ) := by
  have hm (n : ℕ) : Measurable (sampleError P Φ n) :=
    (stronglyMeasurable_sampleError hΦ n).measurable
  have h1 := tendstoInDistribution_count (p := normSeminorm ℝ H) (r := (· < ·)) hB continuous_norm
    (Or.inl rfl) hm (hasPathLimit_sampleError (X := fun ω => ω) hB hΦ hi (MeasurePreserving.id _))
    (hasSmallTail_sampleError (X := fun ω => ω) hB hΦ hi (MeasurePreserving.id _)) le_rfl
  refine hasCountLimit_of_tendsto hB hi hm h1 ?_
  have h2 : Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ 2) *
      (Measure.infinitePi fun _ : ℕ => P) {ω | ε < ‖sampleError P Φ 0 ω‖}) (𝓝[>] 0) (𝓝 0) := by
    have h3 := ENNReal.tendsto_ofReal (tendsto_sq_nhdsGT_zero.mono_right nhdsWithin_le_nhds)
    rw [ENNReal.ofReal_zero] at h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun ε => zero_le)
      fun ε => mul_le_of_le_one_right' prob_le_one
  have h3 := h2.add (tendsto_sq_mul_exceedanceSum_of_memLp (hΦ.measurable.sub_const _)
    (hi.sub (memLp_const _)) (integral_sub_mean_eq_zero hi))
  rw [zero_add, ← featureVariance_eq hi] at h3
  refine h3.congr fun ε => ?_
  rw [lintegral_exceedances fun n => (hm n).norm, tsum_eq_zero_add'
    (f := fun n => (Measure.infinitePi fun _ : ℕ => P) {ω | ε < ‖sampleError P Φ n ω‖})
    CompleteLattice.summable, mul_add, ← tsum_measure_lt_norm_sampleError]

variable [StandardBorelSpace E] [Nonempty E] {R : HarmonicRule E a₀} {M : Mixture R} {m : ℕ → ℝ}

omit [StandardBorelSpace E] [Nonempty E] [IsProbabilityMeasure P] [CompleteSpace H]
  [SecondCountableTopology H] in
theorem measurable_meanError (R : HarmonicRule E a₀) (hΦ : StronglyMeasurable Φ) (n : ℕ) :
    Measurable (meanError R Φ P n) :=
  ((((hΦ.integral_kernel (κ := R.opinion n)).comp_measurable (measurable_samplePrefix n)).sub
    stronglyMeasurable_const)).measurable






theorem _root_.CovarianceLoss.Intervention.Mixture.BoundedOperators.exists_countLimit
    {H₀ : Type v} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀] {Ψ : E → H₀}
    {L : ℝ} (S : M.BoundedOperators Ψ L) (ha₀ : 0 < a₀) (hbud : M.WithinBudget m)
    (hm : Tendsto (fun n : ℕ => m n / n) atTop (𝓝 0)) (hΨ : StronglyMeasurable Ψ)
    (hb : ∀ y, ‖Ψ y‖ ≤ C₀) (c₀ : H) (T : H₀ →L[ℝ] H) :
    ∃ B : ℝ≥0 → (ℕ → ℝ≥0 → ℝ) → H,
      IsBrownianPath brownianSeqLaw (featureCovariance P fun y => c₀ + T (Ψ y)) B ∧
      (∀ ω, Continuous fun t => B t ω) ∧
      HasCountLimit (Measure.infinitePi fun _ : ℕ => P) (meanError R (fun y => c₀ + T (Ψ y)) P)
        brownianSeqLaw B (featureVariance P fun y => c₀ + T (Ψ y)) := by
  have hΦ := Mixture.stronglyMeasurable_affine c₀ T hΨ
  have hi := memLp_two_of_norm_le hΦ (Mixture.norm_affine_le c₀ T hb) P
  obtain ⟨B, hB, hc⟩ := exists_continuous_isBrownianPath_featureCovariance hi
  exact ⟨B, hB, hc, hasCountLimit_of_tendsto hB hi (measurable_meanError R hΦ)
    (S.tendstoInDistribution_count ha₀ hbud hm hΨ hb c₀ T hB (p := normSeminorm ℝ H)
      (r := (· < ·)) continuous_norm (Or.inl rfl) le_rfl)
    (S.tendsto_sq_mul_lintegral_exceedances ha₀ hbud hm hΨ hb c₀ T)⟩






theorem _root_.CovarianceLoss.Intervention.Mixture.exists_countLimit_of_sqrt_budget
    (M : Mixture R) (ha₀ : 0 < a₀) (hbud : M.WithinBudget m)
    (hm : Tendsto (fun n : ℕ => m n / √n) atTop (𝓝 0)) (hΦ : StronglyMeasurable Φ)
    (hb : ∀ y, ‖Φ y‖ ≤ C₀) :
    ∃ B : ℝ≥0 → (ℕ → ℝ≥0 → ℝ) → H, IsBrownianPath brownianSeqLaw (featureCovariance P Φ) B ∧
      (∀ ω, Continuous fun t => B t ω) ∧
      HasCountLimit (Measure.infinitePi fun _ : ℕ => P) (meanError R Φ P) brownianSeqLaw B
        (featureVariance P Φ) := by
  have hi := memLp_two_of_norm_le hΦ hb P
  obtain ⟨B, hB, hc⟩ := exists_continuous_isBrownianPath_featureCovariance hi
  exact ⟨B, hB, hc, hasCountLimit_of_tendsto hB hi (measurable_meanError R hΦ)
    (M.tendstoInDistribution_count_of_sqrt_budget ha₀ hbud hm hΦ hb hB (p := normSeminorm ℝ H)
      (r := (· < ·)) continuous_norm (Or.inl rfl) le_rfl)
    (M.tendsto_sq_mul_lintegral_exceedances_of_sqrt_budget ha₀ hbud hm hΦ hb)⟩

end Rules

end CovarianceLoss.ExceedanceLimit
