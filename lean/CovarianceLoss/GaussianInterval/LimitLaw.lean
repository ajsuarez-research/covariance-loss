import CovarianceLoss.DirectPosterior.CommonLimit
import CovarianceLoss.DirectPosterior.CompactTails
import CovarianceLoss.DirectPosterior.PolishLaws
import CovarianceLoss.GaussianInterval.CrimaldiCid


















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {Ω : Type*}

section Mixture

 
theorem stronglyMeasurable_integral_random {m : MeasurableSpace Ω} {κ : Ω → ProbabilityMeasure ℝ}
    (hκ : Measurable κ) {f : ℝ → ℝ} (hf : Measurable f) :
    StronglyMeasurable fun ω => ∫ x, f x ∂(κ ω : Measure ℝ) := by
  set K : Kernel Ω ℝ := ⟨fun ω => (κ ω : Measure ℝ), measurable_subtypeVal.comp hκ⟩
  have : IsMarkovKernel K := ⟨fun ω => (κ ω).2⟩
  exact hf.stronglyMeasurable.integral_kernel (κ := K)

variable {𝒢 m₀ : MeasurableSpace Ω} {μ : Measure Ω}

 
theorem IsCondLaw.bind_eq [IsProbabilityMeasure μ] {Y : Ω → ℝ} {κ : Ω → ProbabilityMeasure ℝ}
    (h : IsCondLaw μ 𝒢 Y κ) (h𝒢 : 𝒢 ≤ m₀) (hY : Measurable Y) :
    μ.bind (fun ω => (κ ω : Measure ℝ)) = μ.map Y := by
  have hκ : Measurable fun ω => (κ ω : Measure ℝ) :=
    measurable_subtypeVal.comp (h.measurable.mono h𝒢 le_rfl)
  ext B hB
  rw [Measure.bind_apply hB hκ.aemeasurable, Measure.map_apply hY hB]
  have h1 : ∫ ω, (κ ω : Measure ℝ).real B ∂μ = μ.real (Y ⁻¹' B) := by
    rw [integral_congr_ae (h.condExp B hB), integral_condExp h𝒢,
      integral_indicator_const _ (hY hB), smul_eq_mul, mul_one]
  have h2 : ∫ ω, (κ ω : Measure ℝ).real B ∂μ = (∫⁻ ω, (κ ω : Measure ℝ) B ∂μ).toReal :=
    integral_toReal ((Measure.measurable_coe hB).comp hκ).aemeasurable
      (ae_of_all _ fun ω => measure_lt_top _ _)
  have h3 : ∫⁻ ω, (κ ω : Measure ℝ) B ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.one_ne_top) ((lintegral_mono fun ω => prob_le_one).trans (by simp))
  exact (ENNReal.toReal_eq_toReal_iff' h3 (measure_ne_top _ _)).1 (h2.symm.trans h1)

omit 𝒢 in
 
theorem lintegral_enorm_integral_sub_le {κ : Ω → ProbabilityMeasure ℝ}
    (hκ : AEMeasurable (fun ω => (κ ω : Measure ℝ)) μ) {f g : ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) {B C : ℝ} (hB : ∀ x, |f x| ≤ B) (hC : ∀ x, |g x| ≤ C) :
    ∫⁻ ω, ‖∫ x, f x ∂(κ ω : Measure ℝ) - ∫ x, g x ∂(κ ω : Measure ℝ)‖ₑ ∂μ ≤
      ∫⁻ x, ‖f x - g x‖ₑ ∂(μ.bind fun ω => (κ ω : Measure ℝ)) := by
  rw [Measure.lintegral_bind hκ (by fun_prop)]
  refine lintegral_mono fun ω => ?_
  rw [← integral_sub (Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB))
    (Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hC))]
  exact eNorm_integral_le_lintegral_eNorm _

end Mixture

namespace IsAdaptedCid

variable {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ m₀}
  {X : ℕ → Ω → ℝ} {Q : ℕ → Ω → ProbabilityMeasure ℝ} {F : Ω → ProbabilityMeasure ℝ}
  {f : ℝ → ℝ} {B : ℝ}

 
theorem comp_measurable (h : IsAdaptedCid μ 𝒢 X) (hf : Measurable f) :
    IsAdaptedCid μ 𝒢 fun n ω => f (X n ω) where
  adapted n := (hf.comp (h.adapted n).measurable).stronglyMeasurable
  same_law n j κ hκ := by
    obtain ⟨κ₀, hκ₀⟩ := exists_isCondLaw (μ := μ) (𝒢.le n) (h.measurable n).aemeasurable
    exact ⟨hκ.measurable, fun B hB => (hκ.condExp B hB).trans ((hκ₀.condExp _ (hf hB)).symm.trans
      ((h.same_law n j κ₀ hκ₀).condExp _ (hf hB)))⟩

theorem integrable_comp (h : IsAdaptedCid μ 𝒢 X) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B)
    (n : ℕ) : Integrable (fun ω => f (X n ω)) μ :=
  Integrable.of_bound (hf.comp (h.measurable n)).aestronglyMeasurable B
    (ae_of_all _ fun ω => hB (X n ω))

 
theorem condExp_comp_eq (h : IsAdaptedCid μ 𝒢 X) (hQ : ∀ n, IsCondLaw μ (𝒢 n) (X n) (Q n))
    (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) (n : ℕ) :
    μ[fun ω => f (X n ω) | 𝒢 n] =ᵐ[μ] fun ω => ∫ x, f x ∂(Q n ω : Measure ℝ) :=
  (hQ n).condExp_comp (𝒢.le n) (h.measurable n).aemeasurable hf.stronglyMeasurable
    (h.integrable_comp hf hB n)

 
theorem ae_exists_tendsto_integral (h : IsAdaptedCid μ 𝒢 X)
    (hQ : ∀ n, IsCondLaw μ (𝒢 n) (X n) (Q n)) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) :
    ∃ V : Ω → ℝ, Integrable V μ ∧ ∫ ω, V ω ∂μ = ∫ ω, f (X 0 ω) ∂μ ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => ∫ x, f x ∂(Q n ω : Measure ℝ)) atTop (𝓝 (V ω)) := by
  obtain ⟨V, h1, h2, -, h3⟩ := (h.comp_measurable hf).exists_limit (h.integrable_comp hf hB)
  refine ⟨V, h1, ?_, ?_⟩
  · rw [← integral_condExp (𝒢.le 0), ← integral_congr_ae (h3 0), integral_condExp (𝒢.le 0)]
  · filter_upwards [h2, ae_all_iff.2 (h.condExp_comp_eq hQ hf hB)] with ω h4 h5
    exact h4.congr h5

 
theorem exists_limit_law (h : IsAdaptedCid μ 𝒢 X) (hQ : ∀ n, IsCondLaw μ (𝒢 n) (X n) (Q n)) :
    ∃ F : Ω → ProbabilityMeasure ℝ, Measurable F ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => Q n ω) atTop (𝓝 (F ω)) := by
  have := DirectPosterior.borelSpace_probabilityMeasure (E := ℝ)
  have hQm (n : ℕ) : Measurable (Q n) := (hQ n).measurable.mono (𝒢.le n) le_rfl
  refine measurable_limit_of_tendsto_metrizable_ae (fun n => (hQm n).aemeasurable) ?_
  obtain ⟨A, hA⟩ : ∃ A : ℕ → Set ℝ, ∀ K : ℕ, A K = (Set.Icc (-(K : ℝ)) K)ᶜ := ⟨_, fun _ => rfl⟩
  have hAm (K : ℕ) : MeasurableSet (A K) := by
    rw [hA]
    exact measurableSet_Icc.compl
  choose V hVi hV0 hV using fun K : ℕ => h.ae_exists_tendsto_integral hQ
    (f := (A K).indicator fun _ => 1) (B := 1) (measurable_const.indicator (hAm K)) fun x => by
      by_cases hx : x ∈ A K <;> simp [hx]
  simp only [integral_indicator_const _ (hAm _), smul_eq_mul, mul_one] at hV
  have hVn (K : ℕ) : 0 ≤ᵐ[μ] V K := by
    filter_upwards [hV K] with ω hω
    exact ge_of_tendsto' hω fun n => measureReal_nonneg
  have hVt : Tendsto (fun K => eLpNorm (V K - 0) 1 μ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun K : ℕ => μ (X 0 ⁻¹' A K)) atTop (𝓝 0) := by
      have h2 := tendsto_measure_iInter_atTop (μ := μ) (s := fun K : ℕ => X 0 ⁻¹' A K)
        (fun K => (h.measurable 0 (hAm K)).nullMeasurableSet) (fun K L hKL => by
          simp only [hA]
          refine Set.preimage_mono (Set.compl_subset_compl.2 (Set.Icc_subset_Icc ?_ ?_))
          · exact neg_le_neg (Nat.cast_le.2 hKL)
          · exact Nat.cast_le.2 hKL) ⟨0, measure_ne_top _ _⟩
      have h3 : ⋂ K : ℕ, X 0 ⁻¹' A K = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
        obtain ⟨K, hK⟩ := exists_nat_ge |X 0 ω|
        have h4 := Set.mem_iInter.1 hω K
        rw [hA] at h4
        exact h4 (abs_le.1 hK)
      rwa [h3, measure_empty] at h2
    refine h1.congr fun K => ?_
    have h3 : ∫ ω, V K ω ∂μ = μ.real (X 0 ⁻¹' A K) := by
      rw [hV0 K]
      have h4 : (fun ω => (A K).indicator (fun _ => (1 : ℝ)) (X 0 ω)) =
          (X 0 ⁻¹' A K).indicator fun _ => 1 := rfl
      rw [h4, integral_indicator_const _ (h.measurable 0 (hAm K)), smul_eq_mul, mul_one]
    rw [sub_zero, eLpNorm_one_eq_lintegral_eNorm (hVi K).aestronglyMeasurable,
      ← ofReal_measureReal, ← h3, ofReal_integral_eq_lintegral_ofReal (hVi K) (hVn K)]
    refine lintegral_congr_ae ?_
    filter_upwards [hVn K] with ω hω
    rw [← ofReal_norm, Real.norm_of_nonneg hω]
  obtain ⟨r, -, hr⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hVt).exists_seq_tendsto_ae
  choose W _ _ hW using fun z : DirectPosterior.TestIndex ℝ => h.ae_exists_tendsto_integral hQ
    (f := fun x => (DirectPosterior.testFun z x : ℝ)) (B := 1) (by fun_prop) fun x => by
      rw [abs_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast DirectPosterior.testFun_le_one z x
  filter_upwards [ae_all_iff.2 hV, hr, ae_all_iff.2 hW] with ω h1 h2 h3
  have ht : IsTightMeasureSet (Set.range fun n => (Q n ω : Measure ℝ)) := by
    refine DirectPosterior.isTight_of_eventually fun ε hε => ?_
    have h5 : Tendsto (fun i => ENNReal.ofReal (V (r i) ω)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal h2
    obtain ⟨i, hi⟩ := (h5.eventually_lt_const hε).exists
    refine ⟨Set.Icc (-(r i : ℝ)) (r i), isCompact_Icc, ?_⟩
    filter_upwards [(ENNReal.tendsto_ofReal (h1 (r i))).eventually_lt_const hi] with n hn
    rw [ofReal_measureReal, hA] at hn
    exact hn.le
  have h4 (z : DirectPosterior.TestIndex ℝ) : Tendsto (fun n =>
      ∫⁻ x, DirectPosterior.testFun z x ∂(Q n ω : Measure ℝ)) atTop
      (𝓝 (ENNReal.ofReal (W z ω))) := by
    simp only [DirectPosterior.lintegral_testFun_eq]
    exact ENNReal.tendsto_ofReal (h3 z)
  obtain ⟨p, hp, -⟩ := DirectPosterior.exists_common_weak_limit ht ht h4 h4
  exact ⟨p, hp⟩

 
theorem bind_predictive (h : IsAdaptedCid μ 𝒢 X) (hQ : ∀ n, IsCondLaw μ (𝒢 n) (X n) (Q n))
    (n : ℕ) : μ.bind (fun ω => (Q n ω : Measure ℝ)) = μ.map (X 0) :=
  ((hQ n).bind_eq (𝒢.le n) (h.measurable n)).trans (h.identDistrib n).map_eq

omit [IsProbabilityMeasure μ] in
theorem aemeasurable_limit_law (hQ : ∀ n, IsCondLaw μ (𝒢 n) (X n) (Q n))
    (hF : ∀ᵐ ω ∂μ, Tendsto (fun n => Q n ω) atTop (𝓝 (F ω))) :
    AEMeasurable F μ := by
  have := DirectPosterior.borelSpace_probabilityMeasure (E := ℝ)
  exact aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n => ((hQ n).measurable.mono (𝒢.le n) le_rfl).aemeasurable) hF

 
theorem bind_limit_law (h : IsAdaptedCid μ 𝒢 X) (hQ : ∀ n, IsCondLaw μ (𝒢 n) (X n) (Q n))
    (hF : ∀ᵐ ω ∂μ, Tendsto (fun n => Q n ω) atTop (𝓝 (F ω))) :
    μ.bind (fun ω => (F ω : Measure ℝ)) = μ.map (X 0) := by
  have : IsFiniteMeasure (μ.map (X 0)) := inferInstance
  have hQm (n : ℕ) : Measurable fun ω => (Q n ω : Measure ℝ) :=
    measurable_subtypeVal.comp ((hQ n).measurable.mono (𝒢.le n) le_rfl)
  have hFm : AEMeasurable (fun ω => (F ω : Measure ℝ)) μ :=
    measurable_subtypeVal.comp_aemeasurable (aemeasurable_limit_law hQ hF)
  refine (ext_of_forall_lintegral_eq_of_IsFiniteMeasure (μ := μ.map (X 0)) fun g => ?_).symm
  have hg : Measurable fun x => (g x : ℝ≥0∞) := by fun_prop
  rw [Measure.lintegral_bind hFm hg.aemeasurable]
  have h1 : Tendsto (fun n => ∫⁻ ω, ∫⁻ x, g x ∂(Q n ω : Measure ℝ) ∂μ) atTop
      (𝓝 (∫⁻ ω, ∫⁻ x, g x ∂(F ω : Measure ℝ) ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => ((nnDist g 0 : ℝ≥0) : ℝ≥0∞))
      (fun n => (Measure.measurable_lintegral hg).comp (hQm n)) (fun n => ae_of_all _ fun ω => ?_)
      (by simp) ?_
    · refine (lintegral_mono fun x =>
        ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound g x)).trans ?_
      simp
    · filter_upwards [hF] with ω hω
      exact ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hω g
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun n => ?_) h1
  rw [← h.bind_predictive hQ n, Measure.lintegral_bind (hQm n).aemeasurable hg.aemeasurable]




theorem tendsto_predictive_integral (h : IsAdaptedCid μ 𝒢 X)
    (hQ : ∀ n, IsCondLaw μ (𝒢 n) (X n) (Q n))
    (hF : ∀ᵐ ω ∂μ, Tendsto (fun n => Q n ω) atTop (𝓝 (F ω))) (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) :
    Integrable (fun ω => ∫ x, f x ∂(F ω : Measure ℝ)) μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => ∫ x, f x ∂(Q n ω : Measure ℝ)) atTop
        (𝓝 (∫ x, f x ∂(F ω : Measure ℝ)))) ∧
      Tendsto (fun n => eLpNorm ((fun ω => ∫ x, f x ∂(Q n ω : Measure ℝ)) -
        fun ω => ∫ x, f x ∂(F ω : Measure ℝ)) 1 μ) atTop (𝓝 0) ∧
      ∀ n, (fun ω => ∫ x, f x ∂(Q n ω : Measure ℝ)) =ᵐ[μ]
        μ[fun ω => ∫ x, f x ∂(F ω : Measure ℝ) | 𝒢 n] := by
  obtain ⟨V, hVi, hVa, hV1, hVc⟩ := (h.comp_measurable hf).exists_limit (h.integrable_comp hf hB)
  have hQf := h.condExp_comp_eq hQ hf hB
  have hFm := aemeasurable_limit_law hQ hF
  have hQm (n : ℕ) : Measurable (Q n) := (hQ n).measurable.mono (𝒢.le n) le_rfl
  have hint {κ : Ω → ProbabilityMeasure ℝ} (hκ : AEMeasurable κ μ) {g : ℝ → ℝ}
      (hg : Measurable g) : AEStronglyMeasurable (fun ω => ∫ x, g x ∂(κ ω : Measure ℝ)) μ := by
    refine ⟨_, stronglyMeasurable_integral_random hκ.measurable_mk hg, ?_⟩
    filter_upwards [hκ.ae_eq_mk] with ω hω
    rw [← hω]
  have tri {u v w : Ω → ℝ} (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ) :
      ∫⁻ ω, ‖u ω - w ω‖ₑ ∂μ ≤ ∫⁻ ω, ‖u ω - v ω‖ₑ ∂μ + ∫⁻ ω, ‖v ω - w ω‖ₑ ∂μ := by
    have h1 : AEMeasurable (fun ω => ‖u ω - v ω‖ₑ) μ := (hu.sub hv).eNorm
    rw [← lintegral_add_left' h1]
    refine lintegral_mono fun ω => ?_
    rw [← sub_add_sub_cancel (u ω) (v ω) (w ω)]
    exact eNorm_add_le _ _
  have hP : Tendsto (fun n => ∫⁻ ω, ‖V ω - ∫ x, f x ∂(Q n ω : Measure ℝ)‖ₑ ∂μ) atTop (𝓝 0) := by
    refine hV1.congr fun n => ?_
    rw [eLpNorm_one_eq_lintegral_eNorm
      ((stronglyMeasurable_condExp.mono (𝒢.le n)).aestronglyMeasurable.sub
        hVi.aestronglyMeasurable)]
    refine lintegral_congr_ae ?_
    filter_upwards [hQf n] with ω hω
    rw [Pi.sub_apply, hω, eNorm_sub_rev]
  have key : V =ᵐ[μ] fun ω => ∫ x, f x ∂(F ω : Measure ℝ) := by
    have h0 : ∫⁻ ω, ‖V ω - ∫ x, f x ∂(F ω : Measure ℝ)‖ₑ ∂μ = 0 := by
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
      rw [zero_add]
      have hfL : MemLp f 1 (μ.map (X 0)) :=
        memLp_one_iff_integrable.2 (Integrable.of_bound hf.aestronglyMeasurable B
          (ae_of_all _ hB))
      obtain ⟨g, hg, -⟩ := hfL.exists_boundedContinuous_eLpNorm_sub_le ENNReal.one_ne_top
        (ε := ((ε / 2 : ℝ≥0) : ℝ≥0∞)) (ENNReal.coe_ne_zero.2 (half_pos hε).ne')
      have hgm : Measurable g := g.continuous.measurable
      have hgB (x : ℝ) : |g x| ≤ ‖g‖ := g.norm_coe_le_norm x
      rw [eLpNorm_one_eq_lintegral_eNorm (hf.sub hgm).aestronglyMeasurable] at hg
      have h1 : ∫⁻ ω, ‖∫ x, g x ∂(F ω : Measure ℝ) - ∫ x, f x ∂(F ω : Measure ℝ)‖ₑ ∂μ ≤
          ((ε / 2 : ℝ≥0) : ℝ≥0∞) := by
        refine le_trans (le_of_eq (lintegral_congr fun ω => eNorm_sub_rev _ _))
          ((lintegral_enorm_integral_sub_le (measurable_subtypeVal.comp_aemeasurable hFm) hf hgm hB
            hgB).trans ?_)
        rw [h.bind_limit_law hQ hF]
        exact hg
      have h2 (n : ℕ) : ∫⁻ ω, ‖∫ x, f x ∂(Q n ω : Measure ℝ) -
          ∫ x, g x ∂(Q n ω : Measure ℝ)‖ₑ ∂μ ≤ ((ε / 2 : ℝ≥0) : ℝ≥0∞) := by
        refine (lintegral_enorm_integral_sub_le
          (measurable_subtypeVal.comp (hQm n)).aemeasurable hf hgm hB hgB).trans ?_
        rw [h.bind_predictive hQ n]
        exact hg
      have h3 : Tendsto (fun n => ∫⁻ ω, ‖∫ x, g x ∂(Q n ω : Measure ℝ) -
          ∫ x, g x ∂(F ω : Measure ℝ)‖ₑ ∂μ) atTop (𝓝 0) := by
        have h4 := tendsto_lintegral_norm_of_dominated_convergence
          (fun n => hint (hQm n).aemeasurable hgm) (bound := fun _ => ‖g‖)
          (integrable_const _).hasFiniteIntegral (fun n => ae_of_all _ fun ω => ?_) (by
            filter_upwards [hF] with ω hω
            exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hω g)
        · simpa only [ofReal_norm] using h4
        · refine (norm_integral_le_of_norm_le_const (ae_of_all _ hgB)).trans ?_
          simp
      have h4 : Tendsto (fun n => ∫⁻ ω, ‖V ω - ∫ x, f x ∂(Q n ω : Measure ℝ)‖ₑ ∂μ +
          (((ε / 2 : ℝ≥0) : ℝ≥0∞) + (∫⁻ ω, ‖∫ x, g x ∂(Q n ω : Measure ℝ) -
            ∫ x, g x ∂(F ω : Measure ℝ)‖ₑ ∂μ + ((ε / 2 : ℝ≥0) : ℝ≥0∞)))) atTop (𝓝 ε) := by
        have h5 := hP.add ((tendsto_const_nhds (x := ((ε / 2 : ℝ≥0) : ℝ≥0∞))).add
          (h3.add (tendsto_const_nhds (x := ((ε / 2 : ℝ≥0) : ℝ≥0∞)))))
        rw [zero_add, zero_add, ← ENNReal.coe_add, add_halves] at h5
        exact h5
      refine ge_of_tendsto' h4 fun n => ?_
      exact (tri hVi.aestronglyMeasurable (hint (hQm n).aemeasurable hf)).trans
        (add_le_add le_rfl ((tri (hint (hQm n).aemeasurable hf)
          (hint (hQm n).aemeasurable hgm)).trans (add_le_add (h2 n)
            ((tri (hint (hQm n).aemeasurable hgm) (hint hFm hgm)).trans (add_le_add le_rfl h1)))))
    have h1 := (lintegral_eq_zero_iff' (hVi.aestronglyMeasurable.sub (hint hFm hf)).eNorm).1 h0
    filter_upwards [h1] with ω hω
    exact sub_eq_zero.1 (eNorm_eq_zero.1 hω)
  refine ⟨hVi.congr key, ?_, ?_,
    fun n => (hQf n).symm.trans ((hVc n).trans (condExp_congr_ae key))⟩
  · filter_upwards [hVa, ae_all_iff.2 hQf, key] with ω h1 h2 h3
    rw [← h3]
    exact h1.congr h2
  · refine hV1.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [hQf n, key] with ω h1 h2
    rw [Pi.sub_apply, Pi.sub_apply, h1, h2]

 
theorem martingale_predictive_integral (h : IsAdaptedCid μ 𝒢 X)
    (hQ : ∀ n, IsCondLaw μ (𝒢 n) (X n) (Q n)) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) :
    Martingale (fun n ω => ∫ x, f x ∂(Q n ω : Measure ℝ)) 𝒢 μ := by
  have h1 := (h.comp_measurable hf).martingale (h.integrable_comp hf hB)
  have h2 := h.condExp_comp_eq hQ hf hB
  exact ⟨fun n => stronglyMeasurable_integral_random (hQ n).measurable hf, @fun n m hnm =>
    (condExp_congr_ae (h2 m).symm).trans ((h1.condExp_ae_eq hnm).trans (h2 n))⟩

end IsAdaptedCid

end CovarianceLoss.GaussianInterval
