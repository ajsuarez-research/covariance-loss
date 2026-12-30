import CovarianceLoss.DirectPosterior.CommonLimit




















namespace CovarianceLoss.DirectPosterior

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal BoundedContinuousFunction

universe u

section Preliminaries

variable {X E : Type u} [MeasurableSpace X] [MeasurableSpace E]

 
theorem iSup_futureFiltration (x : X) :
    ⨆ k, (futureFiltration E x k : MeasurableSpace (ℕ → E)) = MeasurableSpace.pi := by
  refine le_antisymm (iSup_le (futureFiltration E x).le) (iSup_le fun i => ?_)
  refine le_trans ?_ (le_iSup (fun k => (futureFiltration E x k : MeasurableSpace (ℕ → E))) (i + 1))
  have h1 : (fun y : ℕ → E => y i) =
      (fun z : History X E (i + 1) => z.2 ⟨i, Nat.lt_succ_self i⟩) ∘ withStart x (i + 1) := rfl
  rw [h1, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    ((measurable_pi_apply (⟨i, Nat.lt_succ_self i⟩ : Fin (i + 1))).comp measurable_snd).comap_le

 
noncomputable def randomKernel {Ω : Type*} [MeasurableSpace Ω] (T : Ω → ProbabilityMeasure E)
    (hT : Measurable T) : Kernel Ω E :=
  ⟨fun ω => (T ω : Measure E), measurable_subtypeVal.comp hT⟩

instance randomKernel_markov {Ω : Type*} [MeasurableSpace Ω] (T : Ω → ProbabilityMeasure E)
    (hT : Measurable T) : IsMarkovKernel (randomKernel T hT) :=
  ⟨fun ω => (inferInstance : IsProbabilityMeasure (T ω : Measure E))⟩

variable {F : Type*} [NormedAddCommGroup F]

 
noncomputable def truncation (Φ : E → F) (M : ℕ) : E → F :=
  {e | ‖Φ e‖ ≤ M}.indicator Φ

theorem stronglyMeasurable_truncation {Φ : E → F} (hΦ : StronglyMeasurable Φ) (M : ℕ) :
    StronglyMeasurable (truncation Φ M) :=
  hΦ.indicator (hΦ.norm.measurable measurableSet_Iic)

omit [MeasurableSpace E] in
theorem norm_truncation_le (Φ : E → F) (M : ℕ) (e : E) : ‖truncation Φ M e‖ ≤ M := by
  unfold truncation
  by_cases h : e ∈ {e | ‖Φ e‖ ≤ (M : ℝ)}
  · rw [Set.indicator_of_mem h]
    exact h
  · rw [Set.indicator_of_notMem h, norm_zero]
    exact Nat.cast_nonneg M

omit [MeasurableSpace E] in
theorem norm_truncation_le_norm (Φ : E → F) (M : ℕ) (e : E) : ‖truncation Φ M e‖ ≤ ‖Φ e‖ :=
  norm_indicator_le_norm_self _ _

omit [MeasurableSpace E] in
theorem truncation_eventually_eq (Φ : E → F) (e : E) : ∀ᶠ M in atTop, truncation Φ M e = Φ e := by
  obtain ⟨M, hM⟩ := exists_nat_ge ‖Φ e‖
  filter_upwards [eventually_ge_atTop M] with N hN
  exact Set.indicator_of_mem (s := {e | ‖Φ e‖ ≤ (N : ℝ)}) (hM.trans (Nat.cast_le.2 hN)) Φ

omit [MeasurableSpace E] in
theorem truncation_mono (Φ : E → F) (e : E) : Monotone fun M => ‖truncation Φ M e‖ₑ ^ 2 := by
  intro M N hMN
  refine pow_le_pow_left (eNorm_le_iff_norm_le.2 ?_) 2
  unfold truncation
  by_cases h : e ∈ {e | ‖Φ e‖ ≤ (M : ℝ)}
  · have h' : e ∈ {e | ‖Φ e‖ ≤ (N : ℝ)} :=
      show ‖Φ e‖ ≤ (N : ℝ) from le_trans h (Nat.cast_le.2 hMN)
    rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
  · rw [Set.indicator_of_notMem h, norm_zero]
    exact norm_nonneg _

 
theorem tendsto_lintegral_truncation_sq {Φ : E → F} (hΦ : StronglyMeasurable Φ) (m : Measure E) :
    Tendsto (fun M => ∫⁻ e, ‖truncation Φ M e‖ₑ ^ 2 ∂m) atTop (𝓝 (∫⁻ e, ‖Φ e‖ₑ ^ 2 ∂m)) := by
  refine lintegral_tendsto_of_tendsto_of_monotone
    (fun M => ((stronglyMeasurable_truncation hΦ M).eNorm.pow_const 2).aemeasurable)
    (ae_of_all _ fun e => truncation_mono Φ e) (ae_of_all _ fun e => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [truncation_eventually_eq Φ e] with M hM
  rw [hM]

 
theorem tendsto_integral_truncation [NormedSpace ℝ F] {Φ : E → F} (hΦ : StronglyMeasurable Φ)
    {m : Measure E} (hi : Integrable Φ m) :
    Tendsto (fun M => ∫ e, truncation Φ M e ∂m) atTop (𝓝 (∫ e, Φ e ∂m)) := by
  refine tendsto_integral_of_dominated_convergence (fun e => ‖Φ e‖)
    (fun M => (stronglyMeasurable_truncation hΦ M).aestronglyMeasurable) hi.norm
    (fun M => ae_of_all _ (norm_truncation_le_norm Φ M)) (ae_of_all _ fun e => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [truncation_eventually_eq Φ e] with M hM
  rw [hM]

theorem norm_integral_truncation_le [NormedSpace ℝ F] (Φ : E → F) {m : Measure E}
    (hi : Integrable Φ m) (M : ℕ) : ‖∫ e, truncation Φ M e ∂m‖ ≤ ∫ e, ‖Φ e‖ ∂m :=
  norm_integral_le_of_norm_le hi.norm (ae_of_all _ (norm_truncation_le_norm Φ M))

end Preliminaries

variable {X E : Type u} [MeasurableSpace X] [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  [TopologicalSpace E] [PolishSpace E] [BorelSpace E]
  {q : (k : ℕ) → Kernel (History X E k) E} [∀ k, IsMarkovKernel (q k)]
  {x : X} {T : (ℕ → E) → ProbabilityMeasure E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

namespace IsCid

omit [PolishSpace E] in
 
theorem condExp_limit_continuous (h : IsCid q)
    (hlim : ∀ᵐ y ∂continuation q x, Tendsto (fun k => pathOpinion q x k y) atTop (𝓝 (T y)))
    (g : E →ᵇ ℝ) (N : ℕ) :
    (continuation q x)[fun y => ∫ e, g e ∂(T y : Measure E) | futureFiltration E x N]
      =ᵐ[continuation q x] featureMean q g x N := by
  have hM := h.martingale_featureMean x (Φ := g) g.continuous.stronglyMeasurable (g.integrable _)
  have hb (k : ℕ) (y : ℕ → E) : ‖featureMean q g x k y‖ ≤ ‖g‖ := by
    have h1 := norm_integral_le_of_norm_le_const (μ := q k (withStart x k y))
      (ae_of_all _ g.norm_coe_le_norm)
    rwa [probReal_univ, mul_one] at h1
  have hN : (continuation q x)[featureMean q g x N | futureFiltration E x N] =
      featureMean q g x N :=
    condExp_of_stronglyMeasurable ((futureFiltration E x).le N) (hM.stronglyAdapted N)
      (hM.integrable N)
  have h2 := tendsto_condExp_unique (m := futureFiltration E x N) (μ := continuation q x)
    (fun k => featureMean q g x (k + N)) (fun _ => featureMean q g x N)
    (fun y => ∫ e, g e ∂(T y : Measure E)) (featureMean q g x N) (fun k => hM.integrable _)
    (fun _ => hM.integrable _) ?_ (ae_of_all _ fun y => tendsto_const_nhds) (fun _ => ‖g‖)
    (integrable_const _) (fun _ => ‖g‖) (integrable_const _) (fun k => ae_of_all _ (hb _))
    (fun k => ae_of_all _ (hb _)) fun k => ?_
  · rwa [hN] at h2
  · filter_upwards [hlim] with y hy
    exact ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hy) g).comp
      (tendsto_add_atTop_nat N)
  · rw [hN]
    exact hM.condExp_ae_eq (Nat.le_add_left N k)



theorem mixture_limit (h : IsCid q) (hT : Measurable T)
    (hlim : ∀ᵐ y ∂continuation q x, Tendsto (fun k => pathOpinion q x k y) atTop (𝓝 (T y)))
    (N : ℕ) {G : Set (ℕ → E)} (hG : MeasurableSet[futureFiltration E x N] G) :
    randomKernel T hT ∘ₘ (continuation q x).restrict G =
      (q N).comap (withStart x N) (measurable_withStart x N) ∘ₘ (continuation q x).restrict G := by
  have hG' : MeasurableSet G := (futureFiltration E x).le N _ hG
  refine eq_of_testFun (by rw [Measure.comp_apply_univ, Measure.comp_apply_univ]) fun z => ?_
  have hz : Measurable fun e => (testFun z e : ℝ≥0∞) :=
    (testFun z).continuous.measurable.coe_nnreal_ennreal
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hz.aemeasurable,
    Measure.lintegral_bind (Kernel.aemeasurable _) hz.aemeasurable]
  obtain ⟨g, hg⟩ : ∃ g : E →ᵇ ℝ, ∀ e, g e = (testFun z e : ℝ) :=
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun e => (testFun z e : ℝ))
      (NNReal.continuous_coe.comp (testFun z).continuous) 1 fun e => by
        rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
        exact_mod_cast testFun_le_one z e, fun _ => rfl⟩
  have hg0 (e : E) : 0 ≤ g e := by rw [hg]; exact NNReal.coe_nonneg _
  have hiT : Integrable (fun y => ∫ e, g e ∂(T y : Measure E)) (continuation q x) := by
    refine Integrable.of_bound (g.continuous.stronglyMeasurable.integral_kernel
      (κ := randomKernel T hT)).aestronglyMeasurable ‖g‖ (ae_of_all _ fun y => ?_)
    have h1 := norm_integral_le_of_norm_le_const (μ := (T y : Measure E))
      (ae_of_all _ g.norm_coe_le_norm)
    rwa [probReal_univ, mul_one] at h1
  have hiQ := h.integrable_featureMean x g.continuous.stronglyMeasurable (g.integrable _) N
  have h2 : ∫ y in G, ∫ e, g e ∂(T y : Measure E) ∂continuation q x =
      ∫ y in G, featureMean q g x N y ∂continuation q x := by
    rw [← setIntegral_condExp ((futureFiltration E x).le N) hiT hG]
    exact setIntegral_congr_ae hG'
      ((h.condExp_limit_continuous hlim g N).mono fun y hy _ => hy)
  have h3 (y : ℕ → E) : ∫⁻ e, testFun z e ∂(randomKernel T hT y) =
      ENNReal.ofReal (∫ e, g e ∂(T y : Measure E)) := by
    simp_rw [hg]
    exact lintegral_testFun_eq z (T y)
  have h4 (y : ℕ → E) :
      ∫⁻ e, testFun z e ∂((q N).comap (withStart x N) (measurable_withStart x N) y) =
        ENNReal.ofReal (featureMean q g x N y) := by
    have h5 := lintegral_testFun_eq z (pathOpinion q x N y)
    simp_rw [← hg] at h5
    exact h5
  simp_rw [h3, h4]
  rw [← ofReal_integral_eq_lintegral_ofReal hiT.integrableOn
      (ae_of_all _ fun y => integral_nonneg hg0),
    ← ofReal_integral_eq_lintegral_ofReal hiQ.integrableOn
      (ae_of_all _ fun y => integral_nonneg hg0), h2]

 
theorem limit_barycenter (h : IsCid q) (hT : Measurable T)
    (hlim : ∀ᵐ y ∂continuation q x, Tendsto (fun k => pathOpinion q x k y) atTop (𝓝 (T y))) :
    randomKernel T hT ∘ₘ continuation q x = q 0 (start x) := by
  have h1 := h.mixture_limit hT hlim 0 (G := Set.univ) MeasurableSet.univ
  rw [Measure.restrict_univ] at h1
  rw [h1]
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _)]
  simp only [Kernel.comap_apply, withStart_zero_eq, lintegral_const, measure_univ, mul_one]

theorem lintegral_limit (h : IsCid q) (hT : Measurable T)
    (hlim : ∀ᵐ y ∂continuation q x, Tendsto (fun k => pathOpinion q x k y) atTop (𝓝 (T y)))
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, ∫⁻ e, f e ∂(T y : Measure E) ∂continuation q x = ∫⁻ e, f e ∂q 0 (start x) := by
  rw [← h.limit_barycenter hT hlim, Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable]
  rfl

 
theorem condExp_limit_bounded (h : IsCid q) (hT : Measurable T)
    (hlim : ∀ᵐ y ∂continuation q x, Tendsto (fun k => pathOpinion q x k y) atTop (𝓝 (T y)))
    {Φ : E → F} (hΦ : StronglyMeasurable Φ) {B : ℝ} (hB : ∀ e, ‖Φ e‖ ≤ B) (N : ℕ) :
    (continuation q x)[fun y => ∫ e, Φ e ∂(T y : Measure E) | futureFiltration E x N]
      =ᵐ[continuation q x] featureMean q Φ x N := by
  have hi (m : Measure E) [IsFiniteMeasure m] : Integrable Φ m :=
    Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  have hiT : Integrable (fun y => ∫ e, Φ e ∂(T y : Measure E)) (continuation q x) := by
    refine Integrable.of_bound (hΦ.integral_kernel (κ := randomKernel T hT)).aestronglyMeasurable B
      (ae_of_all _ fun y => ?_)
    have h1 := norm_integral_le_of_norm_le_const (μ := (T y : Measure E)) (ae_of_all _ hB)
    rwa [probReal_univ, mul_one] at h1
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((futureFiltration E x).le N) hiT
    (fun s _ _ => (h.integrable_featureMean x hΦ (hi _) N).integrableOn) (fun G hG _ => ?_)
    (stronglyMeasurable_featureMean hΦ x N).aestronglyMeasurable).symm
  have h2 := integral_mixture (κ := randomKernel T hT) (p := (continuation q x).restrict G)
    (Φ := Φ) (hi _)
  have h3 := integral_mixture (κ := (q N).comap (withStart x N) (measurable_withStart x N))
    (p := (continuation q x).restrict G) (Φ := Φ) (hi _)
  rw [h.mixture_limit hT hlim N hG] at h2
  exact h3.symm.trans h2

 
theorem condExp_limit_measureReal (h : IsCid q) (hT : Measurable T)
    (hlim : ∀ᵐ y ∂continuation q x, Tendsto (fun k => pathOpinion q x k y) atTop (𝓝 (T y)))
    {A : Set E} (hA : MeasurableSet A) (N : ℕ) :
    (continuation q x)[fun y => (T y : Measure E).real A | futureFiltration E x N]
      =ᵐ[continuation q x] fun y => (pathOpinion q x N y : Measure E).real A := by
  have h1 := h.condExp_limit_bounded hT hlim (Φ := A.indicator fun _ => (1 : ℝ)) (B := 1)
    (stronglyMeasurable_const.indicator hA)
    (fun e => (norm_indicator_le_norm_self _ _).trans (by simp)) N
  have h2 (m : Measure E) : ∫ e, A.indicator (fun _ => (1 : ℝ)) e ∂m = m.real A := by
    rw [integral_indicator_const _ hA, smul_eq_mul, mul_one]
  simp only [h2] at h1
  exact h1.trans (ae_of_all _ fun y => h2 _)

omit [NormedSpace ℝ F] [CompleteSpace F] in
 
theorem lintegral_limit_sq (h : IsCid q) (hT : Measurable T)
    (hlim : ∀ᵐ y ∂continuation q x, Tendsto (fun k => pathOpinion q x k y) atTop (𝓝 (T y)))
    {Φ : E → F} (hΦ : StronglyMeasurable Φ) :
    ∫⁻ y, ∫⁻ e, ‖Φ e‖ₑ ^ 2 ∂(T y : Measure E) ∂continuation q x =
      ∫⁻ e, ‖Φ e‖ₑ ^ 2 ∂q 0 (start x) := by
  have hm (M : ℕ) : Measurable fun e => ‖truncation Φ M e‖ₑ ^ 2 :=
    (stronglyMeasurable_truncation hΦ M).eNorm.pow_const 2
  have h1 : Tendsto (fun M => ∫⁻ y, ∫⁻ e, ‖truncation Φ M e‖ₑ ^ 2 ∂(T y : Measure E)
      ∂continuation q x) atTop
      (𝓝 (∫⁻ y, ∫⁻ e, ‖Φ e‖ₑ ^ 2 ∂(T y : Measure E) ∂continuation q x)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun M => ?_) (ae_of_all _ fun y => ?_)
      (ae_of_all _ fun y => tendsto_lintegral_truncation_sq hΦ _)
    · exact ((hm M).lintegral_kernel (κ := randomKernel T hT)).aemeasurable
    · exact fun M N hMN => lintegral_mono fun e => truncation_mono Φ e hMN
  refine tendsto_nhds_unique h1 ((tendsto_lintegral_truncation_sq hΦ _).congr fun M => ?_)
  exact (h.lintegral_limit hT hlim (hm M)).symm

omit [CompleteSpace F] in
 
theorem lintegral_limit_feature_sq_le (h : IsCid q) (hT : Measurable T)
    (hlim : ∀ᵐ y ∂continuation q x, Tendsto (fun k => pathOpinion q x k y) atTop (𝓝 (T y)))
    {Φ : E → F} (hΦ : StronglyMeasurable Φ) :
    ∫⁻ y, ‖∫ e, Φ e ∂(T y : Measure E)‖ₑ ^ 2 ∂continuation q x ≤
      ∫⁻ e, ‖Φ e‖ₑ ^ 2 ∂q 0 (start x) := by
  rw [← h.lintegral_limit_sq hT hlim hΦ]
  exact lintegral_mono fun y => enorm_integral_sq_le _ hΦ.aestronglyMeasurable

omit [NormedSpace ℝ F] [CompleteSpace F] in
theorem ae_integrable_limit (h : IsCid q) (hT : Measurable T)
    (hlim : ∀ᵐ y ∂continuation q x, Tendsto (fun k => pathOpinion q x k y) atTop (𝓝 (T y)))
    {Φ : E → F} (hΦ : StronglyMeasurable Φ) (hi : Integrable Φ (q 0 (start x))) :
    ∀ᵐ y ∂continuation q x, Integrable Φ (T y : Measure E) := by
  have h1 := h.lintegral_limit hT hlim hΦ.eNorm
  have h2 := ae_lt_top (hΦ.eNorm.lintegral_kernel (κ := randomKernel T hT))
    (h1.trans_lt hi.2).ne
  filter_upwards [h2] with y hy
  exact ⟨hΦ.aestronglyMeasurable, hy⟩

omit [CompleteSpace F] in
theorem integrable_limit_feature (h : IsCid q) (hT : Measurable T)
    (hlim : ∀ᵐ y ∂continuation q x, Tendsto (fun k => pathOpinion q x k y) atTop (𝓝 (T y)))
    {Φ : E → F} (hΦ : StronglyMeasurable Φ) (hi : Integrable Φ (q 0 (start x))) :
    Integrable (fun y => ∫ e, Φ e ∂(T y : Measure E)) (continuation q x) := by
  refine ⟨(hΦ.integral_kernel (κ := randomKernel T hT)).aestronglyMeasurable, ?_⟩
  refine (lintegral_mono fun y => eNorm_integral_le_lintegral_eNorm Φ).trans_lt ?_
  rw [h.lintegral_limit hT hlim hΦ.eNorm]
  exact hi.2



theorem condExp_limit_feature (h : IsCid q) (hT : Measurable T)
    (hlim : ∀ᵐ y ∂continuation q x, Tendsto (fun k => pathOpinion q x k y) atTop (𝓝 (T y)))
    {Φ : E → F} (hΦ : StronglyMeasurable Φ) (hi : Integrable Φ (q 0 (start x))) (N : ℕ) :
    (continuation q x)[fun y => ∫ e, Φ e ∂(T y : Measure E) | futureFiltration E x N]
      =ᵐ[continuation q x] featureMean q Φ x N := by
  have hm (M : ℕ) := stronglyMeasurable_truncation hΦ M
  have him (M : ℕ) : Integrable (truncation Φ M) (q 0 (start x)) :=
    hi.mono (hm M).aestronglyMeasurable (ae_of_all _ (norm_truncation_le_norm Φ M))
  have hN {Ψ : E → F} (hΨ : StronglyMeasurable Ψ) (hj : Integrable Ψ (q 0 (start x))) :
      (continuation q x)[featureMean q Ψ x N | futureFiltration E x N] = featureMean q Ψ x N :=
    condExp_of_stronglyMeasurable ((futureFiltration E x).le N)
      (stronglyMeasurable_featureMean hΨ x N) (h.integrable_featureMean x hΨ hj N)
  have h1 := h.ae_integrable_limit hT hlim hΦ hi
  have h2 := h.ae_integrable x hΦ hi N
  have h3 := tendsto_condExp_unique (m := futureFiltration E x N) (μ := continuation q x)
    (fun M y => ∫ e, truncation Φ M e ∂(T y : Measure E))
    (fun M => featureMean q (truncation Φ M) x N) (fun y => ∫ e, Φ e ∂(T y : Measure E))
    (featureMean q Φ x N) (fun M => h.integrable_limit_feature hT hlim (hm M) (him M))
    (fun M => h.integrable_featureMean x (hm M) (him M) N)
    (h1.mono fun y hy => tendsto_integral_truncation hΦ hy)
    (h2.mono fun y hy => tendsto_integral_truncation hΦ hy)
    (fun y => ∫ e, ‖Φ e‖ ∂(T y : Measure E)) (h.integrable_limit_feature hT hlim hΦ.norm hi.norm)
    (featureMean q (fun e => ‖Φ e‖) x N) (h.integrable_featureMean x hΦ.norm hi.norm N)
    (fun M => h1.mono fun y hy => norm_integral_truncation_le Φ hy M)
    (fun M => h2.mono fun y hy => norm_integral_truncation_le Φ hy M) fun M => ?_
  · rwa [hN hΦ hi] at h3
  · rw [hN (hm M) (him M)]
    exact h.condExp_limit_bounded hT hlim (hm M) (norm_truncation_le Φ M) N

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {Φ : E → H}

 
theorem ae_tendsto_featureMean (h : IsCid q) (hT : Measurable T)
    (hlim : ∀ᵐ y ∂continuation q x, Tendsto (fun k => pathOpinion q x k y) atTop (𝓝 (T y)))
    (hΦ : StronglyMeasurable Φ) (hi : Integrable Φ (q 0 (start x))) :
    ∀ᵐ y ∂continuation q x,
      Tendsto (fun k => featureMean q Φ x k y) atTop (𝓝 (∫ e, Φ e ∂(T y : Measure E))) := by
  have hm : StronglyMeasurable[⨆ k, futureFiltration E x k]
      fun y => ∫ e, Φ e ∂(T y : Measure E) := by
    rw [iSup_futureFiltration]
    exact hΦ.integral_kernel (κ := randomKernel T hT)
  have h1 := tendsto_ae_condExp_of_terminal (futureFiltration E x)
    (h.integrable_limit_feature hT hlim hΦ hi) hm
  filter_upwards [h1, ae_all_iff.2 fun N => h.condExp_limit_feature hT hlim hΦ hi N] with y h2 h3
  exact h2.congr h3



theorem limit_feature (h : IsCid q) (hT : Measurable T)
    (hlim : ∀ᵐ y ∂continuation q x, Tendsto (fun k => pathOpinion q x k y) atTop (𝓝 (T y)))
    (hΦ : StronglyMeasurable Φ) (h2 : MemLp Φ 2 (q 0 (start x))) {Θ : (ℕ → E) → H}
    (hΘ : ∀ᵐ y ∂continuation q x, Tendsto (fun k => featureMean q Φ x k y) atTop (𝓝 (Θ y))) :
    (∀ᵐ y ∂continuation q x, ∫⁻ e, ‖Φ e‖ₑ ^ 2 ∂(T y : Measure E) < ∞) ∧
      ∀ᵐ y ∂continuation q x, Θ y = ∫ e, Φ e ∂(T y : Measure E) := by
  constructor
  · refine ae_lt_top ((hΦ.eNorm.pow_const 2).lintegral_kernel (κ := randomKernel T hT)) ?_
    have h3 := h.lintegral_limit_sq hT hlim hΦ
    have h4 := ((memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).1 h2).2
    refine ne_of_lt (h3.trans_lt (lt_of_eq_of_lt (lintegral_congr fun e => ?_) h4))
    rw [eNorm_pow, eNorm_norm]
  · filter_upwards [hΘ, h.ae_tendsto_featureMean hT hlim hΦ (h2.integrable one_le_two)]
      with y h5 h6
    exact tendsto_nhds_unique h5 h6



theorem ae_tendsto_average (h : IsCid q) (hT : Measurable T)
    (hlim : ∀ᵐ y ∂continuation q x, Tendsto (fun k => pathOpinion q x k y) atTop (𝓝 (T y)))
    (hΦ : StronglyMeasurable Φ) {B : ℝ} (hB : ∀ e, ‖Φ e‖ ≤ B) {n : ℕ} (c : Fin n → E) :
    ∀ᵐ y ∂continuation q x, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ •
      ∑ i ∈ Finset.range N, Φ (joinedPath c y i)) atTop (𝓝 (∫ e, Φ e ∂(T y : Measure E))) :=
  ae_average_joinedPath x hΦ hB (h.ae_tendsto_featureMean hT hlim hΦ
    (Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB))) c

end Hilbert

end IsCid

end CovarianceLoss.DirectPosterior
