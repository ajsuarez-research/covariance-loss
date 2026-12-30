import CovarianceLoss.GaussianInterval.VectorConditionalLaw
import Mathlib.Probability.Kernel.CondDistrib
















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal InnerProductSpace

variable {Ω : Type*} {m₀ : MeasurableSpace Ω}

section Definition

variable {E : Type*} [MeasurableSpace E]




structure IsVectorCondLaw (μ : Measure Ω) (𝒢 : MeasurableSpace Ω) (X : Ω → E)
    (κ : Ω → ProbabilityMeasure E) : Prop where
  measurable : Measurable[𝒢] κ
  condExp : ∀ B, MeasurableSet B →
    (fun ω => (κ ω : Measure E).real B) =ᵐ[μ] μ[(X ⁻¹' B).indicator fun _ => (1 : ℝ) | 𝒢]



def VectorConditionalLimit [TopologicalSpace E] [OpensMeasurableSpace E] (μ : Measure Ω)
    (𝒢 : ℕ → MeasurableSpace Ω) (X : ℕ → Ω → E) (K : Ω → ProbabilityMeasure E) : Prop :=
  ∀ κ : ℕ → Ω → ProbabilityMeasure E, (∀ n, IsVectorCondLaw μ (𝒢 n) (X n) (κ n)) →
    ∀ᵐ ω ∂μ, Tendsto (fun n => κ n ω) atTop (𝓝 (K ω))

 
theorem isVectorCondLaw_real {μ : Measure Ω} {𝒢 : MeasurableSpace Ω} {X : Ω → ℝ}
    {κ : Ω → ProbabilityMeasure ℝ} : IsVectorCondLaw μ 𝒢 X κ ↔ IsCondLaw μ 𝒢 X κ :=
  ⟨fun h => ⟨h.measurable, h.condExp⟩, fun h => ⟨h.measurable, h.condExp⟩⟩

 
theorem vectorConditionalLimit_real {μ : Measure Ω} {𝒢 : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ}
    {K : Ω → ProbabilityMeasure ℝ} :
    VectorConditionalLimit μ 𝒢 X K ↔ ConvergesConditionally μ 𝒢 X K :=
  ⟨fun h κ hκ => h κ fun n => isVectorCondLaw_real.2 (hκ n),
    fun h κ hκ => h κ fun n => isVectorCondLaw_real.1 (hκ n)⟩

 
theorem VectorConditionalLimit.congr_limit [TopologicalSpace E] [OpensMeasurableSpace E]
    {μ : Measure Ω} {𝒢 : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → E} {K K' : Ω → ProbabilityMeasure E}
    (h : VectorConditionalLimit μ 𝒢 X K) (hK : K =ᵐ[μ] K') : VectorConditionalLimit μ 𝒢 X K' :=
  fun κ hκ => by
    filter_upwards [h κ hκ, hK] with ω h1 h2
    rwa [← h2]

variable {F : Type*} [MeasurableSpace F] {μ : Measure Ω} {𝒢 : MeasurableSpace Ω} {X : Ω → E}
  {κ : Ω → ProbabilityMeasure E}

 
theorem IsVectorCondLaw.map (h : IsVectorCondLaw μ 𝒢 X κ) {g : E → F} (hg : Measurable g) :
    IsVectorCondLaw μ 𝒢 (fun ω => g (X ω)) fun ω => (κ ω).map g where
  measurable := Measurable.subtype_mk
    ((Measure.measurable_map g hg).comp (measurable_subtypeVal.comp h.measurable))
  condExp B hB := by
    refine EventuallyEq.trans (Eventually.of_forall fun ω => ?_) (h.condExp _ (hg hB))
    exact map_measureReal_apply hg hB

 
theorem isVectorCondLaw_condDistrib [StandardBorelSpace E] [Nonempty E] [IsFiniteMeasure μ]
    (h𝒢 : 𝒢 ≤ m₀) (hX : AEMeasurable X μ) : IsVectorCondLaw μ 𝒢 X
      fun ω => ⟨@condDistrib Ω Ω E _ _ _ m₀ 𝒢 X id μ _ ω, inferInstance⟩ := by
  refine ⟨Measurable.subtype_mk (Kernel.measurable _), fun B hB => ?_⟩
  have h1 := condDistrib_ae_eq_condExp (mβ := 𝒢) (X := id) (μ := μ) (measurable_id'' h𝒢)
    hX.measurable_mk hB
  rw [← condDistrib_congr hX.ae_eq_mk (EventuallyEq.refl _ (id : Ω → Ω)),
    MeasurableSpace.comap_id] at h1
  refine h1.trans (condExp_congr_ae ?_)
  filter_upwards [hX.ae_eq_mk] with ω hω
  have h2 : ω ∈ hX.mk X ⁻¹' B ↔ ω ∈ X ⁻¹' B := by rw [Set.mem_preimage, Set.mem_preimage, hω]
  by_cases h3 : ω ∈ X ⁻¹' B
  · rw [Set.indicator_of_mem h3, Set.indicator_of_mem (h2.2 h3)]
  · rw [Set.indicator_of_notMem h3, Set.indicator_of_notMem fun h4 => h3 (h2.1 h4)]

 
theorem exists_isVectorCondLaw [StandardBorelSpace E] [Nonempty E] [IsFiniteMeasure μ]
    (h𝒢 : 𝒢 ≤ m₀) (hX : AEMeasurable X μ) : ∃ κ, IsVectorCondLaw μ 𝒢 X κ :=
  ⟨_, isVectorCondLaw_condDistrib h𝒢 hX⟩

end Definition

section Projections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] {μ : Measure Ω} [IsFiniteMeasure μ]

omit [SecondCountableTopology E] in
 
theorem charFun_map_inner_one (ν : ProbabilityMeasure E) (u : E) :
    charFun ((ν.map fun x => ⟪x, u⟫_ℝ : ProbabilityMeasure ℝ) : Measure ℝ) 1 =
      charFun (ν : Measure E) u := by
  have h1 := charFun_map_eq_charFun_map_inner_one (μ := (ν : Measure E)) (Y := id)
    aemeasurable_id u
  rw [Measure.map_id] at h1
  exact h1.symm

section Versions

variable {𝒢 : MeasurableSpace Ω} {X : Ω → E} {κ κ' : Ω → ProbabilityMeasure E}

omit [SecondCountableTopology E] in
 
theorem IsVectorCondLaw.condExp_exp (h : IsVectorCondLaw μ 𝒢 X κ) (h𝒢 : 𝒢 ≤ m₀)
    (hX : AEMeasurable X μ) (u : E) : μ[fun ω => Complex.exp (⟪X ω, u⟫_ℝ * Complex.I) | 𝒢] =ᵐ[μ]
      fun ω => charFun (κ ω : Measure E) u := by
  have h1 := (isVectorCondLaw_real.1 (h.map (g := fun x => ⟪x, u⟫_ℝ) (by fun_prop))).condExp_exp
    h𝒢 (by fun_prop) 1
  simpa only [one_mul, charFun_map_inner_one] using h1

 
theorem IsVectorCondLaw.ae_eq [CompleteSpace E] (h : IsVectorCondLaw μ 𝒢 X κ)
    (h' : IsVectorCondLaw μ 𝒢 X κ') (h𝒢 : 𝒢 ≤ m₀) (hX : AEMeasurable X μ) : κ =ᵐ[μ] κ' := by
  have h1 : ∀ᵐ ω ∂μ, ∀ k, charFun (κ ω : Measure E) (TopologicalSpace.denseSeq E k) =
      charFun (κ' ω : Measure E) (TopologicalSpace.denseSeq E k) :=
    ae_all_iff.2 fun k => (h.condExp_exp h𝒢 hX _).symm.trans (h'.condExp_exp h𝒢 hX _)
  filter_upwards [h1] with ω hω
  refine ProbabilityMeasure.toMeasure_injective (Measure.ext_of_charFun ?_)
  refine Continuous.ext_on (TopologicalSpace.denseRange_denseSeq E) (by fun_prop) (by fun_prop) ?_
  rintro _ ⟨k, rfl⟩
  exact hω k




theorem IsVectorCondLaw.condExp_prod [CompleteSpace E] (h : IsVectorCondLaw μ 𝒢 X κ) (h𝒢 : 𝒢 ≤ m₀)
    (hX : AEMeasurable X μ) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {f : Ω × E → G} (hf : StronglyMeasurable[𝒢.prod inferInstance] f)
    (hfi : Integrable (fun ω => f (ω, X ω)) μ) :
    μ[fun ω => f (ω, X ω) | 𝒢] =ᵐ[μ] fun ω => ∫ x, f (ω, x) ∂(κ ω : Measure E) := by
  have h1 := condExp_prod_ae_eq_integral_condDistrib (mβ := 𝒢) (X := id) (measurable_id'' h𝒢) hX
    hf hfi
  rw [MeasurableSpace.comap_id] at h1
  filter_upwards [h1, h.ae_eq (isVectorCondLaw_condDistrib h𝒢 hX) h𝒢 hX] with ω h2 h3
  rw [h3]
  exact h2

end Versions

variable {𝒢 : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → E} {K : Ω → ProbabilityMeasure E}




theorem vectorConditionalLimit_iff_inner [FiniteDimensional ℝ E] (h𝒢 : ∀ n, 𝒢 n ≤ m₀)
    (hX : ∀ n, AEMeasurable (X n) μ) (hK : Measurable K) : VectorConditionalLimit μ 𝒢 X K ↔
      ∀ u : E, ConvergesConditionally μ 𝒢 (fun n ω => ⟪X n ω, u⟫_ℝ)
        fun ω => (K ω).map fun x => ⟪x, u⟫_ℝ := by
  have := FiniteDimensional.completeSpace ℝ E
  have hg (u : E) : Continuous fun x : E => ⟪x, u⟫_ℝ := by fun_prop
  constructor
  · intro h u κ' hκ'
    choose κ hκ using fun n => exists_isVectorCondLaw (h𝒢 n) (hX n)
    have h1 (n : ℕ) := (isVectorCondLaw_real.1 ((hκ n).map (hg u).measurable)).ae_eq (hκ' n)
    filter_upwards [h κ hκ, ae_all_iff.2 h1] with ω h2 h3
    exact (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h2 (hg u)).congr h3
  · intro h κ hκ
    refine ae_tendsto_of_forall_frequency (fun n => (hκ n).measurable.mono (h𝒢 n) le_rfl) hK
      fun u => ?_
    filter_upwards [h u _ fun n => isVectorCondLaw_real.1 ((hκ n).map (hg u).measurable)]
      with ω hω
    have h1 := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hω) 1
    simpa only [charFun_map_inner_one] using h1

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
  [BorelSpace F] [SecondCountableTopology F] {A : ℕ → Ω → E →L[ℝ] F} {A' : Ω → E →L[ℝ] F}
  {K' : Ω → ProbabilityMeasure F}




theorem VectorConditionalLimit.known_linear_on [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (h : VectorConditionalLimit μ 𝒢 X K) (h𝒢 : ∀ n, 𝒢 n ≤ m₀) (hX : ∀ n, AEMeasurable (X n) μ)
    (hA : ∀ n, StronglyMeasurable[𝒢 n] (A n)) {S : Set Ω} (hS : NullMeasurableSet S μ)
    (hlim : ∀ᵐ ω ∂μ, ω ∈ S → Tendsto (fun n => A n ω) atTop (𝓝 (A' ω))) (hK' : Measurable K')
    (hKK' : ∀ᵐ ω ∂μ, ω ∈ S → K' ω = (K ω).map (A' ω)) {κ' : ℕ → Ω → ProbabilityMeasure F}
    (hκ' : ∀ n, IsVectorCondLaw μ (𝒢 n) (fun ω => A n ω (X n ω)) (κ' n)) :
    ∀ᵐ ω ∂μ, ω ∈ S → Tendsto (fun n => κ' n ω) atTop (𝓝 (K' ω)) := by
  have := FiniteDimensional.completeSpace ℝ E
  have := FiniteDimensional.completeSpace ℝ F
  choose κ hκ using fun n => exists_isVectorCondLaw (h𝒢 n) (hX n)
  refine (ae_restrict_iff'₀ hS).1 (ae_tendsto_of_forall_frequency
    (fun n => (hκ' n).measurable.mono (h𝒢 n) le_rfl) hK' fun v => (ae_restrict_iff'₀ hS).2 ?_)
  have hadj : Continuous fun B : E →L[ℝ] F => ContinuousLinearMap.adjoint B v :=
    (ContinuousLinearMap.apply ℝ E v).continuous.comp
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := F)).continuous
  have hAX (n : ℕ) : AEMeasurable (fun ω => A n ω (X n ω)) μ :=
    ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := F)).continuous.comp_aestronglyMeasurable
      (((hA n).mono (h𝒢 n)).aestronglyMeasurable.prodMk
        (hX n).aestronglyMeasurable)).aemeasurable
  have h1 (n : ℕ) : ∀ᵐ ω ∂μ, charFun (κ' n ω : Measure F) v =
      charFun (κ n ω : Measure E) (ContinuousLinearMap.adjoint (A n ω) v) := by
    have h2 : StronglyMeasurable[𝒢 n] fun ω => ContinuousLinearMap.adjoint (A n ω) v :=
      hadj.comp_stronglyMeasurable (hA n)
    have h3 : StronglyMeasurable[(𝒢 n).prod inferInstance] fun p : Ω × E =>
        Complex.exp (⟪p.2, ContinuousLinearMap.adjoint (A n p.1) v⟫_ℝ * Complex.I) := by
      have h4 : StronglyMeasurable[(𝒢 n).prod inferInstance] fun p : Ω × E =>
          ⟪p.2, ContinuousLinearMap.adjoint (A n p.1) v⟫_ℝ :=
        continuous_inner.comp_stronglyMeasurable (measurable_snd.stronglyMeasurable.prodMk
          (h2.comp_measurable measurable_fst))
      exact (by fun_prop : Continuous fun r : ℝ => Complex.exp (r * Complex.I))
        |>.comp_stronglyMeasurable h4
    have h4 := (hκ n).condExp_prod (h𝒢 n) (hX n) h3 (Integrable.of_bound
      ((by fun_prop : Continuous fun r : ℝ => Complex.exp (r * Complex.I))
        |>.comp_aestronglyMeasurable ((hX n).aestronglyMeasurable.inner
          (h2.mono (h𝒢 n)).aestronglyMeasurable)) 1
      (ae_of_all _ fun ω => by rw [Complex.norm_exp_ofReal_mul_I]))
    filter_upwards [(hκ' n).condExp_exp (h𝒢 n) (hAX n) v, h4] with ω h5 h6
    rw [← h5, charFun_apply, ← h6]
    simp only [ContinuousLinearMap.adjoint_inner_right]
  filter_upwards [h κ hκ, hlim, ae_all_iff.2 h1, hKK'] with ω h2 h3 h4 h5 hω
  have h6 := tendsto_charFun_moving h2 ((hadj.tendsto _).comp (h3 hω))
  have h7 : charFun (K' ω : Measure F) v =
      charFun (K ω : Measure E) (ContinuousLinearMap.adjoint (A' ω) v) := by
    rw [h5 hω, ProbabilityMeasure.toMeasure_map, charFun_apply, charFun_apply,
      integral_map (by fun_prop) (by fun_prop)]
    simp only [ContinuousLinearMap.adjoint_inner_right]
  rw [h7]
  exact h6.congr fun n => (h4 n).symm




theorem VectorConditionalLimit.known_linear [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (h : VectorConditionalLimit μ 𝒢 X K) (h𝒢 : ∀ n, 𝒢 n ≤ m₀) (hX : ∀ n, AEMeasurable (X n) μ)
    (hA : ∀ n, StronglyMeasurable[𝒢 n] (A n))
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => A n ω) atTop (𝓝 (A' ω))) (hK' : Measurable K')
    (hKK' : ∀ᵐ ω ∂μ, K' ω = (K ω).map (A' ω)) :
    VectorConditionalLimit μ 𝒢 (fun n ω => A n ω (X n ω)) K' := by
  intro κ' hκ'
  have h1 := h.known_linear_on h𝒢 hX hA (S := Set.univ) nullMeasurableSet_univ
    (hlim.mono fun ω h _ => h) hK' (hKK'.mono fun ω h _ => h) hκ'
  exact h1.mono fun ω h => h (Set.mem_univ ω)

end Projections

end CovarianceLoss.GaussianInterval
