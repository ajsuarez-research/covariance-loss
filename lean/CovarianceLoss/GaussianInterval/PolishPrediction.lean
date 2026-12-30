import CovarianceLoss.GaussianInterval.ObservedData
import Mathlib.Probability.Kernel.Disintegration.StandardBorel




















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E] {𝒢 : Filtration ℕ m₀}
  {X : ℕ → Ω → E} {Q : ℕ → Ω → ProbabilityMeasure E} {T : Ω → ProbabilityMeasure E} {f : E → ℝ}
  {B : ℝ}



theorem exists_real_factor (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ x, |g x| ≤ max B 0) ∧ ∀ ν : ProbabilityMeasure E,
      ∫ x, g x ∂((ν.map (embeddingReal E) : ProbabilityMeasure ℝ) : Measure ℝ) =
        ∫ z, f z ∂(ν : Measure E) := by
  have he := measurableEmbedding_embeddingReal E
  refine ⟨Function.extend (embeddingReal E) f 0, he.measurable_extend hf measurable_const,
    fun x => ?_, fun ν => ?_⟩
  · by_cases hx : ∃ z, embeddingReal E z = x
    · obtain ⟨z, rfl⟩ := hx
      rw [he.injective.extend_apply]
      exact (hB z).trans (le_max_left _ _)
    · rw [Function.extend_apply' _ _ _ hx]
      simp
  · rw [ProbabilityMeasure.toMeasure_map, he.integral_map]
    simp only [he.injective.extend_apply]

omit [IsProbabilityMeasure μ] in
 
theorem isCondLaw_map_embeddingReal {𝒢 : MeasurableSpace Ω} {Y : Ω → E}
    {κ : Ω → ProbabilityMeasure E} (h : IsVectorCondLaw μ 𝒢 Y κ) :
    IsCondLaw μ 𝒢 (fun ω => embeddingReal E (Y ω)) fun ω => (κ ω).map (embeddingReal E) :=
  isVectorCondLaw_real.1 (h.map (measurableEmbedding_embeddingReal E).measurable)



theorem exists_countable_isPiSystem_open (E : Type*) [TopologicalSpace E]
    [SecondCountableTopology E] : ∃ S : Set (Set E), S.Countable ∧ IsPiSystem S ∧
      (∀ s ∈ S, IsOpen s) ∧ ∀ u : Set E, IsOpen u → ∀ x ∈ u, ∃ s ∈ S, s ∈ 𝓝 x ∧ s ⊆ u := by
  classical
  have hb := TopologicalSpace.isBasis_countableBasis E
  have hc : Countable (TopologicalSpace.countableBasis E) :=
    (TopologicalSpace.countable_countableBasis E).to_subtype
  refine ⟨Set.range fun F : Finset (TopologicalSpace.countableBasis E) => ⋂ b ∈ F, (b : Set E),
    Set.countable_range _, ?_, ?_, fun u hu x hx => ?_⟩
  · rintro _ ⟨F, rfl⟩ _ ⟨G, rfl⟩ _
    refine ⟨F ∪ G, ?_⟩
    ext x
    simp only [Set.mem_iInter, Set.mem_inter_iff, Finset.mem_union]
    exact ⟨fun h => ⟨fun b hb => h b (.inl hb), fun b hb => h b (.inr hb)⟩,
      fun h b hb => hb.elim (h.1 b) (h.2 b)⟩
  · rintro _ ⟨F, rfl⟩
    exact isOpen_biInter_finset fun b _ => hb.isOpen b.2
  · obtain ⟨s, hs, hxs, hsu⟩ := hb.exists_subset_of_mem_open hx hu
    exact ⟨s, ⟨{⟨s, hs⟩}, by simp⟩, (hb.isOpen hs).mem_nhds hxs, hsu⟩

 
theorem exists_limit_law_of_polish
    (h : ∀ f : E → ℝ, Measurable f → IsAdaptedCid μ 𝒢 fun n ω => f (X n ω))
    (hQ : ∀ n, IsVectorCondLaw μ (𝒢 n) (X n) (Q n)) :
    ∃ T : Ω → ProbabilityMeasure E, ∀ᵐ ω ∂μ, Tendsto (fun n => Q n ω) atTop (𝓝 (T ω)) ∧
      Tendsto (fun n => (Q n ω).map (embeddingReal E)) atTop
        (𝓝 ((T ω).map (embeddingReal E))) := by
  have he := measurableEmbedding_embeddingReal E
  have hY := h _ he.measurable
  have hQ' := fun n => isCondLaw_map_embeddingReal (hQ n)
  obtain ⟨F, -, hF⟩ := hY.exists_limit_law hQ'
  have hset {A : Set E} (hA : MeasurableSet A) : ∀ᵐ ω ∂μ, Tendsto (fun n =>
      (Q n ω : Measure E).real A) atTop (𝓝 ((F ω : Measure ℝ).real (embeddingReal E '' A))) := by
    have hA' : MeasurableSet (embeddingReal E '' A) := he.measurableSet_image.2 hA
    have h1 := (hY.tendsto_predictive_integral hQ' hF (f := (embeddingReal E '' A).indicator
      fun _ => 1) (B := 1) (measurable_const.indicator hA') fun x => by
        by_cases hx : x ∈ embeddingReal E '' A <;> simp [hx]).2.1
    simp only [integral_indicator_const _ hA', smul_eq_mul, mul_one] at h1
    filter_upwards [h1] with ω hω
    refine hω.congr fun n => ?_
    rw [ProbabilityMeasure.toMeasure_map, map_measureReal_apply he.measurable hA',
      he.injective.preimage_image]
  obtain ⟨S, hSc, hSp, hSo, hSn⟩ := exists_countable_isPiSystem_open E
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have : Nonempty (ProbabilityMeasure E) := ⟨⟨Measure.dirac (X 0 ω₀), inferInstance⟩⟩
  have h0 (ω : Ω) (hω : (F ω : Measure ℝ).real (Set.range (embeddingReal E)) = 1) :
      ∃ ν : ProbabilityMeasure E, (ν : Measure E) = (F ω : Measure ℝ).comap (embeddingReal E) := by
    have h1 : IsProbabilityMeasure ((F ω : Measure ℝ).comap (embeddingReal E)) := by
      refine ⟨?_⟩
      rw [he.comap_apply, Set.image_univ, ← ofReal_measureReal, hω, ENNReal.ofReal_one]
    exact ⟨⟨_, h1⟩, rfl⟩
  choose! T hT using h0
  refine ⟨T, ?_⟩
  filter_upwards [hF, hset MeasurableSet.univ,
    (ae_ball_iff hSc).2 fun s hs => hset (hSo s hs).measurableSet] with ω h1 h2 h3
  have h4 : (F ω : Measure ℝ).real (Set.range (embeddingReal E)) = 1 := by
    rw [Set.image_univ] at h2
    refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun n => ?_)
    rw [probReal_univ]
  constructor
  · refine hSp.tendsto_probabilityMeasure_of_tendsto_of_mem (fun s hs => (hSo s hs).measurableSet)
      hSn fun s hs => ?_
    refine NNReal.tendsto_coe.1 ((h3 s hs).congr' ?_ |>.trans (le_of_eq ?_))
    · exact Eventually.of_forall fun n => rfl
    · congr 1
      change (F ω : Measure ℝ).real (embeddingReal E '' s) = (T ω : Measure E).real s
      rw [hT ω h4, measureReal_def, measureReal_def, he.comap_apply]
  · refine h1.trans (le_of_eq ?_)
    congr 1
    refine ProbabilityMeasure.toMeasure_injective ?_
    rw [ProbabilityMeasure.toMeasure_map, hT ω h4, he.map_comap, Measure.restrict_eq_self_of_ae_mem]
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff he.measurableSet_range).2
      (by rw [← ofReal_measureReal, h4, ENNReal.ofReal_one])

 
theorem ae_tendsto_map_embeddingReal
    (h : ∀ f : E → ℝ, Measurable f → IsAdaptedCid μ 𝒢 fun n ω => f (X n ω))
    (hQ : ∀ n, IsVectorCondLaw μ (𝒢 n) (X n) (Q n))
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun n => Q n ω) atTop (𝓝 (T ω))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (Q n ω).map (embeddingReal E)) atTop
      (𝓝 ((T ω).map (embeddingReal E))) := by
  obtain ⟨T', hT'⟩ := exists_limit_law_of_polish h hQ
  filter_upwards [hT, hT'] with ω h1 h2
  rw [tendsto_nhds_unique h1 h2.1]
  exact h2.2




theorem tendsto_predictive_integral_of_polish
    (h : ∀ f : E → ℝ, Measurable f → IsAdaptedCid μ 𝒢 fun n ω => f (X n ω))
    (hQ : ∀ n, IsVectorCondLaw μ (𝒢 n) (X n) (Q n))
    (hT : ∀ᵐ ω ∂μ, Tendsto (fun n => Q n ω) atTop (𝓝 (T ω))) (hf : Measurable f)
    (hB : ∀ x, |f x| ≤ B) :
    Integrable (fun ω => ∫ x, f x ∂(T ω : Measure E)) μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => ∫ x, f x ∂(Q n ω : Measure E)) atTop
        (𝓝 (∫ x, f x ∂(T ω : Measure E)))) ∧
      Tendsto (fun n => eLpNorm ((fun ω => ∫ x, f x ∂(Q n ω : Measure E)) -
        fun ω => ∫ x, f x ∂(T ω : Measure E)) 1 μ) atTop (𝓝 0) ∧
      ∀ n, (fun ω => ∫ x, f x ∂(Q n ω : Measure E)) =ᵐ[μ]
        μ[fun ω => ∫ x, f x ∂(T ω : Measure E) | 𝒢 n] := by
  obtain ⟨g, hg, hgB, hgf⟩ := exists_real_factor hf hB
  have h1 := (h _ (measurableEmbedding_embeddingReal E).measurable).tendsto_predictive_integral
    (fun n => isCondLaw_map_embeddingReal (hQ n)) (ae_tendsto_map_embeddingReal h hQ hT) hg hgB
  simpa only [hgf] using h1

 
theorem martingale_predictive_integral_of_polish
    (h : ∀ f : E → ℝ, Measurable f → IsAdaptedCid μ 𝒢 fun n ω => f (X n ω))
    (hQ : ∀ n, IsVectorCondLaw μ (𝒢 n) (X n) (Q n)) (hf : Measurable f) (hB : ∀ x, |f x| ≤ B) :
    Martingale (fun n ω => ∫ x, f x ∂(Q n ω : Measure E)) 𝒢 μ := by
  obtain ⟨g, hg, hgB, hgf⟩ := exists_real_factor hf hB
  have h1 := (h _ (measurableEmbedding_embeddingReal E).measurable).martingale_predictive_integral
    (fun n => isCondLaw_map_embeddingReal (hQ n)) hg hgB
  simpa only [hgf] using h1

end CovarianceLoss.GaussianInterval
