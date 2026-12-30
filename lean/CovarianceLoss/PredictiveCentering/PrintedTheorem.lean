import CovarianceLoss.PredictiveCentering.CenteringLimit


















namespace CovarianceLoss.PredictiveCentering

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.FixedKernel CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace E]




structure IsCidFor (μ : Measure Ω) (𝒢 : Filtration ℕ m₀) (X : ℕ → Ω → E) : Prop where
  adapted : ∀ n, Measurable[𝒢 (n + 1)] (X n)
  same_mean : ∀ f : E → ℝ, Measurable f → (∃ C, ∀ x, |f x| ≤ C) → ∀ n j,
    μ[fun ω => f (X (n + j) ω) | 𝒢 n] =ᵐ[μ] μ[fun ω => f (X n ω) | 𝒢 n]

variable {μ : Measure Ω} {𝒢 : Filtration ℕ m₀} {X : ℕ → Ω → E}

 
theorem IsCidFor.comp (h : IsCidFor μ 𝒢 X) {f : E → ℝ} (hf : Measurable f) :
    IsAdaptedCid μ 𝒢 fun n ω => f (X n ω) where
  adapted n := (hf.comp (h.adapted n)).stronglyMeasurable
  same_law n j κ hκ :=
    { measurable := hκ.measurable
      condExp := fun B hB => (hκ.condExp B hB).trans
        (h.same_mean ((f ⁻¹' B).indicator fun _ => 1) (measurable_const.indicator (hf hB))
          ⟨1, fun x => by by_cases hx : x ∈ f ⁻¹' B <;> simp [hx]⟩ n j).symm }

variable [IsProbabilityMeasure μ] {f : E → ℝ}

 
theorem exists_predictive_limit (h : IsCidFor μ 𝒢 X) (hf : Measurable f)
    (hfi : Integrable (fun ω => f (X 0 ω)) μ) : ∃ V : Ω → ℝ, Measurable V ∧ Integrable V μ ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[fun ω => f (X n ω) | 𝒢 n]) ω) atTop (𝓝 (V ω)) := by
  have h1 := h.comp hf
  obtain ⟨V, hVi, hV, -, -⟩ := h1.exists_limit fun n => (h1.identDistrib n).integrable_iff.2 hfi
  refine ⟨hVi.aestronglyMeasurable.mk V, hVi.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
    hVi.congr hVi.aestronglyMeasurable.ae_eq_mk, ?_⟩
  filter_upwards [hV, hVi.aestronglyMeasurable.ae_eq_mk] with ω h2 h3
  rwa [← h3]

omit [IsProbabilityMeasure μ] in
theorem memLp_two_of_integrable_sq (h : IsCidFor μ 𝒢 X) (hf : Measurable f)
    (hf2 : Integrable (fun ω => f (X 0 ω) ^ 2) μ) : MemLp (fun ω => f (X 0 ω)) 2 μ :=
  (memLp_two_iff_integrable_sq
    (hf.comp ((h.adapted 0).mono (𝒢.le _) le_rfl)).aestronglyMeasurable).2 hf2





theorem stableLimit_centering_of_ae (h : IsCidFor μ 𝒢 X) (hf : Measurable f)
    (hf2 : Integrable (fun ω => f (X 0 ω) ^ 2) μ) {C : ℝ≥0}
    (hC : ∀ n, ∫ ω, centeringError μ 𝒢 (fun n ω => f (X n ω)) n ω ^ 2 ∂μ ≤ C) {σ2 : Ω → ℝ}
    (hσ : Measurable σ2) (hM : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      ∑ j ∈ range n, centeringIncrement μ 𝒢 (fun n ω => f (X n ω)) j ω ^ 2) atTop (𝓝 (σ2 ω))) :
    StableLimit μ (centeringError μ 𝒢 fun n ω => f (X n ω)) (normalKernel hσ) :=
  stableLimit_centeringError (h.comp hf) (memLp_two_of_integrable_sq h hf hf2) hC hσ
    (tendstoInMeasure_of_tendsto_ae (fun _ => ((Finset.measurable_fun_sum _ fun j _ =>
      ((stronglyMeasurable_centeringIncrement (h.comp hf) j).mono (𝒢.le _)).measurable.pow_const
        2).const_mul _).aestronglyMeasurable) hM)



theorem stableLimit_predictionErrors (h : IsCidFor μ 𝒢 X) (hf : Measurable f)
    (hf2 : Integrable (fun ω => f (X 0 ω) ^ 2) μ) {V W : Ω → ℝ} (hVm : Measurable V)
    (hWm : Measurable W)
    (hV : ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[fun ω => f (X n ω) | 𝒢 n]) ω) atTop (𝓝 (V ω)))
    (hW : ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[fun ω => f (X n ω) ^ 2 | 𝒢 n]) ω) atTop (𝓝 (W ω))) :
    StableLimit μ (predictionErrorSum μ 𝒢 fun n ω => f (X n ω))
      (normalKernel (hWm.sub (hVm.pow_const 2) : Measurable fun ω => W ω - V ω ^ 2)) :=
  stableLimit_predictionErrorSum (h.comp hf) (h.comp (hf.pow_const 2))
    (memLp_two_of_integrable_sq h hf hf2) hVm hWm hV hW





theorem stableLimit_centering_of_revision (h : IsCidFor μ 𝒢 X) (hf : Measurable f)
    (hf2 : Integrable (fun ω => f (X 0 ω) ^ 2) μ) {V W : Ω → ℝ} (hVm : Measurable V)
    (hWm : Measurable W)
    (hV : ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[fun ω => f (X n ω) | 𝒢 n]) ω) atTop (𝓝 (V ω)))
    (hW : ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[fun ω => f (X n ω) ^ 2 | 𝒢 n]) ω) atTop (𝓝 (W ω)))
    {C : ℝ≥0} (hC : ∀ n, ∫ ω, centeringError μ 𝒢 (fun n ω => f (X n ω)) n ω ^ 2 ∂μ ≤ C)
    (hD : TendstoInMeasure μ (fun (n : ℕ) ω => (n : ℝ)⁻¹ *
      ∑ j ∈ range n, weightedRevision μ 𝒢 (fun n ω => f (X n ω)) j ω ^ 2) atTop fun _ => 0) :
    TendstoInMeasure μ (fun n ω => predictionErrorSum μ 𝒢 (fun n ω => f (X n ω)) n ω -
        centeringError μ 𝒢 (fun n ω => f (X n ω)) n ω) atTop (fun _ => 0) ∧
      StableLimit μ (centeringError μ 𝒢 fun n ω => f (X n ω))
        (normalKernel (hWm.sub (hVm.pow_const 2) : Measurable fun ω => W ω - V ω ^ 2)) :=
  ⟨tendstoInMeasure_predictionErrorSum_sub (h.comp hf) (memLp_two_of_integrable_sq h hf hf2) hC hD,
    stableLimit_centeringError_of_revision (h.comp hf) (h.comp (hf.pow_const 2))
      (memLp_two_of_integrable_sq h hf hf2) hVm hWm hV hW hC hD⟩

end CovarianceLoss.PredictiveCentering
