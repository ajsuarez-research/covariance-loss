import Mathlib.Analysis.Convex.Integral
import CovarianceLoss.FeatureLimit
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

open MeasureTheory ProbabilityTheory Filter Topology

namespace CovarianceLoss.HilbertCoupling

variable {Ω E H : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [MeasurableSpace E] {M Q : Kernel Ω E} [IsMarkovKernel M] [IsMarkovKernel Q]

theorem restricted_mixture_eq (hm : m ≤ m₀)
    (h : ∀ A, MeasurableSet A →
      (fun ω ↦ (Q ω A).toReal) =ᵐ[μ] μ[fun ω ↦ (M ω A).toReal | m])
    (s : Set Ω) (hs : MeasurableSet[m] s) :
    Q ∘ₘ (μ.restrict s) = M ∘ₘ (μ.restrict s) := by
  ext A hA
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
  have hi : Integrable (fun ω ↦ (M ω A).toReal) μ := by
    apply integrable_toReal_of_lintegral_ne_top (M.measurable_coe hA).aemeasurable
    rw [← Measure.bind_apply hA M.aemeasurable]
    exact measure_ne_top _ _
  rw [Measure.bind_apply hA Q.aemeasurable, Measure.bind_apply hA M.aemeasurable,
    ← integral_toReal (Q.measurable_coe hA).aemeasurable
      (Eventually.of_forall fun ω ↦ measure_lt_top (Q ω) A),
    ← integral_toReal (M.measurable_coe hA).aemeasurable
      (Eventually.of_forall fun ω ↦ measure_lt_top (M ω) A)]
  exact (integral_congr_ae (ae_restrict_of_ae (h A hA))).trans (setIntegral_condExp hm hi hs)

variable [NormedAddCommGroup H] [NormedSpace ℝ H] {Φ : E → H}

omit [IsFiniteMeasure μ] [IsMarkovKernel M] in
theorem integrable_feature_mean (hΦ : Integrable Φ (M ∘ₘ μ)) :
    Integrable (fun ω ↦ ∫ x, Φ x ∂M ω) μ := by
  rw [Measure.comp_eq_comp_const_apply] at hΦ
  exact hΦ.integral_comp

omit [IsFiniteMeasure μ] [IsMarkovKernel M] in
theorem setIntegral_feature_mean (hΦ : Integrable Φ (M ∘ₘ μ)) (s : Set Ω) :
    (∫ ω in s, ∫ x, Φ x ∂M ω ∂μ) = ∫ x, Φ x ∂(M ∘ₘ (μ.restrict s)) := by
  have hi : Integrable Φ (M ∘ₘ (μ.restrict s)) := by
    apply hΦ.mono_measure
    refine Measure.le_iff.2 fun A hA ↦ ?_
    rw [Measure.bind_apply hA M.aemeasurable, Measure.bind_apply hA M.aemeasurable]
    exact lintegral_mono' Measure.restrict_le_self (le_refl _)
  rw [Measure.comp_eq_comp_const_apply] at hi ⊢
  exact (Kernel.integral_comp hi).symm

omit [IsMarkovKernel Q] in
theorem stronglyMeasurable_feature_mean (hQ : Measurable[m] (fun ω ↦ Q ω))
    (hΦ : StronglyMeasurable Φ) :
    StronglyMeasurable[m] (fun ω ↦ ∫ x, Φ x ∂Q ω) := by
  let R := @Kernel.mk Ω E m _ (fun ω ↦ Q ω) hQ
  exact hΦ.integral_kernel (κ := R)

variable [CompleteSpace H]

theorem feature_condExp (hm : m ≤ m₀) (hQ : Measurable[m] (fun ω ↦ Q ω))
    (h : ∀ A, MeasurableSet A →
      (fun ω ↦ (Q ω A).toReal) =ᵐ[μ] μ[fun ω ↦ (M ω A).toReal | m])
    (hΦ : StronglyMeasurable Φ) (hi : Integrable Φ (M ∘ₘ μ)) :
    (fun ω ↦ ∫ x, Φ x ∂Q ω) =ᵐ[μ] μ[fun ω ↦ ∫ x, Φ x ∂M ω | m] := by
  have hmix : Q ∘ₘ μ = M ∘ₘ μ := by
    simpa only [Measure.restrict_univ] using restricted_mixture_eq hm h Set.univ .univ
  have hiQ : Integrable Φ (Q ∘ₘ μ) := hmix.symm ▸ hi
  refine ae_eq_condExp_of_forall_setIntegral_eq hm (integrable_feature_mean hi)
    (fun _ _ _ ↦ (integrable_feature_mean hiQ).integrableOn) ?_
    (stronglyMeasurable_feature_mean hQ hΦ).aestronglyMeasurable
  intro s hs _
  rw [setIntegral_feature_mean hiQ, setIntegral_feature_mean hi, restricted_mixture_eq hm h s hs]

omit [CompleteSpace H] in
theorem measurable_evaluation (hΦ : StronglyMeasurable Φ) :
    MeasurableSet {q : Measure E | Integrable Φ q} ∧
      StronglyMeasurable (fun q : Measure E ↦ ∫ x, Φ x ∂q) := by
  let R : Kernel (Measure E) E := ⟨id, measurable_id⟩
  exact ⟨measurableSet_integrable (κ := R) hΦ, hΦ.integral_kernel (κ := R)⟩

omit [IsFiniteMeasure μ] [IsMarkovKernel M] [CompleteSpace H] in
theorem feature_domain (hΦ : StronglyMeasurable Φ) (hi : Integrable Φ (M ∘ₘ μ)) :
    MeasurableSet {ω | Integrable Φ (M ω)} ∧ (∀ᵐ ω ∂μ, Integrable Φ (M ω)) ∧
    (∀ ω, ¬Integrable Φ (M ω) → (∫ x, Φ x ∂M ω) = 0) :=
  ⟨measurableSet_integrable hΦ, Measure.ae_integrable_of_integrable_comp hi,
    fun _ h ↦ integral_undef h⟩

theorem memLp_feature_mean (hΦ : MemLp Φ 2 (M ∘ₘ μ)) :
    MemLp (fun ω ↦ ∫ x, Φ x ∂M ω) 2 μ := by
  have hi := hΦ.integrable (by norm_num)
  have h₂ := hΦ.norm.integrable_sq
  rw [memLp_two_iff_integrable_sq_norm (integrable_feature_mean hi).1]
  refine (integrable_feature_mean h₂).mono_nonneg ?_ ?_ ?_
  · exact (integrable_feature_mean hi).1.norm.pow 2
  · exact Eventually.of_forall fun ω ↦ sq_nonneg _
  filter_upwards [Measure.ae_integrable_of_integrable_comp hi,
    Measure.ae_integrable_of_integrable_comp h₂] with ω hω hω₂
  have hc : ConvexOn ℝ Set.univ (fun x : H ↦ ‖x‖ ^ 2) :=
    (convexOn_norm convex_univ).pow (fun _ _ ↦ norm_nonneg _) 2
  exact hc.map_integral_le ((continuous_norm.pow 2).continuousOn) isClosed_univ
    (Eventually.of_forall fun _ ↦ Set.mem_univ _) hω hω₂

theorem mixture_eq_of_mean (q : Measure E) [IsFiniteMeasure q]
    (h : ∀ A, MeasurableSet A → (∫ ω, (M ω A).toReal ∂μ) = (q A).toReal) :
    M ∘ₘ μ = q := by
  ext A hA
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
  rw [Measure.bind_apply hA M.aemeasurable, ← integral_toReal
    (M.measurable_coe hA).aemeasurable (Eventually.of_forall fun ω ↦ measure_lt_top (M ω) A)]
  exact h A hA

variable [TopologicalSpace.SeparableSpace H]

theorem terminal_feature (ℱ : Filtration ℕ m₀) (Q : ℕ → Kernel Ω E)
    [∀ k, IsMarkovKernel (Q k)] (n : ℕ) (Θ : Ω → H)
    (hQ : ∀ k, Measurable[ℱ k] (fun ω ↦ Q (n + k) ω))
    (h : ∀ k A, MeasurableSet A →
      (fun ω ↦ (Q (n + k) ω A).toReal) =ᵐ[μ] μ[fun ω ↦ (M ω A).toReal | ℱ k])
    (hΦ : StronglyMeasurable Φ) (hi : Integrable Φ (M ∘ₘ μ))
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ ∫ x, Φ x ∂Q (n + k) ω) atTop (𝓝 (Θ ω))) :
    Θ =ᵐ[μ] μ[fun ω ↦ ∫ x, Φ x ∂M ω | ⨆ k, ℱ k] :=
  terminal_condExp ℱ (fun j ω ↦ ∫ x, Φ x ∂Q j ω) n Θ
    (fun k ↦ feature_condExp (ℱ.le k) (hQ k) (h k) hΦ hi) hΘ

theorem feature_path (ℱ : Filtration ℕ m₀) (Q : ℕ → Kernel Ω E)
    [∀ k, IsMarkovKernel (Q k)] (n : ℕ) (q : Measure E) [IsProbabilityMeasure q]
    (hM : ∀ A, MeasurableSet A → (∫ ω, (M ω A).toReal ∂μ) = (q A).toReal)
    (hQ : ∀ k, Measurable[ℱ k] (fun ω ↦ Q (n + k) ω))
    (h : ∀ k A, MeasurableSet A →
      (fun ω ↦ (Q (n + k) ω A).toReal) =ᵐ[μ] μ[fun ω ↦ (M ω A).toReal | ℱ k])
    (hΦ : StronglyMeasurable Φ) (hi : Integrable Φ q) :
    let V := fun ω ↦ ∫ x, Φ x ∂M ω
    let Y := fun k ω ↦ ∫ x, Φ x ∂Q (n + k) ω
    Integrable V μ ∧ (∀ k, Y k =ᵐ[μ] μ[V | ℱ k]) ∧
      Martingale Y ℱ μ ∧ UniformIntegrable Y 1 μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k ↦ Y k ω) atTop (𝓝 (μ[V | ⨆ k, ℱ k] ω))) ∧
      Tendsto (fun k ↦ eLpNorm (Y k - μ[V | ⨆ j, ℱ j]) 1 μ) atTop (𝓝 0) := by
  have hiM : Integrable Φ (M ∘ₘ μ) := by rwa [mixture_eq_of_mean q hM]
  have hV := integrable_feature_mean hiM
  let Y (j : ℕ) (ω : Ω) := ∫ x, Φ x ∂Q j ω
  have he := fun k ↦ feature_condExp (ℱ.le k) (hQ k) (h k) hΦ hiM
  exact ⟨hV, he, feature_martingale ℱ Y n
    (fun k ↦ stronglyMeasurable_feature_mean (hQ k) hΦ) he, feature_convergence ℱ hV Y n he⟩

end CovarianceLoss.HilbertCoupling
