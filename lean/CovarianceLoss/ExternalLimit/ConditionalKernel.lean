import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.HasCondDistrib
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Process.Filtration























namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω 𝒵 𝒴 : Type*} {m₀ : MeasurableSpace Ω} [MeasurableSpace 𝒵] [MeasurableSpace 𝒴]
  {μ : Measure Ω} {Z : Ω → 𝒵} {Y : Ω → 𝒴} {κ : Kernel 𝒵 𝒴}



theorem setLIntegral_comp_of_hasCondDistrib [IsFiniteMeasure μ] [IsSFiniteKernel κ]
    (h : HasCondDistrib Y Z κ μ) (hZ : Measurable Z) {F : 𝒵 × 𝒴 → ℝ≥0∞} (hF : Measurable F)
    {B : Set 𝒵} (hB : MeasurableSet B) :
    ∫⁻ ω in Z ⁻¹' B, F (Z ω, Y ω) ∂μ = ∫⁻ ω in Z ⁻¹' B, ∫⁻ y, F (Z ω, y) ∂κ (Z ω) ∂μ := by
  have hG : Measurable fun p => ∫⁻ q, F (p, q) ∂(κ p) := hF.lintegral_kernel_prod_right'
  have h1 : ∫⁻ ω in Z ⁻¹' B, F (Z ω, Y ω) ∂μ =
      ∫⁻ p in B ×ˢ Set.univ, F p ∂(μ.map Z ⊗ₘ κ) := by
    rw [← h.map_eq, ← lintegral_indicator (hB.prod MeasurableSet.univ),
      lintegral_map' (hF.indicator (hB.prod MeasurableSet.univ)).aemeasurable h.aemeasurable,
      ← lintegral_indicator (hZ hB)]
    refine lintegral_congr fun ω => ?_
    by_cases h2 : Z ω ∈ B
    · rw [Set.indicator_of_mem (show ω ∈ Z ⁻¹' B from h2),
        Set.indicator_of_mem (show (Z ω, Y ω) ∈ B ×ˢ Set.univ from ⟨h2, Set.mem_univ _⟩)]
    · rw [Set.indicator_of_notMem (show ω ∉ Z ⁻¹' B from h2),
        Set.indicator_of_notMem (show (Z ω, Y ω) ∉ B ×ˢ Set.univ from fun h3 => h2 h3.1)]
  rw [h1, Measure.setLIntegral_compProd hF hB MeasurableSet.univ,
    setLIntegral_map hB (by simpa only [Measure.restrict_univ] using hG) hZ]
  simp only [Measure.restrict_univ]



theorem lintegral_comp_of_hasCondDistrib [IsFiniteMeasure μ] [IsSFiniteKernel κ]
    (h : HasCondDistrib Y Z κ μ) (hZ : Measurable Z) {F : 𝒵 × 𝒴 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (Z ω, Y ω) ∂μ = ∫⁻ ω, ∫⁻ y, F (Z ω, y) ∂κ (Z ω) ∂μ := by
  have h1 := setLIntegral_comp_of_hasCondDistrib h hZ hF MeasurableSet.univ
  rwa [Set.preimage_univ, Measure.restrict_univ] at h1




theorem condExp_comp_of_hasCondDistrib [IsFiniteMeasure μ] [IsSFiniteKernel κ] {G' : Type*}
    [NormedAddCommGroup G'] [NormedSpace ℝ G'] [CompleteSpace G']
    (h : HasCondDistrib Y Z κ μ) (hZ : Measurable Z) {G : 𝒵 × 𝒴 → G'}
    (hG : StronglyMeasurable G) (hint : Integrable (fun ω => G (Z ω, Y ω)) μ) :
    μ[fun ω => G (Z ω, Y ω) | MeasurableSpace.comap Z inferInstance] =ᵐ[μ]
      fun ω => ∫ y, G (Z ω, y) ∂κ (Z ω) := by
  have hm : MeasurableSpace.comap Z inferInstance ≤ m₀ := hZ.comap_le
  have hφ : StronglyMeasurable fun p => ∫ y, G (p, y) ∂κ p := hG.integral_kernel_prod_right'
  have hGint : Integrable G (μ.map Z ⊗ₘ κ) := by
    rw [← h.map_eq]
    exact (integrable_map_measure hG.aestronglyMeasurable h.aemeasurable).2 hint
  have hφint : Integrable (fun p => ∫ y, G (p, y) ∂κ p) (μ.map Z) := by
    have h1 := (Measure.integrable_compProd_iff hGint.aestronglyMeasurable).1 hGint
    refine h1.2.mono hφ.aestronglyMeasurable (.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
    exact norm_integral_le_integral_norm _
  have hgint : Integrable (fun ω => ∫ y, G (Z ω, y) ∂κ (Z ω)) μ :=
    (integrable_map_measure hφ.aestronglyMeasurable hZ.aemeasurable).1 hφint
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hint (fun s _ _ => hgint.integrableOn) ?_
    (hφ.comp_measurable (comap_measurable Z)).aestronglyMeasurable).symm
  rintro _ ⟨B, hB, rfl⟩ -
  have h1 : ∫ ω in Z ⁻¹' B, G (Z ω, Y ω) ∂μ = ∫ p in B ×ˢ Set.univ, G p ∂(μ.map Z ⊗ₘ κ) := by
    rw [← h.map_eq, setIntegral_map (hB.prod MeasurableSet.univ) hG.aestronglyMeasurable
      h.aemeasurable]
    congr 2
    ext ω
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
  rw [h1, Measure.setIntegral_compProd hB MeasurableSet.univ hGint.integrableOn]
  simp only [Measure.restrict_univ]
  rw [setIntegral_map hB hφ.aestronglyMeasurable hZ.aemeasurable]



theorem natural_eq_comap_fin {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.MetrizableSpace E] [MeasurableSpace E] [BorelSpace E] (θ : ℕ → Ω → E)
    (hθ : ∀ n, StronglyMeasurable (θ n)) (n : ℕ) :
    Filtration.natural θ hθ n =
      MeasurableSpace.comap (fun ω (i : Fin (n + 1)) => θ i ω) inferInstance := by
  refine le_antisymm (iSup₂_le fun j hj => ?_) ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨(fun p : Fin (n + 1) → E => p ⟨j, Nat.lt_succ_of_le hj⟩) ⁻¹' t,
      measurable_pi_apply _ ht, rfl⟩
  · show MeasurableSpace.comap (fun ω (i : Fin (n + 1)) => θ i ω) MeasurableSpace.pi ≤ _
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_le fun i => ?_
    rw [MeasurableSpace.comap_comp]
    exact le_iSup₂_of_le (i : ℕ) (Nat.le_of_lt_succ i.2) le_rfl




theorem condExp_natural_comp_of_hasCondDistrib [IsFiniteMeasure μ] {E 𝒳 : Type*}
    [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace 𝒳] {κ : Kernel E 𝒳} [IsSFiniteKernel κ] {θ : ℕ → Ω → E} {X : ℕ → Ω → 𝒳}
    (hθ : ∀ n, StronglyMeasurable (θ n))
    (hlaw : ∀ n, HasCondDistrib (X n) (fun ω (i : Fin (n + 1)) => θ i ω)
      (κ.comap (fun p => p (Fin.last n)) (measurable_pi_apply _)) μ)
    {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G'] [CompleteSpace G']
    {g : E × 𝒳 → G'} (hg : StronglyMeasurable g) (n : ℕ)
    (hint : Integrable (fun ω => g (θ n ω, X n ω)) μ) :
    μ[fun ω => g (θ n ω, X n ω) | Filtration.natural θ hθ n] =ᵐ[μ]
      fun ω => ∫ y, g (θ n ω, y) ∂κ (θ n ω) := by
  rw [natural_eq_comap_fin]
  have hG : StronglyMeasurable fun p : (Fin (n + 1) → E) × 𝒳 => g (p.1 (Fin.last n), p.2) :=
    hg.comp_measurable
      (((measurable_pi_apply (Fin.last n)).comp measurable_fst).prodMk measurable_snd)
  exact condExp_comp_of_hasCondDistrib (hlaw n) (measurable_pi_iff.2 fun i => (hθ i).measurable)
    hG hint




theorem hasCondDistrib_of_condExp_indicator {Ω 𝒵 𝒴 : Type*} {m m₀ : MeasurableSpace Ω}
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒴] {μ : Measure Ω} {Z : Ω → 𝒵} {Y : Ω → 𝒴}
    {κ : Kernel 𝒵 𝒴} (hm : m ≤ m₀) [IsFiniteMeasure μ] [IsMarkovKernel κ]
    (hZ : Measurable[m] Z) (hY : Measurable Y)
    (h : ∀ A, MeasurableSet A →
      μ[(Y ⁻¹' A).indicator fun _ => (1 : ℝ) | m] =ᵐ[μ] fun ω => (κ (Z ω)).real A) :
    HasCondDistrib Y Z κ μ := by
  have hZ' : Measurable Z := hZ.mono hm le_rfl
  refine ⟨(hZ'.prodMk hY).aemeasurable, Measure.ext_prod fun {B A} hB hA => ?_⟩
  have hS : MeasurableSet[m] (Z ⁻¹' B) := hZ hB
  have hint : Integrable ((Y ⁻¹' A).indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const 1).indicator (hY hA)
  have h1 := setIntegral_condExp hm hint hS
  rw [setIntegral_congr_ae (hm _ hS) ((h A hA).mono fun ω hω _ => hω)] at h1
  have h2 : ∫ ω in Z ⁻¹' B, (Y ⁻¹' A).indicator (fun _ => (1 : ℝ)) ω ∂μ =
      (μ (Z ⁻¹' B ∩ Y ⁻¹' A)).toReal := by
    rw [integral_indicator_const _ (hY hA), smul_eq_mul, mul_one, Set.inter_comm,
      ← Measure.restrict_apply (hY hA)]
    rfl
  have h3 : ∫ ω in Z ⁻¹' B, (κ (Z ω)).real A ∂μ = (∫⁻ ω in Z ⁻¹' B, κ (Z ω) A ∂μ).toReal :=
    integral_toReal ((κ.measurable_coe hA).comp hZ').aemeasurable
      (ae_of_all _ fun ω => measure_lt_top _ _)
  have h4 : ∫⁻ ω in Z ⁻¹' B, κ (Z ω) A ∂μ ≠ ∞ := by
    refine ((lintegral_mono fun ω => prob_le_one).trans_lt ?_).ne
    rw [lintegral_one]
    exact measure_lt_top _ _
  rw [Measure.map_apply (hZ'.prodMk hY) (hB.prod hA), Measure.compProd_apply_prod hB hA,
    setLIntegral_map hB (κ.measurable_coe hA) hZ', Set.mk_preimage_prod]
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) h4).1 ?_
  rw [← h2, ← h3]
  exact h1.symm




theorem hasCondDistrib_history_of_condExp_indicator [IsFiniteMeasure μ] [IsMarkovKernel κ]
    {ℱ : Filtration ℕ m₀} {θ : ℕ → Ω → 𝒵} {X : ℕ → Ω → 𝒴} (hθ : ∀ n, Measurable[ℱ n] (θ n))
    (hX : ∀ n, Measurable (X n))
    (h : ∀ n A, MeasurableSet A →
      μ[(X n ⁻¹' A).indicator fun _ => (1 : ℝ) | ℱ n] =ᵐ[μ] fun ω => (κ (θ n ω)).real A)
    (n : ℕ) :
    HasCondDistrib (X n) (fun ω (i : Fin (n + 1)) => θ i ω)
      (κ.comap (fun p => p (Fin.last n)) (measurable_pi_apply _)) μ := by
  refine hasCondDistrib_of_condExp_indicator (ℱ.le n) ?_ (hX n) fun A hA => h n A hA
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap (fun ω (i : Fin (n + 1)) => θ i ω) MeasurableSpace.pi ≤ _
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  refine iSup_le fun i => ?_
  rw [MeasurableSpace.comap_comp]
  exact (hθ i).comap_le.trans (ℱ.mono (Nat.le_of_lt_succ i.2))

end CovarianceLoss.ExternalLimit
