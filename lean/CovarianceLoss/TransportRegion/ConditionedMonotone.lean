import CovarianceLoss.TransportRegion.MonotonePairs
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Support



















open MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

variable {Ω H : Type*} {m m₁ m₂ m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] {U V V' V₁ V₂ : Ω → H}

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem inner_sub_sub_swap (a b c d : H) : ⟪a - c, b - d⟫ = ⟪c - a, d - b⟫ := by
  rw [← neg_sub c a, ← neg_sub d b, inner_neg_neg]

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in



theorem ae_inner_nonneg_condExp (hm : m ≤ m₀) (hV : MemLp V 2 μ) (hU : MemLp U 2 μ)
    (hUm : AEStronglyMeasurable[m] U μ) (hV' : V' =ᵐ[μ] μ[V | m]) (v u : H)
    (h : ∀ᵐ ω ∂μ, 0 ≤ ⟪V ω - v, U ω - u⟫) : ∀ᵐ ω ∂μ, 0 ≤ ⟪V' ω - v, U ω - u⟫ := by
  have hf : MemLp (fun ω ↦ V ω - v) 2 μ := hV.sub (memLp_const v)
  have hg : MemLp (fun ω ↦ U ω - u) 2 μ := hU.sub (memLp_const u)
  have hgm : AEStronglyMeasurable[m] (fun ω ↦ U ω - u) μ := hUm.sub aestronglyMeasurable_const
  have hfg : Integrable (fun ω ↦ innerSL ℝ (V ω - v) (U ω - u)) μ := by
    refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp _) (hg.toLp _)).congr ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω h₁ h₂
    rw [h₁, h₂]
    rfl
  have hpull := condExp_bilin_of_aestronglyMeasurable_right (innerSL ℝ) hgm hfg
    (hf.integrable (by norm_num))
  have hnn : 0 ≤ᵐ[μ] μ[fun ω ↦ innerSL ℝ (V ω - v) (U ω - u) | m] := condExp_nonneg h
  have hsub : μ[fun ω ↦ V ω - v | m] =ᵐ[μ] fun ω ↦ V' ω - v := by
    have h₁ := condExp_sub (hV.integrable (by norm_num)) (integrable_const v) m
    rw [condExp_const hm] at h₁
    filter_upwards [h₁, hV'] with ω h₁ h₂
    rw [h₂]
    exact h₁
  filter_upwards [hpull, hnn, hsub] with ω h₁ h₂ h₃
  rw [h₁, h₃] at h₂
  exact h₂

 
theorem inner_nonneg_of_condExp_support_aux (hm₁ : m₁ ≤ m₀) (hm₂ : m₂ ≤ m₀)
    (hVm : Measurable V) (hUm : Measurable U) (hV : MemLp V 2 μ) (hU : MemLp U 2 μ)
    (hU₁ : AEStronglyMeasurable[m₁] U μ) (hU₂ : AEStronglyMeasurable[m₂] U μ)
    (hmono : MonotonePairs (μ.map fun ω ↦ (V ω, U ω)).support) {z₁ z₂ : H × H}
    (hz₁ : z₁ ∈ (μ.map fun ω ↦ ((μ[V | m₁]) ω, U ω)).support)
    (hz₂ : z₂ ∈ (μ.map fun ω ↦ ((μ[V | m₂]) ω, U ω)).support) :
    0 ≤ ⟪z₁.1 - z₂.1, z₁.2 - z₂.2⟫ := by
  have hc₁ : Measurable (μ[V | m₁]) := (stronglyMeasurable_condExp.mono hm₁).measurable
  have hc₂ : Measurable (μ[V | m₂]) := (stronglyMeasurable_condExp.mono hm₂).measurable
  have hN : ∀ᵐ ω ∂μ, (V ω, U ω) ∈ (μ.map fun ω ↦ (V ω, U ω)).support :=
    ae_of_ae_map (hVm.prodMk hUm).aemeasurable Measure.support_mem_ae
  have h₀ : ∀ᵐ ω' ∂μ, ∀ᵐ ω ∂μ, 0 ≤ ⟪V ω - V ω', U ω - U ω'⟫ := by
    filter_upwards [hN] with ω' hω'
    filter_upwards [hN] with ω hω
    exact hmono _ hω _ hω'
  have h₁ : ∀ᵐ ω' ∂μ, ∀ᵐ ω ∂μ, 0 ≤ ⟪(μ[V | m₁]) ω - V ω', U ω - U ω'⟫ := by
    filter_upwards [h₀] with ω' hω'
    exact ae_inner_nonneg_condExp hm₁ hV hU hU₁ EventuallyEq.rfl _ _ hω'
  have hmeas : MeasurableSet
      {p : Ω × Ω | 0 ≤ ⟪(μ[V | m₁]) p.2 - V p.1, U p.2 - U p.1⟫} := by
    refine measurableSet_le measurable_const ?_
    exact ((hc₁.comp measurable_snd).sub (hVm.comp measurable_fst)).inner
      ((hUm.comp measurable_snd).sub (hUm.comp measurable_fst))
  have h₂ : ∀ᵐ ω ∂μ, ∀ᵐ ω' ∂μ, 0 ≤ ⟪(μ[V | m₁]) ω - V ω', U ω - U ω'⟫ :=
    (Measure.ae_ae_comm (p := fun ω' ω ↦ 0 ≤ ⟪(μ[V | m₁]) ω - V ω', U ω - U ω'⟫) hmeas).1 h₁
  have h₃ : ∀ᵐ ω ∂μ, ∀ᵐ ω' ∂μ, 0 ≤ ⟪(μ[V | m₁]) ω - (μ[V | m₂]) ω', U ω - U ω'⟫ := by
    filter_upwards [h₂] with ω hω
    have h := ae_inner_nonneg_condExp hm₂ hV hU hU₂ EventuallyEq.rfl ((μ[V | m₁]) ω) (U ω)
      (hω.mono fun ω' h ↦ by rwa [inner_sub_sub_swap] at h)
    filter_upwards [h] with ω' h
    rwa [inner_sub_sub_swap] at h
  by_contra hneg
  rw [not_le] at hneg
  have hf : Continuous fun pq : (H × H) × (H × H) ↦ ⟪pq.1.1 - pq.2.1, pq.1.2 - pq.2.2⟫ := by
    fun_prop
  have hopen : IsOpen {pq : (H × H) × (H × H) | ⟪pq.1.1 - pq.2.1, pq.1.2 - pq.2.2⟫ < 0} :=
    isOpen_lt hf continuous_const
  obtain ⟨B₁, B₂, hB₁, hB₂, hz₁B, hz₂B, hsub⟩ := isOpen_prod_iff.1 hopen z₁ z₂ hneg
  have hp₁ : 0 < μ ((fun ω ↦ ((μ[V | m₁]) ω, U ω)) ⁻¹' B₁) := by
    have h := (Measure.mem_support_iff_forall z₁).1 hz₁ B₁ (hB₁.mem_nhds hz₁B)
    rwa [Measure.map_apply (hc₁.prodMk hUm) hB₁.measurableSet] at h
  have hp₂ : 0 < μ ((fun ω ↦ ((μ[V | m₂]) ω, U ω)) ⁻¹' B₂) := by
    have h := (Measure.mem_support_iff_forall z₂).1 hz₂ B₂ (hB₂.mem_nhds hz₂B)
    rwa [Measure.map_apply (hc₂.prodMk hUm) hB₂.measurableSet] at h
  obtain ⟨ω, hω, hQ⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hp₁.ne' (ae_restrict_of_ae h₃)
  obtain ⟨ω', hω', hQ'⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hp₂.ne' (ae_restrict_of_ae hQ)
  have hlt : ⟪(μ[V | m₁]) ω - (μ[V | m₂]) ω', U ω - U ω'⟫ < 0 := hsub (Set.mk_mem_prod hω hω')
  linarith





theorem inner_nonneg_of_condExp_support (hm₁ : m₁ ≤ m₀) (hm₂ : m₂ ≤ m₀) (hV : MemLp V 2 μ)
    (hU : MemLp U 2 μ) (hU₁ : AEStronglyMeasurable[m₁] U μ)
    (hU₂ : AEStronglyMeasurable[m₂] U μ) (hV₁ : V₁ =ᵐ[μ] μ[V | m₁])
    (hV₂ : V₂ =ᵐ[μ] μ[V | m₂]) (hmono : MonotonePairs (μ.map fun ω ↦ (V ω, U ω)).support)
    {z₁ z₂ : H × H} (hz₁ : z₁ ∈ (μ.map fun ω ↦ (V₁ ω, U ω)).support)
    (hz₂ : z₂ ∈ (μ.map fun ω ↦ (V₂ ω, U ω)).support) :
    0 ≤ ⟪z₁.1 - z₂.1, z₁.2 - z₂.2⟫ := by
  obtain ⟨V₀, hV₀m, hV₀⟩ := hV.aestronglyMeasurable
  obtain ⟨U₀, hU₀m, hU₀⟩ := hU.aestronglyMeasurable
  have e₀ : (μ.map fun ω ↦ (V ω, U ω)) = μ.map fun ω ↦ (V₀ ω, U₀ ω) :=
    Measure.map_congr (by filter_upwards [hV₀, hU₀] with ω h₁ h₂ using by rw [h₁, h₂])
  have e₁ : (μ.map fun ω ↦ (V₁ ω, U ω)) = μ.map fun ω ↦ ((μ[V₀ | m₁]) ω, U₀ ω) :=
    Measure.map_congr (by
      filter_upwards [hV₁, condExp_congr_ae (m := m₁) hV₀, hU₀] with ω h₁ h₂ h₃
      rw [h₁, h₂, h₃])
  have e₂ : (μ.map fun ω ↦ (V₂ ω, U ω)) = μ.map fun ω ↦ ((μ[V₀ | m₂]) ω, U₀ ω) :=
    Measure.map_congr (by
      filter_upwards [hV₂, condExp_congr_ae (m := m₂) hV₀, hU₀] with ω h₁ h₂ h₃
      rw [h₁, h₂, h₃])
  rw [e₁] at hz₁
  rw [e₂] at hz₂
  rw [e₀] at hmono
  exact inner_nonneg_of_condExp_support_aux hm₁ hm₂ hV₀m.measurable hU₀m.measurable
    (hV.ae_eq hV₀) (hU.ae_eq hU₀) (hU₁.congr hU₀) (hU₂.congr hU₀) hmono hz₁ hz₂




theorem monotonePairs_iUnion_support {ι : Type*} (𝒢 : ι → MeasurableSpace Ω)
    (hle : ∀ i, 𝒢 i ≤ m₀) (hV : MemLp V 2 μ) (hU : MemLp U 2 μ)
    (hUm : ∀ i, AEStronglyMeasurable[𝒢 i] U μ) {W : ι → Ω → H}
    (hW : ∀ i, W i =ᵐ[μ] μ[V | 𝒢 i])
    (hmono : MonotonePairs (μ.map fun ω ↦ (V ω, U ω)).support) :
    MonotonePairs (⋃ i, (μ.map fun ω ↦ (W i ω, U ω)).support) := by
  intro z hz z' hz'
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hz
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hz'
  exact inner_nonneg_of_condExp_support (hle i) (hle j) hV hU (hUm i) (hUm j) (hW i) (hW j)
    hmono hi hj

end CovarianceLoss.TransportRegion
