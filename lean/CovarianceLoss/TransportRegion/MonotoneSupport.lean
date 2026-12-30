import Probability.Transport
import CovarianceLoss.TransportDef
import CovarianceLoss.TransportRegion.MonotonePairs
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Support
















open MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.TransportRegion

section Swap

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]





theorem exists_swapped_coupling {π : Measure (α × β)} [IsProbabilityMeasure π]
    {B₁ B₂ : Set (α × β)} (hm₁ : MeasurableSet B₁) (hm₂ : MeasurableSet B₂)
    (hdisj : Disjoint B₁ B₂) :
    ∃ σ : Measure (α × β), IsProbabilityMeasure σ ∧ σ.map Prod.fst = π.map Prod.fst ∧
      σ.map Prod.snd = π.map Prod.snd ∧ ∀ c : α × β → ℝ≥0∞, Measurable c →
        ∫⁻ z, c z ∂σ + (π B₂ * ∫⁻ z in B₁, c z ∂π + π B₁ * ∫⁻ z in B₂, c z ∂π) =
          ∫⁻ z, c z ∂π +
            (∫⁻ pq, c (pq.1.1, pq.2.2) ∂(π.restrict B₁).prod (π.restrict B₂) +
              ∫⁻ pq, c (pq.2.1, pq.1.2) ∂(π.restrict B₁).prod (π.restrict B₂)) := by
  obtain ⟨m₁, hm₁e⟩ : ∃ m, m = π B₁ := ⟨_, rfl⟩
  obtain ⟨m₂, hm₂e⟩ : ∃ m, m = π B₂ := ⟨_, rfl⟩
  have hs₁ : 1 - m₁ + m₁ = 1 := tsub_add_cancel_of_le (hm₁e ▸ prob_le_one)
  have hs₂ : 1 - m₂ + m₂ = 1 := tsub_add_cancel_of_le (hm₂e ▸ prob_le_one)
  obtain ⟨π₀, hπ₀⟩ : ∃ ν, ν = π.restrict (B₁ ∪ B₂)ᶜ := ⟨_, rfl⟩
  obtain ⟨π₁, hπ₁⟩ : ∃ ν, ν = π.restrict B₁ := ⟨_, rfl⟩
  obtain ⟨π₂, hπ₂⟩ : ∃ ν, ν = π.restrict B₂ := ⟨_, rfl⟩
  have fin₁ : IsFiniteMeasure π₁ := by
    rw [hπ₁]
    infer_instance
  have fin₂ : IsFiniteMeasure π₂ := by
    rw [hπ₂]
    infer_instance
  have hsplit : π₀ + π₁ + π₂ = π := by
    have h := Measure.restrict_add_restrict_compl (μ := π) (hm₁.union hm₂)
    rw [Measure.restrict_union hdisj hm₂, ← hπ₀, ← hπ₁, ← hπ₂] at h
    rw [add_assoc, add_comm]
    exact h
  have hu₁ : π₁ Set.univ = m₁ := by rw [hπ₁, Measure.restrict_apply_univ, hm₁e]
  have hu₂ : π₂ Set.univ = m₂ := by rw [hπ₂, Measure.restrict_apply_univ, hm₂e]
  rw [← hm₁e, ← hm₂e, ← hπ₁, ← hπ₂]
  obtain ⟨Q, hQ⟩ : ∃ ν, ν = π₁.prod π₂ := ⟨_, rfl⟩
  rw [← hQ]
  have hQfst : Q.map Prod.fst = m₂ • π₁ := by rw [hQ, Measure.map_fst_prod, hu₂]
  have hQsnd : Q.map Prod.snd = m₁ • π₂ := by rw [hQ, Measure.map_snd_prod, hu₁]
  have hf₁₂ : Measurable fun pq : (α × β) × (α × β) ↦ (pq.1.1, pq.2.2) := by fun_prop
  have hf₂₁ : Measurable fun pq : (α × β) × (α × β) ↦ (pq.2.1, pq.1.2) := by fun_prop
  obtain ⟨σ, hσ⟩ : ∃ σ : Measure (α × β), σ = π₀ + (1 - m₂) • π₁ + (1 - m₁) • π₂ +
      Q.map (fun pq : (α × β) × (α × β) ↦ (pq.1.1, pq.2.2)) +
      Q.map (fun pq : (α × β) × (α × β) ↦ (pq.2.1, pq.1.2)) := ⟨_, rfl⟩
  have e₁₁ : (Q.map fun pq : (α × β) × (α × β) ↦ (pq.1.1, pq.2.2)).map Prod.fst =
      m₂ • π₁.map Prod.fst := by
    rw [Measure.map_map measurable_fst hf₁₂]
    change Q.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst, hQfst,
      Measure.map_smul _ measurable_fst.aemeasurable]
  have e₁₂ : (Q.map fun pq : (α × β) × (α × β) ↦ (pq.1.1, pq.2.2)).map Prod.snd =
      m₁ • π₂.map Prod.snd := by
    rw [Measure.map_map measurable_snd hf₁₂]
    change Q.map (Prod.snd ∘ Prod.snd) = _
    rw [← Measure.map_map measurable_snd measurable_snd, hQsnd,
      Measure.map_smul _ measurable_snd.aemeasurable]
  have e₂₁ : (Q.map fun pq : (α × β) × (α × β) ↦ (pq.2.1, pq.1.2)).map Prod.fst =
      m₁ • π₂.map Prod.fst := by
    rw [Measure.map_map measurable_fst hf₂₁]
    change Q.map (Prod.fst ∘ Prod.snd) = _
    rw [← Measure.map_map measurable_fst measurable_snd, hQsnd,
      Measure.map_smul _ measurable_fst.aemeasurable]
  have e₂₂ : (Q.map fun pq : (α × β) × (α × β) ↦ (pq.2.1, pq.1.2)).map Prod.snd =
      m₂ • π₁.map Prod.snd := by
    rw [Measure.map_map measurable_snd hf₂₁]
    change Q.map (Prod.snd ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_snd measurable_fst, hQfst,
      Measure.map_smul _ measurable_snd.aemeasurable]
  have hσfst : σ.map Prod.fst = π.map Prod.fst := by
    rw [← hsplit, hσ]
    simp only [Measure.map_add _ _ measurable_fst,
      Measure.map_smul _ measurable_fst.aemeasurable, e₁₁, e₂₁]
    have h₁ : (1 - m₂) • π₁.map Prod.fst + m₂ • π₁.map Prod.fst = π₁.map Prod.fst := by
      rw [← add_smul, hs₂, one_smul]
    have h₂ : (1 - m₁) • π₂.map Prod.fst + m₁ • π₂.map Prod.fst = π₂.map Prod.fst := by
      rw [← add_smul, hs₁, one_smul]
    calc _ = π₀.map Prod.fst + ((1 - m₂) • π₁.map Prod.fst + m₂ • π₁.map Prod.fst) +
          ((1 - m₁) • π₂.map Prod.fst + m₁ • π₂.map Prod.fst) := by abel
      _ = _ := by rw [h₁, h₂]
  have hσsnd : σ.map Prod.snd = π.map Prod.snd := by
    rw [← hsplit, hσ]
    simp only [Measure.map_add _ _ measurable_snd,
      Measure.map_smul _ measurable_snd.aemeasurable, e₁₂, e₂₂]
    have h₁ : (1 - m₂) • π₁.map Prod.snd + m₂ • π₁.map Prod.snd = π₁.map Prod.snd := by
      rw [← add_smul, hs₂, one_smul]
    have h₂ : (1 - m₁) • π₂.map Prod.snd + m₁ • π₂.map Prod.snd = π₂.map Prod.snd := by
      rw [← add_smul, hs₁, one_smul]
    calc _ = π₀.map Prod.snd + ((1 - m₂) • π₁.map Prod.snd + m₂ • π₁.map Prod.snd) +
          ((1 - m₁) • π₂.map Prod.snd + m₁ • π₂.map Prod.snd) := by abel
      _ = _ := by rw [h₁, h₂]
  have hσprob : IsProbabilityMeasure σ := by
    refine ⟨?_⟩
    have h := congrArg (fun ν : Measure α ↦ ν Set.univ) hσfst
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
      measure_univ] using h
  refine ⟨σ, hσprob, hσfst, hσsnd, fun c hc ↦ ?_⟩
  have hI : ∫⁻ z, c z ∂π = ∫⁻ z, c z ∂π₀ + ∫⁻ z, c z ∂π₁ + ∫⁻ z, c z ∂π₂ := by
    conv_lhs => rw [← hsplit]
    rw [lintegral_add_measure, lintegral_add_measure]
  have hσc : ∫⁻ z, c z ∂σ = ∫⁻ z, c z ∂π₀ + (1 - m₂) * ∫⁻ z, c z ∂π₁ +
      (1 - m₁) * ∫⁻ z, c z ∂π₂ + ∫⁻ pq, c (pq.1.1, pq.2.2) ∂Q +
      ∫⁻ pq, c (pq.2.1, pq.1.2) ∂Q := by
    rw [hσ]
    simp only [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul,
      lintegral_map hc hf₁₂, lintegral_map hc hf₂₁]
  have h₁ : (1 - m₂) * ∫⁻ z, c z ∂π₁ + m₂ * ∫⁻ z, c z ∂π₁ = ∫⁻ z, c z ∂π₁ := by
    rw [← add_mul, hs₂, one_mul]
  have h₂ : (1 - m₁) * ∫⁻ z, c z ∂π₂ + m₁ * ∫⁻ z, c z ∂π₂ = ∫⁻ z, c z ∂π₂ := by
    rw [← add_mul, hs₁, one_mul]
  rw [hσc, hI]
  calc _ = ∫⁻ z, c z ∂π₀ + ((1 - m₂) * ∫⁻ z, c z ∂π₁ + m₂ * ∫⁻ z, c z ∂π₁) +
        ((1 - m₁) * ∫⁻ z, c z ∂π₂ + m₁ * ∫⁻ z, c z ∂π₂) +
        (∫⁻ pq, c (pq.1.1, pq.2.2) ∂Q + ∫⁻ pq, c (pq.2.1, pq.1.2) ∂Q) := by ring
    _ = _ := by rw [h₁, h₂]

end Swap

section Optimal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]



theorem swap_cost_identity (a b c d : H) :
    ‖a - d‖ ^ 2 + ‖c - b‖ ^ 2 = ‖a - b‖ ^ 2 + ‖c - d‖ ^ 2 + 2 * ⟪a - c, b - d⟫ := by
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real, inner_sub_left,
    inner_sub_right, inner_sub_right]
  ring

omit [InnerProductSpace ℝ H] in
theorem edist_sq_eq_ofReal (x y : H) : edist x y ^ 2 = ENNReal.ofReal (‖x - y‖ ^ 2) := by
  exact Agreement.Probability.edist_sq_eq_ofReal x y

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]




theorem monotonePairs_support_of_optimal {π : Measure (H × H)} [IsProbabilityMeasure π]
    (hfin : (∫⁻ z, edist z.1 z.2 ^ 2 ∂π) ≠ ∞)
    (hopt : (∫⁻ z, edist z.1 z.2 ^ 2 ∂π) ≤
      quadraticTransportSq (π.map Prod.fst) (π.map Prod.snd)) :
    MonotonePairs π.support := by
  intro z₁ hz₁ z₂ hz₂
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ, 0 < η ∧ ⟪z₁.1 - z₂.1, z₁.2 - z₂.2⟫ < -η :=
    ⟨-⟪z₁.1 - z₂.1, z₁.2 - z₂.2⟫ / 2, by linarith, by linarith⟩
  have hf : Continuous fun pq : (H × H) × (H × H) ↦ ⟪pq.1.1 - pq.2.1, pq.1.2 - pq.2.2⟫ := by
    fun_prop
  have hopen : IsOpen {pq : (H × H) × (H × H) | ⟪pq.1.1 - pq.2.1, pq.1.2 - pq.2.2⟫ < -η} :=
    isOpen_lt hf continuous_const
  obtain ⟨B₁, B₂, hB₁, hB₂, hz₁B, hz₂B, hsub⟩ := isOpen_prod_iff.1 hopen z₁ z₂ hη
  have hm₁ : MeasurableSet B₁ := hB₁.measurableSet
  have hm₂ : MeasurableSet B₂ := hB₂.measurableSet
  have hpos₁ : 0 < π B₁ := (Measure.mem_support_iff_forall z₁).1 hz₁ B₁ (hB₁.mem_nhds hz₁B)
  have hpos₂ : 0 < π B₂ := (Measure.mem_support_iff_forall z₂).1 hz₂ B₂ (hB₂.mem_nhds hz₂B)
  have hdisj : Disjoint B₁ B₂ := by
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    have h : ⟪p.1 - p.1, p.2 - p.2⟫ < -η := hsub (Set.mk_mem_prod hp₁ hp₂)
    rw [sub_self, inner_zero_left] at h
    linarith
  have hc : Measurable fun z : H × H ↦ edist z.1 z.2 ^ 2 :=
    (measurable_fst.edist measurable_snd).pow_const 2
  obtain ⟨σ, hσprob, hσfst, hσsnd, hσc⟩ := exists_swapped_coupling (π := π) hm₁ hm₂ hdisj
  have hex := hσc _ hc
  obtain ⟨Q, hQ⟩ : ∃ ν, ν = (π.restrict B₁).prod (π.restrict B₂) := ⟨_, rfl⟩
  rw [← hQ] at hex
  have hQu : Q Set.univ = π B₁ * π B₂ := by
    rw [hQ, ← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
      Measure.restrict_apply_univ]
  have hae : ∀ᵐ pq ∂Q, pq ∈ B₁ ×ˢ B₂ := by
    rw [hQ, Measure.prod_restrict]
    exact ae_restrict_mem (hm₁.prod hm₂)
  have hK₁ : (∫⁻ pq, edist pq.1.1 pq.1.2 ^ 2 ∂Q) = π B₂ * ∫⁻ z in B₁, edist z.1 z.2 ^ 2 ∂π := by
    have h := lintegral_map (μ := Q) hc measurable_fst
    rw [hQ, Measure.map_fst_prod, lintegral_smul_measure, Measure.restrict_apply_univ,
      smul_eq_mul, ← hQ] at h
    exact h.symm
  have hK₂ : (∫⁻ pq, edist pq.2.1 pq.2.2 ^ 2 ∂Q) = π B₁ * ∫⁻ z in B₂, edist z.1 z.2 ^ 2 ∂π := by
    have h := lintegral_map (μ := Q) hc measurable_snd
    rw [hQ, Measure.map_snd_prod, lintegral_smul_measure, Measure.restrict_apply_univ,
      smul_eq_mul, ← hQ] at h
    exact h.symm
  have hpoint : ∀ᵐ pq ∂Q, edist pq.1.1 pq.2.2 ^ 2 + edist pq.2.1 pq.1.2 ^ 2 +
      ENNReal.ofReal (2 * η) ≤ edist pq.1.1 pq.1.2 ^ 2 + edist pq.2.1 pq.2.2 ^ 2 := by
    filter_upwards [hae] with pq hpq
    have h : ⟪pq.1.1 - pq.2.1, pq.1.2 - pq.2.2⟫ < -η := hsub hpq
    have hid := swap_cost_identity pq.1.1 pq.1.2 pq.2.1 pq.2.2
    rw [edist_sq_eq_ofReal, edist_sq_eq_ofReal, edist_sq_eq_ofReal, edist_sq_eq_ofReal,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hm₁₂ : Measurable fun pq : (H × H) × (H × H) ↦ edist pq.1.1 pq.2.2 ^ 2 :=
    (measurable_fst.fst.edist measurable_snd.snd).pow_const 2
  have hm₂₁ : Measurable fun pq : (H × H) × (H × H) ↦ edist pq.2.1 pq.1.2 ^ 2 :=
    (measurable_snd.fst.edist measurable_fst.snd).pow_const 2
  have hm₁₁ : Measurable fun pq : (H × H) × (H × H) ↦ edist pq.1.1 pq.1.2 ^ 2 :=
    (measurable_fst.fst.edist measurable_fst.snd).pow_const 2
  have hint := lintegral_mono_ae hpoint
  rw [lintegral_add_right _ measurable_const, lintegral_add_left hm₁₂, lintegral_const,
    lintegral_add_left hm₁₁, hK₁, hK₂, hQu] at hint
  have hI₁ : π B₂ * ∫⁻ z in B₁, edist z.1 z.2 ^ 2 ∂π ≠ ∞ :=
    ENNReal.mul_ne_top (measure_ne_top _ _)
      ((lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hfin.lt_top).ne
  have hI₂ : π B₁ * ∫⁻ z in B₂, edist z.1 z.2 ^ 2 ∂π ≠ ∞ :=
    ENNReal.mul_ne_top (measure_ne_top _ _)
      ((lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hfin.lt_top).ne
  have hK : π B₂ * ∫⁻ z in B₁, edist z.1 z.2 ^ 2 ∂π +
      π B₁ * ∫⁻ z in B₂, edist z.1 z.2 ^ 2 ∂π ≠ ∞ := ENNReal.add_ne_top.2 ⟨hI₁, hI₂⟩
  have hδ : ENNReal.ofReal (2 * η) * (π B₁ * π B₂) ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.2 (by linarith)).ne' (mul_ne_zero hpos₁.ne' hpos₂.ne')
  have hstep : (∫⁻ z, edist z.1 z.2 ^ 2 ∂σ) + ENNReal.ofReal (2 * η) * (π B₁ * π B₂) ≤
      ∫⁻ z, edist z.1 z.2 ^ 2 ∂π := by
    rw [← ENNReal.add_le_add_iff_right hK]
    calc _ = (∫⁻ z, edist z.1 z.2 ^ 2 ∂σ) + (π B₂ * ∫⁻ z in B₁, edist z.1 z.2 ^ 2 ∂π +
          π B₁ * ∫⁻ z in B₂, edist z.1 z.2 ^ 2 ∂π) +
          ENNReal.ofReal (2 * η) * (π B₁ * π B₂) := by ring
      _ = (∫⁻ z, edist z.1 z.2 ^ 2 ∂π) + ((∫⁻ pq, edist pq.1.1 pq.2.2 ^ 2 ∂Q) +
          (∫⁻ pq, edist pq.2.1 pq.1.2 ^ 2 ∂Q) +
          ENNReal.ofReal (2 * η) * (π B₁ * π B₂)) := by rw [hex, add_assoc]
      _ ≤ _ := by gcongr
  have hσfin : (∫⁻ z, edist z.1 z.2 ^ 2 ∂σ) ≠ ∞ :=
    ((le_self_add.trans hstep).trans_lt hfin.lt_top).ne
  have hlt : (∫⁻ z, edist z.1 z.2 ^ 2 ∂σ) < ∫⁻ z, edist z.1 z.2 ^ 2 ∂π :=
    (ENNReal.lt_add_right hσfin hδ).trans_le hstep
  have hle : quadraticTransportSq (π.map Prod.fst) (π.map Prod.snd) ≤
      ∫⁻ z, edist z.1 z.2 ^ 2 ∂σ :=
    iInf_le_of_le σ <| iInf_le_of_le hσprob <| iInf_le_of_le hσfst <| iInf_le_of_le hσsnd le_rfl
  exact absurd (hopt.trans hle) (not_le.2 hlt)

end Optimal

end CovarianceLoss.TransportRegion
