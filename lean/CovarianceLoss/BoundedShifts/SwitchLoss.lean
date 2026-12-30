import CovarianceLoss.BoundedShifts.SwitchCoverage
import CovarianceLoss.ClippedLoss










namespace CovarianceLoss.BoundedShifts

open CovarianceLoss.GaussianInterval
open CovarianceLoss.GaussianInterval.HarmonicRule (polyaRule abs_le_one_of_sq_eq_one)
open CovarianceLoss.GaussianInterval.Clipped (clippedNormal clipped_loss integrable_clip_sq clip
  lipschitz_clip)
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} {g : E → ℝ} (Q₀ : Measure E) [IsProbabilityMeasure Q₀] (ha : 0 < a)
  {P : Measure E} [IsProbabilityMeasure P] [NullSingletonClass P]

section Event

variable (hg : Measurable g) (hg1 : ∀ z, g z ^ 2 = 1) (hP : ∫ z, g z ∂P = 0)

include hg hg1 hP

 
theorem tendsto_measure_centred (ρ : ℝ) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P)
      {ω | samplePrefix n ω ∈ centred Q₀ ha g ρ n}) atTop (𝓝 (gaussianReal 0 1 (Icc (-ρ) ρ))) := by
  refine (DistinctLimits.sampling_tilt (P := P) Q₀ ha (polyaRule Q₀ ha) (fun _ _ _ => rfl) hg hg1
    hP 0 (-ρ) ρ).congr fun n => ?_
  rw [measure_samplePrefix P (measurableSet_centred Q₀ ha hg ρ n)]
  simp only [localTilt_zero]
  congr 1
  ext x
  rw [mem_ofPred_eq, hP, (polyaRule Q₀ ha).integral_terminalLaw ha hg (abs_le_one_of_sq_eq_one hg1),
    zero_sub, mul_neg, mem_Icc, neg_le_neg_iff, neg_le, and_comm]
  exact abs_le.symm

end Event

variable [MeasurableEq E] {A : HarmonicRule E a}
  (hA : ∀ n (x : Fin n → E), Function.Injective x →
    A.opinion n x = (polyaRule Q₀ ha).opinion n x)
  (hg : Measurable g) (hg1 : ∀ z, g z ^ 2 = 1)

include hg hg1 in


theorem tendsto_futureLoss_switch {G : ∀ n, Set (Fin n → E)} (hG : ∀ n, MeasurableSet (G n))
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hi : Integrable (fun z => z ^ 2) ν)
    (hW : Tendsto (fun p : Σ n, Fin n → E =>
      wassersteinTwo (centredErrorLaw (A.terminalLaw g) p.1 p.2) ν)
        (distinctHistories (A.predictiveMean g)) (𝓝 0)) :
    Tendsto (fun p : Σ n, Fin n → E =>
      (switchRule A (polyaRule Q₀ ha) hA hG).futureLoss g p.1 p.2 -
        (G p.1).indicator (fun _ => 1 - ∫ z, z ^ 2 ∂ν) p.2)
      (distinctHistories ((switchRule A (polyaRule Q₀ ha) hA hG).predictiveMean g)) (𝓝 0) := by
  classical
  set S := switchRule A (polyaRule Q₀ ha) hA hG
  have h0 : ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop)] at h
    simpa using h
  have h1 := (S.tendsto_futureLoss_of_wassersteinTwo ha hg hg1 hi
    ((tendsto_length _).mono_left inf_le_left) ((tendsto_statistic _).mono_left inf_le_left)
      (tendsto_wassersteinTwo_switch_active Q₀ ha hA hG hg hg1 hW)).sub_const (1 - ∫ z, z ^ 2 ∂ν)
  have h2 := S.tendsto_futureLoss_of_wassersteinTwo ha hg hg1
    (memLp_id_gaussianReal 2).integrable_sq
    ((tendsto_length _).mono_left inf_le_left) ((tendsto_statistic _).mono_left inf_le_left)
      (tendsto_wassersteinTwo_switch_inactive Q₀ ha hA hG hg hg1)
  rw [sub_self] at h1
  rw [h0, sub_self] at h2
  refine (h1.if h2).congr fun p => ?_
  by_cases hp : p.2 ∈ G p.1
  · rw [ite_eq_left hp, indicator_of_mem hp]
  · rw [ite_eq_right hp, indicator_of_notMem hp, sub_zero]

variable (hP : ∫ z, g z ∂P = 0)

include hg1 hP




theorem tendsto_measure_futureLoss_switch {c : ℝ} (hc : 0 ≤ c) (ρ : ℝ)
    (hW : Tendsto (fun p : Σ n, Fin n → E =>
      wassersteinTwo (centredErrorLaw (A.terminalLaw g) p.1 p.2) (clippedNormal c))
        (distinctHistories (A.predictiveMean g)) (𝓝 0))
    {t : ℝ} (ht : t ∈ Ioo 0 (∫ z, max (z ^ 2 - c ^ 2) 0 ∂gaussianReal 0 1)) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => P) {ω | t ≤
      (switchRule A (polyaRule Q₀ ha) hA (measurableSet_centred Q₀ ha hg ρ)).futureLoss g n
        (samplePrefix n ω)}) atTop (𝓝 (gaussianReal 0 1 (Icc (-ρ) ρ))) := by
  have hi : Integrable (fun z => z ^ 2) (clippedNormal c : Measure ℝ) := by
    rw [clippedNormal, ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure,
      integrable_map_measure (by fun_prop) (lipschitz_clip c).continuous.measurable.aemeasurable]
    exact integrable_clip_sq hc
  have h1 := tendsto_futureLoss_switch Q₀ ha hA hg hg1 (measurableSet_centred Q₀ ha hg ρ) hi hW
  rw [(clipped_loss hc).1] at h1
  set ℓ := ∫ z, max (z ^ 2 - c ^ 2) 0 ∂gaussianReal 0 1
  set S := switchRule A (polyaRule Q₀ ha) hA (measurableSet_centred Q₀ ha hg ρ)
  set μ := Measure.infinitePi fun _ : ℕ => P
  have h2 : Tendsto (fun p : Σ n, Fin n → E => ENNReal.ofReal |S.futureLoss g p.1 p.2 -
      (centred Q₀ ha g ρ p.1).indicator (fun _ => ℓ) p.2|)
      (distinctHistories (S.predictiveMean g)) (𝓝 0) := by
    simpa only [abs_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h1.abs
  have hδ : 0 < min t (ℓ - t) := lt_min ht.1 (sub_pos.2 ht.2)
  have h3 := DistinctLimits.iid_transfer (P := P) Q₀ ha S
    (switchRule_opinion_eq_polyaRule Q₀ ha hA _) hg hg1 hP
      (X := fun n x => ENNReal.ofReal |S.futureLoss g n x -
        (centred Q₀ ha g ρ n).indicator (fun _ => ℓ) x|) h2 _ (ENNReal.ofReal_pos.2 hδ)
  have h4 := tendsto_measure_centred (P := P) Q₀ ha hg hg1 hP ρ
  have h5 := ENNReal.Tendsto.sub h4 h3 (Or.inr ENNReal.zero_ne_top)
  have h6 := h4.add h3
  rw [tsub_zero] at h5
  rw [add_zero] at h6
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h5 h6 (fun n => tsub_le_iff_right.2 ?_)
    fun n => ?_
  · refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_contra h7
    rw [mem_union, not_or] at h7
    obtain ⟨h8, h9⟩ := h7
    rw [mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (abs_nonneg _), not_le,
      indicator_of_mem (show samplePrefix n ω ∈ centred Q₀ ha g ρ n from hω)] at h9
    have h10 := (abs_lt.1 (h9.trans_le (min_le_right _ _))).1
    exact h8 (show t ≤ _ by linarith)
  · refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_contra h7
    rw [mem_union, not_or] at h7
    obtain ⟨h8, h9⟩ := h7
    rw [mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (abs_nonneg _), not_le,
      indicator_of_notMem (show samplePrefix n ω ∉ centred Q₀ ha g ρ n from h8), sub_zero] at h9
    have h10 := (abs_lt.1 (h9.trans_le (min_le_left _ _))).2
    exact absurd (show t ≤ _ from hω) (not_le.2 h10)

 
theorem not_converges_futureLoss_switch {c ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 < ρ)
    (hW : Tendsto (fun p : Σ n, Fin n → E =>
      wassersteinTwo (centredErrorLaw (A.terminalLaw g) p.1 p.2) (clippedNormal c))
        (distinctHistories (A.predictiveMean g)) (𝓝 0)) :
    ¬ConvergesInProbability P ((switchRule A (polyaRule Q₀ ha) hA
      (measurableSet_centred Q₀ ha hg ρ)).futureLoss g) 0 := by
  intro h
  obtain ⟨t, ht0, ht⟩ := exists_between (clipped_loss hc).2
  have h1 := tendsto_measure_futureLoss_switch (P := P) Q₀ ha hA hg hg1 hP hc ρ hW ⟨ht0, ht⟩
  have h2 := h (ENNReal.ofReal t) (ENNReal.ofReal_pos.2 ht0)
  have h3 := le_of_tendsto_of_tendsto' h1 h2 fun n => measure_mono fun ω hω =>
    ENNReal.ofReal_le_ofReal ((show t ≤ _ from hω).trans
      ((sub_zero _).symm.le.trans (le_abs_self _)))
  exact absurd (h3.trans_lt' ((gaussianReal_Ioo_pos 0 one_ne_zero (neg_lt_self hρ)).trans_le
    (measure_mono Ioo_subset_Icc_self))) (lt_irrefl _)

end CovarianceLoss.BoundedShifts
