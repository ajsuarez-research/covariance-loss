import CovarianceLoss.BoundedLipschitz
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace CovarianceLoss.GaussianInterval

variable {H : Type*} [MetricSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] [CompleteSpace H]

omit [CompleteSpace H] [SecondCountableTopology H] in
theorem lowerSemicontinuous_boundedLipschitz :
    LowerSemicontinuous fun p : ProbabilityMeasure H × ProbabilityMeasure H =>
      boundedLipschitz (p.1 : Measure H) (p.2 : Measure H) := by
  unfold boundedLipschitz
  refine lowerSemicontinuous_iSup fun f => lowerSemicontinuous_iSup fun hb =>
    lowerSemicontinuous_iSup fun hf => ?_
  let g := BoundedContinuousFunction.ofNormedAddCommGroup f hf.continuous 1
    (by simpa only [Real.norm_eq_abs] using hb)
  have h := ProbabilityMeasure.continuous_integral g
  exact (ENNReal.continuous_ofReal.comp
    ((h.comp continuous_fst).sub (h.comp continuous_snd)).abs).lowerSemicontinuous

theorem tight_projected_sequence {P : ℕ → ProbabilityMeasure H} {μ : ProbabilityMeasure H}
    (h : Tendsto P atTop (𝓝 μ)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set H, IsCompact K ∧ ∀ n, (P n : Measure H) Kᶜ ≤ ε := by
  have ht := isTightMeasureSet_of_isCompact_closure
    (h.isCompact_insert_range.closure_of_subset (subset_insert μ (range P)))
  obtain ⟨K, hk, hK⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht ε hε
  exact ⟨K, hk, fun n => hK _ ⟨_, mem_range_self n, rfl⟩⟩

theorem coupling_subseq_of_tendsto (Q : ℕ → ProbabilityMeasure (H × H))
    {P R : ℕ → ProbabilityMeasure H} {μ ν : ProbabilityMeasure H}
    (hp : Tendsto P atTop (𝓝 μ)) (hr : Tendsto R atTop (𝓝 ν))
    (h₁ : ∀ n, (Q n : Measure (H × H)).map Prod.fst = P n)
    (h₂ : ∀ n, (Q n : Measure (H × H)).map Prod.snd = R n) :
    ∃ (π : ProbabilityMeasure (H × H)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (Q ∘ φ) atTop (𝓝 π) ∧
      (π : Measure (H × H)).map Prod.fst = μ ∧ (π : Measure (H × H)).map Prod.snd = ν := by
  have hc : IsCompact (closure (range Q)) := by
    apply isCompact_closure_of_isTightMeasureSet
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    have he : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by simp)
    obtain ⟨K, hk, hK⟩ := tight_projected_sequence hp he
    obtain ⟨L, hl, hL⟩ := tight_projected_sequence hr he
    refine ⟨K ×ˢ L, hk.prod hl, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    rw [compl_prod_eq_union]
    refine (measure_union_le _ _).trans ?_
    rw [show Kᶜ ×ˢ (univ : Set H) = Prod.fst ⁻¹' Kᶜ by ext; simp,
      show (univ : Set H) ×ˢ Lᶜ = Prod.snd ⁻¹' Lᶜ by ext; simp,
      ← Measure.map_apply measurable_fst hk.measurableSet.compl,
      ← Measure.map_apply measurable_snd hl.measurableSet.compl, h₁, h₂]
    exact (add_le_add (hK n) (hL n)).trans_eq (ENNReal.add_halves _)
  obtain ⟨π, _, φ, hφ, ht⟩ := hc.tendsto_subseq fun n => subset_closure (mem_range_self n)
  refine ⟨π, φ, hφ, ht, ?_, ?_⟩
  · have hl := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht continuous_fst
    have he : (fun n => ((Q ∘ φ) n).map Prod.fst)
        = P ∘ φ := by
      funext n
      apply ProbabilityMeasure.toMeasure_injective
      exact h₁ (φ n)
    rw [he] at hl
    exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hl (hp.comp hφ.tendsto_atTop))
  · have hl := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht continuous_snd
    have he : (fun n => ((Q ∘ φ) n).map Prod.snd)
        = R ∘ φ := by
      funext n
      apply ProbabilityMeasure.toMeasure_injective
      exact h₂ (φ n)
    rw [he] at hl
    exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hl (hr.comp hφ.tendsto_atTop))

theorem lowerSemicontinuous_quadraticTransportSq :
    LowerSemicontinuous fun p : ProbabilityMeasure H × ProbabilityMeasure H =>
      quadraticTransportSq (p.1 : Measure H) (p.2 : Measure H) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro r
  apply IsSeqClosed.isClosed
  intro p a hp ha
  change quadraticTransportSq (a.1 : Measure H) (a.2 : Measure H) ≤ r
  by_contra! h
  obtain ⟨b, hr, hb⟩ := exists_between h
  have hx (n : ℕ) : quadraticTransportSq ((p n).1 : Measure H) ((p n).2 : Measure H) < b :=
    lt_of_le_of_lt (hp n) hr
  simp only [quadraticTransportSq, iInf_lt_iff] at hx
  choose π hi h₁ h₂ hc using hx
  let Q : ℕ → ProbabilityMeasure (H × H) := fun n => ⟨π n, hi n⟩
  obtain ⟨ρ, φ, _, ht, hμ, hν⟩ := coupling_subseq_of_tendsto Q
    (continuous_fst.continuousAt.tendsto.comp ha) (continuous_snd.continuousAt.tendsto.comp ha) h₁ h₂
  apply hb.not_ge
  refine iInf_le_of_le (ρ : Measure (H × H)) (iInf_le_of_le inferInstance
    (iInf_le_of_le hμ (iInf_le_of_le hν ?_)))
  have hlim := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := (ρ : Measure (H × H))) (μs := fun n => ((Q ∘ φ) n : Measure (H × H)))
    (f := fun z => dist z.1 z.2 ^ 2) (by fun_prop) (fun z => by positivity)
    fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht hG
  simp only [ENNReal.ofReal_pow dist_nonneg, ← edist_dist] at hlim
  exact hlim.trans (liminf_le_of_frequently_le' (Frequently.of_forall fun n => (hc (φ n)).le))

end CovarianceLoss.GaussianInterval
