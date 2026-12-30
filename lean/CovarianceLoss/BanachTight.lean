import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov

open ProbabilityTheory MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace CovarianceLoss.HilbertCoupling.QuantileProcess

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [CompleteSpace E] [SecondCountableTopology E] in
theorem dual_limit {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (h : Tendsto μ atTop (𝓝 ν)) (L : StrongDual ℝ E) :
    Tendsto (fun i ↦ charFunDual (μ i : Measure E) L) atTop
      (𝓝 (charFunDual (ν : Measure E) L)) := by
  have hc := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h L.continuous
  have he := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hc 1
  simpa only [charFunDual_eq_charFun_map_one, ProbabilityMeasure.toMeasure_map] using he

theorem limit_of_tight_dual {μ : ℕ → ProbabilityMeasure E} {ν : ProbabilityMeasure E}
    (ht : IsTightMeasureSet (range (fun i ↦ (μ i : Measure E))))
    (h : ∀ L : StrongDual ℝ E, Tendsto (fun i ↦ charFunDual (μ i : Measure E) L) atTop
      (𝓝 (charFunDual (ν : Measure E) L))) : Tendsto μ atTop (𝓝 ν) := by
  have hc : IsCompact (closure (range μ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply ht.subset
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact mem_range_self i
  refine tendsto_of_subseq_tendsto fun n hn ↦ ?_
  obtain ⟨ρ, _, k, hk, hρ⟩ := hc.tendsto_subseq (x := μ ∘ n)
    (fun i ↦ subset_closure (mem_range_self (n i)))
  have he : ρ = ν := by
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.ext_of_charFunDual
    exact funext fun L ↦ tendsto_nhds_unique (dual_limit hρ L)
      ((h L).comp (hn.comp hk.tendsto_atTop))
  exact ⟨k, by rw [← he]; exact hρ⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {X Y : ℕ → Ω → E} {U V : Ω' → E}

omit [NormedSpace ℝ E] in
theorem tight_marginal (h : TendstoInDistribution X atTop U (fun _ ↦ P) Q) :
    IsTightMeasureSet (range (fun i ↦ P.map (X i))) := by
  have hc := h.tendsto.isCompact_insert_range
  have hc' : IsCompact (closure (range fun i ↦ (P.map (X i)).toProbabilityMeasure)) :=
    hc.closure_of_subset (subset_insert _ _)
  refine (isTightMeasureSet_of_isCompact_closure hc').subset ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨(P.map (X i)).toProbabilityMeasure, ⟨i, rfl⟩, rfl⟩

omit [NormedSpace ℝ E] in
theorem tight_difference (hx : TendstoInDistribution X atTop U (fun _ ↦ P) Q)
    (hy : TendstoInDistribution Y atTop V (fun _ ↦ P) Q) :
    IsTightMeasureSet (range fun i ↦ P.map (X i - Y i)) := by
  let Z := fun i ω ↦ (X i ω, Y i ω)
  have hm (i : ℕ) : AEMeasurable (Z i) P :=
    (hx.forall_aemeasurable i).prodMk (hy.forall_aemeasurable i)
  have ht : IsTightMeasureSet (range fun i ↦ P.map (Z i)) := by
    apply IsTightMeasureSet.prodMk
    · apply (tight_marginal hx).subset
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (Measure.fst_map_prodMk₀ (hx.forall_aemeasurable i)
        (hy.forall_aemeasurable i)).symm⟩
    · apply (tight_marginal hy).subset
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (Measure.snd_map_prodMk₀ (hx.forall_aemeasurable i)
        (hy.forall_aemeasurable i)).symm⟩
  have hs : Continuous (fun p : E × E ↦ p.1 - p.2) := by fun_prop
  apply (ht.map hs).subset
  rintro _ ⟨i, rfl⟩
  exact ⟨_, mem_range_self i, AEMeasurable.map_map_of_aemeasurable hs.aemeasurable (hm i)⟩

end CovarianceLoss.HilbertCoupling.QuantileProcess
