import CovarianceLoss.ProjectionTightness
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

open MeasureTheory Filter Topology InnerProductSpace Set
open scoped RealInnerProductSpace

namespace CovarianceLoss.HilbertCoupling

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {μ : ℕ → ProbabilityMeasure H} {ν : H → ProbabilityMeasure ℝ}

theorem eq_of_inner_laws {P Q : ProbabilityMeasure H}
    (h : ∀ u : H, P.map (fun x ↦ ⟪u, x⟫) = Q.map (fun x ↦ ⟪u, x⟫)) : P = Q := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_charFun
  funext u
  have he (R : ProbabilityMeasure H) :
      charFun (R : Measure H) u = charFun (R.map (fun x ↦ ⟪u, x⟫) : Measure ℝ) 1 := by
    have hx := charFun_map_eq_charFun_map_inner_one
      (μ := (R : Measure H)) measurable_id.aemeasurable u
    rw [Measure.map_id] at hx
    simpa only [ProbabilityMeasure.toMeasure_map, id_eq, real_inner_comm u] using hx
  rw [he P, he Q, h u]

omit [CompleteSpace H] [SecondCountableTopology H] in
theorem inner_laws_of_subseq {m : ℕ → ℕ} {P : ProbabilityMeasure H}
    (h : ∀ u : H, Tendsto (fun i ↦ (μ i).map (fun x ↦ ⟪u, x⟫)) atTop (𝓝 (ν u)))
    (hm : Tendsto m atTop atTop) (hp : Tendsto (μ ∘ m) atTop (𝓝 P)) :
    ∀ u : H, P.map (fun x ↦ ⟪u, x⟫) = ν u := by
  intro u
  have hv := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp
    (show Continuous (fun x : H ↦ ⟪u, x⟫) by fun_prop)
  exact tendsto_nhds_unique hv ((h u).comp hm)

theorem limit_of_tight_inner_laws
    (ht : IsTightMeasureSet (range (fun i ↦ (μ i : Measure H))))
    (h : ∀ u : H, Tendsto (fun i ↦ (μ i).map (fun x ↦ ⟪u, x⟫)) atTop (𝓝 (ν u))) :
    ∃ P : ProbabilityMeasure H, (∀ u : H, P.map (fun x ↦ ⟪u, x⟫) = ν u) ∧
      Tendsto μ atTop (𝓝 P) := by
  have hc : IsCompact (closure (range μ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply ht.subset
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact mem_range_self i
  have hx (i : ℕ) := subset_closure (mem_range_self (f := μ) i)
  obtain ⟨P, _, m, hm, hp⟩ := hc.tendsto_subseq hx
  have hP := inner_laws_of_subseq h hm.tendsto_atTop hp
  refine ⟨P, hP, tendsto_of_subseq_tendsto fun n hn ↦ ?_⟩
  obtain ⟨Q, _, k, hk, hq⟩ := hc.tendsto_subseq (x := μ ∘ n) (fun i ↦ hx (n i))
  have hQ := inner_laws_of_subseq h (hn.comp hk.tendsto_atTop) hq
  have he : Q = P := eq_of_inner_laws fun u ↦ (hQ u).trans (hP u).symm
  exact ⟨k, by rw [← he]; exact hq⟩

end CovarianceLoss.HilbertCoupling
