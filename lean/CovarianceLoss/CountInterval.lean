import CovarianceLoss.UrnBoundary

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace CovarianceLoss.GaussianInterval.TruncatedUrn

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem finite_interval {X : Ω → ℝ} (hx : Measurable X) (hf : (range X).Finite)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    t ∈ equalTailed (μ.map X) α ↔
      α / 2 ≤ (μ.map X).real (Iic t) ∧ (μ.map X).real (Iio t) < 1 - α / 2 := by
  have hμ : IsProbabilityMeasure (μ.map X) := by
    refine ⟨?_⟩
    rw [Measure.map_apply hx MeasurableSet.univ, preimage_univ, measure_univ]
  have hp : 0 < α / 2 := by linarith [hα.1]
  have hp' : α / 2 < 1 := by linarith [hα.2]
  have hu : 1 - α / 2 < 1 := by linarith
  have hu' := sub_pos.mpr hp'
  rw [equalTailed, mem_Icc, lawQuantile_le_iff _ hp hp']
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro ht
    have he : ∃ d : ℝ, d < t ∧ ∀ ω, X ω < t → X ω ≤ d := by
      let s := range X ∩ Iio t
      by_cases hn : s.Nonempty
      · have hs : s.Finite := hf.inter_of_left _
        have hn' : hs.toFinset.Nonempty := by simpa using hn
        have hd : hs.toFinset.max' hn' ∈ s := hs.mem_toFinset.mp (Finset.max'_mem _ _)
        exact ⟨_, hd.2, fun ω hω ↦ Finset.le_max' _ _
          (hs.mem_toFinset.mpr ⟨mem_range_self ω, hω⟩)⟩
      exact ⟨t - 1, by linarith, fun ω hω ↦ (hn ⟨X ω, mem_range_self ω, hω⟩).elim⟩
    obtain ⟨d, hd, he⟩ := he
    have h1 := (lawQuantile_le_iff (μ.map X) hu' hu (c := d)).not.mp (not_le.mpr (hd.trans_le ht))
    refine lt_of_le_of_lt ?_ (lt_of_not_ge h1)
    rw [map_measureReal_apply hx measurableSet_Iio, map_measureReal_apply hx measurableSet_Iic]
    exact measureReal_mono (fun ω hω ↦ he ω hω)
  · intro ht
    by_contra! h
    have hq := (lawQuantile_le_iff (μ.map X) hu' hu).mp le_rfl
    exact ht.not_ge (hq.trans (measureReal_mono (Iic_subset_Iio.mpr h)))

theorem real_count_finset {J : Ω → ℕ} (hJ : Measurable J) (s : Finset ℕ) :
    μ.real {ω | J ω ∈ s} = ∑ j ∈ s, μ.real {ω | J ω = j} := by
  have he : {ω | J ω ∈ s} = ⋃ j ∈ s, {ω | J ω = j} := by ext; simp
  rw [he]
  refine measureReal_biUnion_finset ?_ (fun j _ ↦ hJ (measurableSet_singleton j))
  exact fun i _ j _ hij ↦ Set.disjoint_left.mpr fun ω hi hj ↦ hij (hi.symm.trans hj)

end CovarianceLoss.GaussianInterval.TruncatedUrn
