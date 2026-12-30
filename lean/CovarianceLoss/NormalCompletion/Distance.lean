import CovarianceLoss.GaussianInterval.QuantileSpace
import CovarianceLoss.NormalCompletion.Completion
import CovarianceLoss.TransportWeak








namespace CovarianceLoss.NormalCompletion

open MeasureTheory ProbabilityTheory Filter Set
open CovarianceLoss.GaussianInterval
open scoped ENNReal NNReal Topology

 
noncomputable def completableDist (ν : Measure ℝ) : ℝ≥0∞ :=
  ⨅ ν' ∈ completable, wassersteinTwo ν (ν' : Measure ℝ)

theorem completableDist_le {ν' : ProbabilityMeasure ℝ} (h : ν' ∈ completable) (ν : Measure ℝ) :
    completableDist ν ≤ wassersteinTwo ν (ν' : Measure ℝ) := iInf₂_le ν' h

 
theorem completableDist_le_add (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] :
    completableDist ν₁ ≤ wassersteinTwo ν₁ ν₂ + completableDist ν₂ := by
  unfold completableDist
  simp only [ENNReal.add_iInf]
  exact le_iInf₂ fun ν' h => (iInf₂_le ν' h).trans (wassersteinTwo_triangle ν₁ ν₂ ν')

 
theorem completableDist_eq_zero_of_mem {ν : ProbabilityMeasure ℝ} (h : ν ∈ completable) :
    completableDist (ν : Measure ℝ) = 0 := by
  have h1 := completableDist_le h (ν : Measure ℝ)
  rw [wassersteinTwo_eq_eLpNorm] at h1
  simpa using h1

 
theorem mem_completable_of_completableDist_eq_zero {ν : ProbabilityMeasure ℝ}
    (h : completableDist (ν : Measure ℝ) = 0) : ν ∈ completable := by
  have h1 (k : ℕ) : ∃ ν' ∈ completable,
      wassersteinTwo (ν : Measure ℝ) ((ν' : ProbabilityMeasure ℝ) : Measure ℝ) <
        ((k : ℝ≥0∞) + 1)⁻¹ := by
    have h2 : completableDist (ν : Measure ℝ) < ((k : ℝ≥0∞) + 1)⁻¹ := by
      rw [h]
      exact ENNReal.inv_pos.2 (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩)
    simpa only [completableDist, iInf_lt_iff, exists_prop] using h2
  choose νs hνs hlt using h1
  have h3 : Tendsto (fun k : ℕ => ((k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) :=
    (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).congr fun k => by simp
  have h4 : Tendsto νs atTop (𝓝 ν) := by
    refine tendsto_weak_of_wassersteinTwo ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
      fun k => ?_
    rw [wassersteinTwo_comm]
    exact (hlt k).le
  exact isClosed_completable.mem_of_tendsto h4 (Eventually.of_forall hνs)

theorem completableDist_eq_zero_iff {ν : ProbabilityMeasure ℝ} :
    completableDist (ν : Measure ℝ) = 0 ↔ ν ∈ completable :=
  ⟨mem_completable_of_completableDist_eq_zero, completableDist_eq_zero_of_mem⟩

 
theorem continuous_completableDist {K : ℝ≥0} : Continuous fun ν : fourthMomentBall K =>
    completableDist ((ν : ProbabilityMeasure ℝ) : Measure ℝ) := by
  refine continuous_iff_seqContinuous.mpr fun νs ν hν => ?_
  have hW := tendsto_wassersteinTwo hν
  have h1 : Tendsto (fun k => completableDist ((ν : ProbabilityMeasure ℝ) : Measure ℝ) -
      wassersteinTwo ((νs k : ProbabilityMeasure ℝ) : Measure ℝ)
        ((ν : ProbabilityMeasure ℝ) : Measure ℝ)) atTop
          (𝓝 (completableDist ((ν : ProbabilityMeasure ℝ) : Measure ℝ))) := by
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds hW (Or.inr ENNReal.zero_ne_top)
  have h2 : Tendsto (fun k => wassersteinTwo ((νs k : ProbabilityMeasure ℝ) : Measure ℝ)
      ((ν : ProbabilityMeasure ℝ) : Measure ℝ) +
        completableDist ((ν : ProbabilityMeasure ℝ) : Measure ℝ)) atTop
          (𝓝 (completableDist ((ν : ProbabilityMeasure ℝ) : Measure ℝ))) := by
    simpa using hW.add_const (completableDist ((ν : ProbabilityMeasure ℝ) : Measure ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun k => ?_)
    fun k => completableDist_le_add _ _
  refine tsub_le_iff_left.2 ?_
  have h3 := completableDist_le_add ((ν : ProbabilityMeasure ℝ) : Measure ℝ)
    ((νs k : ProbabilityMeasure ℝ) : Measure ℝ)
  rwa [wassersteinTwo_comm] at h3

end CovarianceLoss.NormalCompletion
