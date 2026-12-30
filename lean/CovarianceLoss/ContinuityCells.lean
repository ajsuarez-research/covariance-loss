import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter Metric Topology TopologicalSpace
open scoped ENNReal

namespace CovarianceLoss.HilbertCoupling

variable {E : Type*} [MeasurableSpace E] [MetricSpace E]

theorem disjointed_null_frontier {P : Measure E} {f : ℕ → Set E}
    (hf : ∀ i, P (frontier (f i)) = 0) (i : ℕ) : P (frontier (disjointed f i)) = 0 := by
  have h (s t : Set E) (hs : P (frontier s) = 0) (ht : P (frontier t) = 0) :
      P (frontier (s ∩ t)) = 0 :=
    measure_mono_null (frontier_inter_subset s t)
      (measure_union_null (measure_mono_null inter_subset_left hs)
        (measure_mono_null inter_subset_right ht))
  rw [disjointed_eq_inter_compl]
  refine h _ _ (hf i) ?_
  induction i with
  | zero => simp
  | succ i ih =>
    have he : (⋂ j < i + 1, (f j)ᶜ) = (⋂ j < i, (f j)ᶜ) ∩ (f i)ᶜ := by
      ext x
      simp only [mem_iInter, mem_inter_iff]
      exact ⟨fun hu ↦ ⟨fun j hj ↦ hu j (by omega), hu i (by omega)⟩,
        fun ⟨hp, hq⟩ j hj ↦ if he : j = i then he.symm ▸ hq else hp j (by omega)⟩
    rw [he]
    exact h _ _ ih (by rw [frontier_compl]; exact hf i)

variable [BorelSpace E] [SecondCountableTopology E]

theorem exists_continuity_cells (P : Measure E) [IsProbabilityMeasure P]
    {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℕ → Set E, (∀ i, MeasurableSet (A i)) ∧
      Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧ (⋃ i, A i) = univ ∧
      (∀ i, P (frontier (A i)) = 0) ∧
      ∀ i x, x ∈ A i → ∀ y, y ∈ A i → dist x y ≤ ε := by
  let := nonempty_of_isProbabilityMeasure P
  let d := denseSeq E
  choose r hr h₀ using fun i ↦ exists_null_frontier_thickening P {d i}
    (by linarith : ε / 4 < ε / 2)
  simp only [thickening_singleton] at h₀
  let f := fun i ↦ ball (d i) (r i)
  refine ⟨disjointed f, MeasurableSet.disjointed (fun _ ↦ measurableSet_ball),
    disjoint_disjointed f, ?_, disjointed_null_frontier h₀, ?_⟩
  · rw [iUnion_disjointed]
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨i, hi⟩ := (denseRange_denseSeq E).exists_dist_lt x (by positivity : 0 < ε / 4)
    exact mem_iUnion.mpr ⟨i, hi.trans (hr i).1⟩
  · intro i x hx y hy
    have h₁ : dist x (d i) < r i := disjointed_subset f i hx
    have h₂ : dist y (d i) < r i := disjointed_subset f i hy
    linarith only [dist_triangle_right x y (d i), h₁, h₂, (hr i).2]

omit [SecondCountableTopology E] in
theorem matched_mass_tendsto {P : ProbabilityMeasure E} {Q : ℕ → ProbabilityMeasure E}
    (ht : Tendsto Q atTop (𝓝 P)) {A : ℕ → Set E} (hm : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (fun i j ↦ Disjoint (A i) (A j))) (hu : (⋃ i, A i) = univ)
    (hf : ∀ i, (P : Measure E) (frontier (A i)) = 0) :
    Tendsto (fun n ↦ ∑' i, min ((Q n : Measure E) (A i)) ((P : Measure E) (A i)))
      atTop (𝓝 1) := by
  let p i := (P : Measure E) (A i)
  let F n i := min ((Q n : Measure E) (A i)) (p i)
  have h₁ : ∫⁻ i, p i ∂Measure.count = 1 := by
    unfold p
    rw [lintegral_count, ← measure_iUnion hd hm, hu, measure_univ]
  have h₂ : ∀ i, Tendsto (fun n ↦ F n i) atTop (𝓝 (p i)) := by
    intro i
    have ht' := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht (hf i)
    simpa [F, p] using ht'.min (tendsto_const_nhds (x := p i))
  have h := tendsto_lintegral_of_dominated_convergence (μ := Measure.count) (F := F) (f := p)
    p (fun _ ↦ measurable_of_countable _) (fun _ ↦ ae_of_all _ fun _ ↦ min_le_right _ _)
    (by rw [h₁]; exact ENNReal.one_ne_top) (ae_of_all _ h₂)
  simp only [h₁, lintegral_count] at h
  exact h

end CovarianceLoss.HilbertCoupling
