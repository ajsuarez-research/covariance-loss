import CovarianceLoss.ContinuityCells
import Mathlib.Topology.Instances.CantorSet
import Mathlib.MeasureTheory.Constructions.Polish.Basic

open MeasureTheory Set Filter Topology

namespace CovarianceLoss.HilbertCoupling

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

theorem exists_continuity_code [StandardBorelSpace E] (P : Measure E) [IsProbabilityMeasure P] :
    ∃ f : E → ℝ, MeasurableEmbedding f ∧ (∀ᵐ x ∂P, ContinuousAt f x) ∧
      ∀ {y : ℕ → E} {x : E}, Tendsto (f ∘ y) atTop (𝓝 (f x)) → Tendsto y atTop (𝓝 x) := by
  classical
  choose A hm _hd hu hf hs using fun n : ℕ =>
    exists_continuity_cells P (show 0 < (1 : ℝ) / (n + 1) by positivity)
  let D (k : ℕ) := A (Nat.unpair k).1 (Nat.unpair k).2
  let c (x : E) (k : ℕ) : Bool := if x ∈ D k then true else false
  have hmeas : Measurable c := by
    exact Measurable.of_eval fun _ => Measurable.ite (hm _ _) measurable_const measurable_const
  have hc : ∀ᵐ x ∂P, ContinuousAt c x := by
    have hn : ∀ᵐ x ∂P, ∀ k, x ∉ frontier (D k) := by
      refine ae_all_iff.mpr fun k => ?_
      simpa only [ae_iff, not_not, ofPred_mem_eq, D] using (hf (Nat.unpair k).1 (Nat.unpair k).2)
    filter_upwards [hn] with x hx
    refine continuousAt_pi.mpr fun k => (show ContinuousAt (fun _ => c x k) x from continuousAt_const).congr ?_
    by_cases h : x ∈ D k
    · have h1 : x ∈ interior (D k) := by
        by_contra h'
        exact hx k ⟨subset_closure h, h'⟩
      filter_upwards [mem_interior_iff_mem_nhds.mp h1] with y hy
      simp [c, hy, h]
    · have h1 : x ∈ (closure (D k))ᶜ := by
        intro h'
        exact hx k ⟨h', fun h'' => h (interior_subset h'')⟩
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h1] with y hy
      have h2 : y ∉ D k := fun h' => hy (subset_closure h')
      simp [c, h2, h]
  have ht {y : ℕ → E} {x : E} (h : Tendsto (c ∘ y) atTop (𝓝 (c x))) :
      Tendsto y atTop (𝓝 x) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨i, hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, A n i by rw [hu]; trivial)
    have h1 := tendsto_pi_nhds.mp h (Nat.pair n i)
    have h2 : c x (Nat.pair n i) ∈ ({true} : Set Bool) := by
      simp [c, D, hi]
    filter_upwards [h1.eventually (IsOpen.mem_nhds (isOpen_discrete _) h2)] with j hj
    have h3 : y j ∈ A n i := by simpa [c, D] using hj
    exact (hs n i _ h3 _ hi).trans_lt hn
  have hinj : Function.Injective c := by
    intro x y h
    exact tendsto_nhds_unique (tendsto_const_nhds (x := x))
      (ht (y := fun _ => x) (x := y) (by rw [← h]; exact tendsto_const_nhds))
  let e : (ℕ → Bool) → ℝ := Subtype.val ∘ cantorSetHomeomorphNatToBool.symm
  have he : IsEmbedding e :=
    IsEmbedding.subtypeVal.comp cantorSetHomeomorphNatToBool.symm.isEmbedding
  refine ⟨e ∘ c, (he.continuous.measurable.comp hmeas).measurableEmbedding
    (he.injective.comp hinj), ?_, fun h => ht (he.tendsto_nhds_iff.mpr h)⟩
  filter_upwards [hc] with x hx
  exact he.continuous.continuousAt.comp hx

end CovarianceLoss.HilbertCoupling
