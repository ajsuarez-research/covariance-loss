import CovarianceLoss.EmpiricalWeak
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open CovarianceLoss.Dirichlet

namespace CovarianceLoss.GaussianInterval

variable {E Ω : Type*} [MeasurableSpace E] [TopologicalSpace E] [SecondCountableTopology E]
  [OpensMeasurableSpace E] [HasOuterApproxClosed E] [MeasurableSpace Ω]

def basisUnion (F : Finset (countableBasis E)) : Set E := ⋃ i ∈ F, (i : Set E)

omit [MeasurableSpace E] [OpensMeasurableSpace E] [HasOuterApproxClosed E] in
theorem isOpen_basisUnion (F : Finset (countableBasis E)) : IsOpen (basisUnion F) :=
  isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ (isBasis_countableBasis E).isOpen i.property

theorem weak_iff_basisUnion {μ : ℕ → ProbabilityMeasure E} {p : ProbabilityMeasure E} :
    Tendsto μ atTop (𝓝 p) ↔ ∀ F : Finset (countableBasis E),
      (p : Measure E) (basisUnion F) ≤
        liminf (fun i ↦ (μ i : Measure E) (basisUnion F)) atTop := by
  classical
  refine ⟨fun h F ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto h
    (isOpen_basisUnion F), fun h ↦ ?_⟩
  apply tendsto_of_forall_isOpen_le_liminf_nat'
  intro U hU
  let I := {F : Finset (countableBasis E) // basisUnion F ⊆ U}
  let S : I → Set E := fun F ↦ basisUnion F.val
  have hd : Directed (· ⊆ ·) S := by
    intro F G
    have he : basisUnion (F.val ∪ G.val) = S F ∪ S G := by
      ext x
      simp [S, basisUnion, or_and_right, exists_or]
    refine ⟨⟨F.val ∪ G.val, he ▸ Set.union_subset F.property G.property⟩, ?_, ?_⟩
    · exact Set.subset_union_left.trans he.symm.subset
    · exact Set.subset_union_right.trans he.symm.subset
  have hu : (⋃ i, S i) = U := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun i ↦ i.property) ?_
    intro x hx
    obtain ⟨A, hA, hxA, huA⟩ :=
      (isBasis_countableBasis E).exists_subset_of_mem_open hx hU
    have he : basisUnion {⟨A, hA⟩} = A := by simp [basisUnion]
    exact Set.mem_iUnion.mpr ⟨⟨{⟨A, hA⟩}, he.subset.trans huA⟩, he.symm.subset hxA⟩
  calc
    (p : Measure E) U = ⨆ i, (p : Measure E) (S i) := by rw [← hu, hd.measure_iUnion]
    _ ≤ _ := iSup_le fun i ↦ (h i.val).trans
      (liminf_le_liminf (Eventually.of_forall fun _ ↦ measure_mono i.property))

theorem measurableSet_weak_graph {μ : ℕ → Ω → ProbabilityMeasure E} {p : Ω → ProbabilityMeasure E}
    (hμ : ∀ i, Measurable (μ i)) (hp : Measurable p) :
    MeasurableSet {ω | Tendsto (fun i ↦ μ i ω) atTop (𝓝 (p ω))} := by
  simp_rw [weak_iff_basisUnion, Set.ofPred_forall]
  refine MeasurableSet.iInter fun F ↦ ?_
  have hm : Measurable (fun q : ProbabilityMeasure E ↦ (q : Measure E) (basisUnion F)) :=
    (Measure.measurable_coe (isOpen_basisUnion F).measurableSet).comp measurable_subtypeVal
  exact measurableSet_le (hm.comp hp) (Measurable.liminf fun i ↦ hm.comp (hμ i))

section Limit

variable [T2Space (ProbabilityMeasure E)] [StandardBorelSpace E] [Nonempty E]

attribute [local instance] probabilityMeasure_standardBorel

def weakGraph (E : Type*) [MeasurableSpace E] [TopologicalSpace E] [OpensMeasurableSpace E] :
    Set ((ℕ → E) × ProbabilityMeasure E) :=
  {z | Tendsto (fun k ↦ empiricalProbability k z.1) atTop (𝓝 z.2)}

omit [T2Space (ProbabilityMeasure E)] [StandardBorelSpace E] [Nonempty E] in
theorem measurableSet_weakGraph : MeasurableSet (weakGraph E) :=
  measurableSet_weak_graph (fun k ↦ (measurable_empiricalProbability k).comp measurable_fst)
    measurable_snd

omit [SecondCountableTopology E] [HasOuterApproxClosed E] [StandardBorelSpace E] [Nonempty E] in
theorem weakGraph_injective : Function.Injective (fun z : weakGraph E ↦ z.val.1) := by
  rintro ⟨⟨x, p⟩, hx⟩ ⟨⟨y, q⟩, hy⟩ h
  change x = y at h
  subst y
  exact Subtype.ext (Prod.ext rfl (tendsto_nhds_unique hx hy))

theorem measurableEmbedding_weakGraph :
    MeasurableEmbedding (fun z : weakGraph E ↦ z.val.1) := by
  have := (measurableSet_weakGraph (E := E)).standardBorel
  exact (measurable_fst.comp measurable_subtypeVal).measurableEmbedding weakGraph_injective

noncomputable def occupationLimit (fallback : ProbabilityMeasure E) : (ℕ → E) → ProbabilityMeasure E :=
  Function.extend (fun z : weakGraph E ↦ z.val.1) (fun z ↦ z.val.2) (fun _ ↦ fallback)

theorem measurable_occupationLimit (fallback : ProbabilityMeasure E) :
    Measurable (occupationLimit fallback) :=
  measurableEmbedding_weakGraph.measurable_extend (measurable_snd.comp measurable_subtypeVal)
    measurable_const

omit [SecondCountableTopology E] [HasOuterApproxClosed E] [StandardBorelSpace E] [Nonempty E] in
theorem occupationLimit_eq (fallback : ProbabilityMeasure E) {y : ℕ → E} {p : ProbabilityMeasure E}
    (h : Tendsto (fun k ↦ empiricalProbability k y) atTop (𝓝 p)) : occupationLimit fallback y = p :=
  weakGraph_injective.extend_apply (fun z ↦ z.val.2) (fun _ ↦ fallback) ⟨(y, p), h⟩

omit [SecondCountableTopology E] [HasOuterApproxClosed E] [T2Space (ProbabilityMeasure E)] [StandardBorelSpace E]
  [Nonempty E] in
theorem occupationLimit_default (fallback : ProbabilityMeasure E) {y : ℕ → E}
    (h : ¬∃ p, Tendsto (fun k ↦ empiricalProbability k y) atTop (𝓝 p)) :
    occupationLimit fallback y = fallback := by
  apply Function.extend_apply'
  rintro ⟨⟨⟨x, p⟩, hx⟩, rfl⟩
  exact h ⟨p, hx⟩

end Limit

end CovarianceLoss.GaussianInterval
