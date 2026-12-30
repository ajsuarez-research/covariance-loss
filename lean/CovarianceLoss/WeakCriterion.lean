import Mathlib.MeasureTheory.Measure.Portmanteau

open MeasureTheory Filter Topology TopologicalSpace

namespace CovarianceLoss.GaussianInterval

variable {E Ω : Type*} [MeasurableSpace E] [TopologicalSpace E] [SecondCountableTopology E]
  [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}

theorem ae_weak_of_ae_mass {μ : ℕ → Ω → ProbabilityMeasure E} {ν : Ω → ProbabilityMeasure E}
    (h : ∀ A : Set E, IsOpen A → ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ (μ n ω : Measure E).real A) atTop (𝓝 ((ν ω : Measure E).real A))) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ μ n ω) atTop (𝓝 (ν ω)) := by
  classical
  let C := countableBasis E
  have hc : IsTopologicalBasis C := isBasis_countableBasis E
  let S := Set.range (fun F : Finset C ↦ ⋂ i ∈ F, (i : Set E))
  have hs : S.Countable := Set.countable_range _
  have ho : ∀ A ∈ S, IsOpen A := by
    rintro _ ⟨F, rfl⟩
    exact isOpen_biInter_finset fun i _ ↦ hc.isOpen i.property
  have hp : IsPiSystem S := by
    rintro _ ⟨F, rfl⟩ _ ⟨G, rfl⟩ _
    refine ⟨F ∪ G, ?_⟩
    ext i
    simp [or_imp, forall_and]
  have hb (u : Set E) (hu : IsOpen u) (x : E) (hx : x ∈ u) :
      ∃ A ∈ S, A ∈ 𝓝 x ∧ A ⊆ u := by
    obtain ⟨A, hA, hxA, huA⟩ := hc.exists_subset_of_mem_open hx hu
    refine ⟨A, ⟨{⟨A, hA⟩}, ?_⟩, (hc.isOpen hA).mem_nhds hxA, huA⟩
    simp
  have hn : ∀ᵐ ω ∂P, ∀ A ∈ S,
      Tendsto (fun n ↦ (μ n ω : Measure E).real A) atTop (𝓝 ((ν ω : Measure E).real A)) :=
    (ae_ball_iff hs).mpr fun A hA ↦ h A (ho A hA)
  filter_upwards [hn] with ω hω
  exact hp.tendsto_probabilityMeasure_of_tendsto_of_mem (fun A hA ↦ (ho A hA).measurableSet)
    hb fun A hA ↦ NNReal.tendsto_coe.mp (hω A hA)

end CovarianceLoss.GaussianInterval
