import CovarianceLoss.GaussianInterval.StoppedFunctional









namespace CovarianceLoss.SparseBarriers

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {Ω : ι → Type*}
  {m : ∀ i, MeasurableSpace (Ω i)} {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {Ω' : Type*} {m' : MeasurableSpace Ω'} {P : Measure Ω'} [IsProbabilityMeasure P]
  {E F : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [HasOuterApproxClosed E] [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
  {M : ∀ i, Ω i → E} {Z : Ω' → E} {V : Ω' → F}

 
theorem tendstoInDistribution_of_ae_tendsto (h : TendstoInDistribution M l Z μ P)
    {f : ι → E → F} (hM : ∀ i, AEMeasurable (fun ω => f i (M i ω)) (μ i))
    (hV : AEMeasurable V P)
    (hc : ∀ᵐ ω ∂P, Tendsto (fun p : ι × E => f p.1 p.2) (l ×ˢ 𝓝 (Z ω)) (𝓝 (V ω))) :
    TendstoInDistribution (fun i ω => f i (M i ω)) l V μ P := by
  refine ⟨hM, hV, tendsto_of_forall_isOpen_le_liminf' fun G hG => ?_⟩
  change (P.map V) G ≤ l.liminf fun i => ((μ i).map fun ω => f i (M i ω)) G
  obtain ⟨A, hA⟩ := l.exists_antitone_basis
  set N : ℕ → Set E := fun k => interior {e | ∀ i ∈ A k, f i e ∈ G} with hN
  have hmono : Monotone N := fun j k hjk => interior_mono fun e he i hi => he i (hA.2 hjk hi)
  have hle (k : ℕ) : P (Z ⁻¹' N k) ≤ l.liminf fun i => ((μ i).map fun ω => f i (M i ω)) G := by
    have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto
      (isOpen_interior (s := {e | ∀ i ∈ A k, f i e ∈ G}))
    change (P.map Z) (N k) ≤ l.liminf fun i => ((μ i).map (M i)) (N k) at h1
    rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit isOpen_interior.measurableSet] at h1
    refine h1.trans (liminf_le_liminf ?_)
    filter_upwards [hA.1.mem_of_mem (i := k) trivial] with i hi
    rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable i) isOpen_interior.measurableSet,
      Measure.map_apply_of_aemeasurable (hM i) hG.measurableSet]
    exact measure_mono fun ω (hω : M i ω ∈ N k) => (interior_subset hω : M i ω ∈ _) i hi
  calc (P.map V) G = P (V ⁻¹' G) := Measure.map_apply_of_aemeasurable hV hG.measurableSet
    _ ≤ P (⋃ k, Z ⁻¹' N k) := by
        refine measure_mono_ae ?_
        filter_upwards [hc] with ω hω hG'
        obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 (hω.eventually (hG.mem_nhds hG'))
        obtain ⟨k, -, hk⟩ := hA.1.mem_iff.1 hp
        exact mem_iUnion.2 ⟨k, mem_interior_iff_mem_nhds.2
          (hq.mono fun e he i hi => hpq (hk hi) he)⟩
    _ = ⨆ k, P (Z ⁻¹' N k) := Monotone.measure_iUnion fun j k hjk => preimage_mono (hmono hjk)
    _ ≤ _ := iSup_le hle

end CovarianceLoss.SparseBarriers
