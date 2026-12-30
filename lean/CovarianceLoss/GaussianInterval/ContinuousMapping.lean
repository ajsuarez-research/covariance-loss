import Mathlib.MeasureTheory.Measure.Portmanteau









namespace CovarianceLoss.GaussianInterval

open MeasureTheory Filter
open scoped Topology

 
theorem tendsto_map_of_ae_continuousAt {X Y ι : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [HasOuterApproxClosed X] [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {l : Filter ι} [l.IsCountablyGenerated] {μs : ι → ProbabilityMeasure X}
    {μ : ProbabilityMeasure X} (h : Tendsto μs l (𝓝 μ)) {f : X → Y} (hf : Measurable f)
    (hc : ∀ᵐ x ∂(μ : Measure X), ContinuousAt f x) :
    Tendsto (fun i => (μs i).map f) l (𝓝 (μ.map f)) := by
  refine tendsto_of_forall_isOpen_le_liminf' fun G hG => ?_
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_apply hf hG.measurableSet]
  calc (μ : Measure X) (f ⁻¹' G) ≤ (μ : Measure X) (interior (f ⁻¹' G)) := by
        refine measure_mono_ae ?_
        filter_upwards [hc] with x hx hxG
        exact mem_interior_iff_mem_nhds.2 (hx.preimage_mem_nhds (hG.mem_nhds hxG))
    _ ≤ l.liminf fun i => (μs i : Measure X) (interior (f ⁻¹' G)) :=
        ProbabilityMeasure.le_liminf_measure_open_of_tendsto h isOpen_interior
    _ ≤ _ := liminf_le_liminf (Eventually.of_forall fun i => measure_mono interior_subset)

end CovarianceLoss.GaussianInterval
