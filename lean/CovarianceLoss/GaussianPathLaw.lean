import CovarianceLoss.BernsteinProjection

open ProbabilityTheory MeasureTheory Filter Topology Set
open scoped Real ENNReal

namespace CovarianceLoss.HilbertCoupling.QuantileProcess

open scoped NNReal BoundedContinuousFunction

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → Path}

theorem path_projection_law
    (hg : IsGaussianProcess (fun (t : unitInterval) ω ↦ U ω t) P)
    (hz : ∀ t, (∫ ω, U ω t ∂P) = 0)
    (L : StrongDual ℝ Path) :
    ∃ s : ℝ≥0, (P.map U).map L = gaussianReal 0 s := by
  have := hg.isProbabilityMeasure
  have hU : AEMeasurable U P := aemeasurable_path hg.aemeasurable
  rw [AEMeasurable.map_map_of_aemeasurable L.measurable.aemeasurable hU]
  let X := fun m ω ↦ L (bernsteinApproximation m (U ω))
  let v := fun m ↦ (Var[X m; P]).toNNReal
  have he (m : ℕ) : P.map (X m) = gaussianReal 0 (v m) := by
    rw [show P.map (X m) = _ from (bernstein_projection hg L m).map_eq_gaussianReal,
      bernstein_centered hg hz]
  have : IsProbabilityMeasure (P.map (L ∘ U)) := by
    constructor
    rw [Measure.map_apply_of_aemeasurable (L.measurable.comp_aemeasurable hU) MeasurableSet.univ,
      preimage_univ, measure_univ]
  refine centered_limit (v := v) fun t ↦ ?_
  simp_rw [← he]
  exact (bernstein_limit hg L).tendsto_charFun t

theorem centered_path_law
    (hg : IsGaussianProcess (fun (t : unitInterval) ω ↦ U ω t) P)
    (hz : ∀ t, (∫ ω, U ω t ∂P) = 0) :
    IsGaussian (P.map U) ∧ ∀ L : StrongDual ℝ Path, (∫ x, L x ∂P.map U) = 0 := by
  constructor
  · refine isGaussian_of_map_eq_gaussianReal fun L ↦ ?_
    obtain ⟨s, hs⟩ := path_projection_law hg hz L
    exact ⟨0, s, hs⟩
  · intro L
    obtain ⟨s, hs⟩ := path_projection_law hg hz L
    have he := integral_map (μ := P.map U) L.measurable.aemeasurable
      (f := id) measurable_id.aestronglyMeasurable
    rw [hs] at he
    exact he.symm.trans integral_id_gaussianReal

end CovarianceLoss.HilbertCoupling.QuantileProcess
