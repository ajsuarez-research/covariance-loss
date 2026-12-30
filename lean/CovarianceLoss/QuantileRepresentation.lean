import CovarianceLoss.ContinuityCode
import CovarianceLoss.GaussianInterval.ContinuousMapping
import CovarianceLoss.GaussianInterval.QuantileConvergence

open MeasureTheory Set Filter Topology
open CovarianceLoss.GaussianInterval

namespace CovarianceLoss.HilbertCoupling

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [StandardBorelSpace E]

theorem exists_quantile_representation (P : ProbabilityMeasure E) :
    ∃ X : ProbabilityMeasure E → ℝ → E,
      (∀ q, Measurable (X q)) ∧
      (∀ q, (volume.restrict (Ioo (0 : ℝ) 1)).map (X q) = (q : Measure E)) ∧
      ∀ {Q : ℕ → ProbabilityMeasure E}, Tendsto Q atTop (𝓝 P) →
        ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun n => X (Q n) t) atTop (𝓝 (X P t)) := by
  let := nonempty_of_isProbabilityMeasure (P : Measure E)
  obtain ⟨f, hf, hc, ht⟩ := exists_continuity_code (P : Measure E)
  let U := volume.restrict (Ioo (0 : ℝ) 1)
  let Y (q : ProbabilityMeasure E) := lawQuantile (q.map f : Measure ℝ)
  have hy (q : ProbabilityMeasure E) : Measurable (Y q) := measurable_lawQuantile_right _
  have hm (q : ProbabilityMeasure E) : U.map (Y q) = (q : Measure E).map f :=
    (map_lawQuantile _).trans (ProbabilityMeasure.toMeasure_map q)
  have he (q : ProbabilityMeasure E) : ∀ᵐ t ∂U, f (hf.invFun (Y q t)) = Y q t := by
    have h : ∀ᵐ z ∂U.map (Y q), z ∈ range f := by
      rw [hm]
      apply (ae_map_iff hf.measurable.aemeasurable (p := fun z => z ∈ range f)
        hf.measurableSet_range).mpr
      exact ae_of_all _ fun x => mem_range_self x
    filter_upwards [ae_of_ae_map (hy q).aemeasurable h] with t h'
    obtain ⟨x, hx⟩ := h'
    rw [← hx, hf.leftInverse_invFun x]
  refine ⟨fun q => hf.invFun ∘ Y q, fun q => hf.measurable_invFun.comp (hy q), ?_, ?_⟩
  · intro q
    change U.map (hf.invFun ∘ Y q) = _
    rw [← Measure.map_map hf.measurable_invFun (hy q), hm,
      Measure.map_map hf.measurable_invFun hf.measurable, hf.leftInverse_invFun.id, Measure.map_id]
  · intro Q hQ
    have hlim := ae_tendsto_lawQuantile (tendsto_map_of_ae_continuousAt hQ hf.measurable hc)
    filter_upwards [hlim, he P, ae_all_iff.mpr fun n => he (Q n)] with t h h₀ h₁
    apply ht
    change Tendsto (fun n => f (hf.invFun (Y (Q n) t))) atTop (𝓝 (f (hf.invFun (Y P t))))
    simp_rw [h₁, h₀]
    exact h

end CovarianceLoss.HilbertCoupling
