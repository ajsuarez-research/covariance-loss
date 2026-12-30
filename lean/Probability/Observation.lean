import Mathlib.Probability.ProductMeasure

open MeasureTheory

namespace Agreement.Probability

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
  {μ : (i : ι) → Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)]

theorem integral_comp_eval_infinitePi {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {i : ι} {g : X i → F} (hg : AEStronglyMeasurable g (μ i)) :
    ∫ x, g (x i) ∂Measure.infinitePi μ = ∫ x, g x ∂μ i := by
  have h := measurePreserving_eval_infinitePi μ i
  have hg' : AEStronglyMeasurable g ((Measure.infinitePi μ).map (Function.eval i)) := by
    rw [h.map_eq]
    exact hg
  simpa only [h.map_eq] using (integral_map h.measurable.aemeasurable hg').symm

end Agreement.Probability
