import Mathlib.MeasureTheory.Integral.IntegrableOn

open MeasureTheory

namespace Agreement.Probability

variable {E : Type*} [MeasurableSpace E] {q : Measure E} [IsProbabilityMeasure q] {g : E → ℝ}
  {C : ℝ}

theorem integrable_of_abs_le (hg : Measurable g) (hC : ∀ x, |g x| ≤ C) : Integrable g q :=
  Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hC)

end Agreement.Probability
