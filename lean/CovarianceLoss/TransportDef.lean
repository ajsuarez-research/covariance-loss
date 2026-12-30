import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.EMetricSpace.Defs

open MeasureTheory
open scoped ENNReal

namespace CovarianceLoss

noncomputable def quadraticTransportSq {H : Type*} [MeasurableSpace H] [PseudoEMetricSpace H]
    (P Q : Measure H) : ℝ≥0∞ :=
  ⨅ (π : Measure (H × H)) (_ : IsProbabilityMeasure π)
    (_ : π.map Prod.fst = P) (_ : π.map Prod.snd = Q), ∫⁻ z, edist z.1 z.2 ^ 2 ∂π

end CovarianceLoss
