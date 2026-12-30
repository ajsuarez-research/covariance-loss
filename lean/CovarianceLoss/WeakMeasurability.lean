import CovarianceLoss.TransportLower
import CovarianceLoss.DirectPosterior.PolishLaws

open MeasureTheory
open scoped ENNReal

namespace CovarianceLoss.GaussianInterval

open DirectPosterior

variable {H : Type*} [MetricSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H]

theorem measurable_weak_pair {Ω : Type*} [MeasurableSpace Ω]
    {P R : Ω → ProbabilityMeasure H} (hp : Measurable P) (hr : Measurable R)
    {f : ProbabilityMeasure H × ProbabilityMeasure H → ℝ≥0∞} (hf : LowerSemicontinuous f) :
    Measurable fun ω => f (P ω, R ω) := by
  have : SecondCountableTopology (ProbabilityMeasure H) :=
    secondCountableTopology_probabilityMeasure
  have : BorelSpace (ProbabilityMeasure H) := borelSpace_probabilityMeasure
  exact hf.measurable.comp (hp.prodMk hr)

theorem measurable_boundedLipschitz_pair :
    Measurable fun p : ProbabilityMeasure H × ProbabilityMeasure H =>
      boundedLipschitz (p.1 : Measure H) (p.2 : Measure H) :=
  measurable_weak_pair measurable_fst measurable_snd lowerSemicontinuous_boundedLipschitz

theorem measurable_quadraticTransportSq_pair [CompleteSpace H] :
    Measurable fun p : ProbabilityMeasure H × ProbabilityMeasure H =>
      quadraticTransportSq (p.1 : Measure H) (p.2 : Measure H) :=
  measurable_weak_pair measurable_fst measurable_snd lowerSemicontinuous_quadraticTransportSq

theorem measurable_wassersteinTwo_pair [CompleteSpace H] :
    Measurable fun p : ProbabilityMeasure H × ProbabilityMeasure H =>
      wassersteinTwo (p.1 : Measure H) (p.2 : Measure H) :=
  ENNReal.continuous_rpow_const.measurable.comp measurable_quadraticTransportSq_pair

end CovarianceLoss.GaussianInterval
