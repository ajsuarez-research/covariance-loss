import CovarianceLoss.OccupationIntervals
import CovarianceLoss.SpectralCollapse.CredibleBall

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet
open CovarianceLoss.HilbertCoupling
open scoped ENNReal RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a)
  (ha : 0 < a) [TopologicalSpace E] [PolishSpace E] [BorelSpace E]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}

include ha

theorem occupation_feature_event (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : Integrable Φ (R.opinion n x)) {s : Set H} (hs : MeasurableSet s) :
    (continuation (R.future n) x).real {y | R.terminalFeature Φ n x y ∈ s} =
      (R.occupationPosterior n x).real
        {q : ProbabilityMeasure E | (∫ z, Φ z ∂(q : Measure E)) ∈ s} := by
  have hm := (R.stronglyMeasurable_terminalFeature hΦ n x).measurable
  have hg : Measurable (fun q : ProbabilityMeasure E ↦ ∫ z, Φ z ∂(q : Measure E)) :=
    (hΦ.integral_kernel (κ := evaluation E)).measurable
  have he := congrArg (fun μ : Measure H ↦ μ s) (R.terminalFeature_occupation ha n x hΦ hi)
  simp only [Measure.map_apply hm hs, Measure.map_apply hg hs] at he
  exact congrArg ENNReal.toReal he

theorem credibleRadius_occupation (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : Integrable Φ (R.opinion n x)) (α : ℝ) :
    R.credibleRadius Φ α n x =
      sInf {t : ℝ | 0 ≤ t ∧ 1 - α ≤ (R.occupationPosterior n x).real
        {q : ProbabilityMeasure E |
          ‖(∫ z, Φ z ∂(q : Measure E)) - ∫ z, Φ z ∂R.opinion n x‖ ≤ t}} := by
  unfold credibleRadius
  congr 1
  ext t
  let s := {w : H | ‖w - ∫ z, Φ z ∂R.opinion n x‖ ≤ t}
  have hs : MeasurableSet s := measurableSet_le (by fun_prop) measurable_const
  have he := R.occupation_feature_event ha n x hΦ hi hs
  exact and_congr_right fun _ ↦ iff_of_eq (congrArg (fun r : ℝ ↦ 1 - α ≤ r) he)

end CovarianceLoss.GaussianInterval.HarmonicRule
