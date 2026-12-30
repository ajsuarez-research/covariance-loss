import CovarianceLoss.IdentityTail
import CovarianceLoss.JointPath.Shifted

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H}

theorem terminal_projection_latent (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) :
    let μ := R.jointLaw ha n x
    let ℱ := observed (Fin n → E) E (ProbabilityMeasure E)
    let Y := fun i ω ↦ ∫ y, Φ y ∂latentMeasure n i ω
    μ[Y 0 | ⨆ j, ℱ j] =ᵐ[μ] μ[Y k | ⨆ j, ℱ j] :=
  R.terminal_projection_of_forecasts ha n x hΦ hi k
    (shifted_path_coupling (R.coupledStep_fst ha n) (R.coupledStep_snd ha n)
      (R.coupledStep_mean ha n) n x (R.latentKernel_mean ha n) k)

theorem completion_error_eq_suffixLoss (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 (R.opinion n x)) (k : ℕ) :
    let μ := R.jointLaw ha n x
    let ℱ := observed (Fin n → E) E (ProbabilityMeasure E)
    let Y := fun i ω ↦ ∫ y, Φ y ∂latentMeasure n i ω
    let Θ := μ[Y 0 | ⨆ j, ℱ j]
    let C := quadraticTransportSq (R.scaledCompletionLaw ha Φ n x k : Measure H)
      (R.scaledFeatureLaw Φ n x : Measure H)
    let D := n * ∫ ω, ‖Y k ω - Θ ω‖ ^ 2 ∂μ
    C ≠ ∞ ∧ C.toReal ≤ D ∧ D = R.suffixLoss Φ n x k ∧
      ((∀ i ≥ n + k, ∀ z y, R.smoothing i (z, y) = Measure.dirac y) → D = 0 ∧ C = 0) :=
  R.completion_error_of_forecasts ha n x hΦ hi k
    (shifted_path_coupling (R.coupledStep_fst ha n) (R.coupledStep_snd ha n)
      (R.coupledStep_mean ha n) n x (R.latentKernel_mean ha n) k)

end CovarianceLoss.GaussianInterval.HarmonicRule
