import CovarianceLoss.HarmonicIncrements
import CovarianceLoss.FiniteForecast
import CovarianceLoss.WeakTransport

open MeasureTheory InnerProductSpace ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology Real RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

include ha

theorem horizon_fourth (n : ℕ) (x : Fin n → E)
    (hΦ : StronglyMeasurable Φ) (hb : ∀ z, ‖Φ z‖ ≤ B) (k : ℕ) :
    (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂(R.scaledHorizonLaw Φ n x k : Measure H)) ≤
      ENNReal.ofReal (48 * B ^ 4) := by
  obtain ⟨h, hA, _⟩ := R.jointLaw_bounded_increments ha n x hΦ hb
  have hm := h.memLp k 4
  have hi := hm.integrable_norm_pow (p := 4) (by decide)
  have hF : Measurable (fun z : H ↦ ENNReal.ofReal (‖z‖ ^ 4)) := by fun_prop
  rw [R.scaledHorizonLaw_map ha n x hΦ k, Function.comp_def, lintegral_map' hF.aemeasurable
    hm.aestronglyMeasurable.aemeasurable]
  refine le_trans (ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ ↦ by positivity)).symm.le ?_
  apply ENNReal.ofReal_le_ofReal
  refine (h.sharp_fourth_le k).trans ((sub_le_self _ (by positivity)).trans ?_)
  rw [show 48 * B ^ 4 = 3 * (4 * B ^ 2) ^ 2 by ring]
  gcongr
  exact hA k

theorem horizon_wasserstein_of_weak (hΦ : StronglyMeasurable Φ) (hb : ∀ z, ‖Φ z‖ ≤ B)
    {n k : ℕ → ℕ} (x : ∀ i, Fin (n i) → E) {G : ProbabilityMeasure H}
    (hw : Tendsto (fun i ↦ R.scaledHorizonLaw Φ (n i) (x i) (k i)) atTop (𝓝 G)) :
    Tendsto (fun i ↦ wassersteinTwo (R.scaledHorizonLaw Φ (n i) (x i) (k i) : Measure H)
      (G : Measure H)) atTop (𝓝 0) := by
  refine tendsto_wassersteinTwo_of_fourth (K := (48 * B ^ 4).toNNReal) hw fun i ↦ ?_
  rw [ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ (by positivity)]
  exact R.horizon_fourth ha (n i) (x i) hΦ hb (k i)

end CovarianceLoss.GaussianInterval.HarmonicRule
