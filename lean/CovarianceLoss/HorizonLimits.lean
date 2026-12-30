import CovarianceLoss.TruncationTransport
import CovarianceLoss.TransportWeak
import CovarianceLoss.HorizonFactors

open MeasureTheory ProbabilityTheory Filter Topology
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open scoped ENNReal NNReal RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

include ha in
theorem tendsto_truncation (hΦ : StronglyMeasurable Φ) (hb : ∀ y, ‖Φ y‖ ≤ B)
    {k : ℕ → ℕ} (hk : Tendsto (fun n : ℕ ↦ ((n : ℝ) + k n) / n) atTop atTop)
    (x : ∀ n, Fin n → E) :
    Tendsto (fun n ↦ wassersteinTwo (R.scaledFeatureLaw Φ n (x n) : Measure H)
      (R.scaledHorizonLaw Φ n (x n) (k n) : Measure H)) atTop (𝓝 0) := by
  apply tendsto_transport_iff_wassersteinTwo.mp
  have hf := tendsto_inv_atTop_zero.comp hk
  simp only [Function.comp_def, inv_div] at hf
  have hlim := hf.mul_const (B ^ 2)
  rw [zero_mul] at hlim
  have ht := ENNReal.tendsto_ofReal hlim
  rw [ENNReal.ofReal_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  refine (R.finite_continuation_bound ha n (x n) hΦ hb _).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) (by linarith)

end CovarianceLoss.GaussianInterval.HarmonicRule
