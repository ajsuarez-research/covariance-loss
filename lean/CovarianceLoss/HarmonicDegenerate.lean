import CovarianceLoss.HarmonicFeatureLoss
import CovarianceLoss.GaussianInterval.FreezeRule

open MeasureTheory ProbabilityTheory
open CovarianceLoss.HilbertCoupling CovarianceLoss.JointPath
open scoped ENNReal

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)

theorem future_eq_of_freeze_path (ha : 0 ≤ a) (n : ℕ) (x : Fin n → E) (y : ℕ → E)
    (hfr : ∀ k, R.futureSmoothing n k (withStart x k y, y k) =
      R.future n k (withStart x k y)) :
    ∀ k, R.future n k (withStart x k y) = R.opinion n x := by
  intro k
  induction k with
  | zero =>
    rw [show withStart x 0 y = start x from Prod.ext rfl (Subsingleton.elim _ _), R.future_zero]
  | succ k ih =>
    have h0 : (0 : ℝ) ≤ (a + n + k + 1)⁻¹ := by positivity
    have h1 : (a + n + k + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (le_add_of_nonneg_left (by positivity))
    rw [withStart_succ, (R.harmonicSteps n).update k, hfr k, ih,
      ofReal_smul_add_ofReal_smul h0 h1]

theorem stepDeficit_eq_zero_of_dirac [MeasurableSingletonClass E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Φ : E → H) (n k : ℕ) (z : History (Fin n → E) E k)
    (h : ∀ y, (R.futureSmoothing n k).sectR z y = Measure.dirac y) :
    R.stepDeficit Φ n k z = 0 := by
  simp only [stepDeficit, kernelLoss, h, featureVariance, integral_dirac, sub_self, integral_zero]

end CovarianceLoss.GaussianInterval.HarmonicRule
