import CovarianceLoss.ClippedRestart
import CovarianceLoss.ContinuationLimit.ContrastLimit

open MeasureTheory ProbabilityTheory Set Filter Topology
open CovarianceLoss.JointPath
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

open HarmonicRule

universe u

open CovarianceLoss.ContinuationLimit

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) {g : E → ℝ}

theorem centred_fourth (ha : 0 < a) (hg : Measurable g) (hg1 : ∀ z, g z ^ 2 = 1)
    (k : ℕ) (x : Fin k → E) :
    (∫⁻ z, ENNReal.ofReal (z ^ 4) ∂centredErrorLaw (R.terminalLaw g) k x) ≤ 3 := by
  have hb := abs_le_one_of_sq_eq_one hg1
  rw [centredErrorLaw_terminalLaw R ha hg hb]
  have h := (R.scaledFeature_fourth ha k x hg.stronglyMeasurable
    (fun z => (Real.norm_eq_abs _).le.trans (hb z))).1
  simp only [Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)] at h
  refine h.trans ?_
  rw [← ENNReal.coe_ofNat]
  apply ENNReal.coe_le_coe.mpr
  apply NNReal.coe_le_coe.mp
  change (3 : ℝ) * 1 ^ 4 ≤ ((3 : ℝ≥0) : ℝ)
  norm_num

theorem restartLaw_rescale (ha : 0 < a) (hg : Measurable g) (hg1 : ∀ z, g z ^ 2 = 1)
    {k : ℕ} (hk : 0 < k) (x : Fin k → E) :
    (restartLaw R g k x : Measure ℝ) = (centredErrorLaw (R.terminalLaw g) k x).map
      (fun z => √(a + k) / √k * z) := by
  rw [restartLaw_eq hg, centredErrorLaw, R.integral_terminalLaw ha hg (abs_le_one_of_sq_eq_one hg1),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp only [Function.comp_apply, predictiveMean, ← mul_assoc, div_mul_cancel₀ _ (by positivity : √k ≠ 0)]

theorem restartLaw_fourth (ha : 0 < a) (hg : Measurable g) (hg1 : ∀ z, g z ^ 2 = 1)
    {k : ℕ} (hk : 0 < k) (x : Fin k → E) :
    (∫⁻ z, ENNReal.ofReal (z ^ 4) ∂(restartLaw R g k x : Measure ℝ)) ≤
      ENNReal.ofReal (3 * (1 + a / k) ^ 2) := by
  have he : (√(a + k) / √k) ^ 4 = (1 + a / k) ^ 2 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, div_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), add_comm a, add_div, div_self (by positivity : (k : ℝ) ≠ 0)]
  rw [restartLaw_rescale R ha hg hg1 hk, lintegral_map (by fun_prop) (by fun_prop)]
  simp_rw [mul_pow, he, ENNReal.ofReal_mul (sq_nonneg _)]
  rw [lintegral_const_mul _ (by fun_prop), mul_comm (3 : ℝ), ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_ofNat]
  exact mul_le_mul_right (centred_fourth R ha hg hg1 k x) _

end CovarianceLoss.GaussianInterval.Clipped
