import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

namespace CovarianceLoss

open MeasureTheory
open scoped ENNReal NNReal

theorem eLpNorm_two_eq_lintegral_sq {E : Type*} [MeasurableSpace E] {ν : Measure E} {f : E → ℝ}
    (hf : AEStronglyMeasurable f ν) :
    eLpNorm f 2 ν = (∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂ν) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat]
  congr 1
  refine lintegral_congr fun y => ?_
  rw [← ofReal_norm, ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (norm_nonneg _),
    Real.norm_eq_abs, sq_abs]

end CovarianceLoss
