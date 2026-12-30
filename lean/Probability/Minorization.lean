import Mathlib.MeasureTheory.Measure.CompleteLattice
import Mathlib.Basic.ENNReal.Real

open MeasureTheory
open scoped ENNReal

namespace Agreement.Probability

theorem smul_div_le_of_smul_le {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} {s t : ℝ} (ht : 0 < t)
    (h : ENNReal.ofReal s • μ ≤ ENNReal.ofReal t • ν) :
    ENNReal.ofReal (s / t) • μ ≤ ν := by
  have h' : ENNReal.ofReal t⁻¹ • (ENNReal.ofReal s • μ) ≤
      ENNReal.ofReal t⁻¹ • (ENNReal.ofReal t • ν) := by
    refine Measure.le_iff'.2 fun A ↦ ?_
    simpa only [smul_apply, smul_eq_mul] using
      mul_le_mul_right (Measure.le_iff'.1 h A) (ENNReal.ofReal t⁻¹)
  rwa [smul_smul, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le), inv_mul_cancel₀ ht.ne',
    ENNReal.ofReal_one, one_smul, mul_comm t⁻¹ s, ← div_eq_mul_inv] at h'

end Agreement.Probability
