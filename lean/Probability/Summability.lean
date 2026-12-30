import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory

namespace Agreement.Probability

theorem ae_summable_of_nonneg {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Countable ι] {X : ι → Ω → ℝ} (hm : ∀ i, Measurable (X i)) (hl : ∀ i x, 0 ≤ X i x)
    (hint : ∀ i, Integrable (X i) μ) (hs : Summable (fun i => ∫ x, X i x ∂μ)) :
    ∀ᵐ x ∂μ, Summable (fun i => X i x) := by
  have h : (∑' i, eLpNorm (X i) 1 μ) ≠ ⊤ := by
    simp_rw [eLpNorm_one_eq_lintegral_eNorm (hm _).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hint _), Real.norm_of_nonneg (hl _ _)]
    exact hs.tsum_ofReal_ne_top
  simpa only [Real.norm_of_nonneg (hl _ _)] using
    summable_norm_of_tsum_eLpNorm_ne_top le_rfl h

end Agreement.Probability
