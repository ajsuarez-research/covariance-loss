import CovarianceLoss.StickMarginals

open MeasureTheory ProbabilityTheory
open CovarianceLoss.HilbertCoupling
open scoped RealInnerProductSpace ENNReal

namespace CovarianceLoss.Dirichlet

variable {E H : Type*} [MeasurableSpace E] {q : Measure E} [IsProbabilityMeasure q]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {X : E → H} {B s : ℝ}

omit [CompleteSpace H] in
theorem stick_feature_mean (hs : 0 < s) (hi : Integrable X q) :
    (∫ p, ∫ x, X x ∂(p : Measure E) ∂stickLaw s hs q) = ∫ x, X x ∂q := by
  have he : evaluation E ∘ₘ stickLaw s hs q = q :=
    mixture_eq_of_mean q fun _ hA ↦ cell_mean hs q hA
  have h : Integrable X (evaluation E ∘ₘ stickLaw s hs q) := he.symm ▸ hi
  simpa only [evaluation_apply, setIntegral_univ, Measure.restrict_univ, he] using
    setIntegral_feature_mean h Set.univ

theorem stick_centered_second (hs : 0 < s) (hm : StronglyMeasurable X)
    (hi : MemLp X 2 q) (hc : ∫ x, X x ∂q = 0) :
    (∫ p, ‖∫ x, X x ∂(p : Measure E)‖ ^ 2 ∂stickLaw s hs q) =
      (∫ x, ‖X x‖ ^ 2 ∂q) / (s + 1) := by
  simpa [featureVariance, hc, evaluation_apply] using variance_of_beta hs (stickLaw_beta hs q) hm hi

theorem stick_centered_inner_second (hs : 0 < s) (hm : StronglyMeasurable X)
    (hb : ∀ x, ‖X x‖ ≤ B) (hc : ∫ x, X x ∂q = 0) (z : H) :
    (∫ p, ⟪z, ∫ x, X x ∂(p : Measure E)⟫ ^ 2 ∂stickLaw s hs q) =
      (∫ x, ⟪z, X x⟫ ^ 2 ∂q) / (s + 1) := by
  have hi : MemLp X 2 q := MemLp.of_bound hm.aestronglyMeasurable B (ae_of_all _ hb)
  have hz : (∫ x, ⟪z, X x⟫ ∂q) = 0 := by
    rw [integral_inner (hi.integrable (by norm_num)), hc, inner_zero_right]
  have hp (p : ProbabilityMeasure E) : Integrable X (p : Measure E) :=
    Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ hb)
  have hm' : StronglyMeasurable (fun x ↦ ⟪z, X x⟫) := stronglyMeasurable_const.inner hm
  have hv := stick_centered_second hs hm' (hi.const_inner (𝕜 := ℝ) z) hz
  simp only [Real.norm_eq_abs, sq_abs] at hv
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun p ↦ ?_)) hv
  rw [integral_inner (𝕜 := ℝ) (hp p)]

theorem refresh_feature (hm : StronglyMeasurable X) (hb : ∀ x, ‖X x‖ ≤ B)
    (w : ℝ) (hw : 0 < w ∧ w < 1) (x : E) (p : ProbabilityMeasure E) :
    (∫ y, X y ∂(refresh ((w, x), p) : Measure E)) =
      w • (∫ y, X y ∂(p : Measure E)) + (1 - w) • X x := by
  have hr : (retained w).toReal = w := by
    rw [retained, min_eq_left (ENNReal.ofReal_lt_one.mpr hw.2).le, ENNReal.toReal_ofReal hw.1.le]
  have h₁ : retained w ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (retained_le w)
  have h₂ : 1 - retained w ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hi (r : Measure E) [IsProbabilityMeasure r] : Integrable X r :=
    Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ hb)
  change (∫ y, X y ∂((1 - retained w) • Measure.dirac x + retained w • (p : Measure E))) = _
  rw [integral_add_measure ((hi _).smul_measure h₂) ((hi _).smul_measure h₁),
    integral_smul_measure, integral_smul_measure, integral_dirac' _ _ hm,
    ENNReal.toReal_sub_of_le (retained_le w) ENNReal.one_ne_top, hr, ENNReal.toReal_one, add_comm]

end CovarianceLoss.Dirichlet
