import CovarianceLoss.StickFeatureMoments
import CovarianceLoss.FourthMixture
import CovarianceLoss.FourthWeights

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace CovarianceLoss.Dirichlet

variable {E H : Type*} [MeasurableSpace E] {q : Measure E} [IsProbabilityMeasure q]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {X : E → H} {B s : ℝ}

theorem stick_refresh_integral (hs : 0 < s)
    {f : ProbabilityMeasure E → ℝ} (hf : Measurable f) (hi : Integrable f (stickLaw s hs q)) :
    (∫ p, f p ∂stickLaw s hs q) =
      ∫ w, ∫ x, ∫ p, f (refresh ((w, x), p)) ∂stickLaw s hs q ∂q ∂betaMeasure s 1 := by
  let := isProbabilityMeasureBeta hs (by norm_num : (0 : ℝ) < 1)
  let μ := stickLaw s hs q
  let W := betaMeasure s 1
  let g := fun z : ℝ × E × ProbabilityMeasure E ↦ refresh ((z.1, z.2.1), z.2.2)
  have hg : Measurable g := measurable_refresh.comp
    ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  have he : (W.prod (q.prod μ)).map g = μ := by
    rw [← Measure.prodAssoc_prod, Measure.map_map hg MeasurableEquiv.prodAssoc.measurable]
    exact stickLaw_refresh hs q
  have hi' : Integrable (fun z ↦ f (g z)) (W.prod (q.prod μ)) := by
    apply (integrable_map_measure hf.aestronglyMeasurable hg.aemeasurable).mp
    rwa [he]
  change (∫ p, f p ∂μ) = _
  conv_lhs => rw [← he]
  rw [integral_map hg.aemeasurable hf.aestronglyMeasurable, integral_prod _ hi']
  apply integral_congr_ae
  filter_upwards [hi'.prod_right_ae] with w hw
  exact integral_prod _ hw

theorem stick_centered_fourth (hs : 0 < s) (hm : StronglyMeasurable X)
    (hb : ∀ x, ‖X x‖ ≤ B) (hc : ∫ x, X x ∂q = 0) :
    (s + 1) * (s + 2) * (s + 3) *
        (∫ p, ‖∫ x, X x ∂(p : Measure E)‖ ^ 4 ∂stickLaw s hs q) =
      s * ((∫ x, ‖X x‖ ^ 2 ∂q) ^ 2 + 2 * ∫ x, ∫ y, ⟪X x, X y⟫ ^ 2 ∂q ∂q) +
        6 * ∫ x, ‖X x‖ ^ 4 ∂q := by
  let Y (p : ProbabilityMeasure E) := ∫ x, X x ∂(p : Measure E)
  have hY : StronglyMeasurable Y := hm.integral_kernel (κ := evaluation E)
  have hB (p : ProbabilityMeasure E) : ‖Y p‖ ≤ B := by
    simpa [Y] using norm_integral_le_of_norm_le_const (ae_of_all (p : Measure E) hb)
  have hi : MemLp X 2 q := MemLp.of_bound hm.aestronglyMeasurable B (ae_of_all _ hb)
  have h₀ : ∫ p, Y p ∂stickLaw s hs q = 0 :=
    (stick_feature_mean hs (hi.integrable (by norm_num))).trans hc
  have h₂ : (∫ p, ‖Y p‖ ^ 2 ∂stickLaw s hs q) = (∫ x, ‖X x‖ ^ 2 ∂q) / (s + 1) :=
    stick_centered_second hs hm hi hc
  have h₄ : Integrable (fun p ↦ ‖Y p‖ ^ 4) (stickLaw s hs q) :=
    (MemLp.of_bound hY.aestronglyMeasurable B (ae_of_all _ hB)).integrable_norm_pow (by decide)
  apply fourth_fixed_point hs
  refine (stick_refresh_integral hs (hY.norm.measurable.pow_const 4) h₄).trans ?_
  apply integral_congr_ae
  filter_upwards [beta_open_interval s 1] with r hr
  refine Eq.trans ?_ ((independent_fourth_integral hY hB h₀ hm hb hc r (1 - r)).trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun x ↦ integral_congr_ae (ae_of_all _ fun p ↦ ?_))
    dsimp only [Y]
    rw [refresh_feature hm hb r hr]
  · have hp (x : E) : (∫ p, ⟪X x, Y p⟫ ^ 2 ∂stickLaw s hs q) =
        (∫ y, ⟪X x, X y⟫ ^ 2 ∂q) / (s + 1) := stick_centered_inner_second hs hm hb hc _
    simp only [hp, h₂, integral_div]
    rfl

end CovarianceLoss.Dirichlet
