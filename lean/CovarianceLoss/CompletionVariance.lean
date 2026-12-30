import CovarianceLoss.HorizonVariance
import CovarianceLoss.StickKernel
import CovarianceLoss.StickFeatureMoments

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.HilbertCoupling

namespace CovarianceLoss.Dirichlet

variable {Ω E H : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {s : ℝ} {Φ : E → H} {q : Measure E} [IsProbabilityMeasure q]

theorem stick_feature_variance (hs : 0 < s) (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 q) :
    featureVariance (stickLaw s hs q) (fun p ↦ ∫ y, Φ y ∂(p : Measure E)) =
      featureVariance q Φ / (s + 1) := by
  have hb : BetaMarginals (stickLaw s hs q) (evaluation E) q s := stickLaw_beta hs q
  have hm := mixture_of_rectangles hs (rectangles_of_beta hs hb)
  have hi' : MemLp Φ 2 (evaluation E ∘ₘ stickLaw s hs q) := by rwa [hm]
  have hX := memLp_feature_mean (M := evaluation E) (μ := stickLaw s hs q) hi'
  simp only [evaluation_apply] at hX
  rw [featureVariance_eq hX, stick_feature_mean hs (hi.integrable (by norm_num))]
  simpa only [evaluation_apply] using variance_of_beta hs hb hΦ hi

variable [StandardBorelSpace E] [Nonempty E] {Q : Kernel Ω E} [IsMarkovKernel Q]

omit [IsProbabilityMeasure q] in
theorem completion_variance (hs : 0 < s) (hm : Q ∘ₘ μ = q)
    (hΦ : StronglyMeasurable Φ) (hi : MemLp Φ 2 q) :
    let Y := fun p : ProbabilityMeasure E ↦ ∫ y, Φ y ∂(p : Measure E)
    let X := fun z ↦ ∫ y, Φ y ∂Q z
    featureVariance (stickKernel s hs Q ∘ₘ μ) Y =
      featureVariance q Φ / (s + 1) + s / (s + 1) * featureVariance μ X := by
  intro Y X
  let K := stickKernel s hs Q
  have hm' : evaluation E ∘ₘ (K ∘ₘ μ) = q := by
    unfold K
    rw [Measure.comp_assoc, stickKernel_mean, hm]
  have hiY : MemLp Y 2 (K ∘ₘ μ) := by
    have h2 : MemLp Φ 2 (evaluation E ∘ₘ (K ∘ₘ μ)) := by rwa [hm']
    simpa only [Y, evaluation_apply] using
      memLp_feature_mean (M := evaluation E) (μ := K ∘ₘ μ) h2
  have hi' : MemLp Φ 2 (Q ∘ₘ μ) := by rwa [hm]
  have hr : ∀ᵐ z ∂μ, MemLp Φ 2 (Q z) := by
    filter_upwards [Measure.ae_integrable_of_integrable_comp hi'.norm.integrable_sq] with z hz
    exact (memLp_two_iff_integrable_sq_norm hΦ.aestronglyMeasurable).2 hz
  have hv := (mixture_featureVariance (Q := K) (μ := μ) rfl hiY).2.2.2
  have he : (fun z ↦ featureVariance (K z) Y) =ᵐ[μ]
      fun z ↦ featureVariance (Q z) Φ / (s + 1) :=
    hr.mono fun z hz ↦ stick_feature_variance (q := Q z) hs hΦ hz
  have hx : (fun z ↦ ∫ p, Y p ∂K z) =ᵐ[μ] X :=
    hr.mono fun z hz ↦ stick_feature_mean (q := Q z) hs (hz.integrable (by norm_num))
  have hx' : featureVariance μ (fun z ↦ ∫ p, Y p ∂K z) = featureVariance μ X := by
    unfold featureVariance
    rw [integral_congr_ae hx]
    congr 1
    apply integral_congr_ae
    filter_upwards [hx] with z hz
    exact congrArg (fun y ↦ ‖y‖ ^ 2) hz
  rw [integral_congr_ae he, integral_div, (mixture_featureVariance hm hi).2.2.2, hx'] at hv
  change featureVariance (K ∘ₘ μ) Y = _
  change (featureVariance q Φ - featureVariance μ X) / (s + 1) =
    featureVariance (K ∘ₘ μ) Y - featureVariance μ X at hv
  rw [eq_add_of_sub_eq' hv.symm]
  field_simp
  ring

end CovarianceLoss.Dirichlet
