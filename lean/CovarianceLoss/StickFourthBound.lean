import CovarianceLoss.StickFourthMoment
import CovarianceLoss.CenteredFourthBound
import CovarianceLoss.FourthEnvelope

open MeasureTheory
open CovarianceLoss.HilbertCoupling

namespace CovarianceLoss.Dirichlet

variable {E H : Type*} [MeasurableSpace E] {q : Measure E} [IsProbabilityMeasure q]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : E → H} {B s : ℝ}

theorem stick_fourth_bound (hs : 0 < s) (hm : StronglyMeasurable Φ) (hb : ∀ x, ‖Φ x‖ ≤ B)
    (q : Measure E) [IsProbabilityMeasure q] :
    (s + 1) * (s + 2) * (s + 3) *
        (∫ p, ‖(∫ x, Φ x ∂(p : Measure E)) - ∫ x, Φ x ∂q‖ ^ 4 ∂stickLaw s hs q) ≤
      B ^ 4 * fourthEnvelope s := by
  let m := ∫ x, Φ x ∂q
  let u := B ^ 2 - ‖m‖ ^ 2
  let X := fun x ↦ Φ x - m
  have hi : MemLp Φ 2 q := MemLp.of_bound hm.aestronglyMeasurable B (ae_of_all _ hb)
  have hx : MemLp X 2 q := hi.sub (memLp_const m)
  have hb' : ‖m‖ ≤ B := by simpa [m] using norm_integral_le_of_norm_le_const (ae_of_all q hb)
  have hX (x : E) : ‖X x‖ ≤ B + B := (norm_sub_le _ _).trans (add_le_add (hb x) hb')
  have he (p : Measure E) [IsProbabilityMeasure p] :
      (∫ x, X x ∂p) = (∫ x, Φ x ∂p) - m := by
    unfold X
    rw [integral_sub (Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all p hb))
      (integrable_const _), integral_const, probReal_univ, one_smul]
  have hc : ∫ x, X x ∂q = 0 := (he q).trans (sub_self m)
  have hv : (∫ x, ‖X x‖ ^ 2 ∂q) ≤ u := by
    refine (featureVariance_eq hi).symm.le.trans (sub_le_sub ?_ le_rfl)
    simpa using integral_mono hi.norm.integrable_sq (integrable_const (B ^ 2))
      (fun x ↦ pow_le_pow_left₀ (norm_nonneg _) (hb x) 2)
  have hu : 0 ≤ u := (integral_nonneg fun _ ↦ sq_nonneg _).trans hv
  have hub : u ≤ B ^ 2 := sub_le_self _ (sq_nonneg _)
  have hw := centered_fourth_le hx hc m (fun x ↦ by simpa [X] using hb x)
  have hf := stick_centered_fourth (X := X) hs (hm.sub stronglyMeasurable_const) hX hc
  change _ * (∫ p, ‖(∫ x, Φ x ∂(p : Measure E)) - m‖ ^ 4 ∂stickLaw s hs q) ≤ _
  simp_rw [← he]
  rw [hf, show B ^ 4 = (B ^ 2) ^ 2 by ring]
  refine le_trans (fourth_numerator_le hs (integral_nonneg fun _ ↦ sq_nonneg _)
    hv hub (pair_second_le hx) ?_) (fourth_quadratic_le hu hub s)
  rwa [show B ^ 2 - u = ‖m‖ ^ 2 by unfold u; ring]

theorem stick_scaled_fourth_bound (hs : 0 < s) (hm : StronglyMeasurable Φ) (hb : ∀ x, ‖Φ x‖ ≤ B)
    (q : Measure E) [IsProbabilityMeasure q] {t : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) :
    (∫ p, ‖Real.sqrt t • ((∫ x, Φ x ∂(p : Measure E)) - ∫ x, Φ x ∂q)‖ ^ 4 ∂stickLaw s hs q) ≤
        t ^ 2 * B ^ 4 * fourthEnvelope s / ((s + 1) * (s + 2) * (s + 3)) ∧
      t ^ 2 * B ^ 4 * fourthEnvelope s / ((s + 1) * (s + 2) * (s + 3)) ≤ 3 * B ^ 4 := by
  have he : ‖Real.sqrt t‖ ^ 4 = t ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt ht]
  constructor
  · simp_rw [norm_smul, mul_pow, he]
    rw [integral_const_mul, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (stick_fourth_bound hs hm hb q) (sq_nonneg t)]
  · rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (scaled_fourth_envelope_lt hs ht hts).le
      (by positivity : 0 ≤ B ^ 4)]

end CovarianceLoss.Dirichlet
