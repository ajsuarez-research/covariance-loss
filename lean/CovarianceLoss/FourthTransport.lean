import CovarianceLoss.CellCoupling
import CovarianceLoss.TransportDef

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace CovarianceLoss.HilbertCoupling

variable {H : Type*} [NormedAddCommGroup H]

theorem dist_square_fourth_le (x y : H) {r : ℝ} (hr : 0 < r) :
    dist x y ^ 2 ≤ r * (‖x‖ ^ 4 + ‖y‖ ^ 4) + 2 / r := by
  have h (u : ℝ) : 2 * u ^ 2 ≤ r * u ^ 4 + 1 / r := by
    rw [add_comm (r * u ^ 4), ← sub_le_iff_le_add, le_div_iff₀ hr]
    linarith only [sq_nonneg (r * u ^ 2 - 1)]
  have hxy : dist x y ≤ ‖x‖ + ‖y‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
  rw [show 2 / r = 1 / r + 1 / r by ring]
  linarith only [h ‖x‖, h ‖y‖, pow_le_pow_left₀ dist_nonneg hxy 2, sq_nonneg (‖x‖ - ‖y‖)]

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem coupling_cost_fourth_le {P Q : Measure H} {γ : Measure (H × H)} [IsProbabilityMeasure γ]
    (hx : γ.fst = P) (hy : γ.snd = Q) {K : ℝ≥0}
    (hP : (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂P) ≤ K)
    (hQ : (∫⁻ z, ENNReal.ofReal (‖z‖ ^ 4) ∂Q) ≤ K) {r : ℝ} (hr : 0 < r) :
    quadraticTransportSq P Q ≤ ENNReal.ofReal (r ^ 2) + ENNReal.ofReal r * (K + K : ℝ≥0∞) +
      ENNReal.ofReal (2 / r) * γ {z | r < dist z.1 z.2} := by
  let A := {z : H × H | r < dist z.1 z.2}
  let f := fun x : H ↦ ENNReal.ofReal (‖x‖ ^ 4)
  have hm : Measurable f := (measurable_id.norm.pow_const 4).ennreal_ofReal
  have ha : MeasurableSet A := measurableSet_lt measurable_const (measurable_fst.dist measurable_snd)
  have h₁ : (∫⁻ z, f z.1 ∂γ) ≤ K := by
    rw [← lintegral_map hm measurable_fst, show γ.map Prod.fst = P from hx]
    exact hP
  have h₂ : (∫⁻ z, f z.2 ∂γ) ≤ K := by
    rw [← lintegral_map hm measurable_snd, show γ.map Prod.snd = Q from hy]
    exact hQ
  refine le_trans (iInf_le_of_le γ (iInf_le_of_le ‹IsProbabilityMeasure γ›
    (iInf_le_of_le hx (iInf_le_of_le hy le_rfl)))) ?_
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (r ^ 2) + ENNReal.ofReal r * (f z.1 + f z.2) +
          A.indicator (fun _ ↦ ENNReal.ofReal (2 / r)) z ∂γ := by
      refine lintegral_mono fun z ↦ ?_
      rw [edist_dist, ← ENNReal.ofReal_pow dist_nonneg]
      by_cases h : z ∈ A
      · rw [indicator_of_mem h]
        refine le_trans (ENNReal.ofReal_le_ofReal (dist_square_fourth_le z.1 z.2 hr)) ?_
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hr.le,
          ENNReal.ofReal_add (by positivity) (by positivity)]
        exact add_le_add_left le_add_self _
      · have hd : dist z.1 z.2 ≤ r := le_of_not_gt h
        exact le_trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg hd 2))
          (le_trans le_self_add le_self_add)
    _ ≤ _ := by
      rw [lintegral_add_right _ (measurable_const.indicator ha),
        lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator_const ha,
        lintegral_add_left (show Measurable (fun z : H × H ↦ f z.1) from hm.comp measurable_fst)]
      exact add_le_add_left (add_le_add_right (mul_le_mul_right (add_le_add h₁ h₂) _) _) _

end CovarianceLoss.HilbertCoupling
