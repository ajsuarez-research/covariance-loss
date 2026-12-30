import Mathlib.Probability.Distributions.Gaussian.Real

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace CovarianceLoss.GaussianInterval.GaussianLocation

noncomputable def update (m : ℕ) (x y : ℝ) : ℝ := x + (y - x) / (m + 1)

noncomputable def incrementVar (m : ℕ) (v : ℝ≥0) : ℝ≥0 := v / (m + 1) ^ 2

theorem increment_law (m : ℕ) (x : ℝ) (v : ℝ≥0) :
    (gaussianReal x v).map (fun y ↦ update m x y - x) = gaussianReal 0 (incrementVar m v) := by
  simp only [update, add_sub_cancel_left]
  rw [← Function.comp_def (fun z : ℝ ↦ z / (m + 1)) (fun y : ℝ ↦ y - x),
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_sub_const,
    gaussianReal_map_div_const, sub_self, zero_div]
  congr 1

theorem update_law (m : ℕ) (x : ℝ) (v : ℝ≥0) :
    (gaussianReal x v).map (update m x) = gaussianReal x (incrementVar m v) := by
  have h := congrArg (Measure.map (fun z : ℝ ↦ x + z)) (increment_law m x v)
  rw [Measure.map_map (by fun_prop) (by unfold update; fun_prop),
    gaussianReal_map_const_add, zero_add] at h
  simpa [Function.comp_def] using h

theorem gaussian_mixture (x : ℝ) (u v : ℝ≥0) :
    (gaussianReal x u).bind (fun z ↦ gaussianReal z v) = gaussianReal x (u + v) := by
  have h := gaussianReal_conv_gaussianReal (m₁ := x) (m₂ := 0) (v₁ := u) (v₂ := v)
  rw [add_zero] at h
  rw [← h]
  change _ = ((gaussianReal x u).prod (gaussianReal 0 v)).map (fun p ↦ p.1 + p.2)
  rw [Measure.prod_eq_of_sfinite, Measure.map_bind Measurable.map_prodMk_left.aemeasurable
    (by fun_prop)]
  congr 1
  funext z
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  change _ = (gaussianReal 0 v).map (fun y ↦ z + y)
  rw [gaussianReal_map_const_add, zero_add]

theorem mixed_predictive (m : ℕ) (x : ℝ) (v : ℝ≥0) :
    (gaussianReal x v).bind (fun y ↦ gaussianReal (update m x y) v) =
      gaussianReal x (incrementVar m v + v) := by
  rw [← gaussian_mixture, ← update_law, Measure.bind_map (by unfold update; fun_prop)]
  exact (measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)).aemeasurable

theorem variance_mixed_predictive (m : ℕ) (x : ℝ) (v : ℝ≥0) :
    Var[id; (gaussianReal x v).bind (fun y ↦ gaussianReal (update m x y) v)] =
      Var[id; gaussianReal x v] + (v : ℝ) / (m + 1) ^ 2 := by
  rw [mixed_predictive, variance_id_gaussianReal, variance_id_gaussianReal]
  simp [incrementVar, add_comm]

theorem not_martingale (m : ℕ) (x : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    (gaussianReal x v).bind (fun y ↦ gaussianReal (update m x y) v) ≠ gaussianReal x v := by
  intro h
  have he := variance_mixed_predictive m x v
  rw [h] at he
  have hp : 0 < (v : ℝ) / (m + 1) ^ 2 := by positivity
  exact (ne_of_lt (lt_add_of_pos_right _ hp)) he

end CovarianceLoss.GaussianInterval.GaussianLocation
