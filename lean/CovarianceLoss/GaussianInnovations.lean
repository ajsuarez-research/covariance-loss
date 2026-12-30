import CovarianceLoss.GaussianForecast

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace CovarianceLoss.GaussianInterval.GaussianLocation

theorem update_arithmetic_mean {m : ℕ} (hm : 0 < m) (y : Fin (m + 1) → ℝ) :
    update m ((m : ℝ)⁻¹ * ∑ i : Fin m, y i.castSucc) (y (Fin.last m)) =
      ((m : ℝ) + 1)⁻¹ * ∑ i, y i := by
  rw [Fin.sum_univ_castSucc y, update]
  have hm' : (m : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem independent_of_past (n k : ℕ) (v : ℝ≥0) (i : Fin k) :
    IndepFun (fun e : Fin k → ℝ ↦ fun j : ↥(Finset.Iio i) ↦ e j)
      (fun e ↦ e i) (innovations n k v) := by
  have hd : Disjoint (Finset.Iio i) ({i} : Finset (Fin k)) := by simp
  have h := (independent_innovations n k v).indepFun_finset _ _ hd (fun j ↦ measurable_pi_apply j)
  exact h.comp measurable_id (measurable_pi_apply (⟨i, by simp⟩ : ↥({i} : Finset (Fin k))))

theorem simulated_observation (m : ℕ) (x : ℝ) (v : ℝ≥0) :
    (gaussianReal 0 (incrementVar m v)).map (fun e ↦ x + (m + 1) * e) = gaussianReal x v := by
  rw [← Function.comp_def (fun z ↦ x + z) (fun e : ℝ ↦ (m + 1) * e),
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add, mul_zero, zero_add]
  congr 1
  apply NNReal.eq
  simp [incrementVar]
  field_simp

theorem simulated_update (m : ℕ) (x e : ℝ) :
    update m x (x + (m + 1) * e) = x + e := by
  have h : (m : ℝ) + 1 ≠ 0 := by positivity
  simp [update, mul_div_cancel_left₀ _ h]

theorem unbounded_feature (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) (B : ℝ) :
    0 < gaussianReal μ v {x | B < |x|} := by
  refine pos_iff_ne_zero.2 fun he ↦ ENNReal.top_ne_zero ?_
  have hh := gaussianReal_absolutelyContinuous' μ hv.ne' he
  rw [← Real.volume_Ioi (a := B)]
  exact measure_mono_null (fun x hx ↦ lt_of_lt_of_le hx (le_abs_self x)) hh

theorem unbounded_sample_mean {n : ℕ} (hn : 0 < n) (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) (B : ℝ) :
    0 < (Measure.pi fun _ : Fin n ↦ gaussianReal μ v) {x | B < |(n : ℝ)⁻¹ * ∑ i, x i|} := by
  have h := unbounded_feature μ (v := v / n) (by positivity) B
  rwa [← sample_mean_law hn μ v, Measure.map_apply (by fun_prop)
    (measurableSet_lt measurable_const continuous_abs.measurable)] at h

end CovarianceLoss.GaussianInterval.GaussianLocation
