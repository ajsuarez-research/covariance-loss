import CovarianceLoss.GaussianSum
import CovarianceLoss.GaussianUpdate

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace CovarianceLoss.GaussianInterval.GaussianLocation

noncomputable def innovations (n k : ℕ) (v : ℝ≥0) : Measure (Fin k → ℝ) :=
  Measure.pi fun i : Fin k ↦ gaussianReal 0 (incrementVar (n + i.val) v)

theorem independent_innovations (n k : ℕ) (v : ℝ≥0) :
    iIndepFun (fun i : Fin k ↦ fun x : Fin k → ℝ ↦ x i) (innovations n k v) :=
  iIndepFun_pi (μ := fun i : Fin k ↦ gaussianReal 0 (incrementVar (n + i.val) v))
    (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)

theorem innovation_law (n k : ℕ) (v : ℝ≥0) (i : Fin k) :
    (innovations n k v).map (fun x ↦ x i) = gaussianReal 0 (incrementVar (n + i.val) v) :=
  (measurePreserving_eval (fun i : Fin k ↦ gaussianReal 0 (incrementVar (n + i.val) v)) i).map_eq

noncomputable def time (n k : ℕ) : ℝ≥0 :=
  ∑ j ∈ range k, (((n : ℝ≥0) + j + 1) ^ 2)⁻¹

theorem time_real (n k : ℕ) :
    (time n k : ℝ) = ∑ j ∈ range k, (((n : ℝ) + j + 1) ^ 2)⁻¹ := by
  simp [time]

theorem time_pos (n : ℕ) {k : ℕ} (hk : 0 < k) : 0 < time n k :=
  sum_pos (fun _ _ ↦ by positivity) (nonempty_range_iff.mpr hk.ne')

noncomputable def forecast (n k : ℕ) (x : ℝ) (v : ℝ≥0) : Measure ℝ :=
  (innovations n k v).map (fun e ↦ x + ∑ i, e i)

theorem forecast_law (n k : ℕ) (x : ℝ) (v : ℝ≥0) :
    forecast n k x v = gaussianReal x (v * time n k) := by
  unfold forecast innovations
  rw [← Function.comp_def (fun z ↦ x + z) (fun e : Fin k → ℝ ↦ ∑ i, e i),
    ← Measure.map_map (by fun_prop) (by fun_prop),
    gaussian_sum_law (fun _ : Fin k ↦ 0) (fun i ↦ incrementVar (n + i.val) v),
    gaussianReal_map_const_add, sum_const_zero, zero_add]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ incrementVar (n + i) v)]
  simp [incrementVar, time, mul_sum, div_eq_mul_inv]

theorem forecast_zero (n : ℕ) (x : ℝ) (v : ℝ≥0) :
    forecast n 0 x v = Measure.dirac x := by
  simp [forecast_law, time, gaussianReal_zero_var]

theorem forecast_succ (n k : ℕ) (x : ℝ) (v : ℝ≥0) :
    forecast n (k + 1) x v = (forecast n k x v).bind
      (fun z ↦ (gaussianReal z v).map (update (n + k) z)) := by
  simp only [forecast_law, update_law, gaussian_mixture]
  simp [time, sum_range_succ, incrementVar, div_eq_mul_inv, mul_add]

theorem forecast_variance (n k : ℕ) (x : ℝ) (v : ℝ≥0) :
    Var[id; forecast n k x v] =
      (v : ℝ) * ∑ j ∈ range k, (((n : ℝ) + j + 1) ^ 2)⁻¹ := by
  rw [forecast_law, variance_id_gaussianReal, NNReal.coe_mul, time_real]

end CovarianceLoss.GaussianInterval.GaussianLocation
