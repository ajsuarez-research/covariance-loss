import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace CovarianceLoss.GaussianInterval.GaussianLocation

theorem gaussian_sum_law {ι : Type*} [Fintype ι] (m : ι → ℝ) (v : ι → ℝ≥0)
    (s : Finset ι) :
    (Measure.pi fun i ↦ gaussianReal (m i) (v i)).map (fun x ↦ ∑ i ∈ s, x i) =
      gaussianReal (∑ i ∈ s, m i) (∑ i ∈ s, v i) := by
  classical
  let P (i : ι) := gaussianReal (m i) (v i)
  let X (i : ι) (x : ι → ℝ) := x i
  have hm (i : ι) : Measurable (X i) := measurable_pi_apply i
  have hind : iIndepFun X (Measure.pi P) :=
    iIndepFun_pi (μ := P) (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hmap (i : ι) : (Measure.pi P).map (X i) = P i :=
    (measurePreserving_eval P i).map_eq
  change (Measure.pi P).map (fun x ↦ ∑ i ∈ s, X i x) = _
  simp only [← Finset.sum_apply]
  induction s using Finset.induction_on with
  | empty => simp [Measure.map_const, gaussianReal_zero_var]
  | @insert i s hi ih =>
    have hsum : Measurable (∑ j ∈ s, X j) := by fun_prop
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi,
      (hind.indepFun_finsetSum_of_notMem hm hi).symm.map_add_eq_map_conv_map (hm i) hsum,
      hmap, ih]
    exact gaussianReal_conv_gaussianReal

theorem sample_mean_law {n : ℕ} (hn : 0 < n) (μ : ℝ) (v : ℝ≥0) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal μ v).map (fun x ↦ (n : ℝ)⁻¹ * ∑ i, x i) =
      gaussianReal μ (v / n) := by
  rw [← Function.comp_def (fun y : ℝ ↦ (n : ℝ)⁻¹ * y) (fun x : Fin n → ℝ ↦ ∑ i, x i),
    ← Measure.map_map (by fun_prop) (by fun_prop),
    gaussian_sum_law (fun _ ↦ μ) (fun _ ↦ v), gaussianReal_map_const_mul]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  congr 1
  · simp [nsmul_eq_mul, hn']
  · apply NNReal.eq
    simp [nsmul_eq_mul]
    field_simp

end CovarianceLoss.GaussianInterval.GaussianLocation
