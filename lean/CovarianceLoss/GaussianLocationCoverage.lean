import CovarianceLoss.GaussianForecast
import CovarianceLoss.GaussianInterval.CellCoverage
import CovarianceLoss.GaussianInterval.PosteriorLaw
import CovarianceLoss.GaussianInterval.RandomLaw
import CovarianceLoss.GaussianInterval.WassersteinLine
import CovarianceLoss.SpectralCollapse.StepCoverage

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Real

namespace CovarianceLoss.GaussianInterval.GaussianLocation

theorem translated_quantile (x : ℝ) {v : ℝ≥0} (hv : 0 < v) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    lawQuantile (gaussianReal x v) p = x + √v * normalQuantile p := by
  have h := lawQuantile_map_const_add (gaussianReal 0 v) x hp
  rwa [gaussianReal_map_const_add, zero_add,
    SpectralCollapse.StepWeights.lawQuantile_gaussianReal_var hv.ne' hp] at h

theorem equalTailed_forecast (n : ℕ) {k : ℕ} (hk : 0 < k) (x : ℝ)
    {v : ℝ≥0} (hv : 0 < v) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    equalTailed (forecast n k x v) α =
      Icc (x - √((v : ℝ) * time n k) * normalQuantile (1 - α / 2))
        (x + √((v : ℝ) * time n k) * normalQuantile (1 - α / 2)) := by
  have hp : α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hα.1, by linarith [hα.2]⟩
  have hq : 1 - α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.2 hp.2, sub_lt_self _ hp.1⟩
  have hvt := mul_pos hv (time_pos n hk)
  rw [equalTailed, forecast_law, translated_quantile x hvt hp, translated_quantile x hvt hq,
    NNReal.coe_mul, normalQuantile_one_sub hp.1 hp.2, mul_neg, sub_neg_eq_add]

noncomputable def coverage (n k : ℕ) (μ : ℝ) (v : ℝ≥0) (α : ℝ) : ℝ :=
  (Measure.pi fun _ : Fin n ↦ gaussianReal μ v).real
    {x | μ ∈ equalTailed (forecast n k ((n : ℝ)⁻¹ * ∑ i, x i) v) α}

theorem coverage_eq {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (μ : ℝ)
    {v : ℝ≥0} (hv : 0 < v) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    coverage n k μ v α =
      2 * stdCDF (normalQuantile (1 - α / 2) * √((n : ℝ) * time n k)) - 1 := by
  let z := normalQuantile (1 - α / 2)
  let r := √((v : ℝ) * time n k) * z
  have hz : 0 < z := (gaussianReal_Icc_normalQuantile hα).2
  have hr : 0 ≤ r := mul_nonneg (Real.sqrt_nonneg _) hz.le
  have he : {x : Fin n → ℝ | μ ∈ equalTailed (forecast n k ((n : ℝ)⁻¹ * ∑ i, x i) v) α} =
      (fun x : Fin n → ℝ ↦ (n : ℝ)⁻¹ * ∑ i, x i) ⁻¹' Icc (μ - r) (μ + r) := by
    ext x
    rw [mem_ofPred, equalTailed_forecast n hk _ hv hα, mem_Icc, mem_preimage, mem_Icc]
    change _ - r ≤ μ ∧ μ ≤ _ + r ↔ _
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have hvar : (v / n : ℝ≥0) ≠ 0 := by positivity
  have hm := gaussianReal_real_Icc_centered μ hvar hr
  rw [← sample_mean_law hn μ v, Measure.real, Measure.map_apply (by fun_prop) measurableSet_Icc,
    NNReal.coe_div, NNReal.coe_natCast] at hm
  rw [coverage, he, Measure.real, hm]
  have heq : r / √((v : ℝ) / n) = z * √((n : ℝ) * time n k) := by
    dsimp [r]
    rw [Real.sqrt_mul v.coe_nonneg, Real.sqrt_div v.coe_nonneg,
      Real.sqrt_mul (Nat.cast_nonneg _)]
    field_simp
  rw [heq]

end CovarianceLoss.GaussianInterval.GaussianLocation
