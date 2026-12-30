import CovarianceLoss.ClippedDecomposition
import CovarianceLoss.GaussianInterval.WassersteinLine

open MeasureTheory ProbabilityTheory Set Filter Topology
open CovarianceLoss.JointPath
open scoped ENNReal NNReal Real

namespace CovarianceLoss.GaussianInterval.Clipped

open HarmonicRule

universe u

theorem scaled_distance (ν : Measure ℝ) [IsProbabilityMeasure ν] {r : ℝ} (hr : 0 < r) :
    wassersteinTwo (ν.map fun x => r * x) ν =
      (ENNReal.ofReal ((r-1)^2) * ∫⁻ z, ENNReal.ofReal (z ^ 2) ∂ν) ^ (1 / 2 : ℝ) := by
  have hm : Measurable (fun z : ℝ => ENNReal.ofReal (z ^ 2)) := by fun_prop
  rw [wassersteinTwo, quadraticTransportSq_eq_lintegral_lawQuantile,
    ← lintegral_comp_lawQuantile ν hm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
  rw [lawQuantile_map_const_mul ν hr hp, ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  ring

theorem affine_distance_le (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r : ℝ} (hr : 0 < r) (d : ℝ) :
    wassersteinTwo (μ.map fun x => r * x + d) ν ≤
      ENNReal.ofReal |d| + (ENNReal.ofReal r * wassersteinTwo μ ν +
        (ENNReal.ofReal ((r-1)^2) * ∫⁻ z, ENNReal.ofReal (z ^ 2) ∂ν) ^ (1 / 2 : ℝ)) := by
  let T : ℝ → ℝ := fun z => r * z
  have ht : Measurable T := by unfold T; fun_prop
  have hμ := (Measure.isProbabilityMeasure_map_iff (μ := μ) ht.aemeasurable).mpr inferInstance
  have hν := (Measure.isProbabilityMeasure_map_iff (μ := ν) ht.aemeasurable).mpr inferInstance
  have hd := wassersteinTwo_map_const_add_const_add (μ.map T) d 0
  rw [Measure.map_map (by fun_prop) ht, sub_zero] at hd
  simp only [Function.comp_def, zero_add, add_comm d] at hd
  rw [show (fun x : ℝ => x) = id from rfl, Measure.map_id] at hd
  refine (wassersteinTwo_triangle _ (μ.map T) ν).trans (add_le_add hd.le ?_)
  refine (wassersteinTwo_triangle _ (ν.map T) ν).trans_eq ?_
  rw [wassersteinTwo_map_const_mul μ ν hr, scaled_distance ν hr]

theorem tendsto_affine_distance {μ : ℕ → ProbabilityMeasure ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {r d : ℕ → ℝ} (hi : Integrable (fun x => x ^ 2) ν)
    (hμ : Tendsto (fun i => wassersteinTwo (μ i) ν) atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 1)) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun i => wassersteinTwo ((μ i : Measure ℝ).map fun x => r i * x + d i) ν)
      atTop (𝓝 0) := by
  have hfin : (∫⁻ z, ENNReal.ofReal (z ^ 2) ∂ν) ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  have h₁ := ENNReal.tendsto_ofReal hd.abs
  have h₂ := ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal hr) (Or.inr ENNReal.zero_ne_top) hμ
    (Or.inr ENNReal.ofReal_ne_top)
  have h₃ := ENNReal.Tendsto.mul_const
    (ENNReal.tendsto_ofReal ((hr.sub_const 1).pow 2)) (Or.inr hfin)
  have h₄ := (ENNReal.continuous_rpow_const (y := 1 / 2)).continuousAt.tendsto.comp h₃
  have h := h₁.add (h₂.add h₄)
  simp only [Function.comp_def, abs_zero, sub_self, zero_pow (by decide : 2 ≠ 0),
    ENNReal.ofReal_zero, zero_mul, mul_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2),
    add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun i => bot_le) ?_
  filter_upwards [hr.eventually_const_lt one_pos] with i hri
  exact affine_distance_le (μ i) ν hri (d i)

end CovarianceLoss.GaussianInterval.Clipped
