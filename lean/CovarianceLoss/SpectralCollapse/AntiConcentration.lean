import Mathlib.Analysis.Real.Pi.Bounds
import ProbabilityApproximation.ChenShao.UniformBerryEsseen
import CovarianceLoss.GaussianInterval.Mass










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem stdPDF_le_one (x : ℝ) : stdPDF x ≤ 1 := by
  rw [stdPDF_eq]
  have h1 : (1 : ℝ) ≤ √(2 * Real.pi) := by
    rw [Real.one_le_sqrt]
    linarith [Real.pi_gt_three]
  calc (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) ≤ 1 * 1 :=
        mul_le_mul (inv_le_one_of_one_le₀ h1)
          (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])) (Real.exp_pos _).le zero_le_one
    _ = 1 := one_mul 1

 
theorem stdCDF_sub_le {x y : ℝ} (h : x ≤ y) : stdCDF y - stdCDF x ≤ y - x := by
  have h1 := image_sub_le_mul_sub_of_deriv_le (f := stdCDF) (C := 1)
    (fun x => (hasDerivAt_stdCDF x).differentiableAt)
    (fun x => by rw [(hasDerivAt_stdCDF x).deriv]; exact stdPDF_le_one x) h
  rwa [one_mul] at h1

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {b v : ℝ}

 
private theorem abs_cdf_sum_div_sub_le (hm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (hb : ∀ i ω, |X i ω| ≤ b) (hv : 0 < v)
    (hvar : ∑ i, Var[X i; μ] = v) (x : ℝ) :
    |cdf (μ.map fun ω => ∑ i, X i ω / √v) x - stdCDF x| ≤ 30 * b / √v := by
  classical
  have hs : 0 < √v := Real.sqrt_pos.2 hv
  have hY (i : ι) : Measurable fun ω => X i ω / √v := (hm i).div_const _
  have hYb (i : ι) (ω : Ω) : |X i ω / √v| ≤ b / √v := by
    rw [abs_div, abs_of_pos hs]
    exact div_le_div_of_nonneg_right (hb i ω) hs.le
  have hYvar (i : ι) : Var[fun ω => X i ω / √v; μ] = Var[X i; μ] / v := by
    simp only [div_eq_mul_inv]
    rw [variance_mul_const, inv_pow, Real.sq_sqrt hv.le]
  have hYmean (i : ι) : ∫ ω, X i ω / √v ∂μ = 0 := by
    rw [integral_div, hmean, zero_div]
  have h3 (i : ι) : Integrable (fun ω => |X i ω / √v| ^ 3) μ :=
    Integrable.of_bound ((hY i).norm.pow_const 3).aestronglyMeasurable ((b / √v) ^ 3)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hYb i ω) 3)
  have hsum : ∑ i, Var[fun ω => X i ω / √v; μ] = 1 := by
    simp only [hYvar]
    rw [← Finset.sum_div, hvar, div_self hv.ne']
  have hBE := uniformBerryEsseen_thirdMoment (μ := μ) (X := fun i ω => X i ω / √v)
    (fun i => MemLp.of_bound (hY i).aestronglyMeasurable _ (ae_of_all _ (hYb i))) hY
    (hind.comp (fun _ t => t / √v) fun _ => measurable_id.div_const _) hYmean hsum h3 x
  refine hBE.trans ?_
  have hthird : thirdMomentSum (X := fun i ω => X i ω / √v) μ ≤ b / √v := by
    have h1 (i : ι) : ∫ ω, |X i ω / √v| ^ 3 ∂μ ≤ b / √v * Var[fun ω => X i ω / √v; μ] := by
      rw [variance_of_integral_eq_zero (hY i).aemeasurable (hYmean i), ← integral_const_mul]
      refine integral_mono (h3 i) ((MemLp.of_bound (hY i).aestronglyMeasurable _
        (ae_of_all _ (hYb i))).integrable_sq.const_mul _) fun ω => ?_
      change |X i ω / √v| ^ 3 ≤ b / √v * (X i ω / √v) ^ 2
      rw [← sq_abs (X i ω / √v), pow_succ']
      exact mul_le_mul_of_nonneg_right (hYb i ω) (sq_nonneg _)
    calc thirdMomentSum (X := fun i ω => X i ω / √v) μ
        ≤ ∑ i, b / √v * Var[fun ω => X i ω / √v; μ] := Finset.sum_le_sum fun i _ => h1 i
      _ = b / √v := by rw [← Finset.mul_sum, hsum, mul_one]
  calc thirdMomentBerryEsseenConstant * thirdMomentSum (X := fun i ω => X i ω / √v) μ
      ≤ 30 * (b / √v) := by
        rw [thirdMomentBerryEsseenConstant]
        exact mul_le_mul_of_nonneg_left hthird (by norm_num)
    _ = 30 * b / √v := by ring




theorem measureReal_abs_add_sum_le (hm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (hb : ∀ i ω, |X i ω| ≤ b) (hv : 0 < v)
    (hvar : ∑ i, Var[X i; μ] = v) (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | |c + ∑ i, X i ω| ≤ r} ≤ (2 * r + 60 * b) / √v := by
  have hs : 0 < √v := Real.sqrt_pos.2 hv
  have hS : Measurable fun ω => ∑ i, X i ω / √v :=
    Finset.measurable_fun_sum _ fun i _ => (hm i).div_const _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set x := (-r - c) / √v - ε with hx
  set y := (r - c) / √v with hy
  have hxy : x ≤ y := by
    have h1 : (-r - c) / √v ≤ (r - c) / √v := div_le_div_of_nonneg_right (by linarith) hs.le
    linarith
  have hsub : {ω | |c + ∑ i, X i ω| ≤ r} ⊆ (fun ω => ∑ i, X i ω / √v) ⁻¹' Set.Ioc x y := by
    intro ω hω
    rw [Set.mem_ofPred_eq, abs_le] at hω
    rw [Set.mem_preimage, ← Finset.sum_div, Set.mem_Ioc]
    constructor
    · have h1 : (-r - c) / √v ≤ (∑ i, X i ω) / √v :=
        div_le_div_of_nonneg_right (by linarith [hω.1]) hs.le
      linarith
    · exact div_le_div_of_nonneg_right (by linarith [hω.2]) hs.le
  have h1 : μ.real {ω | |c + ∑ i, X i ω| ≤ r} ≤
      (μ.map fun ω => ∑ i, X i ω / √v).real (Set.Ioc x y) := by
    rw [map_measureReal_apply hS measurableSet_Ioc]
    exact measureReal_mono hsub
  have h2 : (μ.map fun ω => ∑ i, X i ω / √v).real (Set.Ioc x y) =
      cdf (μ.map fun ω => ∑ i, X i ω / √v) y - cdf (μ.map fun ω => ∑ i, X i ω / √v) x := by
    rw [cdf_eq_real, cdf_eq_real, ← Set.Iic_sdiff_Iic,
      measureReal_sdiff (Set.Iic_subset_Iic.2 hxy) measurableSet_Iic]
  have h3 := abs_le.1 (abs_cdf_sum_div_sub_le hm hind hmean hb hv hvar y)
  have h4 := abs_le.1 (abs_cdf_sum_div_sub_le hm hind hmean hb hv hvar x)
  have h5 := stdCDF_sub_le hxy
  have h6 : y - x = 2 * r / √v + ε := by
    rw [hx, hy]
    ring
  have h7 : (2 * r + 60 * b) / √v = 2 * r / √v + 2 * (30 * b / √v) := by ring
  linarith [h3.1, h3.2, h4.1, h4.2]

end CovarianceLoss.GaussianInterval
