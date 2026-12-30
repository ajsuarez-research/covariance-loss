import CovarianceLoss.Intervention.Exceedance
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Prod













namespace CovarianceLoss.Intervention

open MeasureTheory Filter Finset
open scoped Topology ENNReal

section Pathwise

 
theorem integral_level {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    ∫ t in (0 : ℝ)..1, (if t < c then (1 : ℝ) else 0) = c := by
  have h2 : (fun t : ℝ => if t < c then (1 : ℝ) else 0) = (Set.Iio c).indicator 1 := by
    funext t
    simp [Set.indicator_apply]
  rw [h2, intervalIntegral.integral_of_le zero_le_one, integral_indicator_one measurableSet_Iio,
    measureReal_restrict_apply measurableSet_Iio]
  have h3 : (Set.Iio c ∩ Set.Ioc (0 : ℝ) 1 : Set ℝ) = Set.Ioo 0 c := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans h1⟩⟩
  rw [h3, Real.volume_real_Ioo_of_le h0, sub_zero]



theorem sum_weight_eq_integral {u : ℕ → ℝ} (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1) (n : ℕ) :
    ∑ i ∈ range n, u i = ∫ t in (0 : ℝ)..1, ∑ i ∈ range n, if t < u i then (1 : ℝ) else 0 := by
  rw [intervalIntegral.integral_finsetSum fun i _ => ?_]
  · exact sum_congr rfl fun i _ => (integral_level (h0 i) (h1 i)).symm
  · have h2 : (fun t : ℝ => if t < u i then (1 : ℝ) else 0) = (Set.Iio (u i)).indicator 1 := by
      funext t
      simp [Set.indicator_apply]
    rw [h2]
    exact ⟨(integrable_const (1 : ℝ)).indicator measurableSet_Iio,
      (integrable_const (1 : ℝ)).indicator measurableSet_Iio⟩

variable {Ω : Type*}



theorem ofReal_sum_weight_mul_le {u e : ℕ → Ω → ℝ} {m : ℝ} {n : ℕ} {ω : Ω}
    (h0 : ∀ i, 0 ≤ u i ω) (h1 : ∀ i, u i ω ≤ 1) (he : ∀ i, 0 ≤ e i ω)
    (hm : ∑ i ∈ range n, u i ω ≤ m) :
    ENNReal.ofReal (∑ i ∈ range n, u i ω * e i ω) ≤
      ∫⁻ t in Set.Ioi (0 : ℝ), min (ENNReal.ofReal m) (exceedances e t ω) := by
  have h2 (i : ℕ) : ENNReal.ofReal (e i ω) =
      ∫⁻ t in Set.Ioi (0 : ℝ), (Set.Iio (e i ω)).indicator 1 t := by
    rw [lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
      Set.inter_comm, Set.Ioi_inter_Iio, Real.volume_Ioo, sub_zero]
  have h3 : ENNReal.ofReal (∑ i ∈ range n, u i ω * e i ω) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ∑ i ∈ range n,
        ENNReal.ofReal (u i ω) * (Set.Iio (e i ω)).indicator 1 t := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (h0 i) (he i),
      lintegral_finsetSum _ fun i _ =>
        (measurable_one.indicator measurableSet_Iio).const_mul (ENNReal.ofReal (u i ω))]
    refine sum_congr rfl fun i _ => ?_
    rw [lintegral_const_mul _ (measurable_one.indicator measurableSet_Iio), ← h2,
      ENNReal.ofReal_mul (h0 i)]
  rw [h3]
  refine lintegral_mono fun t => le_min ?_ ?_
  · refine (sum_le_sum fun i _ => mul_le_of_le_one_right' ?_).trans ?_
    · exact Set.indicator_apply_le' (fun _ => le_rfl) fun _ => zero_le
    · rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => h0 i]
      exact ENNReal.ofReal_le_ofReal hm
  · refine (sum_le_sum fun i _ => ?_).trans (sum_le_tsum (range n))
    refine (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (h1 i))).trans_eq ?_
    by_cases h : t < e i ω <;> simp [h]

end Pathwise

section Tail



theorem lintegral_min_rpow_le {κ A m : ℝ} (hκ : 1 < κ) (hA : 0 ≤ A) (hm : 0 ≤ m) :
    ∫⁻ t in Set.Ioi (0 : ℝ), min (ENNReal.ofReal m) (ENNReal.ofReal (A * t ^ (-κ))) ≤
      ENNReal.ofReal (κ / (κ - 1) * A ^ (1 / κ) * m ^ (1 - 1 / κ)) := by
  have hκ0 : 0 < κ := one_pos.trans hκ
  have hκ1 : 0 < κ - 1 := sub_pos.2 hκ
  rcases hA.eq_or_lt with rfl | hA'
  · simp
  rcases hm.eq_or_lt with rfl | hm'
  · simp
  set s := (A / m) ^ (1 / κ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos (div_pos hA' hm') _
  have hsκ : s ^ κ = A / m := by
    rw [hs, ← Real.rpow_mul (div_nonneg hA hm), one_div_mul_cancel hκ0.ne', Real.rpow_one]
  rw [← Set.Ioc_union_Ioi_eq_Ioi hs0.le,
    lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl)]
  have h1 : ∫⁻ t in Set.Ioc 0 s, min (ENNReal.ofReal m) (ENNReal.ofReal (A * t ^ (-κ))) ≤
      ENNReal.ofReal (m * s) := by
    refine (lintegral_mono fun t => min_le_left _ _).trans_eq ?_
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul hm]
  have h2 : ∫⁻ t in Set.Ioi s, min (ENNReal.ofReal m) (ENNReal.ofReal (A * t ^ (-κ))) ≤
      ENNReal.ofReal (A * (s ^ (1 - κ) / (κ - 1))) := by
    refine (lintegral_mono fun t => min_le_right _ _).trans_eq ?_
    have h3 := (integrableOn_Ioi_rpow_of_lt (by linarith : -κ < -1) hs0).const_mul A
    rw [← ofReal_integral_eq_lintegral_ofReal h3
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht =>
        mul_nonneg hA (Real.rpow_nonneg (hs0.le.trans (le_of_lt ht)) _))),
      integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hs0]
    congr 2
    rw [neg_add_eq_sub, ← neg_sub κ 1, neg_div_neg_eq]
  refine (add_le_add h1 h2).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  have h4 : A * s ^ (1 - κ) = m * s := by
    rw [Real.rpow_sub hs0, Real.rpow_one, hsκ]
    field_simp
  have h5 : m * s = A ^ (1 / κ) * m ^ (1 - 1 / κ) := by
    rw [hs, Real.div_rpow hA hm, Real.rpow_sub hm', Real.rpow_one]
    field_simp
  rw [mul_div_assoc', h4, mul_assoc (κ / (κ - 1)), ← h5]
  field_simp
  ring

end Tail

section Expectation

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

theorem measurable_exceedances_prod {e : ℕ → Ω → ℝ} (he : ∀ n, Measurable (e n)) :
    Measurable fun z : Ω × ℝ => exceedances e z.2 z.1 := by
  refine Measurable.tsum fun n => ?_
  have h : MeasurableSet {z : Ω × ℝ | z.2 < e n z.1} :=
    measurableSet_lt measurable_snd ((he n).comp measurable_fst)
  exact measurable_one.indicator h




theorem lintegral_sum_weight_mul_le [SFinite μ] {u e : ℕ → Ω → ℝ} {κ A m : ℝ} {n : ℕ}
    (hκ : 1 < κ) (hA : 0 ≤ A) (h0 : ∀ i ω, 0 ≤ u i ω) (h1 : ∀ i ω, u i ω ≤ 1)
    (he0 : ∀ i ω, 0 ≤ e i ω) (he : ∀ i, Measurable (e i)) (hm0 : 0 ≤ m)
    (hm : ∀ ω, ∑ i ∈ range n, u i ω ≤ m)
    (hN : ∀ t : ℝ, 0 < t → ∫⁻ ω, exceedances e t ω ∂μ ≤ ENNReal.ofReal (A * t ^ (-κ)))
    (hμ : μ Set.univ ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (∑ i ∈ range n, u i ω * e i ω) ∂μ ≤
      ENNReal.ofReal (κ / (κ - 1) * A ^ (1 / κ) * m ^ (1 - 1 / κ)) := by
  refine (lintegral_mono fun ω => ofReal_sum_weight_mul_le (h0 · ω) (h1 · ω) (he0 · ω)
    (hm ω)).trans ?_
  rw [lintegral_lintegral_swap
    (measurable_const.min (measurable_exceedances_prod he)).aemeasurable]
  refine (setLIntegral_mono' measurableSet_Ioi fun t ht => le_min ?_ ?_).trans
    (lintegral_min_rpow_le hκ hA hm0)
  · refine (lintegral_mono fun ω => min_le_left _ _).trans ?_
    rw [lintegral_const]
    exact mul_le_of_le_one_right' hμ
  · exact (lintegral_mono fun ω => min_le_right _ _).trans (hN t ht)

variable [IsProbabilityMeasure μ] {u e : ℕ → Ω → ℝ} {A m : ℝ} {n : ℕ}




theorem integral_sum_weight_mul_le (hA : 0 ≤ A) (h0 : ∀ i ω, 0 ≤ u i ω) (h1 : ∀ i ω, u i ω ≤ 1)
    (hu : ∀ i, Measurable (u i)) (he0 : ∀ i ω, 0 ≤ e i ω) (he : ∀ i, Measurable (e i))
    (hm0 : 0 ≤ m) (hm : ∀ ω, ∑ i ∈ range n, u i ω ≤ m)
    (hN : ∀ t : ℝ, 0 < t → ∫⁻ ω, exceedances e t ω ∂μ ≤ ENNReal.ofReal (A / t ^ 2)) :
    ∫ ω, ∑ i ∈ range n, u i ω * e i ω ∂μ ≤ 2 * √(A * m) := by
  have h2 := lintegral_sum_weight_mul_le (μ := μ) one_lt_two hA h0 h1 he0 he hm0 hm
    (fun t ht => (hN t ht).trans_eq (by
      rw [Real.rpow_neg ht.le, Real.rpow_two, div_eq_mul_inv])) measure_univ.le
  have h3 : (2 : ℝ) / (2 - 1) * A ^ (1 / 2 : ℝ) * m ^ (1 - 1 / 2 : ℝ) = 2 * √(A * m) := by
    rw [Real.sqrt_mul hA, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    norm_num
    ring
  rw [h3] at h2
  have h4 : 0 ≤ᵐ[μ] fun ω => ∑ i ∈ range n, u i ω * e i ω :=
    ae_of_all _ fun ω => sum_nonneg fun i _ => mul_nonneg (h0 i ω) (he0 i ω)
  rw [integral_eq_lintegral_of_nonneg_ae h4
    (Finset.measurable_fun_sum _ fun i _ => (hu i).mul (he i)).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h2

end Expectation

end CovarianceLoss.Intervention
