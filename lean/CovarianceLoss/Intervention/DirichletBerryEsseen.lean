import CovarianceLoss.GaussianInterval.StickPartition
import CovarianceLoss.Intervention.GammaBerryEsseen













namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Set
open CovarianceLoss.GaussianInterval
open CovarianceLoss.Dirichlet

section Normal

theorem stdCDF_mem_Icc (x : ℝ) : 0 ≤ stdCDF x ∧ stdCDF x ≤ 1 :=
  ⟨(stdCDF_pos x).le, (stdCDF_lt_one x).le⟩

theorem abs_stdCDF_sub_le_one (x y : ℝ) : |stdCDF x - stdCDF y| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [(stdCDF_mem_Icc x).1, (stdCDF_mem_Icc x).2, (stdCDF_mem_Icc y).1,
    (stdCDF_mem_Icc y).2]

 
theorem abs_stdCDF_sub_le_of_le {c x y : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |stdCDF x - stdCDF y| ≤ 1 / c ^ 2 := by
  have h1 := one_sub_stdCDF_le hc
  have h2 := strictMono_stdCDF.monotone hx
  have h3 := strictMono_stdCDF.monotone hy
  rw [abs_le]
  constructor <;> linarith [(stdCDF_mem_Icc x).2, (stdCDF_mem_Icc y).2]



theorem abs_stdCDF_div_sqrt_sub_le {s : ℝ} (hs : 0 < s) (z : ℝ) :
    |stdCDF (z / √(1 + z ^ 2 / s)) - stdCDF z| ≤ 2 / √s := by
  have hs' : 0 < √s := Real.sqrt_pos.2 hs
  have hr : 0 < 1 + z ^ 2 / s := by positivity
  have hr' : 0 < √(1 + z ^ 2 / s) := Real.sqrt_pos.2 hr
  rcases le_total s 1 with h1 | h1
  · refine (abs_stdCDF_sub_le_one _ _).trans ?_
    rw [le_div_iff₀ hs', one_mul]
    linarith [Real.sqrt_le_one.2 h1]
  have h1' : 1 ≤ √s := Real.one_le_sqrt.2 h1
  have hss : √s * √s = s := Real.mul_self_sqrt hs.le
  rcases le_total (z ^ 2) √s with hz | hz
  · have h2 := abs_stdCDF_mul_sub_mul_le (inv_pos.2 hr') one_pos z
    have h3 : (√(1 + z ^ 2 / s))⁻¹ ^ 2 = (1 + z ^ 2 / s)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hr.le]
    have h4 : (1 + z ^ 2 / s)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
    rw [h3, one_pow, one_mul, min_eq_left h4, abs_sub_comm ((1 + z ^ 2 / s)⁻¹),
      abs_of_nonneg (sub_nonneg.2 h4), inv_mul_eq_div] at h2
    refine h2.trans ?_
    have h5 : (1 - (1 + z ^ 2 / s)⁻¹) / (1 + z ^ 2 / s)⁻¹ = z ^ 2 / s := by
      field_simp
      ring
    rw [h5, div_le_div_iff₀ hs hs']
    nlinarith
  · have key {z : ℝ} (hz : √s ≤ z ^ 2) (hz0 : 0 ≤ z) :
        |stdCDF (z / √(1 + z ^ 2 / s)) - stdCDF z| ≤ 2 / √s := by
      have hr : 0 < 1 + z ^ 2 / s := by positivity
      have hr' : 0 < √(1 + z ^ 2 / s) := Real.sqrt_pos.2 hr
      have hz2 : 0 < z ^ 2 := hs'.trans_le hz
      have hzpos : 0 < z := by
        rcases hz0.eq_or_lt with h | h
        · rw [← h] at hz2
          norm_num at hz2
        · exact h
      have h2 : z / √(1 + z ^ 2 / s) ≤ z :=
        div_le_self hz0 (Real.one_le_sqrt.2 (le_add_of_nonneg_right (by positivity)))
      refine (abs_stdCDF_sub_le_of_le (div_pos hzpos hr') le_rfl h2).trans ?_
      rw [div_pow, Real.sq_sqrt hr.le, one_div_div, div_le_div_iff₀ hz2 hs']
      have h3 : (1 + z ^ 2 / s) * √s = √s + z ^ 2 / √s := by
        field_simp
        nlinarith
      rw [h3]
      have h4 : z ^ 2 / √s ≤ z ^ 2 := div_le_self hz2.le h1'
      linarith
    rcases le_total 0 z with h | h
    · exact key hz h
    · have h2 := key (z := -z) (by rwa [neg_sq]) (neg_nonneg.2 h)
      rw [neg_sq, neg_div, stdCDF_neg, stdCDF_neg, abs_sub_comm] at h2
      convert h2 using 2
      ring

end Normal

section Partition

variable {J : Type*} [Fintype J] {α g : J → ℝ}



theorem real_dirichletSum_le (hα : ∀ j, 0 ≤ α j) (hs : 0 < ∑ j, α j) (g : J → ℝ) (y : ℝ) :
    (gammaNormalizedLaw α).real {w | ∑ j, g j * w j ≤ y} =
      ((gammaVectorMeasure α).map (gammaSum (fun j => g j - y) α)).real
        (Iic (∑ j, (y - g j) * α j)) := by
  have hm : MeasurableSet {w : J → ℝ | ∑ j, g j * w j ≤ y} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [gammaNormalizedLaw, map_measureReal_apply measurable_gammaNormalized hm,
    map_measureReal_apply (measurable_gammaSum _ _) measurableSet_Iic]
  refine measureReal_congr ?_
  filter_upwards [ae_gammaTotal_pos hα hs] with x hx
  change ∑ j, g j * (x j / gammaTotal x) ≤ y ↔ gammaSum (fun j => g j - y) α x ≤ _
  have h1 : ∑ j, g j * (x j / gammaTotal x) = (∑ j, g j * x j) / gammaTotal x := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => (mul_div_assoc _ _ _).symm
  have h2 : gammaSum (fun j => g j - y) α x - ∑ j, (y - g j) * α j =
      ∑ j, g j * x j - y * gammaTotal x := by
    rw [gammaSum, gammaTotal, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, div_le_iff₀ hx, ← sub_nonpos, ← h2, sub_nonpos]




theorem kolmogorovBound_dirichletSum {s B m v : ℝ} (hs : 0 < s) {q : J → ℝ} (hq : ∀ j, 0 ≤ q j)
    (h1 : ∑ j, q j = 1) (hg : ∀ j, |g j| ≤ B) (hm : ∑ j, q j * g j = m)
    (hv : ∑ j, q j * (g j - m) ^ 2 = v) (hv0 : 0 < v) :
    KolmogorovBound ((gammaNormalizedLaw fun j => s * q j).map fun w => ∑ j, g j * w j - m)
      (fun d => stdCDF (√s * d / √v)) ((420 * B / √v + 212) / √s) := by
  intro d
  have hα (j : J) : 0 ≤ s * q j := mul_nonneg hs.le (hq j)
  have hsum : ∑ j, s * q j = s := by rw [← Finset.mul_sum, h1, mul_one]
  have hs' : 0 < √s := Real.sqrt_pos.2 hs
  have hv' : 0 < √v := Real.sqrt_pos.2 hv0
  have hvd : 0 < v + d ^ 2 := by positivity
  have hvd' : 0 < √(v + d ^ 2) := Real.sqrt_pos.2 hvd
  have hmB : |m| ≤ B := by
    rw [← hm]
    calc |∑ j, q j * g j| ≤ ∑ j, |q j * g j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, q j * B := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_of_nonneg (hq j)]
          exact mul_le_mul_of_nonneg_left (hg j) (hq j)
      _ = B := by rw [← Finset.sum_mul, h1, one_mul]
  have hlaw : ((gammaNormalizedLaw fun j => s * q j).map fun w => ∑ j, g j * w j - m).real
      (Iic d) = (gammaNormalizedLaw fun j => s * q j).real {w | ∑ j, g j * w j ≤ m + d} := by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]
    congr 1
    ext w
    simp only [mem_preimage, mem_Iic, mem_ofPred_eq, sub_le_iff_le_add, add_comm]
  have hvar : ∑ j, (g j - (m + d)) ^ 2 * (s * q j) = s * (v + d ^ 2) := by
    have h2 (j : J) : (g j - (m + d)) ^ 2 * (s * q j) =
        s * (q j * (g j - m) ^ 2) - 2 * s * d * (q j * g j) +
          (2 * s * d * m + s * d ^ 2) * q j := by
      ring
    simp only [h2]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hv, hm, h1]
    ring
  have hcut : ∑ j, (m + d - g j) * (s * q j) = s * d := by
    have h2 (j : J) : (m + d - g j) * (s * q j) = s * (m + d) * q j - s * (q j * g j) := by ring
    simp only [h2]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, hm]
    ring
  have h2 := kolmogorovBound_gammaSum (α := fun j => s * q j) (β := fun j => g j - (m + d))
    (b := 2 * B + |d|) hα (fun j => by
      refine (abs_sub _ _).trans ?_
      linarith [hg j, abs_add_le m d]) (by rw [hvar]; positivity) (s * d)
  rw [hvar, Real.sqrt_mul hs.le] at h2
  rw [hlaw, real_dirichletSum_le hα (by rwa [hsum]), hcut]
  have h3 := abs_stdCDF_div_sqrt_sub_le hs (√s * d / √v)
  have h4 : √s * d / √v / √(1 + (√s * d / √v) ^ 2 / s) = s * d / (√s * √(v + d ^ 2)) := by
    have h5 : 1 + (√s * d / √v) ^ 2 / s = (v + d ^ 2) / v := by
      rw [div_pow, mul_pow, Real.sq_sqrt hs.le, Real.sq_sqrt hv0.le]
      field_simp
    rw [h5, Real.sqrt_div hvd.le]
    field_simp
    rw [Real.sq_sqrt hs.le, mul_comm]
  rw [h4] at h3
  refine (abs_sub_le _ _ _).trans ((add_le_add h2 h3).trans ?_)
  have h5 : (2 * B + |d|) / √(v + d ^ 2) ≤ 2 * B / √v + 1 := by
    rw [add_div]
    have hB : 0 ≤ B := (abs_nonneg _).trans hmB
    refine add_le_add ?_ ?_
    · exact div_le_div_of_nonneg_left (by positivity) hv'
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg d)))
    · rw [div_le_one hvd', ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left hv0.le)
  calc 210 * (2 * B + |d|) / (√s * √(v + d ^ 2)) + 2 / √s
      = (210 * ((2 * B + |d|) / √(v + d ^ 2)) + 2) / √s := by
        field_simp
    _ ≤ (210 * (2 * B / √v + 1) + 2) / √s :=
        div_le_div_of_nonneg_right (by linarith) hs'.le
    _ = (420 * B / √v + 212) / √s := by ring

end Partition

end CovarianceLoss.Intervention
