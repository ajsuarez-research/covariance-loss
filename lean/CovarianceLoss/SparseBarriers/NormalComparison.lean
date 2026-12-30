import CovarianceLoss.GaussianInterval.Mass








namespace CovarianceLoss.SparseBarriers

open CovarianceLoss.GaussianInterval
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

 
noncomputable def normalTail (x : ℝ) : ℝ := (gaussianReal 0 1).real (Ioi x)

theorem normalTail_eq (x : ℝ) : normalTail x = 1 - stdCDF x := by
  rw [normalTail, stdCDF, cdf_eq_real, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

theorem normalTail_pos (x : ℝ) : 0 < normalTail x := by
  rw [normalTail_eq]
  linarith [(strictMono_stdCDF (lt_add_one x)).trans_le (cdf_le_one (gaussianReal 0 1) (x + 1))]

theorem strictAnti_normalTail : StrictAnti normalTail := fun x y h => by
  rw [normalTail_eq, normalTail_eq]
  linarith [strictMono_stdCDF h]

 
theorem normalTail_le_exp_mul {x y : ℝ} (hxy : x ≤ y) :
    normalTail y ≤ Real.exp (-((y ^ 2 - x ^ 2) / 2)) * normalTail x := by
  have h1 : gaussianReal 0 1 (Ioi y) = gaussianReal (0 - (y - x)) 1 (Ioi x) := by
    rw [← gaussianReal_map_sub_const (y - x), Measure.map_apply (by fun_prop) measurableSet_Ioi]
    congr 1
    ext t
    simp only [mem_Ioi, mem_preimage]
    constructor <;> intro h <;> linarith
  have h2 : gaussianReal 0 1 (Ioi y) ≤
      ENNReal.ofReal (Real.exp (-((y ^ 2 - x ^ 2) / 2))) * gaussianReal 0 1 (Ioi x) := by
    rw [h1, gaussianReal_apply _ one_ne_zero, gaussianReal_apply _ one_ne_zero,
      ← lintegral_const_mul _ (measurable_gaussianPDF 0 1)]
    refine setLIntegral_mono (by fun_prop) fun t ht => ?_
    rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal, gaussianPDFReal, mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h3 : x < t := ht
    rw [NNReal.coe_one, mul_one]
    nlinarith [mul_nonneg (sub_nonneg.2 hxy) (sub_nonneg.2 h3.le)]
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h2
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h3

 
theorem gaussianReal_half_Ioi (y : ℝ) :
    (gaussianReal 0 (1 / 2)).real (Ioi y) = normalTail (√2 * y) := by
  have h1 : (gaussianReal 0 (1 / 2)).map (√2 * ·) = gaussianReal 0 1 := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    refine NNReal.eq ?_
    push_cast
    rw [Real.sq_sqrt zero_le_two]
    norm_num
  rw [normalTail, ← h1, map_measureReal_apply (by fun_prop) measurableSet_Ioi]
  congr 1
  ext t
  simp only [mem_Ioi, mem_preimage]
  exact (mul_lt_mul_iff_right₀ (Real.sqrt_pos.2 zero_lt_two)).symm

 
theorem exp_neg_le {s : ℝ} (hs : 0 ≤ s) : Real.exp (-s) ≤ 1 / (1 + s) := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp s])

 
theorem normalTail_sqrt_two_mul_le {x : ℝ} (hx : 0 ≤ x) :
    normalTail (√2 * x) ≤ Real.exp (-(x ^ 2 / 2)) * normalTail x := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h1 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 one_le_two
  have h3 : ((√2 * x) ^ 2 - x ^ 2) / 2 = x ^ 2 / 2 := by
    rw [mul_pow, h2]
    ring
  have h4 := normalTail_le_exp_mul (x := x) (y := √2 * x) (by nlinarith)
  rwa [h3] at h4

 
theorem normalTail_sqrt_two_mul_nine_tenths_le {x : ℝ} (hx : 0 ≤ x) :
    normalTail (√2 * (9 / 10 * x)) ≤ Real.exp (-(31 / 100 * x ^ 2)) * normalTail x := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h1 : (10 / 9 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h3 : ((√2 * (9 / 10 * x)) ^ 2 - x ^ 2) / 2 = 31 / 100 * x ^ 2 := by
    rw [mul_pow, h2]
    ring
  have h4 := normalTail_le_exp_mul (x := x) (y := √2 * (9 / 10 * x)) (by nlinarith)
  rwa [h3] at h4

 
theorem one_lt_two_sub_exp {x : ℝ} (hx : 3 ≤ x) :
    1 < 2 - 2 * Real.exp (-(x ^ 2 / 2)) - 2 * Real.exp (-(31 / 100 * x ^ 2)) := by
  have h1 : Real.exp (-(x ^ 2 / 2)) ≤ 2 / 11 := by
    refine (exp_neg_le (by positivity)).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h2 : Real.exp (-(31 / 100 * x ^ 2)) ≤ 100 / 379 := by
    refine (exp_neg_le (by positivity)).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

end CovarianceLoss.SparseBarriers
