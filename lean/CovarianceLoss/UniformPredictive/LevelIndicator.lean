import CovarianceLoss.DistributionLimit.UniformLevels

















namespace CovarianceLoss.UniformPredictive

open MeasureTheory ProbabilityTheory Set
open CovarianceLoss.GaussianInterval CovarianceLoss.DistributionLimit

variable (ν : Measure ℝ) {u v : ℝ}

 
noncomputable def quantileWeight (u : ℝ) : ℝ :=
  (u - ν.real (Iio (lawQuantile ν u))) / ν.real {lawQuantile ν u}

 
noncomputable def levelIndicator (u y : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if 1 ≤ u then 1 else
    (Iio (lawQuantile ν u)).indicator (fun _ => 1) y +
      ({lawQuantile ν u} : Set ℝ).indicator (fun _ => quantileWeight ν u) y

theorem measurable_levelIndicator (u : ℝ) : Measurable (levelIndicator ν u) := by
  unfold levelIndicator
  split_ifs
  · exact measurable_const
  · exact measurable_const
  · exact (measurable_const.indicator measurableSet_Iio).add
      (measurable_const.indicator (measurableSet_singleton _))

theorem levelIndicator_of_le_zero (hu : u ≤ 0) (y : ℝ) : levelIndicator ν u y = 0 := by
  rw [levelIndicator, ite_eq_left hu]

theorem levelIndicator_of_one_le (hu : 1 ≤ u) (y : ℝ) : levelIndicator ν u y = 1 := by
  rw [levelIndicator, ite_eq_right (by linarith), ite_eq_left hu]

theorem levelIndicator_of_mem (h0 : 0 < u) (h1 : u < 1) (y : ℝ) : levelIndicator ν u y =
    (Iio (lawQuantile ν u)).indicator (fun _ => 1) y +
      ({lawQuantile ν u} : Set ℝ).indicator (fun _ => quantileWeight ν u) y := by
  rw [levelIndicator, ite_eq_right h0.not_ge, ite_eq_right h1.not_ge]

theorem levelIndicator_of_lt (h0 : 0 < u) (h1 : u < 1) {y : ℝ} (hy : y < lawQuantile ν u) :
    levelIndicator ν u y = 1 := by
  rw [levelIndicator_of_mem ν h0 h1, indicator_of_mem (mem_Iio.2 hy),
    indicator_of_notMem (by simpa using hy.ne), add_zero]

theorem levelIndicator_quantile (h0 : 0 < u) (h1 : u < 1) :
    levelIndicator ν u (lawQuantile ν u) = quantileWeight ν u := by
  rw [levelIndicator_of_mem ν h0 h1, indicator_of_notMem (by simp),
    indicator_of_mem (mem_singleton _), zero_add]

theorem levelIndicator_of_gt (h0 : 0 < u) (h1 : u < 1) {y : ℝ} (hy : lawQuantile ν u < y) :
    levelIndicator ν u y = 0 := by
  rw [levelIndicator_of_mem ν h0 h1, indicator_of_notMem (by simpa using hy.le),
    indicator_of_notMem (by simpa using hy.ne'), add_zero]

variable [IsProbabilityMeasure ν]

theorem level_le_add (h0 : 0 < u) (h1 : u < 1) :
    u ≤ ν.real (Iio (lawQuantile ν u)) + ν.real {lawQuantile ν u} := by
  have h2 : ν.real (Iic (lawQuantile ν u)) =
      ν.real (Iio (lawQuantile ν u)) + ν.real {lawQuantile ν u} := by
    rw [← Iio_union_right, measureReal_union (by simp) (measurableSet_singleton _)]
  exact h2 ▸ (lawQuantile_le_iff ν h0 h1).1 le_rfl

theorem quantileWeight_nonneg (h0 : 0 < u) (h1 : u < 1) : 0 ≤ quantileWeight ν u :=
  div_nonneg (sub_nonneg.2 (real_Iio_lawQuantile_le ν h0 h1)) measureReal_nonneg

theorem quantileWeight_le_one (h0 : 0 < u) (h1 : u < 1) : quantileWeight ν u ≤ 1 :=
  div_le_one_of_le₀ (by linarith [level_le_add ν h0 h1]) measureReal_nonneg

theorem levelIndicator_nonneg (u y : ℝ) : 0 ≤ levelIndicator ν u y := by
  rcases le_or_gt u 0 with h0 | h0
  · rw [levelIndicator_of_le_zero ν h0]
  rcases le_or_gt 1 u with h1 | h1
  · rw [levelIndicator_of_one_le ν h1]
    exact zero_le_one
  rw [levelIndicator_of_mem ν h0 h1]
  exact add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) y)
    (indicator_nonneg (fun _ _ => quantileWeight_nonneg ν h0 h1) y)

theorem levelIndicator_le_one (u y : ℝ) : levelIndicator ν u y ≤ 1 := by
  rcases le_or_gt u 0 with h0 | h0
  · rw [levelIndicator_of_le_zero ν h0]
    exact zero_le_one
  rcases le_or_gt 1 u with h1 | h1
  · rw [levelIndicator_of_one_le ν h1]
  rcases lt_trichotomy y (lawQuantile ν u) with hy | rfl | hy
  · rw [levelIndicator_of_lt ν h0 h1 hy]
  · rw [levelIndicator_quantile ν h0 h1]
    exact quantileWeight_le_one ν h0 h1
  · rw [levelIndicator_of_gt ν h0 h1 hy]
    exact zero_le_one

 
theorem levelIndicator_mono (y : ℝ) : Monotone fun u => levelIndicator ν u y := by
  intro u v huv
  change levelIndicator ν u y ≤ levelIndicator ν v y
  rcases le_or_gt u 0 with h0 | h0
  · rw [levelIndicator_of_le_zero ν h0]
    exact levelIndicator_nonneg ν v y
  rcases le_or_gt 1 v with h1 | h1
  · rw [levelIndicator_of_one_le ν h1]
    exact levelIndicator_le_one ν u y
  have hu1 : u < 1 := huv.trans_lt h1
  have hv0 : 0 < v := h0.trans_le huv
  rcases (lawQuantile_mono ν h0 huv h1).lt_or_eq with h | h
  · rcases lt_or_ge y (lawQuantile ν v) with hy | hy
    · rw [levelIndicator_of_lt ν hv0 h1 hy]
      exact levelIndicator_le_one ν u y
    · rw [levelIndicator_of_gt ν h0 hu1 (h.trans_le hy)]
      exact levelIndicator_nonneg ν v y
  · rcases lt_trichotomy y (lawQuantile ν v) with hy | hy | hy
    · rw [levelIndicator_of_lt ν hv0 h1 hy]
      exact levelIndicator_le_one ν u y
    · subst hy
      have h2 := levelIndicator_quantile ν h0 hu1
      rw [h] at h2
      rw [h2, levelIndicator_quantile ν hv0 h1, quantileWeight, quantileWeight, h]
      exact div_le_div_of_nonneg_right (by linarith) measureReal_nonneg
    · rw [levelIndicator_of_gt ν h0 hu1 (h ▸ hy)]
      exact levelIndicator_nonneg ν v y

 
theorem integral_levelIndicator (h0 : 0 ≤ u) (h1 : u ≤ 1) : ∫ y, levelIndicator ν u y ∂ν = u := by
  rcases h0.eq_or_lt with rfl | h0
  · simp [levelIndicator_of_le_zero ν le_rfl]
  rcases h1.eq_or_lt with rfl | h1
  · simp [levelIndicator_of_one_le ν le_rfl]
  simp only [levelIndicator_of_mem ν h0 h1]
  rw [integral_add ((integrable_const 1).indicator measurableSet_Iio)
    ((integrable_const _).indicator (measurableSet_singleton _)),
    integral_indicator_const _ measurableSet_Iio,
    integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul, smul_eq_mul, mul_one,
    quantileWeight]
  rcases eq_or_ne (ν.real {lawQuantile ν u}) 0 with h2 | h2
  · have h3 := level_le_add ν h0 h1
    have h4 := real_Iio_lawQuantile_le ν h0 h1
    rw [h2] at h3 ⊢
    linarith
  · field_simp
    ring

 
theorem levelIndicator_le_indicator {t : ℝ} (h1 : u < 1) (hut : u ≤ ν.real (Iic t)) (y : ℝ) :
    levelIndicator ν u y ≤ (Iic t).indicator (fun _ => 1) y := by
  rcases le_or_gt u 0 with h0 | h0
  · rw [levelIndicator_of_le_zero ν h0]
    exact indicator_nonneg (fun _ _ => zero_le_one) y
  have h2 := (lawQuantile_le_iff ν h0 h1).2 hut
  rcases le_or_gt y t with hy | hy
  · rw [indicator_of_mem (mem_Iic.2 hy)]
    exact levelIndicator_le_one ν u y
  · rw [levelIndicator_of_gt ν h0 h1 (h2.trans_lt hy)]
    exact indicator_nonneg (fun _ _ => zero_le_one) y

 
theorem indicator_le_levelIndicator {t : ℝ} (htv : ν.real (Iic t) < v) (y : ℝ) :
    (Iic t).indicator (fun _ => 1) y ≤ levelIndicator ν v y := by
  rcases le_or_gt 1 v with h1 | h1
  · rw [levelIndicator_of_one_le ν h1]
    exact indicator_le_self' (fun _ _ => zero_le_one) y
  have h0 : 0 < v := measureReal_nonneg.trans_lt htv
  have h2 : t < lawQuantile ν v := lt_of_not_ge fun h =>
    absurd ((lawQuantile_le_iff ν h0 h1).1 h) htv.not_ge
  rcases le_or_gt y t with hy | hy
  · rw [levelIndicator_of_lt ν h0 h1 (hy.trans_lt h2)]
    exact indicator_le_self' (fun _ _ => zero_le_one) y
  · rw [indicator_of_notMem (by simpa using hy)]
    exact levelIndicator_nonneg ν v y

end CovarianceLoss.UniformPredictive
