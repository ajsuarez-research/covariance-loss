import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence













namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

section SmallBall

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] {ν : Measure F} [IsGaussian ν]

 
theorem measure_ball_zero_pos (hν : ∫ x, x ∂ν = 0) {δ : ℝ} (hδ : 0 < δ) :
    0 < ν (Metric.ball 0 δ) := by
  have h0 : ν Set.univ ≠ 0 := by simp
  obtain ⟨c, -, hc⟩ := exists_mem_forall_mem_nhdsWithin_pos_measure h0
  have hc' : 0 < ν (Metric.ball c (δ / 2)) := hc _ (by
    rw [nhdsWithin_univ]
    exact Metric.ball_mem_nhds c (half_pos hδ))
  have h1 := IsGaussian.map_rotation_eq_self (μ := ν) (by simpa using hν) (-(Real.pi / 4))
  have h2 : (ν.prod ν) (Metric.ball c (δ / 2) ×ˢ Metric.ball c (δ / 2)) ≤
      (ν.prod ν) (Metric.ball 0 δ ×ˢ Set.univ) := by
    conv_rhs => rw [← h1]
    rw [Measure.map_apply (by fun_prop) (measurableSet_ball.prod .univ)]
    refine measure_mono ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine ⟨?_, Set.mem_univ _⟩
    rw [ContinuousLinearMap.rotation_apply]
    simp only [mem_ball_zero_iff, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    rw [neg_smul, ← sub_eq_add_neg, ← smul_sub, norm_smul]
    have h3 : ‖x - y‖ < δ := by
      have h4 := dist_triangle_right x y c
      rw [dist_eq_norm] at h4
      linarith [Metric.mem_ball.1 hx, Metric.mem_ball.1 hy]
    have h5 : ‖√2 / 2‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (by positivity), div_le_one two_pos]
      exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    exact (mul_le_of_le_one_left (norm_nonneg _) h5).trans_lt h3
  rw [Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one] at h2
  exact (ENNReal.mul_pos hc'.ne' hc'.ne').trans_le h2

end SmallBall

section Line

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

 
theorem finite_norm_line {v : H} (hv : v ≠ 0) (y : H) (r : ℝ) :
    {t : ℝ | ‖y + t • v‖ = r}.Finite := by
  rcases Set.eq_empty_or_nonempty {t : ℝ | ‖y + t • v‖ = r} with h | ⟨t₁, h₁⟩
  · rw [h]
    exact Set.finite_empty
  · have hv' : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
    refine (Set.toFinite {t₁, -t₁ - 2 * ⟪y, v⟫ / ‖v‖ ^ 2}).subset fun t ht => ?_
    have hq (t : ℝ) : ‖y + t • v‖ ^ 2 = ‖v‖ ^ 2 * t ^ 2 + 2 * ⟪y, v⟫ * t + ‖y‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    have h2 : (t - t₁) * (‖v‖ ^ 2 * (t + t₁) + 2 * ⟪y, v⟫) = 0 := by
      have h3 : ‖y + t • v‖ ^ 2 = ‖y + t₁ • v‖ ^ 2 := by
        rw [Set.mem_ofPred_eq] at ht h₁
        rw [ht, h₁]
      rw [hq, hq] at h3
      linear_combination h3
    rcases mul_eq_zero.1 h2 with h3 | h3
    · left
      linarith
    · right
      rw [Set.mem_singleton_iff]
      field_simp
      linarith

end Line

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {γ : Measure H} [IsGaussian γ]




theorem exists_split (hγ : ∫ x, x ∂γ = 0) (hγ0 : γ ≠ Measure.dirac 0) :
    ∃ (v : H) (s : ℝ≥0) (ν : Measure H), v ≠ 0 ∧ s ≠ 0 ∧ IsGaussian ν ∧ ∫ x, x ∂ν = 0 ∧
      (ν.prod (gaussianReal 0 s)).map (fun z => z.1 + z.2 • v) = γ := by
  obtain ⟨L, hL⟩ : ∃ L : StrongDual ℝ H, Var[L; γ] ≠ 0 := by
    by_contra! h
    have h1 := IsGaussian.eq_dirac_of_variance_eq_zero h
    rw [hγ] at h1
    exact hγ0 h1
  have hL2 : MemLp L 2 γ := IsGaussian.memLp_dual γ L 2 (by simp)
  have hid : MemLp (fun x : H => x) 2 γ := IsGaussian.memLp_two_id
  have hL0 : ∫ x, L x ∂γ = 0 := by
    rw [IsGaussian.integral_dual, hγ, map_zero]
  have hvar : Var[L; γ] = ∫ x, L x ^ 2 ∂γ := variance_of_integral_eq_zero hL2.aemeasurable hL0
  have hLx : Integrable (fun x => L x • x) γ :=
    memLp_one_iff_integrable.1 (hL2.smul (p := 2) (q := 2) (r := 1) hid)
  set v : H := (Var[L; γ])⁻¹ • ∫ x, L x • x ∂γ with hv
  have hinner (y : H) : ⟪y, v⟫ * Var[L; γ] = ∫ x, L x * ⟪y, x⟫ ∂γ := by
    rw [hv, inner_smul_right, ← integral_inner hLx]
    simp only [inner_smul_right]
    field_simp
  have hLv : L v = 1 := by
    have h1 : L (∫ x, L x • x ∂γ) = ∫ x, L x ^ 2 ∂γ := by
      rw [← L.integral_comp_comm hLx]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [map_smul, smul_eq_mul]
      ring
    rw [hv, map_smul, h1, ← hvar, smul_eq_mul, inv_mul_cancel₀ hL]
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, map_zero] at hLv
    exact zero_ne_one hLv
  set Y : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - L.smulRight v with hY
  have hYx (x : H) : Y x = x - L x • v := by simp [hY]
  have hG : HasGaussianLaw (fun x => (Y x, L x)) γ :=
    IsGaussian.hasGaussianLaw_id.map_fun (Y.prod L)
  have hind : IndepFun (fun x => Y x) (fun x => L x) γ := by
    refine hG.indepFun_of_covariance_inner fun y t => ?_
    have h1 : (fun x => ⟪y, Y x⟫) = fun x => ⟪y, x⟫ - ⟪y, v⟫ * L x := by
      ext x
      rw [hYx, inner_sub_right, inner_smul_right]
      ring
    have h2 : (fun x => ⟪t, L x⟫) = fun x => t * L x := by
      ext x
      simp [mul_comm]
    have hy : MemLp (fun x : H => ⟪y, x⟫) 2 γ := hid.const_inner y
    have hy' : MemLp (fun x : H => ⟪y, x⟫ - ⟪y, v⟫ * L x) 2 γ := hy.sub (hL2.const_mul _)
    rw [h1, h2, covariance_const_mul_right, covariance_eq_sub hy' hL2]
    simp only [Pi.mul_apply, hL0, mul_zero, sub_zero]
    have h3 : ∫ x, (⟪y, x⟫ - ⟪y, v⟫ * L x) * L x ∂γ =
        ∫ x, L x * ⟪y, x⟫ ∂γ - ⟪y, v⟫ * ∫ x, L x ^ 2 ∂γ := by
      rw [← integral_const_mul, ← integral_sub]
      · refine integral_congr_ae (ae_of_all _ fun x => ?_)
        ring
      · exact hL2.integrable_mul hy
      · exact hL2.integrable_sq.const_mul _
    rw [h3, ← hvar, ← hinner, sub_self, mul_zero]
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).1 hind
  have hξ : γ.map L = gaussianReal 0 (Var[L; γ]).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal L, hL0]
  refine ⟨v, (Var[L; γ]).toNNReal, γ.map Y, hv0, ?_, inferInstance, ?_, ?_⟩
  · rw [Ne, Real.toNNReal_eq_zero, not_le]
    exact lt_of_le_of_ne (variance_nonneg _ _) hL.symm
  · rw [ContinuousLinearMap.integral_id_map IsGaussian.integrable_id, hγ, map_zero]
  · rw [← hξ, ← hprod, Measure.map_map (by fun_prop) (by fun_prop)]
    have h1 : (fun z : H × ℝ => z.1 + z.2 • v) ∘ (fun x => (Y x, L x)) = id := by
      ext x
      simp [hYx]
    rw [h1, Measure.map_id]



theorem measure_norm_eq (hγ : ∫ x, x ∂γ = 0) (hγ0 : γ ≠ Measure.dirac 0) (r : ℝ) :
    γ {x | ‖x‖ = r} = 0 := by
  obtain ⟨v, s, ν, hv, hs, hνG, -, h⟩ := exists_split hγ hγ0
  have hm : MeasurableSet {x : H | ‖x‖ = r} := measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have hf : Measurable fun z : H × ℝ => z.1 + z.2 • v := by fun_prop
  rw [← h, Measure.map_apply hf hm, Measure.measure_prod_null (hf hm)]
  have := nullSingletonClass_gaussianReal (μ := 0) hs
  exact ae_of_all _ fun y => (finite_norm_line hv y r).measure_zero _

omit [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] in
theorem measurableSet_shell (r s : ℝ) : MeasurableSet {x : H | r < ‖x‖ ∧ ‖x‖ < s} :=
  (measurable_norm (α := H) measurableSet_Ioi).inter (measurable_norm measurableSet_Iio)



theorem measure_shell_pos (hγ : ∫ x, x ∂γ = 0) (hγ0 : γ ≠ Measure.dirac 0) {r s : ℝ}
    (hr : 0 ≤ r) (hrs : r < s) : 0 < γ {x | r < ‖x‖ ∧ ‖x‖ < s} := by
  obtain ⟨v, w, ν, hv, hw, hνG, hν, h⟩ := exists_split hγ hγ0
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hm : MeasurableSet {x : H | r < ‖x‖ ∧ ‖x‖ < s} := measurableSet_shell r s
  have hf : Measurable fun z : H × ℝ => z.1 + z.2 • v := by fun_prop
  set δ := (s - r) / 4 with hδ
  have hδ0 : 0 < δ := by
    rw [hδ]
    linarith
  have : (gaussianReal 0 w).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 hw).isOpenPosMeasure
  have h1 : 0 < gaussianReal 0 w (Set.Ioo ((r + δ) / ‖v‖) ((s - δ) / ‖v‖)) := by
    refine isOpen_Ioo.measure_pos _ (Set.nonempty_Ioo.2 ?_)
    gcongr
    linarith
  rw [← h, Measure.map_apply hf hm]
  refine (ENNReal.mul_pos (measure_ball_zero_pos hν hδ0).ne' h1.ne').trans_le ?_
  rw [← Measure.prod_prod]
  refine measure_mono ?_
  rintro ⟨y, t⟩ ⟨hy, ht⟩
  rw [mem_ball_zero_iff] at hy
  have h2 : r + δ < t * ‖v‖ := (div_lt_iff₀ hv').1 ht.1
  have h3 : t * ‖v‖ < s - δ := (lt_div_iff₀ hv').1 ht.2
  have h4 : ‖t • v‖ = t * ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg]
    by_contra! h5
    nlinarith
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · have h5 := norm_sub_le (y + t • v) y
    rw [add_sub_cancel_left, h4] at h5
    linarith
  · have h5 := norm_add_le y (t • v)
    rw [h4] at h5
    linarith

section Distribution

 
noncomputable def normCDF {H : Type*} [NormedAddCommGroup H] [MeasurableSpace H] (γ : Measure H)
    (r : ℝ) : ℝ :=
  γ.real {x | ‖x‖ ≤ r}

omit [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] [IsGaussian γ] in
theorem normCDF_eq_real_map (r : ℝ) :
    normCDF γ r = (γ.map fun x => ‖x‖).real (Set.Iic r) := by
  rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]
  rfl

omit [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] [BorelSpace H]
  [IsGaussian γ] in
theorem monotone_normCDF [IsFiniteMeasure γ] : Monotone (normCDF γ) := fun _ _ h =>
  measureReal_mono fun x (hx : ‖x‖ ≤ _) => hx.trans h

 
theorem continuousAt_cdf {ν : Measure ℝ} [IsProbabilityMeasure ν] {t : ℝ} (h : ν {t} = 0) :
    ContinuousAt (cdf ν) t := by
  rw [(monotone_cdf ν).continuousAt_iff_leftLim_eq_rightLim, (cdf ν).rightLim_eq]
  have h1 := (cdf ν).measure_singleton t
  rw [measure_cdf, h] at h1
  have h2 := ENNReal.ofReal_eq_zero.1 h1.symm
  exact le_antisymm ((monotone_cdf ν).leftLim_le le_rfl) (by linarith)

 
theorem continuous_normCDF (hγ : ∫ x, x ∂γ = 0) (hγ0 : γ ≠ Measure.dirac 0) :
    Continuous (normCDF γ) := by
  have hm : Measurable fun x : H => ‖x‖ := by fun_prop
  have : IsProbabilityMeasure (γ.map fun x => ‖x‖) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have h1 : normCDF γ = cdf (γ.map fun x => ‖x‖) := by
    ext r
    rw [normCDF_eq_real_map, cdf_eq_real]
  rw [h1, continuous_iff_continuousAt]
  refine fun t => continuousAt_cdf ?_
  rw [Measure.map_apply hm (measurableSet_singleton t)]
  exact measure_norm_eq hγ hγ0 t

 
theorem strictMonoOn_normCDF (hγ : ∫ x, x ∂γ = 0) (hγ0 : γ ≠ Measure.dirac 0) :
    StrictMonoOn (normCDF γ) (Set.Ici 0) := by
  intro r hr s _ hrs
  have h1 := measure_shell_pos hγ hγ0 hr hrs
  have h2 : {x : H | ‖x‖ ≤ r} ∪ {x | r < ‖x‖ ∧ ‖x‖ < s} ⊆ {x | ‖x‖ ≤ s} := by
    rintro x (hx | hx)
    · exact le_trans hx hrs.le
    · exact hx.2.le
  have h3 : Disjoint {x : H | ‖x‖ ≤ r} {x | r < ‖x‖ ∧ ‖x‖ < s} := by
    rw [Set.disjoint_left]
    exact fun x hx hx' => not_lt.2 hx hx'.1
  have h4 := measureReal_union (μ := γ) h3 (measurableSet_shell r s)
  have h5 : 0 < γ.real {x : H | r < ‖x‖ ∧ ‖x‖ < s} :=
    ENNReal.toReal_pos h1.ne' (measure_ne_top _ _)
  have h6 : γ.real ({x : H | ‖x‖ ≤ r} ∪ {x | r < ‖x‖ ∧ ‖x‖ < s}) ≤ normCDF γ s :=
    measureReal_mono h2
  rw [h4] at h6
  exact (lt_add_of_pos_right _ h5).trans_le h6

 
theorem normCDF_zero (hγ : ∫ x, x ∂γ = 0) (hγ0 : γ ≠ Measure.dirac 0) : normCDF γ 0 = 0 := by
  have h1 : {x : H | ‖x‖ ≤ 0} = {x | ‖x‖ = 0} := by
    ext x
    exact ⟨fun h => le_antisymm h (norm_nonneg x), fun h => le_of_eq h⟩
  rw [normCDF, h1, measureReal_def, measure_norm_eq hγ hγ0, ENNReal.toReal_zero]

end Distribution

end CovarianceLoss.Interior
