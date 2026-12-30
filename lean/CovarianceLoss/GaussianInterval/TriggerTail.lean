import CovarianceLoss.GaussianInterval.TriggerExample
import CovarianceLoss.GaussianInterval.NormalTail
import Mathlib.Analysis.Calculus.DerivativeTest










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Real

section Maximum

variable {d d₁ d₂ : ℝ → ℝ} {X e : ℝ}

 
theorem not_isLocalMax_of_second_deriv_pos {s : Set ℝ} {m : ℝ} (hs : s ∈ 𝓝 m)
    (h1 : ∀ x ∈ s, HasDerivAt d (d₁ x) x) (h2 : HasDerivAt d₁ (d₂ m) m) (h0 : d₁ m = 0)
    (hpos : 0 < d₂ m) : ¬ IsLocalMax d m := by
  intro hmax
  have hd : deriv d =ᶠ[𝓝 m] d₁ := by
    filter_upwards [hs] with x hx using (h1 x hx).deriv
  have hdd : deriv (deriv d) m = d₂ m := by rw [hd.deriv_eq, h2.deriv]
  have hmin : IsLocalMin d m := isLocalMin_of_deriv_deriv_pos (by rw [hdd]; exact hpos)
    (by rw [hd.eq_of_nhds, h0]) (h1 m (mem_of_mem_nhds hs)).continuousAt
  have hconst : d =ᶠ[𝓝 m] fun _ => d m := by
    filter_upwards [hmax, hmin] with x hx1 hx2 using le_antisymm hx1 hx2
  have h3 : deriv d =ᶠ[𝓝 m] fun _ => 0 := by
    refine hconst.deriv.trans (Eventually.of_forall fun x => ?_)
    exact deriv_const x (d m)
  rw [h3.deriv_eq, deriv_const] at hdd
  exact hpos.ne hdd



theorem nonpos_of_differential_inequality (he : 0 < e) (hc : ContinuousOn d (Icc 0 X))
    (h1 : ∀ x ∈ Ioo 0 X, HasDerivAt d (d₁ x) x) (h2 : ∀ x ∈ Ioo 0 X, HasDerivAt d₁ (d₂ x) x)
    (hL : ∀ x ∈ Ioo 0 X, 0 ≤ d₂ x + x * d₁ x - e * d x) (h0 : d 0 ≤ 0) (hX : d X ≤ 0) {x : ℝ}
    (hx : x ∈ Icc 0 X) : d x ≤ 0 := by
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ hc
  refine (hmax hx).trans ?_
  by_contra hpos
  rw [not_le] at hpos
  have hm0 : 0 < m := lt_of_le_of_ne hm.1 fun h => by
    rw [← h] at hpos
    exact absurd h0 hpos.not_ge
  have hmX : m < X := lt_of_le_of_ne hm.2 fun h => by
    rw [h] at hpos
    exact absurd hX hpos.not_ge
  have hmem : m ∈ Ioo 0 X := ⟨hm0, hmX⟩
  have hloc : IsLocalMax d m := hmax.isLocalMax (Icc_mem_nhds hm0 hmX)
  have hcrit : d₁ m = 0 := hloc.hasDerivAt_eq_zero (h1 m hmem)
  have h3 := hL m hmem
  rw [hcrit, mul_zero, add_zero] at h3
  exact not_isLocalMax_of_second_deriv_pos (Ioo_mem_nhds hm0 hmX) h1 (h2 m hmem) hcrit
    (by nlinarith [mul_pos he hpos]) hloc

end Maximum

section Density

 
theorem mul_stdPDF_le_one {y : ℝ} (hy : 0 ≤ y) : y * stdPDF y ≤ 1 := by
  have h1 := inv_sqrt_two_pi_mem
  have h2 : Real.exp (-(y ^ 2 / 2)) * (1 + y ^ 2 / 2) ≤ 1 := by
    have h3 := Real.add_one_le_exp (y ^ 2 / 2)
    calc Real.exp (-(y ^ 2 / 2)) * (1 + y ^ 2 / 2)
        ≤ Real.exp (-(y ^ 2 / 2)) * Real.exp (y ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h4 := Real.exp_pos (-(y ^ 2 / 2))
  have h5 : y * Real.exp (-(y ^ 2 / 2)) ≤ 1 := by
    refine le_trans ?_ h2
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (y - 1)]) h4.le
  rw [stdPDF_eq, neg_div]
  calc y * ((√(2 * π))⁻¹ * Real.exp (-(y ^ 2 / 2)))
      = (√(2 * π))⁻¹ * (y * Real.exp (-(y ^ 2 / 2))) := by ring
    _ ≤ 1 * 1 := mul_le_mul (by linarith [h1.2]) h5 (by positivity) zero_le_one
    _ = 1 := one_mul 1

 
theorem pow_three_mul_stdPDF_le_one {y : ℝ} (hy : 0 ≤ y) : y ^ 3 * stdPDF y ≤ 1 := by
  have h1 := inv_sqrt_two_pi_mem
  have h2 : Real.exp (-(y ^ 2 / 2)) * (1 + y ^ 2 / 2 + (y ^ 2 / 2) ^ 2 / 2) ≤ 1 := by
    have h3 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ y ^ 2 / 2 by positivity)
    calc Real.exp (-(y ^ 2 / 2)) * (1 + y ^ 2 / 2 + (y ^ 2 / 2) ^ 2 / 2)
        ≤ Real.exp (-(y ^ 2 / 2)) * Real.exp (y ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h4 := Real.exp_pos (-(y ^ 2 / 2))
  have h5 : y ^ 3 * Real.exp (-(y ^ 2 / 2)) ≤ 2 := by
    have h6 : y ^ 3 ≤ 2 * (1 + y ^ 2 / 2 + (y ^ 2 / 2) ^ 2 / 2) := by
      nlinarith [sq_nonneg (y * (y - 2)), sq_nonneg y]
    have h7 := mul_le_mul_of_nonneg_left h6 h4.le
    linarith
  rw [stdPDF_eq, neg_div]
  calc y ^ 3 * ((√(2 * π))⁻¹ * Real.exp (-(y ^ 2 / 2)))
      = (√(2 * π))⁻¹ * (y ^ 3 * Real.exp (-(y ^ 2 / 2))) := by ring
    _ ≤ (1 / 2) * 2 := mul_le_mul (by linarith [h1.2]) h5 (by positivity) (by norm_num)
    _ = 1 := by norm_num

end Density

section Tail

 
noncomputable def mixtureTail (η x : ℝ) : ℝ := ∫ v, (1 - stdCDF (x / √v)) ∂(betaMeasure 1 η)

 
noncomputable def mixtureDensity (η x : ℝ) : ℝ := ∫ v, stdPDF (x / √v) / √v ∂(betaMeasure 1 η)

 
noncomputable def mixtureSlope (η x : ℝ) : ℝ :=
  ∫ v, x * stdPDF (x / √v) / √v ^ 3 ∂(betaMeasure 1 η)

variable {η x : ℝ}

theorem abs_one_sub_stdCDF_le (y : ℝ) : ‖1 - stdCDF y‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [stdCDF_pos y, stdCDF_lt_one y]

theorem measurable_tail_integrand (x : ℝ) : Measurable fun v : ℝ => 1 - stdCDF (x / √v) :=
  (continuous_stdCDF.measurable.comp (by fun_prop)).const_sub 1

theorem measurable_density_integrand (x : ℝ) : Measurable fun v : ℝ => stdPDF (x / √v) / √v :=
  (continuous_stdPDF.measurable.comp (by fun_prop)).div (by fun_prop)

theorem measurable_slope_integrand (x : ℝ) :
    Measurable fun v : ℝ => x * stdPDF (x / √v) / √v ^ 3 :=
  ((continuous_stdPDF.measurable.comp (by fun_prop)).const_mul x).div (by fun_prop)

theorem norm_density_integrand_le (hx : 0 < x) {v : ℝ} (hv : 0 < v) :
    ‖stdPDF (x / √v) / √v‖ ≤ 1 / x := by
  have hs : 0 < √v := Real.sqrt_pos.2 hv
  have h1 := mul_stdPDF_le_one (y := x / √v) (by positivity)
  have h2 := (stdPDF_pos (x / √v)).le
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_div_iff₀ hs hx]
  have h3 : x / √v * stdPDF (x / √v) * √v = stdPDF (x / √v) * x := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_right h1 hs.le]

theorem norm_slope_integrand_le (hx : 0 < x) {v : ℝ} (hv : 0 < v) :
    ‖x * stdPDF (x / √v) / √v ^ 3‖ ≤ 1 / x ^ 2 := by
  have hs : 0 < √v := Real.sqrt_pos.2 hv
  have h1 := pow_three_mul_stdPDF_le_one (y := x / √v) (by positivity)
  have h2 := (stdPDF_pos (x / √v)).le
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  have h3 : (x / √v) ^ 3 * stdPDF (x / √v) * √v ^ 3 = x * stdPDF (x / √v) * x ^ 2 := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ √v ^ 3)]

theorem mixtureTail_eq (hη : 0 < η) (x : ℝ) :
    mixtureTail η x = 1 - (triggerLaw 1 η 1).real (Iic x) := by
  have := isProbabilityMeasureBeta one_pos hη
  have hi : Integrable (fun v : ℝ => stdCDF (x / √v)) (betaMeasure 1 η) :=
    Integrable.of_bound (continuous_stdCDF.measurable.comp (by fun_prop)).aestronglyMeasurable 1
      (ae_of_all _ fun v => by
        rw [Real.norm_eq_abs, abs_of_pos (stdCDF_pos _)]
        exact (stdCDF_lt_one _).le)
  rw [real_Iic_triggerLaw_one hη, ← integral_betaMeasure_one hη fun v => stdCDF (x / √v),
    mixtureTail, integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul]

theorem mixtureTail_zero (hη : 0 < η) : mixtureTail η 0 = 1 / 2 := by
  have := isProbabilityMeasureBeta one_pos hη
  simp only [mixtureTail, zero_div, stdCDF_zero, integral_const, probReal_univ, one_smul]
  norm_num

theorem continuous_mixtureTail (hη : 0 < η) : Continuous (mixtureTail η) := by
  have := isProbabilityMeasureBeta one_pos hη
  refine continuous_of_dominated (bound := fun _ => 1)
    (fun x => (measurable_tail_integrand x).aestronglyMeasurable)
    (fun x => ae_of_all _ fun v => abs_one_sub_stdCDF_le _) (integrable_const _)
    (ae_of_all _ fun v => ?_)
  exact continuous_const.sub (continuous_stdCDF.comp (continuous_id.div_const _))

theorem mixtureTail_nonneg (η x : ℝ) : 0 ≤ mixtureTail η x :=
  integral_nonneg fun v => by
    have := stdCDF_lt_one (x / √v)
    simp only [Pi.zero_apply]
    linarith

 
theorem mixtureTail_le (hη : 0 < η) (hx : 0 ≤ x) : mixtureTail η x ≤ 1 - stdCDF x := by
  have := isProbabilityMeasureBeta one_pos hη
  have h1 : mixtureTail η x ≤ ∫ _, (1 - stdCDF x) ∂(betaMeasure 1 η) := by
    refine integral_mono_ae (Integrable.of_bound (measurable_tail_integrand x).aestronglyMeasurable
      1 (ae_of_all _ fun v => abs_one_sub_stdCDF_le _)) (integrable_const _) ?_
    filter_upwards [Dirichlet.beta_open_interval 1 η] with v hv
    have hs : 0 < √v := Real.sqrt_pos.2 hv.1
    have h2 : x ≤ x / √v := by
      rw [le_div_iff₀ hs]
      exact mul_le_of_le_one_right hx (Real.sqrt_le_one.2 hv.2.le)
    have h3 := strictMono_stdCDF.monotone h2
    linarith
  rwa [integral_const, probReal_univ, one_smul] at h1

 
theorem hasDerivAt_mixtureTail (hη : 0 < η) (hx : 0 < x) :
    HasDerivAt (mixtureTail η) (-mixtureDensity η x) x := by
  have := isProbabilityMeasureBeta one_pos hη
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := betaMeasure 1 η)
    (F := fun x v => 1 - stdCDF (x / √v)) (F' := fun x v => -(stdPDF (x / √v) / √v))
    (bound := fun _ => 2 / x) (Ioi_mem_nhds (half_lt_self hx))
    (Eventually.of_forall fun y => (measurable_tail_integrand y).aestronglyMeasurable)
    (Integrable.of_bound (measurable_tail_integrand x).aestronglyMeasurable 1
      (ae_of_all _ fun v => abs_one_sub_stdCDF_le _))
    (measurable_density_integrand x).neg.aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · rwa [integral_neg] at h
  · filter_upwards [Dirichlet.beta_open_interval 1 η] with v hv y hy
    have hy' : x / 2 < y := hy
    rw [norm_neg]
    refine (norm_density_integrand_le (by linarith) hv.1).trans ?_
    rw [div_le_div_iff₀ (by linarith) hx]
    linarith
  · refine ae_of_all _ fun v y _ => ?_
    have h1 := ((hasDerivAt_stdCDF (y / √v)).comp y ((hasDerivAt_id y).div_const √v)).const_sub 1
    refine h1.congr_deriv ?_
    ring

 
theorem hasDerivAt_mixtureDensity (hη : 0 < η) (hx : 0 < x) :
    HasDerivAt (mixtureDensity η) (-mixtureSlope η x) x := by
  have := isProbabilityMeasureBeta one_pos hη
  have hbeta := Dirichlet.beta_open_interval 1 η
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := betaMeasure 1 η)
    (F := fun x v => stdPDF (x / √v) / √v) (F' := fun x v => -(x * stdPDF (x / √v) / √v ^ 3))
    (bound := fun _ => 4 / x ^ 2) (Ioi_mem_nhds (half_lt_self hx))
    (Eventually.of_forall fun y => (measurable_density_integrand y).aestronglyMeasurable)
    (Integrable.of_bound (measurable_density_integrand x).aestronglyMeasurable (1 / x)
      (hbeta.mono fun v hv => norm_density_integrand_le hx hv.1))
    (measurable_slope_integrand x).neg.aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · rwa [integral_neg] at h
  · filter_upwards [hbeta] with v hv y hy
    have hy' : x / 2 < y := hy
    have hy0 : 0 < y := by linarith
    rw [norm_neg]
    refine (norm_slope_integrand_le hy0 hv.1).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · filter_upwards [hbeta] with v hv y _
    have hs : √v ≠ 0 := (Real.sqrt_pos.2 hv.1).ne'
    have h1 := ((hasDerivAt_stdPDF (y / √v)).comp y ((hasDerivAt_id y).div_const √v)).div_const √v
    refine h1.congr_deriv ?_
    field_simp



theorem mixtureSlope_eq (hη : 0 < η) (hx : 0 < x) :
    mixtureSlope η x = x * mixtureDensity η x + 2 * η * mixtureTail η x := by
  have := isProbabilityMeasureBeta one_pos hη
  have hbeta := Dirichlet.beta_open_interval 1 η
  set g : ℝ → ℝ := fun v => x * stdPDF (x / √v) / √v ^ 3 - x * (stdPDF (x / √v) / √v) -
    2 * η * (1 - stdCDF (x / √v)) with hg
  have hgm : Measurable g := ((measurable_slope_integrand x).sub
    ((measurable_density_integrand x).const_mul x)).sub
      ((measurable_tail_integrand x).const_mul (2 * η))
  have h1 : Integrable (fun v => x * stdPDF (x / √v) / √v ^ 3) (betaMeasure 1 η) :=
    Integrable.of_bound (measurable_slope_integrand x).aestronglyMeasurable (1 / x ^ 2)
      (hbeta.mono fun v hv => norm_slope_integrand_le hx hv.1)
  have h2 : Integrable (fun v => stdPDF (x / √v) / √v) (betaMeasure 1 η) :=
    Integrable.of_bound (measurable_density_integrand x).aestronglyMeasurable (1 / x)
      (hbeta.mono fun v hv => norm_density_integrand_le hx hv.1)
  have h3 : Integrable (fun v => 1 - stdCDF (x / √v)) (betaMeasure 1 η) :=
    Integrable.of_bound (measurable_tail_integrand x).aestronglyMeasurable 1
      (ae_of_all _ fun v => abs_one_sub_stdCDF_le _)
  have h4 : ∫ v, g v ∂(betaMeasure 1 η) =
      mixtureSlope η x - x * mixtureDensity η x - 2 * η * mixtureTail η x := by
    have h5 : ∫ v, g v ∂(betaMeasure 1 η) =
        ∫ v, (x * stdPDF (x / √v) / √v ^ 3 - x * (stdPDF (x / √v) / √v)) ∂(betaMeasure 1 η) -
          ∫ v, 2 * η * (1 - stdCDF (x / √v)) ∂(betaMeasure 1 η) :=
      integral_sub (h1.sub (h2.const_mul x)) (h3.const_mul (2 * η))
    rw [h5, integral_sub h1 (h2.const_mul x), integral_const_mul, integral_const_mul]
    rfl
  suffices h : ∫ v in (0 : ℝ)..1, g v * (1 - v) ^ (η - 1) = 0 by
    rw [integral_betaMeasure_one hη, h, mul_zero] at h4
    linarith
  have hgb : ∀ v ∈ Ioo (0 : ℝ) 1, ‖g v‖ ≤ 1 / x ^ 2 + x * (1 / x) + 2 * η * 1 := fun v hv => by
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (norm_slope_integrand_le hx hv.1) ?_)) ?_)
    · rw [norm_mul, Real.norm_of_nonneg hx.le]
      exact mul_le_mul_of_nonneg_left (norm_density_integrand_le hx hv.1) hx.le
    · rw [norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * η)]
      exact mul_le_mul_of_nonneg_left (abs_one_sub_stdCDF_le _) (by positivity)
  have hint : IntervalIntegrable (fun v => g v * (1 - v) ^ (η - 1)) volume 0 1 := by
    have h5 : IntervalIntegrable (fun v : ℝ => (1 - v) ^ (η - 1)) volume 0 1 := by
      have h6 : IntervalIntegrable (fun v : ℝ => v ^ (η - 1)) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have h7 := h6.comp_sub_left 1
      rw [sub_zero, sub_self] at h7
      exact h7.symm
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h5 ⊢
    exact Integrable.bdd_mul h5 hgm.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ hgb))
  set T : ℝ → ℝ := fun v => 2 * ((1 - v) ^ η * (1 - stdCDF (x / √v))) with hT
  have hderiv : ∀ v ∈ Ioo (0 : ℝ) 1, HasDerivAt T (g v * (1 - v) ^ (η - 1)) v := fun v hv => by
    have hs : 0 < √v := Real.sqrt_pos.2 hv.1
    have h1v : 0 < 1 - v := by linarith [hv.2]
    have h5 : HasDerivAt (fun v : ℝ => (1 - v) ^ η) (-1 * η * (1 - v) ^ (η - 1)) v :=
      ((hasDerivAt_id' v).const_sub 1).rpow_const (Or.inl h1v.ne')
    have h6 : HasDerivAt (fun v : ℝ => x / √v) (-(x * (1 / (2 * √v))) / √v ^ 2) v := by
      refine ((hasDerivAt_const v x).fun_div (Real.hasDerivAt_sqrt hv.1.ne') hs.ne').congr_deriv ?_
      ring
    have h7 := (h5.fun_mul (((hasDerivAt_stdCDF (x / √v)).comp v h6).const_sub 1)).const_mul 2
    refine h7.congr_deriv ?_
    have h8 : (1 - v) ^ η = (1 - v) ^ (η - 1) * (1 - v) := by
      rw [← Real.rpow_add_one h1v.ne', sub_add_cancel]
    have h9 : √v ^ 2 = v := Real.sq_sqrt hv.1.le
    simp only [hg, Function.comp_apply, h8]
    have h10 : 1 - v = 1 - √v ^ 2 := by rw [h9]
    generalize (1 - v) ^ (η - 1) = w at *
    rw [h10]
    generalize stdPDF (x / √v) = p at *
    generalize stdCDF (x / √v) = q at *
    field_simp
    ring
  have hlim0 : Tendsto T (𝓝[>] 0) (𝓝 0) := by
    have h5 : Tendsto (fun v : ℝ => x / √v) (𝓝[>] 0) atTop := by
      have h6 : Tendsto (fun v : ℝ => √v) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h7 := (Real.continuous_sqrt.tendsto 0).mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
          rwa [Real.sqrt_zero] at h7
        · filter_upwards [self_mem_nhdsWithin] with v hv using Real.sqrt_pos.2 hv
      exact (tendsto_inv_nhdsGT_zero.comp h6).const_mul_atTop hx
    have h6 : Tendsto (fun v : ℝ => 1 - stdCDF (x / √v)) (𝓝[>] 0) (𝓝 (1 - 1)) :=
      (tendsto_stdCDF_atTop.comp h5).const_sub 1
    have h7 : Tendsto (fun v : ℝ => (1 - v) ^ η) (𝓝[>] 0) (𝓝 ((1 - 0) ^ η)) :=
      ((continuous_const.sub continuous_id).rpow_const fun _ => Or.inr hη.le).continuousAt.tendsto
        |>.mono_left nhdsWithin_le_nhds
    have h8 := (h7.mul h6).const_mul 2
    rwa [sub_self, mul_zero, mul_zero] at h8
  have hlim1 : Tendsto T (𝓝[<] 1) (𝓝 0) := by
    have h5 : ContinuousAt T 1 := by
      refine continuousAt_const.mul (ContinuousAt.mul ?_ ?_)
      · exact ((continuous_const.sub continuous_id).rpow_const fun _ =>
          Or.inr hη.le).continuousAt
      · refine continuousAt_const.sub (continuous_stdCDF.continuousAt.comp ?_)
        exact continuousAt_const.div Real.continuous_sqrt.continuousAt
          (by rw [Real.sqrt_one]; exact one_ne_zero)
    have h6 : T 1 = 0 := by
      rw [hT]
      simp only [sub_self, Real.zero_rpow hη.ne', zero_mul, mul_zero]
    have h7 := h5.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    rwa [h6] at h7
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv hint hlim0
    hlim1, sub_zero]

end Tail

end CovarianceLoss.GaussianInterval
