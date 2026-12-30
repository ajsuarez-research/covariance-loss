import CovarianceLoss.GaussianInterval.SingleLevelLevels









namespace CovarianceLoss.GaussianInterval.SingleLevel

open MeasureTheory ProbabilityTheory Set Filter

open scoped ENNReal NNReal Topology Real

 
theorem lt_stdCDF_upper : (0.975 : ℝ) < stdCDF 1.959967 := by
  have h1 := cdfPoly_even_le 8 (x := 1.959967) (by norm_num)
  have h2 : (1.1906487 : ℝ) < cdfPoly (2 * 8) 1.959967 := by
    norm_num [cdfPoly, Finset.sum_range_succ, Nat.factorial]
  have h3 := inv_sqrt_two_pi_mem.1
  nlinarith

 
theorem stdCDF_lower_lt : stdCDF 1.9599 < (0.975 : ℝ) := by
  have h1 := le_cdfPoly_odd 7 (x := 1.9599) (by norm_num)
  have h2 : cdfPoly (2 * 7 + 1) 1.9599 < (1.1906443 : ℝ) := by
    norm_num [cdfPoly, Finset.sum_range_succ, Nat.factorial]
  have h3 := inv_sqrt_two_pi_mem
  nlinarith [h3.1, h3.2]

theorem lt_exp_upper : (0.1464991 : ℝ) < Real.exp (-(1.959967 ^ 2 / 2)) := by
  refine lt_of_lt_of_le ?_ (expPoly_even_le 8 (by norm_num))
  norm_num [expPoly, Finset.sum_range_succ, Nat.factorial]

theorem exp_lower_lt : Real.exp (-(1.9599 ^ 2 / 2)) < (0.1465185 : ℝ) := by
  refine lt_of_le_of_lt (le_expPoly_odd 7 (by norm_num)) ?_
  norm_num [expPoly, Finset.sum_range_succ, Nat.factorial]

 
theorem barrier_mem : barrier (1 / 20) ∈ Ioo (1.9599 : ℝ) 1.959967 := by
  have h1 : stdCDF (barrier (1 / 20)) = 0.975 := by
    rw [stdCDF_barrier (by norm_num)]
    norm_num
  constructor
  · rw [← strictMono_stdCDF.lt_iff_lt, h1]
    exact stdCDF_lower_lt
  · rw [← strictMono_stdCDF.lt_iff_lt, h1]
    exact lt_stdCDF_upper

 
theorem antitoneOn_mul_stdPDF : AntitoneOn (fun x => x * stdPDF x) (Ici 1) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => x * stdPDF x) ((1 - x ^ 2) * stdPDF x) x := fun x => by
    refine ((hasDerivAt_id' x).fun_mul (hasDerivAt_stdPDF x)).congr_deriv ?_
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Ici 1)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
  rw [interior_Ici] at hx
  have hx' : (1 : ℝ) < x := hx
  rw [(hd x).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (stdPDF_pos x).le

theorem stdPDF_three_barrier_lt : stdPDF (3 * barrier (1 / 20)) < (1.2416e-8 : ℝ) := by
  have h1 : stdPDF (3 * barrier (1 / 20)) < stdPDF (3 * 1.9599) :=
    stdPDF_lt_of_sq_lt (by nlinarith [barrier_mem.1])
  have h2 : stdPDF (3 * 1.9599) = (√(2 * π))⁻¹ * Real.exp (-(1.9599 ^ 2 / 2)) ^ 9 := by
    rw [stdPDF_eq, ← Real.exp_natCast_mul]
    congr 2
    norm_num
  have h3 : Real.exp (-(1.9599 ^ 2 / 2)) ^ 9 ≤ (0.1465185 : ℝ) ^ 9 :=
    pow_le_pow_left₀ (Real.exp_pos _).le exp_lower_lt.le 9
  have h4 := inv_sqrt_two_pi_mem
  refine h1.trans_le ?_
  rw [h2]
  calc (√(2 * π))⁻¹ * Real.exp (-(1.9599 ^ 2 / 2)) ^ 9
      ≤ 0.39894228041 * (0.1465185 : ℝ) ^ 9 :=
        mul_le_mul h4.2.le h3 (by positivity) (by norm_num)
    _ ≤ 1.2416e-8 := by norm_num

 
theorem one_sub_stdCDF_three_barrier_lt : 1 - stdCDF (3 * barrier (1 / 20)) < (2.2e-9 : ℝ) := by
  have h0 := barrier_mem.1
  have h1 := one_sub_stdCDF_lt (x := 3 * barrier (1 / 20)) (by linarith)
  refine h1.trans ?_
  rw [div_lt_iff₀ (by linarith)]
  nlinarith [stdPDF_three_barrier_lt]

variable {Ω : Type*} [MeasurableSpace Ω] {W : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

 
theorem prob_one_lt_exit_95 (hB : IsBrownianReal B W) :
    W.real {ω | 1 < exit (1 / 20) B ω} ∈ Ioo (0.9 : ℝ) (0.9 + 1e-8) := by
  obtain ⟨h1, h2, h3⟩ := prob_one_lt_exit (α₀ := 1 / 20) (by norm_num) hB
  have h4 := one_sub_stdCDF_three_barrier_lt
  have h5 : (4 : ℝ) * 2.2e-9 < 1e-8 := by norm_num
  have h6 : (0.9 : ℝ) = 1 - 2 * (1 / 20) := by norm_num
  rw [h1, h6]
  constructor <;> linarith

 
theorem one_sub_integral_stopTime_95 (hB : IsBrownianReal B W) :
    |1 - ∫ ω, (stopTime (barrier (1 / 20)) (fun t => B t ω) : ℝ) ∂W - 0.0259| < 0.00005 := by
  have hz := barrier_mem
  have hz0 : 0 < barrier (1 / 20) := by linarith [hz.1]
  have h1 := (isExitLaw_stopLaw hB hz0).one_sub_integral_sq_mem hz0
  rw [(integral_sq_stopLaw hB hz0).1, stdCDF_barrier (by norm_num)] at h1
  have h2 : stdPDF (3 * barrier (1 / 20)) < (1.2416e-8 : ℝ) := stdPDF_three_barrier_lt
  have h3 := one_sub_stdCDF_three_barrier_lt
  have h4 : 0 < 1 - stdCDF (3 * barrier (1 / 20)) := sub_pos.2 (stdCDF_lt_one _)
  have h5 := stdPDF_pos (3 * barrier (1 / 20))
  have hc := inv_sqrt_two_pi_mem
  have h6 : (1.959967 : ℝ) * (0.39894228040 * 0.1464991) ≤
      barrier (1 / 20) * stdPDF (barrier (1 / 20)) := by
    refine le_trans ?_ (antitoneOn_mul_stdPDF (mem_Ici.2 (by linarith [hz.1]))
      (mem_Ici.2 (by norm_num)) hz.2.le)
    simp only
    rw [stdPDF_eq, neg_div]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hc.1.le lt_exp_upper.le (by norm_num)
      (by positivity)) (by norm_num)
  have h7 : barrier (1 / 20) * stdPDF (barrier (1 / 20)) ≤
      (1.9599 : ℝ) * (0.39894228041 * 0.1465185) := by
    refine le_trans (antitoneOn_mul_stdPDF (mem_Ici.2 (by norm_num))
      (mem_Ici.2 (by linarith [hz.1])) hz.1.le) ?_
    simp only
    rw [stdPDF_eq, neg_div]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hc.2.le exp_lower_lt.le (Real.exp_pos _).le
      (by norm_num)) (by norm_num)
  set b := barrier (1 / 20)
  have hb1 : b ^ 2 ≤ 1.959967 ^ 2 := by nlinarith [hz.1, hz.2]
  have hb2 : (1.9599 : ℝ) ^ 2 ≤ b ^ 2 := by nlinarith [hz.1, hz.2]
  have h8 : 2 * b * stdPDF (3 * b) ≤ 2 * 1.959967 * 1.2416e-8 := by
    have h9 : b * stdPDF (3 * b) ≤ 1.959967 * 1.2416e-8 :=
      mul_le_mul hz.2.le h2.le h5.le (by norm_num)
    linarith
  have h10 : 0 ≤ 2 * b * stdPDF (3 * b) := by positivity
  have h11 : 2 * (1 + 3 * b ^ 2) * (1 - stdCDF (3 * b)) ≤ 2 * (1 + 3 * 1.959967 ^ 2) * 2.2e-9 := by
    refine mul_le_mul (by linarith) h3.le h4.le (by norm_num)
  have h12 : 0 ≤ 2 * (1 + 2 * b ^ 2) * (1 - stdCDF (3 * b)) := by positivity
  obtain ⟨h13, h14⟩ := h1
  rw [abs_lt]
  norm_num at h6 h7 h8 h11 hb1 hb2 h13 h14 ⊢
  constructor <;> linarith

 
theorem share_endpoints_95 (hB : IsBrownianReal B W) {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 0.05) :
    lawHalfWidth (W.map (stopped (1 / 20) B)) (1 - α) = barrier (1 / 20) ∧
      2 * stdCDF (lawHalfWidth (W.map (stopped (1 / 20) B)) (1 - α)) - 1 = 0.95 := by
  have h1 := (prob_one_lt_exit_95 hB).2
  have hu : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have h2 : W.real {ω | 1 < exit (1 / 20) B ω} ≤ 1 - α := by
    refine h1.le.trans ?_
    have h3 := hα.2
    norm_num at h3 ⊢
    linarith
  have h4 := (halfWidth_stopped (α₀ := 1 / 20) (by norm_num) hB hu).2.2.1 h2
  refine ⟨h4, ?_⟩
  rw [h4, stdCDF_barrier (by norm_num)]
  norm_num

end CovarianceLoss.GaussianInterval.SingleLevel
