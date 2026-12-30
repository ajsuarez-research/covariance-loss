import CovarianceLoss.GaussianInterval.MatchedCutoff



















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.GaussianInterval.SingleLevel
open scoped ENNReal NNReal Topology Real

section Hinge

variable {η c : ℝ}

 
theorem integral_hinge_betaMeasure (hη : 0 < η) (hc : 0 ≤ c) :
    ∫ v, max ((1 + η) * v - c) 0 ∂(betaMeasure 1 η) = max (1 - c / (1 + η)) 0 ^ (1 + η) := by
  have hx : 0 < 1 + η := by linarith
  rw [integral_betaMeasure_one hη]
  rcases le_total (1 + η) c with h | h
  · have h1 : 1 - c / (1 + η) ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hx, one_mul]
      exact h
    have h2 : ∫ v in (0 : ℝ)..1, max ((1 + η) * v - c) 0 * (1 - v) ^ (η - 1) =
        ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le zero_le_one] at hv
      have h3 : (1 + η) * v - c ≤ 0 := by nlinarith [hv.2]
      simp only [max_eq_right h3, zero_mul]
    rw [max_eq_right h1, Real.zero_rpow hx.ne', h2, intervalIntegral.integral_zero, mul_zero]
  · set t := c / (1 + η) with ht
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := (div_le_one hx).2 h
    have hct : (1 + η) * t = c := by
      rw [ht]
      field_simp
    set F : ℝ → ℝ := fun v => -((1 + η) * v - c) * (1 - v) ^ η - (1 - v) ^ (1 + η) with hF
    set F' : ℝ → ℝ := fun v => η * (((1 + η) * v - c) * (1 - v) ^ (η - 1)) with hF'
    set G : ℝ → ℝ := fun v => η * (max ((1 + η) * v - c) 0 * (1 - v) ^ (η - 1)) with hG
    have hcont : Continuous F := by
      have h1 : Continuous fun v : ℝ => (1 - v) ^ η :=
        (continuous_const.sub continuous_id).rpow_const fun _ => Or.inr hη.le
      have h2 : Continuous fun v : ℝ => (1 - v) ^ (1 + η) :=
        (continuous_const.sub continuous_id).rpow_const fun _ => Or.inr hx.le
      exact (((continuous_const.mul continuous_id).sub continuous_const).neg.mul h1).sub h2
    have hd : ∀ v ∈ Ioo t 1, HasDerivAt F (F' v) v := fun v hv => by
      have h1 : (0 : ℝ) < 1 - v := by linarith [hv.2]
      have h2 : HasDerivAt (fun v : ℝ => 1 - v) (-1) v := (hasDerivAt_id' v).const_sub 1
      have h3 : HasDerivAt (fun v : ℝ => -((1 + η) * v - c)) (-(1 + η)) v := by
        simpa using (((hasDerivAt_id' v).const_mul (1 + η)).sub_const c).fun_neg
      have h4 := (h3.fun_mul (h2.rpow_const (p := η) (Or.inl h1.ne'))).fun_sub
        (h2.rpow_const (p := 1 + η) (Or.inl h1.ne'))
      refine h4.congr_deriv ?_
      rw [add_sub_cancel_left, hF']
      ring
    have hpos : ∀ v ∈ Ioo t 1, 0 ≤ F' v := fun v hv => by
      have h1 : (0 : ℝ) < 1 - v := by linarith [hv.2]
      have h2 : 0 ≤ (1 + η) * v - c := by nlinarith [hv.1]
      have h3 := Real.rpow_nonneg h1.le (η - 1)
      exact mul_nonneg hη.le (mul_nonneg h2 h3)
    have hint : IntervalIntegrable F' volume t 1 := by
      refine intervalIntegral.intervalIntegrable_deriv_of_nonneg hcont.continuousOn ?_ ?_
      · rwa [min_eq_left ht1, max_eq_right ht1]
      · rwa [min_eq_left ht1, max_eq_right ht1]
    have hright : EqOn F' G (uIcc t 1) := fun v hv => by
      rw [uIcc_of_le ht1] at hv
      have h2 : 0 ≤ (1 + η) * v - c := by nlinarith [hv.1]
      simp only [hF', hG, max_eq_left h2]
    have hleft : EqOn (fun _ => (0 : ℝ)) G (uIcc 0 t) := fun v hv => by
      rw [uIcc_of_le ht0] at hv
      have h2 : (1 + η) * v - c ≤ 0 := by nlinarith [hv.2]
      simp only [hG, max_eq_right h2, zero_mul, mul_zero]
    have hint1 : IntervalIntegrable G volume 0 t :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr fun v hv => hleft (uIoc_subset_uIcc hv)
    have hint2 : IntervalIntegrable G volume t 1 :=
      hint.congr fun v hv => hright (uIoc_subset_uIcc hv)
    have h5 : ∫ v in t..1, F' v = F 1 - F t :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht1 hcont.continuousOn hd hint
    rw [← intervalIntegral.integral_const_mul]
    change ∫ v in (0 : ℝ)..1, G v = _
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
      ← intervalIntegral.integral_congr hleft, ← intervalIntegral.integral_congr hright, h5,
      intervalIntegral.integral_zero, zero_add, max_eq_left (by linarith)]
    simp only [hF, hct, sub_self, neg_zero, zero_mul, Real.zero_rpow hη.ne',
      Real.zero_rpow hx.ne', mul_zero, zero_sub, neg_neg]

end Hinge

section Tail

variable {z : ℝ}

 
noncomputable def tailSlope (z w : ℝ) : ℝ :=
  z / 2 * (√(2 * π))⁻¹ * Real.exp (-(z ^ 2 / (2 * w)) - 3 / 2 * Real.log w)

theorem hasDerivAt_tail (z : ℝ) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (fun w => 1 - stdCDF (z / √w)) (tailSlope z w) w := by
  have hs : 0 < √w := Real.sqrt_pos.2 hw
  have h1 := (hasDerivAt_const w z).fun_div (Real.hasDerivAt_sqrt hw.ne') hs.ne'
  have h2 := ((hasDerivAt_stdCDF (z / √w)).comp w h1).const_sub 1
  refine h2.congr_deriv ?_
  have h3 : Real.exp (3 / 2 * Real.log w) = w * √w := by
    rw [show 3 / 2 * Real.log w = Real.log w + Real.log √w by rw [Real.log_sqrt hw.le]; ring,
      Real.exp_add, Real.exp_log hw, Real.exp_log hs]
  have h4 : -(z / √w) ^ 2 / 2 = -(z ^ 2 / (2 * w)) := by
    rw [div_pow, Real.sq_sqrt hw.le]
    field_simp
  rw [tailSlope, Real.exp_sub, h3, stdPDF_eq, h4, Real.sq_sqrt hw.le]
  field_simp
  ring

theorem tailSlope_le {a b : ℝ} (hz : 0 < z) (ha : 0 < a) (hb : 0 < b)
    (h : (1 - a / b) * (z ^ 2 / (2 * a) - 3 / 2) ≤ 0) : tailSlope z b ≤ tailSlope z a := by
  have h1 : 1 - a / b ≤ Real.log b - Real.log a := by
    rw [← Real.log_div hb.ne' ha.ne']
    have h2 := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
    rwa [inv_div] at h2
  have h3 : z ^ 2 / (2 * a) - z ^ 2 / (2 * b) = (1 - a / b) * (z ^ 2 / (2 * a)) := by
    field_simp
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  nlinarith

theorem continuousOn_tail (z : ℝ) : ContinuousOn (fun w => 1 - stdCDF (z / √w)) (Ioi 0) :=
  fun _ hw => (hasDerivAt_tail z hw).continuousAt.continuousWithinAt

 
theorem tangent_le_tail (hz : 0 < z) (hz3 : 3 ≤ z ^ 2) {w : ℝ} (hw : 0 < w)
    (hw3 : 3 * w ≤ z ^ 2) :
    1 - stdCDF z + tailSlope z 1 * (w - 1) ≤ 1 - stdCDF (z / √w) := by
  have hcont {a b : ℝ} (ha : 0 < a) :
      ContinuousOn (fun w => 1 - stdCDF (z / √w)) (Icc a b) :=
    (continuousOn_tail z).mono fun _ hx => ha.trans_le hx.1
  rcases lt_trichotomy w 1 with h | rfl | h
  · obtain ⟨u, hu, h1⟩ := exists_hasDerivAt_eq_slope (fun w => 1 - stdCDF (z / √w))
      (tailSlope z) h (hcont hw) fun x hx => hasDerivAt_tail z (hw.trans hx.1)
    have hu0 : 0 < u := hw.trans hu.1
    have h2 : tailSlope z u ≤ tailSlope z 1 := by
      refine tailSlope_le hz one_pos hu0 (mul_nonpos_of_nonpos_of_nonneg ?_ ?_)
      · rw [sub_nonpos, le_div_iff₀ hu0]
        linarith [hu.2]
      · linarith
    rw [h1, div_le_iff₀ (by linarith), Real.sqrt_one, div_one] at h2
    linarith
  · simp
  · obtain ⟨u, hu, h1⟩ := exists_hasDerivAt_eq_slope (fun w => 1 - stdCDF (z / √w))
      (tailSlope z) h (hcont one_pos) fun x hx => hasDerivAt_tail z (one_pos.trans hx.1)
    have hu0 : 0 < u := one_pos.trans hu.1
    have h2 : tailSlope z 1 ≤ tailSlope z u := by
      refine tailSlope_le hz hu0 one_pos (mul_nonpos_of_nonpos_of_nonneg ?_ ?_)
      · linarith [hu.1]
      · rw [sub_nonneg, le_div_iff₀ (by linarith)]
        linarith [hu.2]
    rw [h1, le_div_iff₀ (by linarith), Real.sqrt_one, div_one] at h2
    linarith

theorem concaveOn_tail (hz : 0 < z) :
    ConcaveOn ℝ (Ici (z ^ 2 / 3)) (fun w => 1 - stdCDF (z / √w)) := by
  have h0 : 0 < z ^ 2 / 3 := by positivity
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici _)
    ((continuousOn_tail z).mono fun _ hx => h0.trans_le hx) (fun x hx => ?_) ?_
  · rw [interior_Ici] at hx
    exact (hasDerivAt_tail z (h0.trans hx)).differentiableAt.differentiableWithinAt
  · intro a ha b hb hab
    rw [interior_Ici] at ha hb
    have ha0 : 0 < a := h0.trans ha
    have hb0 : 0 < b := h0.trans hb
    rw [(hasDerivAt_tail z ha0).deriv, (hasDerivAt_tail z hb0).deriv]
    refine tailSlope_le hz ha0 hb0 (mul_nonpos_of_nonneg_of_nonpos ?_ ?_)
    · rw [sub_nonneg, div_le_one hb0]
      exact hab
    · have h1 : z ^ 2 / 3 < a := ha
      rw [sub_nonpos, div_le_iff₀ (by linarith)]
      linarith

 
theorem affine_le_of_concaveOn {D : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ D f) {u v w p r : ℝ}
    (hu : u ∈ D) (hv : v ∈ D) (hw : w ∈ Icc u v) (h1 : p + r * u ≤ f u) (h2 : p + r * v ≤ f v) :
    p + r * w ≤ f w := by
  rw [← segment_eq_Icc (hw.1.trans hw.2)] at hw
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
  have h3 := hf.2 hu hv ha hb hab
  simp only [smul_eq_mul] at h3 ⊢
  have h4 := mul_le_mul_of_nonneg_left h1 ha
  have h5 := mul_le_mul_of_nonneg_left h2 hb
  have h6 : p + r * (a * u + b * v) = a * (p + r * u) + b * (p + r * v) := by
    linear_combination (-p) * hab
  linarith

end Tail

section Level

theorem tailSlope_barrier_mem : tailSlope (barrier (1 / 20)) 1 ∈ Ioo (0.0572 : ℝ) 0.0573 := by
  have hz := barrier_mem
  have hc := inv_sqrt_two_pi_mem
  have h0 : tailSlope (barrier (1 / 20)) 1 =
      barrier (1 / 20) * stdPDF (barrier (1 / 20)) / 2 := by
    rw [tailSlope, stdPDF_eq, Real.log_one, mul_zero, sub_zero, mul_one, neg_div]
    ring
  have h1 : (1.959967 : ℝ) * (0.39894228040 * 0.1464991) ≤
      barrier (1 / 20) * stdPDF (barrier (1 / 20)) := by
    refine le_trans ?_ (antitoneOn_mul_stdPDF (mem_Ici.2 (by linarith [hz.1]))
      (mem_Ici.2 (by norm_num)) hz.2.le)
    simp only
    rw [stdPDF_eq, neg_div]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hc.1.le lt_exp_upper.le (by norm_num)
      (by positivity)) (by norm_num)
  have h2 : barrier (1 / 20) * stdPDF (barrier (1 / 20)) ≤
      (1.9599 : ℝ) * (0.39894228041 * 0.1465185) := by
    refine le_trans (antitoneOn_mul_stdPDF (mem_Ici.2 (by norm_num))
      (mem_Ici.2 (by linarith [hz.1])) hz.1.le) ?_
    simp only
    rw [stdPDF_eq, neg_div]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hc.2.le exp_lower_lt.le (Real.exp_pos _).le
      (by norm_num)) (by norm_num)
  rw [h0]
  norm_num at h1 h2 ⊢
  constructor <;> linarith

theorem barrier_div_sqrt_le {w x : ℝ} (hw : 0 < w) (hx : 0 < x)
    (h : (1.959967 : ℝ) ^ 2 ≤ x ^ 2 * w) : barrier (1 / 20) / √w ≤ x := by
  have hz := barrier_mem
  rw [div_le_iff₀ (Real.sqrt_pos.2 hw)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hw.le]
  nlinarith [hz.1, hz.2]

 
theorem lt_tail_two : (0.0825 : ℝ) < 1 - stdCDF (barrier (1 / 20) / √2) := by
  have h0 := strictMono_stdCDF.monotone
    (barrier_div_sqrt_le (w := 2) (x := 1.38591) (by norm_num) (by norm_num) (by norm_num))
  have h1 := le_cdfPoly_odd 4 (x := 1.38591) (by norm_num)
  have h2 : cdfPoly (2 * 4 + 1) 1.38591 < (1.0456 : ℝ) := by
    norm_num [cdfPoly, Finset.sum_range_succ, Nat.factorial]
  have h3 := inv_sqrt_two_pi_mem
  nlinarith [h3.1, h3.2]

 
theorem lt_tail_five : (0.19 : ℝ) < 1 - stdCDF (barrier (1 / 20) / √5) := by
  have h0 := strictMono_stdCDF.monotone
    (barrier_div_sqrt_le (w := 5) (x := 0.876524) (by norm_num) (by norm_num) (by norm_num))
  have h1 := le_cdfPoly_odd 3 (x := 0.876524) (by norm_num)
  have h2 : cdfPoly (2 * 3 + 1) 0.876524 < (0.7762 : ℝ) := by
    norm_num [cdfPoly, Finset.sum_range_succ, Nat.factorial]
  have h3 := inv_sqrt_two_pi_mem
  nlinarith [h3.1, h3.2]

 
noncomputable def tangentZero : ℝ := 1 - 1 / (40 * tailSlope (barrier (1 / 20)) 1)

theorem slope_mul_sub_tangentZero (w : ℝ) :
    tailSlope (barrier (1 / 20)) 1 * (w - tangentZero) =
      1 / 40 + tailSlope (barrier (1 / 20)) 1 * (w - 1) := by
  have h : tailSlope (barrier (1 / 20)) 1 ≠ 0 := by linarith [tailSlope_barrier_mem.1]
  rw [tangentZero]
  field_simp
  ring

theorem tangentZero_mem : tangentZero ∈ Ioo (0.56 : ℝ) 0.57 := by
  obtain ⟨h1, h2⟩ := tailSlope_barrier_mem
  have h0 : 0 < 40 * tailSlope (barrier (1 / 20)) 1 := by linarith
  rw [tangentZero]
  constructor
  · have h3 : 1 / (40 * tailSlope (barrier (1 / 20)) 1) < 0.44 := by
      rw [div_lt_iff₀ h0]
      linarith
    linarith
  · have h3 : 0.43 < 1 / (40 * tailSlope (barrier (1 / 20)) 1) := by
      rw [lt_div_iff₀ h0]
      linarith
    linarith

 
theorem hinge_le_tail {w : ℝ} (hw : 0 < w) :
    tailSlope (barrier (1 / 20)) 1 * max (w - tangentZero) 0 -
        (tailSlope (barrier (1 / 20)) 1 - 0.035) * max (w - 2) 0 - 0.035 * max (w - 5) 0 ≤
      1 - stdCDF (barrier (1 / 20) / √w) := by
  have hz := barrier_mem
  have hz0 : 0 < barrier (1 / 20) := by linarith [hz.1]
  have hz3 : 3 ≤ barrier (1 / 20) ^ 2 := by nlinarith [hz.1]
  have hz4 : barrier (1 / 20) ^ 2 ≤ 6 := by nlinarith [hz.1, hz.2]
  have hb := tangentZero_mem
  have hs := tailSlope_barrier_mem
  have h1 : 1 - stdCDF (barrier (1 / 20)) = 1 / 40 := by
    rw [stdCDF_barrier (by norm_num)]
    norm_num
  have hline := slope_mul_sub_tangentZero w
  have htan {w : ℝ} (hw : 0 < w) (hw3 : 3 * w ≤ barrier (1 / 20) ^ 2) :
      1 / 40 + tailSlope (barrier (1 / 20)) 1 * (w - 1) ≤
        1 - stdCDF (barrier (1 / 20) / √w) := by
    rw [← h1]
    exact tangent_le_tail hz0 hz3 hw hw3
  have hconc := concaveOn_tail hz0
  have hm : barrier (1 / 20) ^ 2 / 3 ≤ 2 := by linarith
  rcases le_total w tangentZero with h2 | h2
  · rw [max_eq_right (by linarith), max_eq_right (by linarith [hb.2]),
      max_eq_right (by linarith [hb.2])]
    linarith [stdCDF_lt_one (barrier (1 / 20) / √w)]
  rw [max_eq_left (by linarith), hline]
  rcases le_total w 2 with h3 | h3
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), mul_zero, mul_zero, sub_zero,
      sub_zero]
    rcases le_total (3 * w) (barrier (1 / 20) ^ 2) with h4 | h4
    · exact htan hw h4
    · have h5 := affine_le_of_concaveOn (p := 1 / 40 - tailSlope (barrier (1 / 20)) 1)
        (r := tailSlope (barrier (1 / 20)) 1) hconc (mem_Ici.2 le_rfl) (mem_Ici.2 hm)
        (w := w) ⟨by linarith, h3⟩
        (by linarith [htan (w := barrier (1 / 20) ^ 2 / 3) (by positivity) (by linarith)])
        (by linarith [lt_tail_two, hs.2])
      linarith
  rw [max_eq_left (by linarith)]
  rcases le_total w 5 with h4 | h4
  · rw [max_eq_right (by linarith)]
    have h5 := affine_le_of_concaveOn (p := 1 / 40 + tailSlope (barrier (1 / 20)) 1 - 0.07)
      (r := 0.035) hconc (mem_Ici.2 hm) (mem_Ici.2 (hm.trans (by norm_num : (2 : ℝ) ≤ 5)))
      (w := w) ⟨h3, h4⟩ (by linarith [lt_tail_two, hs.2]) (by linarith [lt_tail_five, hs.2])
    linarith
  · rw [max_eq_left (by linarith)]
    have h5 : stdCDF (barrier (1 / 20) / √w) ≤ stdCDF (barrier (1 / 20) / √5) :=
      strictMono_stdCDF.monotone (div_le_div_of_nonneg_left hz0.le (by positivity)
        (Real.sqrt_le_sqrt h4))
    linarith [lt_tail_five, hs.2]

 
theorem lt_hinge_mean {x : ℝ} (hx : 1 < x) :
    1 / 40 < tailSlope (barrier (1 / 20)) 1 * max (1 - tangentZero / x) 0 ^ x -
      (tailSlope (barrier (1 / 20)) 1 - 0.035) * max (1 - 2 / x) 0 ^ x -
        0.035 * max (1 - 5 / x) 0 ^ x := by
  have hx0 : 0 < x := by linarith
  have hb := tangentZero_mem
  have hs := tailSlope_barrier_mem
  have hbx : tangentZero / x < 1 := (div_lt_one hx0).2 (by linarith [hb.2])
  have h1 := slope_mul_sub_tangentZero 1
  rw [sub_self, mul_zero, add_zero] at h1
  rw [max_eq_left (by linarith : 0 ≤ 1 - tangentZero / x)]
  have hexp {c : ℝ} (hc : 0 ≤ c) : max (1 - c / x) 0 ^ x ≤ Real.exp (-c) := by
    have h2 : max (1 - c / x) 0 ≤ Real.exp (-(c / x)) :=
      max_le (Real.one_sub_le_exp_neg _) (Real.exp_pos _).le
    refine (Real.rpow_le_rpow (le_max_right _ _) h2 hx0.le).trans_eq ?_
    rw [← Real.exp_mul]
    congr 1
    field_simp
  rcases le_total x 2 with h2 | h2
  · have h3 {c : ℝ} (hc : x ≤ c) : max (1 - c / x) 0 ^ x = 0 := by
      rw [max_eq_right, Real.zero_rpow hx0.ne']
      rw [sub_nonpos, le_div_iff₀ hx0, one_mul]
      exact hc
    have h4 : 1 + x * -(tangentZero / x) < (1 + -(tangentZero / x)) ^ x := by
      refine one_add_mul_self_lt_rpow_one_add (by linarith) ?_ hx
      exact neg_ne_zero.2 (div_pos (by linarith [hb.1]) hx0).ne'
    have h5 : 1 + x * -(tangentZero / x) = 1 - tangentZero := by
      field_simp
      ring
    rw [h3 h2, h3 (h2.trans (by norm_num)), mul_zero, mul_zero, sub_zero, sub_zero, ← h1]
    rw [h5, ← sub_eq_add_neg] at h4
    exact mul_lt_mul_of_pos_left h4 (by linarith [hs.1])
  · have h3 : (1 - tangentZero / 2) ^ 2 ≤ (1 - tangentZero / x) ^ x := by
      have h4 := one_add_mul_self_le_rpow_one_add (s := -(tangentZero / x)) (by linarith)
        (p := x / 2) (by linarith)
      have h5 : 1 + x / 2 * -(tangentZero / x) = 1 - tangentZero / 2 := by
        field_simp
        ring
      rw [h5, ← sub_eq_add_neg] at h4
      have h6 : (1 - tangentZero / x) ^ x = ((1 - tangentZero / x) ^ (x / 2)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        congr 1
        push_cast
        ring
      rw [h6]
      exact pow_le_pow_left₀ (by linarith [hb.2]) h4 2
    have h7 := hexp (c := 2) (by norm_num)
    have h8 := hexp (c := 5) (by norm_num)
    have he : Real.exp (-1) < 0.3678794412 := Real.exp_neg_one_lt_d9
    have he0 := Real.exp_pos (-1)
    have h9 : Real.exp (-2) ≤ 0.1354 := by
      rw [show (-2 : ℝ) = ((2 : ℕ) : ℝ) * -1 by norm_num, Real.exp_natCast_mul]
      exact (pow_le_pow_left₀ he0.le he.le 2).trans (by norm_num)
    have h10 : Real.exp (-5) ≤ 0.0068 := by
      rw [show (-5 : ℝ) = ((5 : ℕ) : ℝ) * -1 by norm_num, Real.exp_natCast_mul]
      exact (pow_le_pow_left₀ he0.le he.le 5).trans (by norm_num)
    have h11 : (0.51 : ℝ) ≤ (1 - tangentZero / 2) ^ 2 := by nlinarith [hb.1, hb.2]
    have h12 : 0.0572 * 0.51 ≤ tailSlope (barrier (1 / 20)) 1 * (1 - tangentZero / x) ^ x :=
      mul_le_mul hs.1.le (h11.trans h3) (by norm_num) (by linarith [hs.1])
    have h13 : (tailSlope (barrier (1 / 20)) 1 - 0.035) * max (1 - 2 / x) 0 ^ x ≤
        0.0223 * 0.1354 :=
      mul_le_mul (by linarith [hs.2]) (h7.trans h9)
        (Real.rpow_nonneg (le_max_right _ _) _) (by norm_num)
    have h14 : (0.035 : ℝ) * max (1 - 5 / x) 0 ^ x ≤ 0.035 * 0.0068 :=
      mul_le_mul_of_nonneg_left (h8.trans h10) (by norm_num)
    norm_num at h12 h13 h14 ⊢
    linarith

end Level

section Cutoff

variable {η : ℝ} (hη : 0 < η)

include hη



theorem real_Iic_matched_cutoff_lt :
    (triggerLaw 1 η 1).real (Iic (barrier (1 / 20) / √(1 + η))) < 1 - 1 / 20 / 2 := by
  have := isProbabilityMeasureBeta one_pos hη
  have hx0 : 0 < 1 + η := by linarith
  have hs := tailSlope_barrier_mem
  have hsupp := Dirichlet.beta_open_interval 1 η
  have hcdf (v : ℝ) : barrier (1 / 20) / √(1 + η) / √v = barrier (1 / 20) / √((1 + η) * v) := by
    rw [div_div, ← Real.sqrt_mul hx0.le]
  have hbound (y : ℝ) : ‖stdCDF y‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (stdCDF_pos y).le]
    exact (stdCDF_lt_one y).le
  have hm : Measurable fun v : ℝ => stdCDF (barrier (1 / 20) / √((1 + η) * v)) :=
    strictMono_stdCDF.monotone.measurable.comp (by fun_prop)
  have hint : Integrable (fun v : ℝ => stdCDF (barrier (1 / 20) / √((1 + η) * v)))
      (betaMeasure 1 η) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun v => hbound _)
  have hhinge {c : ℝ} (hc : 0 ≤ c) :
      Integrable (fun v : ℝ => max ((1 + η) * v - c) 0) (betaMeasure 1 η) := by
    refine Integrable.of_bound (by fun_prop) (1 + η) ?_
    filter_upwards [hsupp] with v hv
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by nlinarith [hv.1, hv.2]) hx0.le
  have h1 : (triggerLaw 1 η 1).real (Iic (barrier (1 / 20) / √(1 + η))) =
      ∫ v, stdCDF (barrier (1 / 20) / √((1 + η) * v)) ∂(betaMeasure 1 η) := by
    rw [real_Iic_triggerLaw_one hη, ← integral_betaMeasure_one hη]
    simp only [hcdf]
  have hb : 0 ≤ tangentZero := by linarith [tangentZero_mem.1]
  have i1 := (hhinge hb).const_mul (tailSlope (barrier (1 / 20)) 1)
  have i2 := (hhinge (c := 2) (by norm_num)).const_mul (tailSlope (barrier (1 / 20)) 1 - 0.035)
  have i3 := (hhinge (c := 5) (by norm_num)).const_mul 0.035
  have h2 := integral_mono_ae ((i1.sub i2).sub i3) ((integrable_const 1).sub hint)
    (hsupp.mono fun v hv => hinge_le_tail (mul_pos hx0 hv.1))
  rw [integral_sub' (i1.sub i2) i3, integral_sub' i1 i2, integral_sub' (integrable_const 1) hint,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_hinge_betaMeasure hη hb,
    integral_hinge_betaMeasure hη (by norm_num), integral_hinge_betaMeasure hη (by norm_num),
    integral_const, probReal_univ, one_smul, ← h1] at h2
  have h3 := lt_hinge_mean (x := 1 + η) (by linarith)
  linarith




theorem exists_matched_level_gt : ∃ α₀ ∈ Ioo (1 / 20 : ℝ) 1, ∀ α ∈ Ioo (0 : ℝ) 1, ∀ c : ℝ,
    η * (∫ v in (0 : ℝ)..1, stdCDF (c / √v) * (1 - v) ^ (η - 1)) = 1 - α / 2 →
      (α < α₀ → barrier α / √(1 + η) < c ∧
        2 * stdCDF (barrier α / √(1 + η)) - 1 < 2 * stdCDF c - 1) ∧
      (α = α₀ → c = barrier α / √(1 + η)) ∧
      (α₀ < α → c < barrier α / √(1 + η) ∧
        2 * stdCDF c - 1 < 2 * stdCDF (barrier α / √(1 + η)) - 1) := by
  have := isProbabilityMeasureBeta one_pos hη
  have := isProbabilityMeasure_triggerLaw one_pos hη 1
  obtain ⟨α₀, hα₀, h⟩ := exists_matched_level_printed hη
  refine ⟨α₀, ⟨?_, hα₀.2⟩, h⟩
  obtain ⟨c, ⟨-, hc⟩, -⟩ := existsUnique_rootMixture_cutoff
    (Dirichlet.beta_open_interval 1 η) (α := 1 / 20) (by norm_num)
  have h1 := real_Iic_matched_cutoff_lt hη
  have h2 : (triggerLaw 1 η 1).real (Iic c) = 1 - 1 / 20 / 2 := hc
  have h3 : barrier (1 / 20) / √(1 + η) < c := by
    by_contra hcon
    have h4 := measureReal_mono (μ := triggerLaw 1 η 1) (Iic_subset_Iic.2 (not_lt.1 hcon))
    linarith
  rw [real_Iic_triggerLaw_one hη] at h2
  obtain ⟨-, h4, h5⟩ := h (1 / 20) (by norm_num) c h2
  rcases lt_trichotomy (1 / 20) α₀ with h6 | h6 | h6
  · exact h6
  · exact absurd (h4 h6) h3.ne'
  · exact absurd (h5 h6).1 (not_lt.2 h3.le)

 
theorem matched_cutoff_lt {α c : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 20)
    (hc : η * (∫ v in (0 : ℝ)..1, stdCDF (c / √v) * (1 - v) ^ (η - 1)) = 1 - α / 2) :
    barrier α / √(1 + η) < c ∧ 2 * stdCDF (barrier α / √(1 + η)) - 1 < 2 * stdCDF c - 1 := by
  obtain ⟨α₀, hα₀, h⟩ := exists_matched_level_gt hη
  exact (h α ⟨hα0, by linarith⟩ c hc).1 (hα.trans_lt hα₀.1)

end Cutoff

section Reversal

variable {η : ℝ}



theorem mixtureTail_le_exp (hη : 0 < η) {x : ℝ} (hx : 0 ≤ x) :
    mixtureTail η x ≤ 1 / 2 * Real.exp (-(√(2 * η) * x)) := by
  set μ := √(2 * η) with hμ
  have hμ0 : 0 < μ := Real.sqrt_pos.2 (by positivity)
  have hμ2 : μ ^ 2 = 2 * η := Real.sq_sqrt (by positivity)
  set X := x + 2 * μ + 1 with hX
  have hX1 : 1 ≤ X := by linarith
  have hd (y : ℝ) : HasDerivAt (fun y => Real.exp (-(μ * y))) (-(μ * Real.exp (-(μ * y)))) y := by
    refine ((hasDerivAt_id' y).const_mul μ).fun_neg.exp.congr_deriv ?_
    ring
  have hend : mixtureTail η X ≤ 1 / 2 * Real.exp (-(μ * X)) := by
    have h1 := one_sub_stdCDF_lt (x := X) (by linarith)
    have h2 : stdPDF X / X ≤ stdPDF X := div_le_self (stdPDF_pos X).le hX1
    have h3 : Real.exp (-X ^ 2 / 2) ≤ Real.exp (-(μ * X)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have h4 : stdPDF X ≤ 1 / 2 * Real.exp (-(μ * X)) := by
      rw [stdPDF_eq]
      exact mul_le_mul (by linarith [inv_sqrt_two_pi_mem.2]) h3 (Real.exp_pos _).le (by norm_num)
    linarith [mixtureTail_le hη (zero_le_one.trans hX1)]
  have h := nonpos_of_differential_inequality (e := 2 * η) (X := X) (x := x)
    (d := fun y => mixtureTail η y - 1 / 2 * Real.exp (-(μ * y)))
    (d₁ := fun y => -mixtureDensity η y - 1 / 2 * -(μ * Real.exp (-(μ * y))))
    (d₂ := fun y => - -mixtureSlope η y - 1 / 2 * -(μ * -(μ * Real.exp (-(μ * y))))) (by positivity)
    ((continuous_mixtureTail hη).sub (by fun_prop)).continuousOn
    (fun y hy => (hasDerivAt_mixtureTail hη hy.1).fun_sub ((hd y).const_mul _))
    (fun y hy => (hasDerivAt_mixtureDensity hη hy.1).fun_neg.fun_sub
      (((hd y).const_mul μ).fun_neg.const_mul _))
    (fun y hy => ?_) ?_ ?_ ⟨hx, by linarith⟩
  · linarith
  · rw [mixtureSlope_eq hη hy.1, ← hμ2]
    have h1 : 0 ≤ μ * y * Real.exp (-(μ * y)) :=
      mul_nonneg (mul_nonneg hμ0.le hy.1.le) (Real.exp_pos _).le
    linarith
  · simp only [mixtureTail_zero hη, mul_zero, neg_zero, Real.exp_zero, mul_one, sub_self, le_refl]
  · linarith

theorem lt_barrier_tenth : (1.6448 : ℝ) < barrier (1 / 10) := by
  rw [← strictMono_stdCDF.lt_iff_lt, stdCDF_barrier (by norm_num)]
  have h1 := le_cdfPoly_odd 5 (x := 1.6448) (by norm_num)
  have h2 : cdfPoly (2 * 5 + 1) 1.6448 < (1.12798 : ℝ) := by
    norm_num [cdfPoly, Finset.sum_range_succ, Nat.factorial]
  have h3 := inv_sqrt_two_pi_mem
  nlinarith [h3.1, h3.2]



theorem lt_real_Iic_matched_cutoff (hη : 50 ≤ η) :
    1 - 1 / 10 / 2 < (triggerLaw 1 η 1).real (Iic (barrier (1 / 10) / √(1 + η))) := by
  have hη0 : 0 < η := by linarith
  have hx0 : 0 < 1 + η := by linarith
  have hz := lt_barrier_tenth
  have hz0 : 0 < barrier (1 / 10) := by linarith
  have h1 := mixtureTail_le_exp hη0 (x := barrier (1 / 10) / √(1 + η)) (by positivity)
  have h2 : Real.log 10 < √(2 * η) * (barrier (1 / 10) / √(1 + η)) := by
    have h3 : Real.log 10 < 2.3026 := by
      rw [Real.log_ten_eq]
      linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
    refine h3.trans_le (le_of_sq_le_sq ?_ (by positivity))
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hx0.le, mul_div_assoc',
      le_div_iff₀ hx0]
    nlinarith [mul_lt_mul_of_pos_left (mul_self_lt_mul_self (by norm_num) hz) hη0]
  have h4 : Real.exp (-(√(2 * η) * (barrier (1 / 10) / √(1 + η)))) < 1 / 10 := by
    rw [← Real.lt_log_iff_exp_lt (by norm_num), one_div, Real.log_inv]
    linarith
  rw [mixtureTail_eq hη0] at h1
  linarith



theorem lt_matched_cutoff (hη : 50 ≤ η) {α c : ℝ} (hα : 1 / 10 ≤ α) (hα1 : α < 1)
    (hc : η * (∫ v in (0 : ℝ)..1, stdCDF (c / √v) * (1 - v) ^ (η - 1)) = 1 - α / 2) :
    c < barrier α / √(1 + η) ∧ 2 * stdCDF c - 1 < 2 * stdCDF (barrier α / √(1 + η)) - 1 := by
  have hη0 : 0 < η := by linarith
  have := isProbabilityMeasureBeta one_pos hη0
  have := isProbabilityMeasure_triggerLaw one_pos hη0 1
  obtain ⟨α₀, hα₀, h⟩ := exists_matched_level_printed hη0
  obtain ⟨c', ⟨-, hc'⟩, -⟩ := existsUnique_rootMixture_cutoff
    (Dirichlet.beta_open_interval 1 η) (α := 1 / 10) (by norm_num)
  have h1 := lt_real_Iic_matched_cutoff hη
  have h2 : (triggerLaw 1 η 1).real (Iic c') = 1 - 1 / 10 / 2 := hc'
  have h3 : c' < barrier (1 / 10) / √(1 + η) := by
    by_contra hcon
    have h4 := measureReal_mono (μ := triggerLaw 1 η 1) (Iic_subset_Iic.2 (not_lt.1 hcon))
    linarith
  rw [real_Iic_triggerLaw_one hη0] at h2
  obtain ⟨h4, h5, -⟩ := h (1 / 10) (by norm_num) c' h2
  have h6 : α₀ < 1 / 10 := by
    rcases lt_trichotomy (1 / 10) α₀ with h7 | h7 | h7
    · exact absurd (h4 h7).1 (not_lt.2 h3.le)
    · exact absurd (h5 h7) h3.ne
    · exact h7
  exact (h α ⟨by linarith, hα1⟩ c hc).2.2 (h6.trans_le hα)

end Reversal

end CovarianceLoss.GaussianInterval
