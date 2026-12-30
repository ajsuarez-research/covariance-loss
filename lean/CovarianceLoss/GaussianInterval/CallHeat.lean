import CovarianceLoss.GaussianInterval.NormalTail
import CovarianceLoss.GaussianInterval.TriggerTail










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Real

 
noncomputable def callHeat (w y : ℝ) : ℝ := y * stdCDF (y / √w) + √w * stdPDF (y / √w)

 
noncomputable def heatDensity (w y : ℝ) : ℝ := stdPDF (y / √w) / √w

section Taylor



theorem abs_taylor_two_le {F F' F'' : ℝ → ℝ} {L : ℝ} (h1 : ∀ y, HasDerivAt F (F' y) y)
    (h2 : ∀ y, HasDerivAt F' (F'' y) y) (hL0 : 0 ≤ L)
    (hL : ∀ y z, |F'' y - F'' z| ≤ L * |y - z|) (y d : ℝ) :
    |F (y + d) - F y - F' y * d - F'' y * d ^ 2 / 2| ≤ L * |d| ^ 3 := by
  have h0 : (0 : ℝ) ∈ uIcc 0 d := left_mem_uIcc
  have hd : d ∈ uIcc 0 d := right_mem_uIcc
  have habs : ∀ t ∈ uIcc 0 d, |t| ≤ |d| := fun t ht => by
    simpa using abs_sub_left_of_mem_uIcc ht
  have hs : ∀ t : ℝ, HasDerivAt (fun t => y + t) 1 t := fun t => (hasDerivAt_id t).const_add y
  have h3 : ∀ t ∈ uIcc 0 d, |F' (y + t) - F' y - F'' y * t| ≤ L * |d| ^ 2 := fun t ht => by
    have h4 : ∀ r ∈ uIcc 0 d, HasDerivWithinAt (fun r => F' (y + r) - F' y - F'' y * r)
        (F'' (y + r) - F'' y) (uIcc 0 d) r := fun r _ => by
      have h5 := (((h2 (y + r)).comp r (hs r)).sub_const (F' y)).sub
        ((hasDerivAt_id r).const_mul (F'' y))
      rw [mul_one, mul_one] at h5
      exact h5.hasDerivWithinAt
    have h6 := (convex_uIcc 0 d).norm_image_sub_le_of_norm_hasDerivWithin_le (C := L * |d|) h4
      (fun r hr => by
        have h7 := hL (y + r) y
        rw [add_sub_cancel_left] at h7
        exact h7.trans (mul_le_mul_of_nonneg_left (habs r hr) hL0)) h0 ht
    simp only [add_zero, sub_self, mul_zero, sub_zero, Real.norm_eq_abs] at h6
    calc |F' (y + t) - F' y - F'' y * t| ≤ L * |d| * |t| := h6
      _ ≤ L * |d| * |d| := mul_le_mul_of_nonneg_left (habs t ht) (by positivity)
      _ = L * |d| ^ 2 := by ring
  have h4 : ∀ r ∈ uIcc 0 d, HasDerivWithinAt
      (fun r => F (y + r) - F y - F' y * r - F'' y * r ^ 2 / 2)
      (F' (y + r) - F' y - F'' y * r) (uIcc 0 d) r := fun r _ => by
    have h5 := ((((h1 (y + r)).comp r (hs r)).sub_const (F y)).sub
      ((hasDerivAt_id r).const_mul (F' y))).sub
        (((hasDerivAt_pow 2 r).const_mul (F'' y)).div_const 2)
    refine (h5.congr_deriv ?_).hasDerivWithinAt
    simp only [Nat.cast_ofNat]
    ring
  have h6 := (convex_uIcc 0 d).norm_image_sub_le_of_norm_hasDerivWithin_le (C := L * |d| ^ 2) h4
    h3 h0 hd
  have h7 : F (y + 0) - F y - F' y * 0 - F'' y * 0 ^ 2 / 2 = 0 := by
    rw [add_zero]
    ring
  rw [h7, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h6
  calc _ ≤ L * |d| ^ 2 * |d| := h6
    _ = L * |d| ^ 3 := by ring

end Taylor

section Derivatives

variable {w : ℝ}

private theorem abs_mul_stdPDF_le_one (x : ℝ) : |x| * stdPDF x ≤ 1 := by
  have h := mul_stdPDF_le_one (abs_nonneg x)
  rcases abs_choice x with h1 | h1 <;> rw [h1] at h ⊢
  · exact h
  · rwa [stdPDF_neg] at h

private theorem stdPDF_le_unit (x : ℝ) : stdPDF x ≤ 1 := by
  have h1 := inv_sqrt_two_pi_mem
  have h2 : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
  rw [stdPDF_eq]
  calc (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) ≤ (1 / 2) * 1 :=
        mul_le_mul (by linarith [h1.2]) h2 (Real.exp_pos _).le (by norm_num)
    _ ≤ 1 := by norm_num

 
private theorem sq_mul_stdPDF_le_one (x : ℝ) : x ^ 2 * stdPDF x ≤ 1 := by
  have h1 := inv_sqrt_two_pi_mem
  have h2 : Real.exp (-(x ^ 2 / 2)) * (1 + x ^ 2 / 2) ≤ 1 := by
    have h3 := Real.add_one_le_exp (x ^ 2 / 2)
    calc Real.exp (-(x ^ 2 / 2)) * (1 + x ^ 2 / 2)
        ≤ Real.exp (-(x ^ 2 / 2)) * Real.exp (x ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h4 := Real.exp_pos (-(x ^ 2 / 2))
  have h5 : x ^ 2 * Real.exp (-(x ^ 2 / 2)) ≤ 2 := by nlinarith
  rw [stdPDF_eq, neg_div]
  calc x ^ 2 * ((√(2 * π))⁻¹ * Real.exp (-(x ^ 2 / 2)))
      = (√(2 * π))⁻¹ * (x ^ 2 * Real.exp (-(x ^ 2 / 2))) := by ring
    _ ≤ (1 / 2) * 2 := mul_le_mul (by linarith [h1.2]) h5 (by positivity) (by norm_num)
    _ = 1 := by norm_num

theorem heatDensity_pos (hw : 0 < w) (y : ℝ) : 0 < heatDensity w y :=
  div_pos (stdPDF_pos _) (Real.sqrt_pos.2 hw)

theorem heatDensity_le (w y : ℝ) : heatDensity w y ≤ 1 / √w :=
  div_le_div_of_nonneg_right (stdPDF_le_unit _) (Real.sqrt_nonneg _)

theorem hasDerivAt_stdCDF_div (w y : ℝ) :
    HasDerivAt (fun y => stdCDF (y / √w)) (heatDensity w y) y := by
  have h := (hasDerivAt_stdCDF (y / √w)).comp y ((hasDerivAt_id y).div_const √w)
  rwa [mul_one_div] at h

 
theorem hasDerivAt_callHeat (hw : 0 < w) (y : ℝ) :
    HasDerivAt (callHeat w) (stdCDF (y / √w)) y := by
  have hs : √w ≠ 0 := (Real.sqrt_pos.2 hw).ne'
  have h1 := (hasDerivAt_stdPDF (y / √w)).comp y ((hasDerivAt_id y).div_const √w)
  have h2 := ((hasDerivAt_id y).fun_mul (hasDerivAt_stdCDF_div w y)).fun_add (h1.const_mul √w)
  refine h2.congr_deriv ?_
  rw [heatDensity]
  simp only [id_eq]
  field_simp
  ring

theorem hasDerivAt_heatDensity (hw : 0 < w) (y : ℝ) :
    HasDerivAt (heatDensity w) (-(y / √w * stdPDF (y / √w)) / w) y := by
  have hs : √w ≠ 0 := (Real.sqrt_pos.2 hw).ne'
  have h1 := ((hasDerivAt_stdPDF (y / √w)).comp y ((hasDerivAt_id y).div_const √w)).div_const √w
  refine h1.congr_deriv ?_
  have h2 : 1 / √w / √w = 1 / w := by rw [div_div, Real.mul_self_sqrt hw.le]
  calc -(y / √w) * stdPDF (y / √w) * (1 / √w) / √w
      = -(y / √w) * stdPDF (y / √w) * (1 / √w / √w) := by ring
    _ = -(y / √w * stdPDF (y / √w)) / w := by rw [h2]; ring

 
theorem abs_heatDensity_sub_le (hw : 0 < w) (y z : ℝ) :
    |heatDensity w y - heatDensity w z| ≤ 1 / w * |y - z| := by
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 1 / w) (fun x _ => (hasDerivAt_heatDensity hw x).hasDerivWithinAt)
    (fun x _ => by
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_of_pos (stdPDF_pos _), abs_of_pos hw]
      exact div_le_div_of_nonneg_right (abs_mul_stdPDF_le_one _) hw.le) (mem_univ z) (mem_univ y)
  simpa only [Real.norm_eq_abs] using h

private theorem hasDerivAt_div_sqrt (hw : 0 < w) (y : ℝ) :
    HasDerivAt (fun w => y / √w) (-(y / √w) / (2 * w)) w := by
  have hs : √w ≠ 0 := (Real.sqrt_pos.2 hw).ne'
  have h1 := (Real.hasDerivAt_sqrt hw.ne').inv hs
  have h2 := h1.const_mul y
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
  · rw [Real.sq_sqrt hw.le]
    field_simp
  · simp only [Pi.inv_apply, div_eq_mul_inv]

 
theorem hasDerivAt_callHeat_left (hw : 0 < w) (y : ℝ) :
    HasDerivAt (fun w => callHeat w y) (heatDensity w y / 2) w := by
  have hs : √w ≠ 0 := (Real.sqrt_pos.2 hw).ne'
  have h1 := hasDerivAt_div_sqrt hw y
  have h2 := ((hasDerivAt_stdCDF (y / √w)).comp w h1).const_mul y
  have h3 := (Real.hasDerivAt_sqrt hw.ne').fun_mul ((hasDerivAt_stdPDF (y / √w)).comp w h1)
  refine (h2.fun_add h3).congr_deriv ?_
  rw [heatDensity]
  simp only [Function.comp_apply]
  field_simp
  ring

theorem hasDerivAt_heatDensity_left (hw : 0 < w) (y : ℝ) :
    HasDerivAt (fun w => heatDensity w y)
      (((y / √w) ^ 2 - 1) * stdPDF (y / √w) / (2 * (w * √w))) w := by
  have hs : √w ≠ 0 := (Real.sqrt_pos.2 hw).ne'
  have h1 := hasDerivAt_div_sqrt hw y
  have h3 := ((hasDerivAt_stdPDF (y / √w)).comp w h1).fun_div (Real.hasDerivAt_sqrt hw.ne') hs
  refine h3.congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp
  rw [Real.sq_sqrt hw.le]

private theorem abs_deriv_heatDensity_left_le (hw : 0 < w) (y : ℝ) :
    |((y / √w) ^ 2 - 1) * stdPDF (y / √w) / (2 * (w * √w))| ≤ 1 / (w * √w) := by
  have hs : 0 < √w := Real.sqrt_pos.2 hw
  have h1 := sq_mul_stdPDF_le_one (y / √w)
  have h2 := stdPDF_le_unit (y / √w)
  have h3 := (stdPDF_pos (y / √w)).le
  have h4 : 0 ≤ (y / √w) ^ 2 * stdPDF (y / √w) := by positivity
  rw [abs_div, abs_of_pos (by positivity : 0 < 2 * (w * √w)), sub_mul, one_mul,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 : |(y / √w) ^ 2 * stdPDF (y / √w) - stdPDF (y / √w)| ≤ 1 :=
    abs_le.2 ⟨by linarith, by linarith⟩
  have h6 : 0 < w * √w := by positivity
  nlinarith



theorem abs_callHeat_add_sub_le (hw : 0 < w) {g : ℝ} (hg : 0 ≤ g) (y : ℝ) :
    |callHeat (w + g) y - callHeat w y - heatDensity w y * g / 2| ≤ g ^ 2 / (w * √w) := by
  have h0 : (0 : ℝ) ∈ Icc 0 g := left_mem_Icc.2 hg
  have hgg : g ∈ Icc 0 g := right_mem_Icc.2 hg
  have hs : ∀ t : ℝ, HasDerivAt (fun t => w + t) 1 t := fun t => (hasDerivAt_id t).const_add w
  have hpos : ∀ t ∈ Icc 0 g, 0 < w + t := fun t ht => by linarith [ht.1]
  have hsw : 0 < √w := Real.sqrt_pos.2 hw
  have h3 : ∀ t ∈ Icc 0 g, ‖heatDensity (w + t) y - heatDensity w y‖ ≤ 1 / (w * √w) * g :=
    fun t ht => by
      have h4 := (convex_Icc 0 g).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t => heatDensity (w + t) y) (C := 1 / (w * √w))
        (fun r hr => (((hasDerivAt_heatDensity_left (hpos r hr) y).comp r
          (hs r)).hasDerivWithinAt))
        (fun r hr => by
          rw [mul_one, Real.norm_eq_abs]
          refine (abs_deriv_heatDensity_left_le (hpos r hr) y).trans ?_
          have h5 : w ≤ w + r := by linarith [hr.1]
          refine one_div_le_one_div_of_le (by positivity) ?_
          exact mul_le_mul h5 (Real.sqrt_le_sqrt h5) hsw.le (hpos r hr).le) h0 ht
      simp only [add_zero, sub_zero] at h4
      refine h4.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact ht.2
  have h6 := (convex_Icc 0 g).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => callHeat (w + t) y - callHeat w y - heatDensity w y * t / 2)
    (f' := fun t => (heatDensity (w + t) y - heatDensity w y) / 2) (C := 1 / (w * √w) * g)
    (fun r hr => by
      have h7 := (((hasDerivAt_callHeat_left (hpos r hr) y).comp r (hs r)).sub_const
        (callHeat w y)).sub (((hasDerivAt_id r).const_mul (heatDensity w y)).div_const 2)
      refine (h7.congr_deriv ?_).hasDerivWithinAt
      ring)
    (fun r hr => by
      rw [norm_div, Real.norm_ofNat]
      have h8 := h3 r hr
      have h9 : 0 ≤ ‖heatDensity (w + r) y - heatDensity w y‖ := norm_nonneg _
      linarith) h0 hgg
  simp only [add_zero, sub_self, mul_zero, zero_div, sub_zero, Real.norm_eq_abs,
    abs_of_nonneg hg] at h6
  refine h6.trans (le_of_eq ?_)
  ring




theorem callHeat_step_le (hw : 0 < w) {g : ℝ} (hg : 0 ≤ g) (y d : ℝ) :
    callHeat w (y + d) + heatDensity w y * (g - d ^ 2) / 2 ≤
      callHeat (w + g) y + stdCDF (y / √w) * d + |d| ^ 3 / w + g ^ 2 / (w * √w) := by
  have h1 := abs_taylor_two_le (hasDerivAt_callHeat hw) (hasDerivAt_stdCDF_div w)
    (by positivity : 0 ≤ 1 / w) (abs_heatDensity_sub_le hw) y d
  have h2 := abs_callHeat_add_sub_le hw hg y
  have h3 := (abs_le.1 h1).2
  have h4 := (abs_le.1 h2).1
  have h5 : 1 / w * |d| ^ 3 = |d| ^ 3 / w := by ring
  rw [h5] at h3
  linarith

end Derivatives

section Bounds

variable {w : ℝ}

theorem callHeat_sub_eq_neg (w y : ℝ) : callHeat w y - y = callHeat w (-y) := by
  rw [callHeat, callHeat, neg_div, stdCDF_neg, stdPDF_neg]
  ring

theorem callHeat_nonneg (hw : 0 < w) (y : ℝ) : 0 ≤ callHeat w y := by
  have hs : 0 < √w := Real.sqrt_pos.2 hw
  rcases le_or_gt 0 y with hy | hy
  · exact add_nonneg (mul_nonneg hy (stdCDF_pos _).le) (mul_nonneg hs.le (stdPDF_pos _).le)
  · have h1 : 0 < -y / √w := div_pos (by linarith) hs
    have h2 := one_sub_stdCDF_lt h1
    rw [lt_div_iff₀ h1, ← stdCDF_neg, neg_div, neg_neg, stdPDF_neg] at h2
    have h3 : y = -(-(y / √w)) * √w := by field_simp
    rw [callHeat]
    nth_rewrite 1 [h3]
    nlinarith

theorem self_le_callHeat (hw : 0 < w) (y : ℝ) : y ≤ callHeat w y := by
  have h1 := callHeat_nonneg hw (-y)
  rw [← callHeat_sub_eq_neg] at h1
  linarith

theorem max_le_callHeat (hw : 0 < w) (y : ℝ) : max y 0 ≤ callHeat w y :=
  max_le (self_le_callHeat hw y) (callHeat_nonneg hw y)

theorem abs_callHeat_sub_le (hw : 0 < w) (y z : ℝ) : |callHeat w y - callHeat w z| ≤ |y - z| := by
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
    (fun x _ => (hasDerivAt_callHeat hw x).hasDerivWithinAt)
    (fun x _ => by
      rw [Real.norm_eq_abs, abs_of_pos (stdCDF_pos _)]
      exact (stdCDF_lt_one _).le) (mem_univ z) (mem_univ y)
  simpa only [Real.norm_eq_abs, one_mul] using h

theorem continuous_callHeat (hw : 0 < w) : Continuous (callHeat w) :=
  continuous_iff_continuousAt.2 fun y => (hasDerivAt_callHeat hw y).continuousAt

theorem continuous_heatDensity (hw : 0 < w) : Continuous (heatDensity w) :=
  continuous_iff_continuousAt.2 fun y => (hasDerivAt_heatDensity hw y).continuousAt

theorem strictMono_callHeat (hw : 0 < w) : StrictMono (callHeat w) :=
  strictMono_of_deriv_pos fun y => by
    rw [(hasDerivAt_callHeat hw y).deriv]
    exact stdCDF_pos _

 
theorem callHeat_add_mem (hw : 0 < w) {g : ℝ} (hg : 0 ≤ g) (y : ℝ) :
    callHeat w y ≤ callHeat (w + g) y ∧ callHeat (w + g) y ≤ callHeat w y + g / √w := by
  have hs : 0 < √w := Real.sqrt_pos.2 hw
  have h1 : ∀ t ∈ Icc w (w + g), HasDerivWithinAt (fun w => callHeat w y) (heatDensity t y / 2)
      (Icc w (w + g)) t := fun t ht =>
    (hasDerivAt_callHeat_left (hw.trans_le ht.1) y).hasDerivWithinAt
  have hl : w ∈ Icc w (w + g) := left_mem_Icc.2 (by linarith)
  have hr : w + g ∈ Icc w (w + g) := right_mem_Icc.2 (by linarith)
  constructor
  · refine monotoneOn_of_deriv_nonneg (convex_Icc w (w + g))
      (fun t ht => (h1 t ht).continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_) hl hr
      (by linarith)
    · rw [interior_Icc] at ht
      exact (hasDerivAt_callHeat_left (hw.trans ht.1) y).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [(hasDerivAt_callHeat_left (hw.trans ht.1) y).deriv]
      exact (half_pos (heatDensity_pos (hw.trans ht.1) y)).le
  · have h2 := (convex_Icc w (w + g)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1 / √w) h1
      (fun t ht => by
        have h3 := heatDensity_pos (hw.trans_le ht.1) y
        rw [Real.norm_eq_abs, abs_of_pos (half_pos h3)]
        have h4 := heatDensity_le t y
        have h5 : 1 / √t ≤ 1 / √w := one_div_le_one_div_of_le hs (Real.sqrt_le_sqrt ht.1)
        linarith) hl hr
    rw [add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hg] at h2
    have h3 := (abs_le.1 h2).2
    rw [one_div_mul_eq_div] at h3
    linarith

 
theorem le_heatDensity {δ R A y : ℝ} (hδ : 0 < δ) (h1 : δ ≤ w) (h2 : w ≤ R) (hy : |y| ≤ A) :
    stdPDF (A / √δ) / √R ≤ heatDensity w y := by
  have hw : 0 < w := hδ.trans_le h1
  have hs : 0 < √δ := Real.sqrt_pos.2 hδ
  have h3 : |y / √w| ≤ |A / √δ| := by
    rw [abs_div, abs_div, abs_of_pos hs, abs_of_pos (Real.sqrt_pos.2 hw)]
    exact div_le_div₀ (abs_nonneg _) (hy.trans (le_abs_self A)) hs (Real.sqrt_le_sqrt h1)
  have h4 : stdPDF (A / √δ) ≤ stdPDF (y / √w) := by
    rcases (sq_le_sq.2 h3).eq_or_lt with h5 | h5
    · rw [stdPDF_eq, stdPDF_eq, neg_div, neg_div, h5]
    · exact (stdPDF_lt_of_sq_lt h5).le
  exact div_le_div₀ (stdPDF_pos _).le h4 (Real.sqrt_pos.2 hw) (Real.sqrt_le_sqrt h2)

end Bounds

section Normal

 
theorem lintegral_call_gaussianReal (x : ℝ) :
    ∫⁻ t, ENNReal.ofReal (t - x) ∂(gaussianReal 0 1) = ENNReal.ofReal (callHeat 1 (-x)) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => -stdPDF t - x * stdCDF t) ((t - x) * stdPDF t) t :=
    fun t => by
      refine ((hasDerivAt_stdPDF t).fun_neg.fun_sub
        ((hasDerivAt_stdCDF t).const_mul x)).congr_deriv ?_
      ring
  have hl : Tendsto (fun t => -stdPDF t - x * stdCDF t) atTop (𝓝 (-0 - x * 1)) :=
    tendsto_stdPDF_atTop.neg.sub (tendsto_stdCDF_atTop.const_mul x)
  have hpos : ∀ t ∈ Ioi x, 0 ≤ (t - x) * stdPDF t := fun t ht =>
    mul_nonneg (sub_nonneg.2 (le_of_lt ht)) (stdPDF_pos t).le
  have h1 := integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => hd t) hpos hl
  have hint := integrableOn_Ioi_deriv_of_nonneg' (fun t _ => hd t) hpos hl
  have h2 : callHeat 1 (-x) = ∫ t in Ioi x, (t - x) * stdPDF t := by
    rw [h1, callHeat, Real.sqrt_one, div_one, stdCDF_neg, stdPDF_neg]
    ring
  rw [h2, ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hpos)),
    gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop),
    ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun t => ?_
  rw [Pi.mul_apply, gaussianPDF, mul_comm]
  by_cases ht : t ∈ Ioi x
  · rw [indicator_of_mem ht, ← ENNReal.ofReal_mul (sub_nonneg.2 (le_of_lt ht))]
    rfl
  · rw [indicator_of_notMem ht, ENNReal.ofReal_of_nonpos (sub_nonpos.2 (not_lt.1 ht)), zero_mul]

end Normal

end CovarianceLoss.GaussianInterval
