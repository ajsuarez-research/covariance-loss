import CovarianceLoss.GaussianInterval.Mass
import Mathlib.Analysis.Real.Pi.Bounds









namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter Finset

open scoped ENNReal NNReal Topology Real

 
theorem hasDerivAt_stdPDF (x : ℝ) : HasDerivAt stdPDF (-x * stdPDF x) x := by
  have h1 : stdPDF = fun x => (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) := funext stdPDF_eq
  have h2 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x := by
    have h3 := ((hasDerivAt_pow 2 x).neg).div_const 2
    convert h3 using 1
    simp only [Nat.cast_ofNat]
    ring
  have h4 := (h2.exp).const_mul (√(2 * π))⁻¹
  rw [stdPDF_eq]
  rw [h1]
  convert h4 using 1
  ring

theorem tendsto_stdPDF_atTop : Tendsto stdPDF atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => -x ^ 2 / 2) atTop atBot := by
    have h2 : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos
    refine (tendsto_neg_atTop_atBot.comp h2).congr fun x => ?_
    simp only [Function.comp_apply]
    ring
  have h3 := (Real.tendsto_exp_atBot.comp h1).const_mul (√(2 * π))⁻¹
  rw [mul_zero] at h3
  exact h3.congr fun x => (stdPDF_eq x).symm

theorem tendsto_stdCDF_atTop : Tendsto stdCDF atTop (𝓝 1) :=
  tendsto_cdf_atTop (gaussianReal 0 1)

 
theorem one_sub_stdCDF_lt {x : ℝ} (hx : 0 < x) : 1 - stdCDF x < stdPDF x / x := by
  set F : ℝ → ℝ := fun y => stdPDF y / y - (1 - stdCDF y) with hF
  have hd : ∀ y : ℝ, 0 < y → HasDerivAt F (-(stdPDF y / y ^ 2)) y := fun y hy => by
    have h1 : HasDerivAt F ((-y * stdPDF y * y - stdPDF y * 1) / y ^ 2 - -stdPDF y) y :=
      ((hasDerivAt_stdPDF y).fun_div (hasDerivAt_id y) hy.ne').fun_sub
        ((hasDerivAt_stdCDF y).const_sub 1)
    refine h1.congr_deriv ?_
    have := hy.ne'
    field_simp
    ring
  have hanti : StrictAntiOn F (Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt) fun y hy => ?_
    rw [interior_Ioi] at hy
    have hy' : (0 : ℝ) < y := hy
    rw [(hd y hy).deriv, neg_neg_iff_pos]
    exact div_pos (stdPDF_pos y) (by positivity)
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => stdPDF y / y) atTop (𝓝 0) := by
      have h2 := tendsto_stdPDF_atTop.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
      rw [mul_zero] at h2
      exact h2
    simpa using h1.sub (tendsto_stdCDF_atTop.const_sub 1)
  have h1 : 0 ≤ F (x + 1) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (x + 1)] with y hy
    exact hanti.antitoneOn (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith)) hy
  have h2 : F (x + 1) < F x := hanti (mem_Ioi.2 hx) (mem_Ioi.2 (by linarith)) (by linarith)
  have h3 : 0 < F x := h1.trans_lt h2
  simp only [hF] at h3
  linarith

 
noncomputable def expPoly (n : ℕ) (u : ℝ) : ℝ := ∑ k ∈ range n, (-1) ^ k * (u ^ k / k.factorial)

theorem expPoly_succ (n : ℕ) (u : ℝ) :
    expPoly (n + 1) u = expPoly n u + (-1) ^ n * (u ^ n / n.factorial) :=
  sum_range_succ _ _

theorem hasDerivAt_expPoly (n : ℕ) (u : ℝ) : HasDerivAt (expPoly (n + 1)) (-expPoly n u) u := by
  induction n with
  | zero =>
    have h : expPoly (0 + 1) = fun _ => (1 : ℝ) := by
      funext v
      simp [expPoly]
    rw [h]
    simpa [expPoly] using hasDerivAt_const u (1 : ℝ)
  | succ n ih =>
    have h1 : expPoly (n + 1 + 1) = fun v => expPoly (n + 1) v +
        (-1) ^ (n + 1) * (v ^ (n + 1) / (n + 1).factorial) := funext fun v => expPoly_succ _ v
    have h2 := ih.add ((((hasDerivAt_pow (n + 1) u)).div_const ((n + 1).factorial : ℝ)).const_mul
      ((-1 : ℝ) ^ (n + 1)))
    rw [h1]
    convert h2 using 1
    rw [expPoly_succ, Nat.factorial_succ]
    have h3 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have h4 : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem expPoly_zero_right (n : ℕ) : expPoly (n + 1) 0 = 1 := by
  rw [expPoly, sum_range_succ']
  simp

 
theorem alternating_exp_neg_sub (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (-1) ^ n * (Real.exp (-u) - expPoly n u) := by
  induction n generalizing u with
  | zero =>
    simp only [pow_zero, one_mul, expPoly, range_zero, sum_empty, sub_zero]
    exact (Real.exp_pos _).le
  | succ n ih =>
    set F : ℝ → ℝ := fun v => (-1) ^ (n + 1) * (Real.exp (-v) - expPoly (n + 1) v) with hF
    have hd : ∀ v, HasDerivAt F ((-1) ^ n * (Real.exp (-v) - expPoly n v)) v := fun v => by
      have h1 := ((hasDerivAt_neg v).exp.sub (hasDerivAt_expPoly n v)).const_mul
        ((-1 : ℝ) ^ (n + 1))
      convert h1 using 1
      ring
    have hmono : MonotoneOn F (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun v _ => (hd v).continuousAt.continuousWithinAt)
        (fun v _ => (hd v).differentiableAt.differentiableWithinAt) fun v hv => ?_
      rw [interior_Ici] at hv
      rw [(hd v).deriv]
      exact ih (le_of_lt hv)
    have h0 : F 0 = 0 := by
      simp only [hF, neg_zero, Real.exp_zero, expPoly_zero_right, sub_self, mul_zero]
    rw [← h0]
    exact hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hu) hu

theorem expPoly_even_le (n : ℕ) {u : ℝ} (hu : 0 ≤ u) : expPoly (2 * n) u ≤ Real.exp (-u) := by
  have h := alternating_exp_neg_sub (2 * n) hu
  rw [pow_mul, neg_one_sq, one_pow, one_mul] at h
  linarith

theorem le_expPoly_odd (n : ℕ) {u : ℝ} (hu : 0 ≤ u) : Real.exp (-u) ≤ expPoly (2 * n + 1) u := by
  have h := alternating_exp_neg_sub (2 * n + 1) hu
  rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul] at h
  linarith



noncomputable def cdfPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range n, (-1) ^ k * (x ^ (2 * k + 1) / (2 ^ k * k.factorial * (2 * k + 1)))

theorem hasDerivAt_cdfPoly (n : ℕ) (x : ℝ) :
    HasDerivAt (cdfPoly n) (expPoly n (x ^ 2 / 2)) x := by
  have h : ∀ k ∈ range n, HasDerivAt
      (fun x : ℝ => (-1) ^ k * (x ^ (2 * k + 1) / (2 ^ k * k.factorial * (2 * k + 1))))
      ((-1) ^ k * ((x ^ 2 / 2) ^ k / k.factorial)) x := fun k _ => by
    have h1 := ((hasDerivAt_pow (2 * k + 1) x).div_const
      ((2 : ℝ) ^ k * k.factorial * (2 * k + 1))).const_mul ((-1 : ℝ) ^ k)
    convert h1 using 1
    have h3 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have h4 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    rw [div_pow, ← pow_mul]
    push_cast
    field_simp
  have h2 := HasDerivAt.fun_sum h
  exact h2

theorem cdfPoly_zero_right (n : ℕ) : cdfPoly n 0 = 0 := by
  rw [cdfPoly]
  exact sum_eq_zero fun k _ => by simp

 
theorem cdfPoly_even_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    1 / 2 + (√(2 * π))⁻¹ * cdfPoly (2 * n) x ≤ stdCDF x := by
  set F : ℝ → ℝ := fun y => stdCDF y - (√(2 * π))⁻¹ * cdfPoly (2 * n) y with hF
  have hd : ∀ y, HasDerivAt F ((√(2 * π))⁻¹ * (Real.exp (-(y ^ 2 / 2)) -
      expPoly (2 * n) (y ^ 2 / 2))) y := fun y => by
    have h1 := (hasDerivAt_stdCDF y).sub ((hasDerivAt_cdfPoly (2 * n) y).const_mul (√(2 * π))⁻¹)
    convert h1 using 1
    rw [stdPDF_eq, neg_div]
    ring
  have hmono : Monotone F := monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt) fun y => by
    rw [(hd y).deriv]
    exact mul_nonneg (by positivity) (sub_nonneg.2 (expPoly_even_le n (by positivity)))
  have h1 := hmono hx
  simp only [hF, cdfPoly_zero_right, stdCDF_zero, mul_zero, sub_zero] at h1
  linarith

 
theorem le_cdfPoly_odd (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    stdCDF x ≤ 1 / 2 + (√(2 * π))⁻¹ * cdfPoly (2 * n + 1) x := by
  set F : ℝ → ℝ := fun y => (√(2 * π))⁻¹ * cdfPoly (2 * n + 1) y - stdCDF y with hF
  have hd : ∀ y, HasDerivAt F ((√(2 * π))⁻¹ * (expPoly (2 * n + 1) (y ^ 2 / 2) -
      Real.exp (-(y ^ 2 / 2)))) y := fun y => by
    have h1 := ((hasDerivAt_cdfPoly (2 * n + 1) y).const_mul (√(2 * π))⁻¹).sub (hasDerivAt_stdCDF y)
    convert h1 using 1
    rw [stdPDF_eq, neg_div]
    ring
  have hmono : Monotone F := monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt) fun y => by
    rw [(hd y).deriv]
    exact mul_nonneg (by positivity) (sub_nonneg.2 (le_expPoly_odd n (by positivity)))
  have h1 := hmono hx
  simp only [hF, cdfPoly_zero_right, stdCDF_zero, mul_zero, zero_sub] at h1
  linarith

 
theorem inv_sqrt_two_pi_mem :
    (√(2 * π))⁻¹ ∈ Ioo (0.39894228040 : ℝ) 0.39894228041 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have h0 : 0 < √(2 * π) := by positivity
  constructor
  · rw [lt_inv_comm₀ (by norm_num) h0, Real.sqrt_lt' (by norm_num)]
    norm_num
    linarith
  · rw [inv_lt_comm₀ h0 (by norm_num), Real.lt_sqrt (by norm_num)]
    norm_num
    linarith

end CovarianceLoss.GaussianInterval
