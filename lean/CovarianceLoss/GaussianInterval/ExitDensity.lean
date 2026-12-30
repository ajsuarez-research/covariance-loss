import CovarianceLoss.GaussianInterval.Mass
import CovarianceLoss.GaussianInterval.TripleProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.CharFun










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter

open scoped ENNReal NNReal Topology Real Interval

variable {z : ℝ}

 
noncomputable def exitDensity (z x : ℝ) : ℝ :=
  ∑' m : ℤ, (-1) ^ m * stdPDF (x - 2 * m * z)

theorem stdPDF_shift (z x : ℝ) (m : ℤ) : stdPDF (x - 2 * m * z) =
    stdPDF x * (Real.exp (2 * z * x) ^ m * Real.exp (-(2 * z ^ 2)) ^ (m ^ 2)) := by
  rw [stdPDF_eq, stdPDF_eq, ← Real.exp_intCast_mul, ← Real.exp_intCast_mul, ← Real.exp_add,
    mul_assoc (√(2 * π))⁻¹, ← Real.exp_add]
  congr 2
  push_cast
  ring

theorem stdPDF_le_zero (x : ℝ) : stdPDF x ≤ stdPDF 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact le_rfl
  · exact (stdPDF_lt_of_sq_lt (by rw [zero_pow two_ne_zero]; positivity)).le

 
noncomputable def shiftBound (z R : ℝ) (m : ℤ) : ℝ :=
  stdPDF 0 * (Real.exp (2 * z * R) ^ m * Real.exp (-(2 * z ^ 2)) ^ (m ^ 2)) +
    stdPDF 0 * (Real.exp (-(2 * z * R)) ^ m * Real.exp (-(2 * z ^ 2)) ^ (m ^ 2))

theorem summable_shiftBound (hz : 0 < z) (R : ℝ) : Summable (shiftBound z R) := by
  have h1 : Real.exp (-(2 * z ^ 2)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  exact ((summable_zpow_mul_zpow_sq (Real.exp_pos _) h1 (Real.exp_pos _)).mul_left _).add
    ((summable_zpow_mul_zpow_sq (Real.exp_pos _) h1 (Real.exp_pos _)).mul_left _)

theorem stdPDF_shift_le (z : ℝ) {R x : ℝ} (hx : |x| ≤ R) (m : ℤ) :
    stdPDF (x - 2 * m * z) ≤ shiftBound z R m := by
  have h1 : Real.exp (2 * z * x) ^ m ≤ Real.exp (2 * z * R) ^ m + Real.exp (-(2 * z * R)) ^ m := by
    rw [← Real.exp_intCast_mul, ← Real.exp_intCast_mul, ← Real.exp_intCast_mul]
    obtain ⟨h2, h3⟩ := abs_le.1 hx
    rcases le_total 0 ((m : ℝ) * (2 * z)) with h | h
    · have h4 : (m : ℝ) * (2 * z * x) ≤ m * (2 * z * R) := by nlinarith
      linarith [Real.exp_le_exp.2 h4, Real.exp_pos ((m : ℝ) * -(2 * z * R))]
    · have h4 : (m : ℝ) * (2 * z * x) ≤ m * -(2 * z * R) := by nlinarith
      linarith [Real.exp_le_exp.2 h4, Real.exp_pos ((m : ℝ) * (2 * z * R))]
  have h5 : 0 < Real.exp (-(2 * z ^ 2)) ^ (m ^ 2) := zpow_pos (Real.exp_pos _) _
  have h6 : 0 < Real.exp (2 * z * x) ^ m := zpow_pos (Real.exp_pos _) _
  rw [stdPDF_shift, shiftBound, ← mul_add, ← add_mul]
  exact mul_le_mul (stdPDF_le_zero x) (mul_le_mul_of_nonneg_right h1 h5.le) (by positivity)
    (stdPDF_pos 0).le

theorem norm_neg_one_zpow_mul (m : ℤ) (y : ℝ) : ‖(-1 : ℝ) ^ m * y‖ = |y| := by
  rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Real.norm_eq_abs]

theorem summable_exitDensity (hz : 0 < z) (x : ℝ) :
    Summable fun m : ℤ => (-1 : ℝ) ^ m * stdPDF (x - 2 * m * z) := by
  refine Summable.of_norm_bounded (summable_shiftBound hz |x|) fun m => ?_
  rw [norm_neg_one_zpow_mul, abs_of_pos (stdPDF_pos _)]
  exact stdPDF_shift_le z le_rfl m

theorem hasSum_exitDensity (hz : 0 < z) (x : ℝ) :
    HasSum (fun m : ℤ => (-1 : ℝ) ^ m * stdPDF (x - 2 * m * z)) (exitDensity z x) :=
  (summable_exitDensity hz x).hasSum

theorem continuous_exitDensity (hz : 0 < z) : Continuous (exitDensity z) := by
  rw [continuous_iff_continuousAt]
  intro x
  have h : ContinuousOn (exitDensity z) (Icc (-(|x| + 1)) (|x| + 1)) := by
    refine continuousOn_tsum (u := shiftBound z (|x| + 1)) (fun m => ?_)
      (summable_shiftBound hz _) fun m y hy => ?_
    · exact (continuous_const.mul (continuous_stdPDF.comp (by fun_prop))).continuousOn
    · rw [norm_neg_one_zpow_mul, abs_of_pos (stdPDF_pos _)]
      exact stdPDF_shift_le z (abs_le.2 hy) m
  refine h.continuousAt (Icc_mem_nhds ?_ ?_)
  · linarith [neg_abs_le x]
  · linarith [le_abs_self x]

 
theorem exitDensity_neg (z x : ℝ) : exitDensity z (-x) = exitDensity z x := by
  rw [exitDensity, exitDensity, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun m => ?_
  rw [Equiv.neg_apply, zpow_neg, ← inv_zpow, inv_neg_one, ← stdPDF_neg]
  congr 2
  push_cast
  ring

 
theorem exitDensity_eq (z x : ℝ) : exitDensity z x = stdPDF x *
    ∑' m : ℤ, (-Real.exp (2 * z * x)) ^ m * Real.exp (-(2 * z ^ 2)) ^ (m ^ 2) := by
  rw [exitDensity, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [stdPDF_shift, neg_eq_neg_one_mul (Real.exp (2 * z * x)), mul_zpow]
  ring

 
theorem exitDensity_mem_Ioo {x : ℝ} (hx : |x| < z) :
    exitDensity z x ∈ Ioo 0 (stdPDF x) := by
  have hz : 0 < z := (abs_nonneg x).trans_lt hx
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  obtain ⟨h3, h4⟩ := tsum_neg_zpow_mem_Ioo (q := Real.exp (-(2 * z ^ 2)))
    (w := Real.exp (2 * z * x)) (Real.exp_pos _) (Real.exp_lt_one_iff.2 (by nlinarith))
    (Real.exp_pos _)
    (by rw [← Real.exp_add]; exact Real.exp_lt_one_iff.2 (by nlinarith))
    (by rw [← Real.exp_neg, ← Real.exp_add]; exact Real.exp_lt_one_iff.2 (by nlinarith))
  rw [exitDensity_eq]
  exact ⟨mul_pos (stdPDF_pos x) h3, mul_lt_of_lt_one_right (stdPDF_pos x) h4⟩

 
theorem hasSum_integral_exitDensity (hz : 0 < z) {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    HasSum (fun m : ℤ => (-1 : ℝ) ^ m * ∫ x in -z..z, stdPDF (x - 2 * m * z) * ψ x)
      (∫ x in -z..z, exitDensity z x * ψ x) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hψ.continuousOn (s := Icc (-z) z))
  have hIoc : Ι (-z) z = Ioc (-z) z := uIoc_of_le (by linarith)
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := -z)
    (b := z) (F := fun (m : ℤ) x => (-1 : ℝ) ^ m * (stdPDF (x - 2 * m * z) * ψ x))
    (f := fun x => exitDensity z x * ψ x) (fun m _ => shiftBound z z m * C) (fun m => ?_)
    (fun m => ae_of_all _ fun x hx => ?_)
    (ae_of_all _ fun x _ => (summable_shiftBound hz z).mul_right C)
    intervalIntegrable_const (ae_of_all _ fun x _ => ?_)
  · simpa only [intervalIntegral.integral_const_mul] using h
  · exact (continuous_const.mul
      ((continuous_stdPDF.comp (by fun_prop)).mul hψ)).aestronglyMeasurable
  · rw [hIoc] at hx
    have h1 : |x| ≤ z := abs_le.2 ⟨hx.1.le, hx.2⟩
    have h2 := stdPDF_shift_le z h1 m
    have h3 := hC x ⟨hx.1.le, hx.2⟩
    rw [Real.norm_eq_abs] at h3
    rw [norm_neg_one_zpow_mul, abs_mul, abs_of_pos (stdPDF_pos _)]
    exact mul_le_mul h2 h3 (abs_nonneg _) ((stdPDF_pos _).le.trans h2)
  · refine ((hasSum_exitDensity hz x).mul_right (ψ x)).congr_fun fun m => ?_
    ring

 
theorem hasSum_integral_shift (hz : 0 < z) {F : ℝ → ℝ} (hF : Integrable F) :
    HasSum (fun m : ℤ => ∫ x in -z..z, F (x - 2 * m * z)) (∫ x, F x) := by
  have h2z : (0 : ℝ) < 2 * z := by positivity
  have h1 : Integrable fun y => F (2 * z * y + -z) :=
    (hF.comp_add_right (-z)).comp_mul_left' h2z.ne'
  have h2 := h1.hasSum_intervalIntegral_comp_add_int
  have h3 : ∫ y, F (2 * z * y + -z) = (2 * z)⁻¹ * ∫ x, F x := by
    rw [Measure.integral_comp_mul_left (fun x => F (x + -z)) (2 * z), integral_add_right_eq_self,
      abs_of_pos (inv_pos.2 h2z), smul_eq_mul]
  have h4 : ∀ n : ℤ, ∫ y in (0 : ℝ)..1, F (2 * z * (y + n) + -z) =
      (2 * z)⁻¹ * ∫ x in -z..z, F (x + 2 * n * z) := fun n => by
    have h5 : ∀ y : ℝ, 2 * z * (y + n) + -z = 2 * z * y + (2 * n * z - z) := fun y => by ring
    simp only [h5]
    rw [intervalIntegral.integral_comp_mul_add _ h2z.ne', smul_eq_mul,
      intervalIntegral.integral_comp_add_right]
    congr 2 <;> ring
  rw [h3] at h2
  simp only [h4] at h2
  have h6 := h2.mul_left (2 * z)
  simp only [mul_inv_cancel_left₀ h2z.ne'] at h6
  refine ((Equiv.neg ℤ).hasSum_iff.2 h6).congr_fun fun m => ?_
  simp only [Function.comp_apply, Equiv.neg_apply]
  refine intervalIntegral.integral_congr fun x _ => ?_
  congr 1
  push_cast
  ring

 
theorem integral_stdPDF_mul_sin (θ z : ℝ) : ∫ x, stdPDF x * Real.sin (θ * (x + z)) =
    Real.exp (-(θ ^ 2 / 2)) * Real.sin (θ * z) := by
  have h0 : ∫ x, Real.sin (θ * (x + z)) ∂(gaussianReal 0 1) =
      ∫ x, stdPDF x * Real.sin (θ * (x + z)) :=
    integral_gaussianReal_eq_integral_smul one_ne_zero
  have h1 := charFun_gaussianReal (μ := 0) (v := 1) θ
  rw [charFun_apply_real] at h1
  have h2 : Integrable (fun x : ℝ => Complex.exp (θ * x * Complex.I) *
      Complex.exp ((θ * z : ℝ) * Complex.I)) (gaussianReal 0 1) := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I]
  have h3 := Complex.imCLM.integral_comp_comm h2
  rw [integral_mul_const, h1] at h3
  have h4 : ∀ x : ℝ, Complex.imCLM (Complex.exp (θ * x * Complex.I) *
      Complex.exp ((θ * z : ℝ) * Complex.I)) = Real.sin (θ * (x + z)) := fun x => by
    rw [← Complex.exp_add, Complex.imCLM_apply, ← Complex.exp_ofReal_mul_I_im]
    congr 2
    push_cast
    ring
  have h5 : Complex.imCLM (Complex.exp (θ * (0 : ℝ) * Complex.I - ((1 : ℝ≥0) : ℝ) * θ ^ 2 / 2) *
      Complex.exp ((θ * z : ℝ) * Complex.I)) =
      Real.exp (-(θ ^ 2 / 2)) * Real.sin (θ * z) := by
    have h6 : (θ * (0 : ℝ) * Complex.I - ((1 : ℝ≥0) : ℝ) * θ ^ 2 / 2 : ℂ) =
        ((-(θ ^ 2 / 2) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h6, ← Complex.ofReal_exp, Complex.imCLM_apply, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im]
  simp only [h4] at h3
  rw [← h0, h3, ← h5]

 
theorem integral_exitDensity_mul_sin (hz : 0 < z) (k : ℕ) :
    ∫ x in -z..z, exitDensity z x * Real.sin (k * π / (2 * z) * (x + z)) =
      Real.exp (-((k * π / (2 * z)) ^ 2 / 2)) * Real.sin (k * π / (2 * z) * z) := by
  have hθ : (k : ℝ) * π / (2 * z) * (2 * z) = k * π := by
    field_simp
  rcases Nat.even_or_odd k with hk | hk
  · have h1 : ∀ x : ℝ, Real.sin (k * π / (2 * z) * (-x + z)) =
        -Real.sin (k * π / (2 * z) * (x + z)) := fun x => by
      rw [show k * π / (2 * z) * (-x + z) = k * π - k * π / (2 * z) * (x + z) by
        linear_combination hθ, Real.sin_nat_mul_pi_sub, hk.neg_one_pow, one_mul]
    have h2 : ∫ x in -z..z, exitDensity z x * Real.sin (k * π / (2 * z) * (x + z)) =
        -∫ x in -z..z, exitDensity z x * Real.sin (k * π / (2 * z) * (x + z)) := by
      conv_lhs => rw [← neg_neg z, ← intervalIntegral.integral_comp_neg, neg_neg]
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [exitDensity_neg, h1, mul_neg]
    obtain ⟨j, rfl⟩ := hk
    have h3 : ((j + j : ℕ) : ℝ) * π / (2 * z) * z = j * π := by
      push_cast
      field_simp
      ring
    rw [h3, Real.sin_nat_mul_pi, mul_zero]
    linarith
  · have h1 := hasSum_integral_exitDensity hz
      (ψ := fun x => Real.sin (k * π / (2 * z) * (x + z))) (by fun_prop)
    have h2 : Integrable fun x => stdPDF x * Real.sin (k * π / (2 * z) * (x + z)) := by
      refine (integrable_gaussianPDFReal 0 1).mul_bdd (c := 1) (by fun_prop)
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs]
      exact Real.abs_sin_le_one _
    have h3 := hasSum_integral_shift hz h2
    rw [integral_stdPDF_mul_sin] at h3
    refine h1.unique (h3.congr_fun fun m => ?_)
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have h4 : k * π / (2 * z) * (x - 2 * m * z + z) =
        k * π / (2 * z) * (x + z) - ((m * k : ℤ) : ℝ) * π := by
      push_cast
      linear_combination -(m : ℝ) * hθ
    have h5 : (-1 : ℝ) ^ (m * k : ℤ) = (-1) ^ m := by
      rw [mul_comm, zpow_mul, zpow_natCast, hk.neg_one_pow]
    rw [h4, Real.sin_sub_int_mul_pi, h5]
    ring

end CovarianceLoss.GaussianInterval
