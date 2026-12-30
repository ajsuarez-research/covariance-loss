import CovarianceLoss.LocalizedSampling.SamplingDisplay















namespace CovarianceLoss.LocalizedSampling

open MeasureTheory Filter Matrix CovarianceLoss.CovarianceOrder
open scoped Topology Matrix.Norms.Frobenius



theorem tendsto_harmonic_shift {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => (√(a + n)⁻¹ - √(a + (n + 1 : ℕ))⁻¹) /
      ((a + (n + 1 : ℕ))⁻¹) ^ (3 / 2 : ℝ)) atTop (𝓝 (1 / 2)) := by
  have hx : Tendsto (fun n : ℕ => a + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => 1 + (a + (n : ℝ))⁻¹) atTop (𝓝 1) := by
    have h := (tendsto_inv_atTop_zero.comp hx).const_add 1
    rwa [add_zero] at h
  have h2 : Tendsto (fun n : ℕ => (1 + (a + (n : ℝ))⁻¹) / (√(1 + (a + (n : ℝ))⁻¹) + 1)) atTop
      (𝓝 (1 / 2)) := by
    have h := h1.div (h1.sqrt.add_const 1) (by positivity)
    rwa [Real.sqrt_one, one_add_one_eq_two] at h
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨x, hx0, hxn⟩ : ∃ x : ℝ, 0 < x ∧ x ^ 2 = a + n :=
    ⟨√(a + n), Real.sqrt_pos.2 (by linarith), Real.sq_sqrt (by linarith)⟩
  obtain ⟨y, hy0, hyn⟩ : ∃ y : ℝ, 0 < y ∧ y ^ 2 = a + (n + 1 : ℕ) :=
    ⟨√(a + (n + 1 : ℕ)), Real.sqrt_pos.2 (by positivity), Real.sq_sqrt (by positivity)⟩
  have hxy : y ^ 2 = x ^ 2 + 1 := by
    rw [hyn, hxn]
    push_cast
    ring
  have e1 : 1 + (x ^ 2)⁻¹ = (y / x) ^ 2 := by
    rw [div_pow, hxy]
    field_simp
  have e2 : ((y ^ 2)⁻¹) ^ (3 / 2 : ℝ) = (y ^ 3)⁻¹ := by
    rw [Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast y 2, ← Real.rpow_mul hy0.le]
    norm_num
  rw [← hxn, ← hyn, e1, Real.sqrt_sq (by positivity), e2, Real.sqrt_inv, Real.sqrt_inv,
    Real.sqrt_sq hx0.le, Real.sqrt_sq hy0.le]
  have h4 : (y - x) * (y + x) = 1 := by linear_combination hxy
  field_simp
  linear_combination (-1 : ℝ) * h4

variable {m : Type*} [Fintype m] [DecidableEq m] {A Γ V : Matrix m m ℝ}

omit [Fintype m] in


theorem harmonicShift_eq (A : Matrix m m ℝ) :
    (1 / 2 : ℝ) • (1 : Matrix m m ℝ) + -A = -lyapunovShift A := by
  rw [lyapunovShift, neg_sub, one_div, sub_eq_add_neg]




theorem covariance_of_harmonicShift
    (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hV : lyapunovShift A * V + V * (lyapunovShift A)ᵀ = Γ) :
    (∀ z ∈ spectrum ℂ (((1 / 2 : ℝ) • (1 : Matrix m m ℝ) + -A).map Complex.ofRealHom), z.re < 0) ∧
      V = ∫ s : ℝ in Set.Ioi (0 : ℝ),
        NormedSpace.exp (s • ((1 / 2 : ℝ) • (1 : Matrix m m ℝ) + -A)) * Γ *
          NormedSpace.exp (s • ((1 / 2 : ℝ) • (1 : Matrix m m ℝ) + -A)ᵀ) ∧
      ((1 / 2 : ℝ) • (1 : Matrix m m ℝ) + -A) * V +
        V * ((1 / 2 : ℝ) • (1 : Matrix m m ℝ) + -A)ᵀ + Γ = 0 := by
  rw [harmonicShift_eq, transpose_neg]
  refine ⟨fun z hz => ?_, stable_integral _ _ _ (lyapunovShift_spectrum_re hA) hV, ?_⟩
  · have e : (-lyapunovShift A).map Complex.ofRealHom =
        -((lyapunovShift A).map Complex.ofRealHom) := by
      ext i j
      simp
    rw [e, ← spectrum.neg_eq, Set.mem_neg] at hz
    have h := lyapunovShift_spectrum_re hA _ hz
    rw [Complex.neg_re] at h
    linarith
  · rw [Matrix.neg_mul, Matrix.mul_neg, ← neg_add, hV, neg_add_cancel]

end CovarianceLoss.LocalizedSampling
