import CovarianceLoss.LocalizedSampling.SamplingDisplay









namespace CovarianceLoss.CollapseRate

open Matrix CovarianceLoss.CovarianceOrder CovarianceLoss.LocalizedSampling

variable {m : Type*} [Fintype m] [DecidableEq m]

 
theorem spectrum_half_sub {A : Matrix m m ℝ}
    (hs : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), z.re < 2⁻¹) :
    ∀ z ∈ spectrum ℂ ((lyapunovShift (1 - A)).map Complex.ofRealHom), 0 < z.re := by
  refine lyapunovShift_spectrum_re fun z hz => ?_
  have e : (1 - A).map Complex.ofRealHom =
      algebraMap ℂ (Matrix m m ℂ) 1 - A.map Complex.ofRealHom := by
    rw [map_one]
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [e, ← spectrum.singleton_sub_eq] at hz
  obtain ⟨w, hw, y, hy, rfl⟩ := Set.mem_sub.1 hz
  rw [Set.mem_singleton_iff] at hw
  subst hw
  have := hs y hy
  simp only [Complex.sub_re, Complex.one_re]
  norm_num at this ⊢
  linarith

theorem exists_weight {A Γ : Matrix m m ℝ}
    (hs : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), z.re < 2⁻¹) (hΓ : Γ.PosDef) :
    ∃ S : Matrix m m ℝ, S.PosDef ∧ S * Γ * S = S - S * A - Aᵀ * S ∧
      (S * Γ).trace = 2 * ((Fintype.card m : ℝ) / 2 - A.trace) := by
  have hB := spectrum_half_sub hs
  have eB : lyapunovShift (1 - A) = (2 : ℝ)⁻¹ • (1 : Matrix m m ℝ) - A := by
    unfold lyapunovShift
    ext i j
    rcases eq_or_ne i j with rfl | h
    · simp
      ring
    · simp [h]
  obtain ⟨P, hP, -⟩ := stable_unique (lyapunovShift (1 - A)) Γ hB
  have hPd := posDef_of_lyapunov hB hP hΓ
  have hu : IsUnit P.det := (isUnit_iff_isUnit_det _).1 hPd.isUnit
  have h1 : P⁻¹ * P = 1 := nonsing_inv_mul _ hu
  have h2 : P * P⁻¹ = 1 := mul_nonsing_inv _ hu
  rw [eB] at hP
  refine ⟨P⁻¹, hPd.inv, ?_, ?_⟩
  · calc P⁻¹ * Γ * P⁻¹
        = P⁻¹ * ((2 : ℝ)⁻¹ • (1 : Matrix m m ℝ) - A) * (P * P⁻¹) +
            P⁻¹ * P * ((2 : ℝ)⁻¹ • (1 : Matrix m m ℝ) - A)ᵀ * P⁻¹ := by
          rw [← hP]
          noncomm_ring
      _ = _ := by
          rw [h1, h2, transpose_sub, transpose_smul, transpose_one, mul_one, one_mul, mul_sub,
            sub_mul, Matrix.mul_smul, mul_one, Matrix.smul_mul, one_mul]
          have e : (2 : ℝ)⁻¹ • P⁻¹ + (2 : ℝ)⁻¹ • P⁻¹ = P⁻¹ := by
            rw [← add_smul]
            norm_num
          calc _ = ((2 : ℝ)⁻¹ • P⁻¹ + (2 : ℝ)⁻¹ • P⁻¹) - P⁻¹ * A - Aᵀ * P⁻¹ := by abel
            _ = _ := by rw [e]
  · rw [← hP, mul_add, trace_add, ← mul_assoc, ← mul_assoc, h1, one_mul, trace_transpose,
      trace_mul_cycle, h2, one_mul, trace_sub, trace_smul, trace_one, smul_eq_mul]
    ring

end CovarianceLoss.CollapseRate
