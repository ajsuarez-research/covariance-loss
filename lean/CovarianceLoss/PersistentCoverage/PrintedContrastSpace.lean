import CovarianceLoss.PersistentCoverage.ContrastSpace



















namespace CovarianceLoss.PersistentCoverage

open Matrix NormedSpace MeasureTheory Filter CovarianceLoss.CovarianceOrder
open scoped Matrix.Norms.Frobenius Topology

variable {m : Type*} [Fintype m] [DecidableEq m] {A S V : Matrix m m ℝ} {u : m → ℝ}

 
noncomputable def mulVecRight (u : m → ℝ) : Matrix m m ℝ →L[ℝ] (m → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => X *ᵥ u
      map_add' := fun X Y => add_mulVec X Y u
      map_smul' := fun r X => smul_mulVec r X u }

omit [DecidableEq m] in
@[simp] theorem mulVecRight_apply (u : m → ℝ) (X : Matrix m m ℝ) : mulVecRight u X = X *ᵥ u := rfl



theorem exp_smul_mulVec_of_mulVec_eq {M : Matrix m m ℝ} {c : ℝ} (h : M *ᵥ u = c • u) (t : ℝ) :
    exp (t • M) *ᵥ u = Real.exp (t * c) • u := by
  have h1 (n : ℕ) : (t • M) ^ n *ᵥ u = (t * c) ^ n • u := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mulVec_mulVec, smul_mulVec, h, smul_smul, mulVec_smul, ih, smul_smul,
        pow_succ, mul_comm]
  have h2 := (exp_series_hasSum_exp' (𝕂 := ℝ) (t • M)).mapL (mulVecRight u)
  have h3 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ • (t * c) ^ n) • u)
      (Real.exp (t * c) • u) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (exp_series_hasSum_exp' (𝕂 := ℝ) (t * c)).smul_const u
  refine h2.unique (h3.congr_fun fun n => ?_)
  rw [map_smul, mulVecRight_apply, h1, smul_assoc]

 
noncomputable def excessIntegrand (A S : Matrix m m ℝ) (u : m → ℝ) (t : ℝ) : ℝ :=
  ((Aᵀ - 1) *ᵥ (exp (t • -(lyapunovShift A)ᵀ) *ᵥ u)) ⬝ᵥ
    (S *ᵥ ((Aᵀ - 1) *ᵥ (exp (t • -(lyapunovShift A)ᵀ) *ᵥ u)))

theorem excessIntegrand_nonneg (hS : S.PosSemidef) (t : ℝ) : 0 ≤ excessIntegrand A S u t := by
  have h := hS.dotProduct_mulVec_nonneg ((Aᵀ - 1) *ᵥ (exp (t • -(lyapunovShift A)ᵀ) *ᵥ u))
  rwa [star_trivial] at h

theorem excessIntegrand_zero :
    excessIntegrand A S u 0 = (Aᵀ *ᵥ u - u) ⬝ᵥ (S *ᵥ (Aᵀ *ᵥ u - u)) := by
  rw [excessIntegrand, zero_smul, exp_zero, one_mulVec, sub_mulVec, one_mulVec]

theorem continuous_excessIntegrand : Continuous (excessIntegrand A S u) := by
  have h1 : Continuous fun t : ℝ => exp (t • -(lyapunovShift A)ᵀ) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_const _ t).continuousAt
  have h2 : Continuous fun t : ℝ => exp (t • -(lyapunovShift A)ᵀ) *ᵥ u :=
    (mulVecRight u).continuous.comp h1
  have h3 : Continuous fun x : m → ℝ => ((Aᵀ - 1) *ᵥ x) ⬝ᵥ (S *ᵥ ((Aᵀ - 1) *ᵥ x)) := by
    simp only [dotProduct, mulVec]
    fun_prop
  exact h3.comp h2

 
theorem exists_abs_le_mul_norm {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] (L : Y →ₗ[ℝ] ℝ) : ∃ C, 0 ≤ C ∧ ∀ y, |L y| ≤ C * ‖y‖ :=
  ⟨‖LinearMap.toContinuousLinearMap L‖, norm_nonneg _,
    fun y => (LinearMap.toContinuousLinearMap L).le_opNorm y⟩

 
theorem integrableOn_excessIntegrand
    (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re) :
    IntegrableOn (excessIntegrand A S u) (Set.Ioi 0) := by
  obtain ⟨M, c, hM, hc, hE⟩ := exp_decay (lyapunovShift A) (lyapunovShift_spectrum_re hA)
  obtain ⟨C, hC, hL⟩ := exists_abs_le_mul_norm (Y := Matrix m m ℝ)
    { toFun := fun X => u ⬝ᵥ (X *ᵥ u)
      map_add' := fun X Y => by rw [add_mulVec, dotProduct_add]
      map_smul' := fun r X => by rw [smul_mulVec, dotProduct_smul, RingHom.id_apply] }
  have h1 (t : ℝ) : excessIntegrand A S u t = u ⬝ᵥ ((exp (t • -lyapunovShift A) *
      excessCovariance A S * (exp (t • -lyapunovShift A))ᵀ) *ᵥ u) := by
    have h2 : exp (t • -(lyapunovShift A)ᵀ) = (exp (t • -lyapunovShift A))ᵀ := by
      rw [← Matrix.exp_transpose, transpose_smul, transpose_neg]
    rw [excessIntegrand, h2, ← mulVec_mulVec, ← mulVec_mulVec,
      ← dotProduct_transpose_mulVec_mulVec (exp (t • -lyapunovShift A)),
      quadratic_excessCovariance, sub_mulVec Aᵀ, one_mulVec]
  refine ((integrableOn_exp_mul_Ioi (show 2 * c < 0 by linarith) 0).integrable.const_mul
    (C * (M * M * ‖excessCovariance A S‖))).mono'
      continuous_excessIntegrand.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have he : ‖exp (t • -lyapunovShift A)‖ ≤ M * Real.exp (c * t) := hE t (le_of_lt ht)
  rw [h1, show 2 * c * t = c * t + c * t by ring, Real.exp_add]
  calc
    _ ≤ C * ‖exp (t • -lyapunovShift A) * excessCovariance A S *
          (exp (t • -lyapunovShift A))ᵀ‖ := hL _
    _ ≤ C * (‖exp (t • -lyapunovShift A)‖ * ‖excessCovariance A S‖ *
          ‖(exp (t • -lyapunovShift A))ᵀ‖) :=
      mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) hC
    _ ≤ C * (M * Real.exp (c * t) * ‖excessCovariance A S‖ * (M * Real.exp (c * t))) := by
      rw [Matrix.frobenius_norm_transpose]
      gcongr
    _ = _ := by ring

 
theorem integral_excess_eq_zero_iff
    (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re) (hS : S.PosDef) :
    ∫ t in Set.Ioi (0 : ℝ), excessIntegrand A S u t = 0 ↔ Aᵀ *ᵥ u = u := by
  constructor
  · intro h
    have h1 : excessIntegrand A S u =ᵐ[volume.restrict (Set.Ioi 0)] 0 :=
      (integral_eq_zero_iff_of_nonneg (excessIntegrand_nonneg hS.posSemidef)
        (integrableOn_excessIntegrand hA)).1 h
    have h2 : Set.EqOn (excessIntegrand A S u) 0 (Set.Ioi 0) :=
      Measure.eqOn_of_ae_eq h1 continuous_excessIntegrand.continuousOn continuousOn_const
        (by rw [interior_Ioi]; exact subset_closure)
    have h3 := h2.closure continuous_excessIntegrand continuous_const
    rw [closure_Ioi] at h3
    have h4 : excessIntegrand A S u 0 = 0 := h3 (Set.mem_Ici.2 le_rfl)
    rw [excessIntegrand_zero] at h4
    by_contra hne
    have h5 := hS.dotProduct_mulVec_pos (sub_ne_zero.2 hne)
    rw [star_trivial, h4] at h5
    exact lt_irrefl _ h5
  · intro h
    have h1 : -(lyapunovShift A)ᵀ *ᵥ u = (-(2 : ℝ)⁻¹) • u := by
      rw [neg_mulVec, transpose_lyapunovShift_mulVec, h]
      module
    have h2 (t : ℝ) : excessIntegrand A S u t = 0 := by
      rw [excessIntegrand, exp_smul_mulVec_of_mulVec_eq h1, mulVec_smul, sub_mulVec, one_mulVec, h,
        sub_self, smul_zero, zero_dotProduct]
    simp only [h2, integral_zero]

 
theorem quadratic_excess_eq_zero_iff [Nonempty m]
    (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re) (hS : S.PosDef)
    (hV : lyapunovShift A * V + V * (lyapunovShift A)ᵀ = A * S * Aᵀ) :
    u ⬝ᵥ ((V - S) *ᵥ u) = 0 ↔ Aᵀ *ᵥ u = u := by
  rw [quadratic_excess_integral hA hS.posSemidef hV]
  exact integral_excess_eq_zero_iff hA hS

omit [DecidableEq m] in
 
theorem quadratic_continuation_of_fixed (h : Aᵀ *ᵥ u = u) :
    u ⬝ᵥ ((A * S * Aᵀ) *ᵥ u) = u ⬝ᵥ (S *ᵥ u) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, h, ← dotProduct_transpose_mulVec_mulVec A, h]




theorem ker_total_eq_of_integral [Nonempty m]
    (hA : ∀ z ∈ spectrum ℂ (A.map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re) (hS : S.PosDef)
    (hV : lyapunovShift A * V + V * (lyapunovShift A)ᵀ = A * S * Aᵀ)
    (hSG : (S - A * S * Aᵀ).PosSemidef) :
    LinearMap.ker (V - A * S * Aᵀ).mulVecLin = LinearMap.ker (V - S).mulVecLin ∧
      LinearMap.ker (V - S).mulVecLin = LinearMap.ker (Aᵀ - 1).mulVecLin := by
  have hD := excessCovariance_posSemidef_of_gain_stable hA hS.posSemidef hV
  have hsum : V - A * S * Aᵀ = (V - S) + (S - A * S * Aᵀ) := (sub_add_sub_cancel _ _ _).symm
  have hT : (V - A * S * Aᵀ).PosSemidef := hsum ▸ hD.add hSG
  have h1 (x : m → ℝ) : (V - S) *ᵥ x = 0 ↔ Aᵀ *ᵥ x = x := by
    rw [← quadratic_excess_eq_zero_iff hA hS hV, ← hD.dotProduct_mulVec_zero_iff, star_trivial]
  have h2 (x : m → ℝ) : (V - A * S * Aᵀ) *ᵥ x = 0 ↔ Aᵀ *ᵥ x = x := by
    have h3 : x ⬝ᵥ ((V - A * S * Aᵀ) *ᵥ x) =
        x ⬝ᵥ ((V - S) *ᵥ x) + x ⬝ᵥ ((S - A * S * Aᵀ) *ᵥ x) := by
      rw [hsum, add_mulVec, dotProduct_add]
    have h4 := hD.dotProduct_mulVec_nonneg x
    have h5 := hSG.dotProduct_mulVec_nonneg x
    rw [star_trivial] at h4 h5
    rw [← hT.dotProduct_mulVec_zero_iff, star_trivial, h3]
    constructor
    · intro h
      exact (quadratic_excess_eq_zero_iff hA hS hV).1 (by linarith)
    · intro h
      rw [(quadratic_excess_eq_zero_iff hA hS hV).2 h, sub_mulVec, dotProduct_sub,
        quadratic_continuation_of_fixed h, sub_self, add_zero]
  constructor <;>
  · ext x
    simp only [LinearMap.mem_ker, mulVecLin_apply, h1, h2, sub_mulVec Aᵀ, one_mulVec, sub_eq_zero]

end CovarianceLoss.PersistentCoverage
