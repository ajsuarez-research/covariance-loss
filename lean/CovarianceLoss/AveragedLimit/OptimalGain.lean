import CovarianceLoss.LyapunovIntegral
import CovarianceLoss.AveragedLimit.HurwitzDrift




















namespace CovarianceLoss.AveragedLimit

open Filter Matrix CovarianceLoss.CovarianceOrder
open scoped Topology Matrix.Norms.Frobenius

variable {m : Type*} [Fintype m] [DecidableEq m] {A B G M Sg Γ V : Matrix m m ℝ}

 
noncomputable def quadForm (u : m → ℝ) : Matrix m m ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => u ⬝ᵥ X *ᵥ u
      map_add' := fun X Y => by rw [add_mulVec, dotProduct_add]
      map_smul' := fun r X => by rw [smul_mulVec, dotProduct_smul, RingHom.id_apply] }

omit [DecidableEq m] in
theorem quadForm_apply (u : m → ℝ) (X : Matrix m m ℝ) : quadForm u X = u ⬝ᵥ X *ᵥ u := rfl

omit [DecidableEq m] in
theorem quadForm_neg (u : m → ℝ) (X : Matrix m m ℝ) : quadForm u (-X) = -quadForm u X := by
  rw [quadForm_apply, quadForm_apply, neg_mulVec, dotProduct_neg]

omit [DecidableEq m] in
theorem quadForm_add (u : m → ℝ) (X Y : Matrix m m ℝ) :
    quadForm u (X + Y) = quadForm u X + quadForm u Y := by
  rw [quadForm_apply, add_mulVec, dotProduct_add, quadForm_apply, quadForm_apply]

omit [DecidableEq m] in
theorem quadForm_sub (u : m → ℝ) (X Y : Matrix m m ℝ) :
    quadForm u (X - Y) = quadForm u X - quadForm u Y := by
  rw [quadForm_apply, sub_mulVec, dotProduct_sub, quadForm_apply, quadForm_apply]

omit [DecidableEq m] in
theorem quadForm_smul (u : m → ℝ) (r : ℝ) (X : Matrix m m ℝ) :
    quadForm u (r • X) = r * quadForm u X := by
  rw [quadForm_apply, smul_mulVec, dotProduct_smul, quadForm_apply, smul_eq_mul]

omit [DecidableEq m] in
theorem quadForm_mul_mul_transpose (u : m → ℝ) (C X : Matrix m m ℝ) :
    quadForm u (C * X * Cᵀ) = (Cᵀ *ᵥ u) ⬝ᵥ X *ᵥ (Cᵀ *ᵥ u) := by
  rw [quadForm_apply, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

omit [DecidableEq m] in
theorem quadForm_nonneg {X : Matrix m m ℝ} (hX : X.PosSemidef) (u : m → ℝ) : 0 ≤ quadForm u X := by
  have h := hX.dotProduct_mulVec_nonneg u
  rwa [star_trivial] at h

omit [DecidableEq m] in
theorem quadForm_mul_mul_transpose_nonneg {X : Matrix m m ℝ} (hX : X.PosSemidef)
    (C : Matrix m m ℝ) (u : m → ℝ) : 0 ≤ quadForm u (C * X * Cᵀ) := by
  rw [quadForm_mul_mul_transpose]
  exact quadForm_nonneg hX _

 
noncomputable def gainPath (B M Sg : Matrix m m ℝ) (t : ℝ) : Matrix m m ℝ :=
  Real.exp t • (NormedSpace.exp (t • (-B)) * M * NormedSpace.exp (t • (-Bᵀ))) -
    (NormedSpace.exp (t • (-B)) * Sg + Sg * NormedSpace.exp (t • (-Bᵀ))) + Real.exp (-t) • Sg

theorem exp_smul_neg_transpose (B : Matrix m m ℝ) (t : ℝ) :
    NormedSpace.exp (t • (-Bᵀ)) = (NormedSpace.exp (t • (-B)))ᵀ := by
  rw [← Matrix.exp_transpose, transpose_smul, transpose_neg]



theorem gainPath_identity {E F : Matrix m m ℝ} {a b p q : ℝ} (hM : B * M + M * Bᵀ - M = B * Sg * Bᵀ)
    (hF : F = Eᵀ) (hp : a * a = p) (hq : b * b = q) (hab : a * b = 1) :
    p • (E * (-B) * M * F + E * M * (-Bᵀ * F)) + p • (E * M * F) -
        (E * (-B) * Sg + Sg * (-Bᵀ * F)) + (q * -1) • Sg =
      -((a • (E * B) - b • 1) * Sg * (a • (E * B) - b • 1)ᵀ) := by
  have h1 : E * B * Sg * (Bᵀ * F) = E * B * M * F + E * M * (Bᵀ * F) - E * M * F := by
    calc E * B * Sg * (Bᵀ * F) = E * (B * Sg * Bᵀ) * F := by noncomm_ring
      _ = _ := by rw [← hM]; noncomm_ring
  have h2 : (a • (E * B) - b • 1)ᵀ = a • (Bᵀ * F) - b • 1 := by
    rw [transpose_sub, transpose_smul, transpose_smul, transpose_mul, transpose_one, hF]
  have h3 : (a • (E * B) - b • 1) * Sg * (a • (Bᵀ * F) - b • 1) =
      p • (E * B * Sg * (Bᵀ * F)) - E * B * Sg - Sg * (Bᵀ * F) + q • Sg := by
    have h4 : (a • (E * B) - b • (1 : Matrix m m ℝ)) * Sg * (a • (Bᵀ * F) - b • 1) =
        (a * a) • (E * B * Sg * (Bᵀ * F)) - (a * b) • (E * B * Sg) - (a * b) • (Sg * (Bᵀ * F)) +
          (b * b) • Sg := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_sub]
      module
    rw [h4, hp, hq, hab, one_smul, one_smul]
  rw [h2, h3, h1]
  simp only [Matrix.mul_neg, Matrix.neg_mul]
  module

theorem hasDerivAt_gainPath (hM : B * M + M * Bᵀ - M = B * Sg * Bᵀ) (t : ℝ) :
    HasDerivAt (gainPath B M Sg)
      (-((Real.exp (t / 2) • (NormedSpace.exp (t • (-B)) * B) - Real.exp (-(t / 2)) • 1) * Sg *
        (Real.exp (t / 2) • (NormedSpace.exp (t • (-B)) * B) - Real.exp (-(t / 2)) • 1)ᵀ)) t := by
  have h1 := hasDerivAt_exp_smul_const (-B) t
  have h2 := hasDerivAt_exp_smul_const' (-Bᵀ) t
  have h3 := ((Real.hasDerivAt_exp t).smul ((h1.mul_const M).mul h2)).sub
    ((h1.mul_const Sg).add (h2.const_mul Sg))
  have h4 := h3.add ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t) |>.smul_const Sg)
  refine h4.congr_deriv ?_
  refine gainPath_identity hM (exp_smul_neg_transpose B t) ?_ ?_ ?_
  · rw [← Real.exp_add, add_halves]
  · rw [← Real.exp_add, ← neg_add, add_halves]
  · rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]




theorem posSemidef_sub_of_lyapunov
    (hB : ∀ z ∈ spectrum ℂ (B.map Complex.ofRealHom), 0 < z.re) (hS : Sg.PosSemidef)
    (hMp : M.PosSemidef) (hM : B * M + M * Bᵀ - M = B * Sg * Bᵀ) : (M - Sg).PosSemidef := by
  obtain ⟨K, a, -, ha, hE⟩ := exp_decay B hB
  have hE0 : Tendsto (fun t : ℝ => NormedSpace.exp (t • (-B))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => a * t) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg ha).mpr tendsto_id
    refine squeeze_zero_norm' (a := fun t => K * Real.exp (a * t))
      ((eventually_ge_atTop 0).mono fun t ht => hE t ht) ?_
    simpa using (Real.tendsto_exp_atBot.comp h0).const_mul K
  refine PosSemidef.of_dotProduct_mulVec_nonneg (hMp.isHermitian.sub hS.isHermitian) fun u => ?_
  rw [star_trivial]
  have hd (t : ℝ) := (quadForm u).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_gainPath hM t)
  have hanti : Antitone fun t => quadForm u (gainPath B M Sg t) := by
    refine antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt) fun t => ?_
    have h1 : deriv (fun t => quadForm u (gainPath B M Sg t)) t = _ := (hd t).deriv
    rw [h1]
    exact (quadForm_neg u _).trans_le (neg_nonpos.2 (quadForm_mul_mul_transpose_nonneg hS _ u))
  have hlow (t : ℝ) (ht : 0 ≤ t) : -quadForm u (NormedSpace.exp (t • (-B)) * Sg +
      Sg * (NormedSpace.exp (t • (-B)))ᵀ) ≤ quadForm u (M - Sg) := by
    have h1 : quadForm u (gainPath B M Sg 0) = quadForm u (M - Sg) := by
      congr 1
      simp only [gainPath, zero_smul, NormedSpace.exp_zero, Real.exp_zero, neg_zero, one_smul,
        Matrix.one_mul, Matrix.mul_one]
      abel
    have h2 := hanti ht
    simp only at h2
    rw [h1] at h2
    refine le_trans ?_ h2
    rw [gainPath, exp_smul_neg_transpose, quadForm_add _ _ (Real.exp (-t) • Sg), quadForm_sub,
      quadForm_smul, quadForm_smul]
    have h3 := mul_nonneg (Real.exp_pos t).le
      (quadForm_mul_mul_transpose_nonneg hMp (NormedSpace.exp (t • (-B))) u)
    have h4 := mul_nonneg (Real.exp_pos (-t)).le (quadForm_nonneg hS u)
    linarith
  have hlim : Tendsto (fun t : ℝ => -quadForm u (NormedSpace.exp (t • (-B)) * Sg +
      Sg * (NormedSpace.exp (t • (-B)))ᵀ)) atTop (𝓝 0) := by
    have h1 : Continuous fun X : Matrix m m ℝ => -quadForm u (X * Sg + Sg * Xᵀ) :=
      ((quadForm u).continuous.comp ((continuous_id.mul continuous_const).add
        (continuous_const.mul continuous_id.matrix_transpose))).neg
    have h2 := (h1.tendsto 0).comp hE0
    rw [Matrix.zero_mul, transpose_zero, Matrix.mul_zero, add_zero, map_zero, neg_zero] at h2
    exact h2
  exact le_of_tendsto hlim ((eventually_ge_atTop 0).mono hlow)

 
theorem gain_noise_eq (hA : A.det ≠ 0) (G Γ : Matrix m m ℝ) :
    G * A * (A⁻¹ * Γ * A⁻¹ᵀ) * (G * A)ᵀ = G * Γ * Gᵀ := by
  have h1 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA)
  have h2 : A⁻¹ᵀ * Aᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
  calc G * A * (A⁻¹ * Γ * A⁻¹ᵀ) * (G * A)ᵀ = G * (A * A⁻¹) * Γ * (A⁻¹ᵀ * Aᵀ) * Gᵀ := by
        rw [transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = G * Γ * Gᵀ := by rw [h1, h2, Matrix.mul_one, Matrix.mul_one]

theorem det_ne_zero_of_gain (hGA : ∀ z ∈ spectrum ℂ ((G * A).map Complex.ofRealHom), 0 < z.re) :
    A.det ≠ 0 := by
  have h1 := det_ne_zero_of_hurwitz hGA
  rw [det_mul] at h1
  exact right_ne_zero_of_mul h1





theorem gain_bound (hGA : ∀ z ∈ spectrum ℂ ((G * A).map Complex.ofRealHom), 0 < z.re)
    (hΓ : Γ.PosSemidef) (hVp : V.PosSemidef)
    (hV : lyapunovShift (G * A) * V + V * (lyapunovShift (G * A))ᵀ = G * Γ * Gᵀ) :
    (V - A⁻¹ * Γ * A⁻¹ᵀ).PosSemidef := by
  refine posSemidef_sub_of_lyapunov hGA ?_ hVp ?_
  · have h := hΓ.mul_mul_conjTranspose_same A⁻¹
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  · rw [gain_noise_eq (det_ne_zero_of_gain hGA), ← lyapunovShift_mul_add_mul_transpose, hV]

 
theorem gain_bound_attained (hA : A.det ≠ 0) (Γ : Matrix m m ℝ) :
    lyapunovShift (A⁻¹ * A) * (A⁻¹ * Γ * A⁻¹ᵀ) + A⁻¹ * Γ * A⁻¹ᵀ * (lyapunovShift (A⁻¹ * A))ᵀ =
      A⁻¹ * Γ * A⁻¹ᵀ := by
  rw [lyapunovShift_mul_add_mul_transpose, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA),
    transpose_one, Matrix.one_mul, Matrix.mul_one, add_sub_cancel_right]

 
theorem gain_bound_eq_iff (hA : A.det ≠ 0) (hΓ : Γ.PosDef)
    (hV : lyapunovShift (G * A) * V + V * (lyapunovShift (G * A))ᵀ = G * Γ * Gᵀ) :
    V = A⁻¹ * Γ * A⁻¹ᵀ ↔ G = A⁻¹ := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  have hS : (A⁻¹ * Γ * A⁻¹ᵀ).PosDef := by
    have h1 : Function.Injective A⁻¹.vecMul := by
      refine Matrix.vecMul_injective_of_isUnit ?_
      exact (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_nonsing_inv_det _ hu)
    have h2 := hΓ.mul_mul_conjTranspose_same h1
    rwa [conjTranspose_eq_transpose_of_trivial] at h2
  have hV' : G * A * V + V * (G * A)ᵀ - V = G * A * (A⁻¹ * Γ * A⁻¹ᵀ) * (G * A)ᵀ := by
    rw [gain_noise_eq hA, ← lyapunovShift_mul_add_mul_transpose, hV]
  rw [v_eq_sigma_iff_gain_eq_one hS hV']
  constructor
  · intro h
    calc G = G * A * A⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = A⁻¹ := by rw [h, Matrix.one_mul]
  · intro h
    rw [h, Matrix.nonsing_inv_mul _ hu]

end CovarianceLoss.AveragedLimit
