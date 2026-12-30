import CovarianceLoss.PersistentCoverage.OrderedLimits
import CovarianceLoss.PersistentCoverage.SymmetricCoverage
import CovarianceLoss.PersistentCoverage.TangentSpace




















namespace CovarianceLoss.PersistentCoverage

open MeasureTheory ProbabilityTheory Filter Matrix ContinuousLinearMap
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.SpectralCollapse
open CovarianceLoss.CovarianceOrder CovarianceLoss.ContinuationLimit CovarianceLoss.ExternalLimit
open scoped Topology ENNReal NNReal RealInnerProductSpace InnerProduct

universe u

section Transport

open scoped Matrix.Norms.Frobenius

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {m : Type*} [Fintype m] [DecidableEq m] (Ψ : Matrix m m ℝ ≃⋆ₐ[ℝ] (H →L[ℝ] H))

 
noncomputable def expIntegral (B Q C : H →L[ℝ] H) : H →L[ℝ] H :=
  ∫ t : ℝ in Set.Ioi (0 : ℝ), NormedSpace.exp (t • (-B)) * Q * NormedSpace.exp (t • (-C))

theorem adjoint_mul_adjoint_eq_one {F G : H →L[ℝ] H} (h : F * G = 1) : G† * F† = 1 := by
  have h1 := congrArg star h
  rwa [star_mul, star_one] at h1

omit [DecidableEq m] in
theorem continuous_starAlgEquiv : Continuous Ψ :=
  LinearMap.continuous_of_finiteDimensional Ψ.toAlgEquiv.toLinearMap

theorem starAlgEquiv_exp (M : Matrix m m ℝ) :
    Ψ (NormedSpace.exp M) = NormedSpace.exp (Ψ M) := by
  let : Algebra ℚ (H →L[ℝ] H) := (NormedAlgebra.restrictScalars ℚ ℝ (H →L[ℝ] H)).toAlgebra
  exact NormedSpace.map_exp Ψ (continuous_starAlgEquiv Ψ) M

 
theorem starAlgEquiv_integral (B C Q : Matrix m m ℝ) :
    Ψ (∫ t : ℝ in Set.Ioi (0 : ℝ),
        NormedSpace.exp (t • (-B)) * Q * NormedSpace.exp (t • (-C))) =
      expIntegral (Ψ B) (Ψ Q) (Ψ C) := by
  let e : Matrix m m ℝ ≃L[ℝ] (H →L[ℝ] H) :=
    { Ψ.toAlgEquiv.toLinearEquiv with
      continuous_toFun := continuous_starAlgEquiv Ψ
      continuous_invFun := by
        have : FiniteDimensional ℝ (H →L[ℝ] H) :=
          LinearEquiv.finiteDimensional Ψ.toAlgEquiv.toLinearEquiv
        exact LinearMap.continuous_of_finiteDimensional Ψ.symm.toAlgEquiv.toLinearMap }
  have h1 := ContinuousLinearEquiv.integral_comp_comm (μ := volume.restrict (Set.Ioi (0 : ℝ))) e
    (fun t : ℝ => NormedSpace.exp (t • (-B)) * Q * NormedSpace.exp (t • (-C)))
  refine h1.symm.trans (integral_congr_ae (ae_of_all _ fun t => ?_))
  change Ψ (NormedSpace.exp (t • (-B)) * Q * NormedSpace.exp (t • (-C))) = _
  rw [map_mul, map_mul, starAlgEquiv_exp, starAlgEquiv_exp, map_smul, map_smul, map_neg, map_neg]

end Transport

section Gaussian

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
  [BorelSpace H]

 
structure IsCenteredGaussian (N : Measure H) (C : H →L[ℝ] H) : Prop where
  isGaussian : IsGaussian N
  mean_eq_zero : ∫ v, v ∂N = 0
  covariance_eq (u v : H) : covarianceBilin N u v = ⟪C u, v⟫

 
theorem IsCenteredGaussian.unique [CompleteSpace H] [SecondCountableTopology H] {N N' : Measure H}
    {C : H →L[ℝ] H} (h : IsCenteredGaussian N C) (h' : IsCenteredGaussian N' C) : N = N' := by
  have := h.isGaussian
  have := h'.isGaussian
  exact eq_of_covariance_diag h.mean_eq_zero h'.mean_eq_zero fun u => by
    rw [h.covariance_eq, h'.covariance_eq]

end Gaussian

section Transfer

variable {E : Type u} [Fintype E] [DecidableEq E] [Nonempty E] {m : Type*} [Fintype m]
  [DecidableEq m] {U : Matrix E m ℝ} (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E)

 
theorem isCenteredGaussian_map {C : Matrix m m ℝ} (hC : C.PosSemidef) :
    IsCenteredGaussian ((multivariateGaussian 0 C).map (tangentIso hU hP).symm)
      (coordOp hU hP C) := by
  have h1 : (multivariateGaussian (0 : EuclideanSpace ℝ m) C).map (tangentIso hU hP).symm =
      (multivariateGaussian 0 C).map
        ((tangentIso hU hP).symm : EuclideanSpace ℝ m →L[ℝ] tangentSpace E) := rfl
  refine ⟨?_, ?_, fun u v => ?_⟩
  · rw [h1]
    infer_instance
  · rw [h1, ContinuousLinearMap.integral_id_map IsGaussian.integrable_id]
    simp
  · have hCt : Cᵀ = C := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact hC.isHermitian
    rw [h1, covarianceBilin_map IsGaussian.memLp_two_id, LinearIsometryEquiv.adjoint_eq_symm,
      covarianceBilin_multivariateGaussian hC, real_inner_comm, inner_coordOp,
      inner_toEuclideanCLM, dotProduct_mulVec (tangentIso hU hP v).ofLp, ← mulVec_transpose, hCt,
      dotProduct_comm (C *ᵥ _)]
    rfl

 
theorem tangentIso_orthogonalProjectionOnto (v : EuclideanSpace ℝ E) :
    tangentIso hU hP ((tangentSpace E).orthogonalProjectionOnto v) = tangentCoord U v := by
  refine WithLp.ofLp_injective 2 ?_
  change Uᵀ *ᵥ ((tangentSpace E).starProjection v).ofLp = Uᵀ *ᵥ v.ofLp
  rw [starProjection_tangentSpace, ofLp_toEuclideanCLM, ← hP, mulVec_mulVec, ← Matrix.mul_assoc, hU,
    Matrix.one_mul]

theorem coordOp_lyapunovShift (A : Matrix m m ℝ) :
    coordOp hU hP (lyapunovShift A) = coordOp hU hP A - (2 : ℝ)⁻¹ • 1 := by
  rw [lyapunovShift, map_sub, map_smul, map_one]

theorem coordOp_transpose_lyapunovShift (A : Matrix m m ℝ) :
    coordOp hU hP (lyapunovShift A)ᵀ = (coordOp hU hP A)† - (2 : ℝ)⁻¹ • 1 := by
  rw [lyapunovShift, transpose_sub, transpose_smul, transpose_one, map_sub, map_smul, map_one,
    coordOp_transpose]

 
theorem lyapunov_iff (A G : Matrix m m ℝ) (W : tangentSpace E →L[ℝ] tangentSpace E) :
    (coordOp hU hP A - (2 : ℝ)⁻¹ • 1) * W + W * ((coordOp hU hP A)† - (2 : ℝ)⁻¹ • 1) =
        coordOp hU hP G ↔
      lyapunovShift A * (coordOp hU hP).symm W + (coordOp hU hP).symm W * (lyapunovShift A)ᵀ = G := by
  have h3 : coordOp hU hP (lyapunovShift A * (coordOp hU hP).symm W +
      (coordOp hU hP).symm W * (lyapunovShift A)ᵀ) =
        (coordOp hU hP A - (2 : ℝ)⁻¹ • 1) * W + W * ((coordOp hU hP A)† - (2 : ℝ)⁻¹ • 1) := by
    rw [map_add, map_mul, map_mul, coordOp_lyapunovShift, coordOp_transpose_lyapunovShift,
      StarAlgEquiv.apply_symm_apply]
  rw [← h3]
  exact (coordOp hU hP).injective.eq_iff

end Transfer

section Operators

variable {E : Type u} [Fintype E] [DecidableEq E] (S : PersistentSmoother E) (p : openSimplex E)

 
noncomputable def gainOp : tangentSpace E →L[ℝ] tangentSpace E := tangentOp (S.kernel p)ᵀ

 
noncomputable def multinomialOp : tangentSpace E →L[ℝ] tangentSpace E :=
  tangentOp (probabilityCovariance (p : EuclideanSpace ℝ E))

 
noncomputable def continuationOp : tangentSpace E →L[ℝ] tangentSpace E :=
  gainOp S p * multinomialOp p * (gainOp S p)†

 
theorem coe_gainOp (v : tangentSpace E) : (gainOp S p v : EuclideanSpace ℝ E) =
    toEuclideanCLM (n := E) (𝕜 := ℝ) (S.kernel p)ᵀ v :=
  coe_tangentOp_transpose (S.rowStochastic p) v

 
theorem adjoint_gainOp : (gainOp S p)† = tangentOp (S.kernel p) := by
  rw [gainOp, adjoint_tangentOp, transpose_transpose]

 
theorem coe_multinomialOp (v : tangentSpace E) : (multinomialOp p v : EuclideanSpace ℝ E) =
    toEuclideanCLM (n := E) (𝕜 := ℝ) (probabilityCovariance (p : EuclideanSpace ℝ E)) v :=
  coe_tangentOp_probabilityCovariance p.2.2 v

section Coordinates

variable {m : Type*} [Fintype m] [DecidableEq m] [Nonempty E] {U : Matrix E m ℝ}
  (hU : Uᵀ * U = 1) (hP : U * Uᵀ = simplexProjector E)

theorem coordOp_gain : coordOp hU hP (tangentGain (S.kernel p) U) = gainOp S p :=
  coordOp_tangentGain hU hP _

theorem coordOp_multinomial :
    coordOp hU hP (tangentCovariance (p : EuclideanSpace ℝ E) U) = multinomialOp p :=
  coordOp_tangentCovariance hU hP _

theorem coordOp_continuation : coordOp hU hP (tangentContinuationCovariance
    (p : EuclideanSpace ℝ E) (S.kernel p) U) = continuationOp S p :=
  coordOp_tangentContinuationCovariance hU hP _ _

 
theorem coordinates_of_solution {V : tangentSpace E →L[ℝ] tangentSpace E}
    (hV : (gainOp S p - (2 : ℝ)⁻¹ • 1) * V + V * ((gainOp S p)† - (2 : ℝ)⁻¹ • 1) =
      continuationOp S p) :
    lyapunovShift (tangentGain (S.kernel p) U) * (coordOp hU hP).symm V +
        (coordOp hU hP).symm V * (lyapunovShift (tangentGain (S.kernel p) U))ᵀ =
      tangentContinuationCovariance (p : EuclideanSpace ℝ E) (S.kernel p) U := by
  rw [← coordOp_gain S p hU hP, ← coordOp_continuation S p hU hP] at hV
  exact (lyapunov_iff hU hP _ _ V).1 hV

omit [Nonempty E] in
include hU hP in
theorem spectrum_of_eigenvalue
    (hA : ∀ z : ℂ, IsTangentEigenvalue (S.kernel p) z → 1 / 2 < z.re) :
    ∀ z ∈ spectrum ℂ ((tangentGain (S.kernel p) U).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re :=
  fun z hz => by
    have h1 := hA z ((isTangentEigenvalue_iff_mem_spectrum (S.rowStochastic p) hU hP).2 hz)
    rwa [one_div] at h1

end Coordinates

 
theorem inner_multinomialOp_pos {v : tangentSpace E} (hv : v ≠ 0) :
    0 < ⟪v, multinomialOp p v⟫ := by
  have : Nonempty E := nonempty_of_openSimplex p
  obtain ⟨U, hU, hP⟩ := exists_tangentBasis E
  have h1 := (tangentCovariance_posDef_openSimplex p hU hP).dotProduct_mulVec_pos
    (x := (tangentIso hU hP v).ofLp) fun h => hv <| (tangentIso hU hP).injective <| by
      rw [map_zero]
      exact WithLp.ofLp_injective 2 h
  rw [star_trivial] at h1
  rw [← coordOp_multinomial p hU hP, inner_coordOp, inner_toEuclideanCLM]
  exact h1



theorem inverse_mul_continuationOp {B : tangentSpace E →L[ℝ] tangentSpace E}
    (hB : B * gainOp S p = 1) : B * continuationOp S p * B† = multinomialOp p := by
  have h1 : (gainOp S p)† * B† = 1 := adjoint_mul_adjoint_eq_one hB
  rw [continuationOp, ← mul_assoc, ← mul_assoc, hB, one_mul, mul_assoc, h1, mul_one]

section Stable

 
theorem nonempty_tangentIndex (E : Type u) [Fintype E] [Nontrivial E] :
    Nonempty (Fin (Fintype.card E - 1)) :=
  ⟨⟨0, by have := Fintype.one_lt_card (α := E); omega⟩⟩

variable [Nontrivial E] (hA : ∀ z : ℂ, IsTangentEigenvalue (S.kernel p) z → 1 / 2 < z.re)

include hA

 
theorem isUnit_gainOp : IsUnit (gainOp S p) := by
  obtain ⟨U, hU, hP⟩ := exists_tangentBasis E
  rw [← coordOp_gain S p hU hP]
  exact ((isUnit_iff_isUnit_det _).2 (det_ne_zero_of_gain_stable
    (spectrum_of_eigenvalue S p hU hP hA)).isUnit).map (coordOp hU hP)

 
theorem inner_continuationOp_pos {v : tangentSpace E} (hv : v ≠ 0) :
    0 < ⟪v, continuationOp S p v⟫ := by
  obtain ⟨B, hB⟩ := (isUnit_gainOp S p hA).exists_right_inv
  have h1 : ((gainOp S p)†) v ≠ 0 := by
    intro h
    refine hv ?_
    have h2 : B† * (gainOp S p)† = 1 := adjoint_mul_adjoint_eq_one hB
    calc v = (B† * (gainOp S p)†) v := by rw [h2]; rfl
      _ = 0 := by rw [mul_apply_eq_comp, h, map_zero]
  have h2 := inner_multinomialOp_pos p h1
  rwa [adjoint_inner_left] at h2

 
theorem existsUnique_solution : ∃! V : tangentSpace E →L[ℝ] tangentSpace E,
    (gainOp S p - (2 : ℝ)⁻¹ • 1) * V + V * ((gainOp S p)† - (2 : ℝ)⁻¹ • 1) =
      continuationOp S p := by
  obtain ⟨U, hU, hP⟩ := exists_tangentBasis E
  obtain ⟨V, hV, hVu⟩ := existsUnique_samplingCovariance S (spectrum_of_eigenvalue S p hU hP hA)
  refine ⟨coordOp hU hP V, ?_, fun W hW => ?_⟩
  · have h1 := (lyapunov_iff hU hP (tangentGain (S.kernel p) U) (tangentContinuationCovariance
      (p : EuclideanSpace ℝ E) (S.kernel p) U) (coordOp hU hP V)).2 <| by
        rw [StarAlgEquiv.symm_apply_apply]
        exact hV
    rwa [coordOp_gain, coordOp_continuation] at h1
  · rw [← hVu _ (coordinates_of_solution S p hU hP hW), StarAlgEquiv.apply_symm_apply]

variable {V : tangentSpace E →L[ℝ] tangentSpace E}
  (hV : (gainOp S p - (2 : ℝ)⁻¹ • 1) * V + V * ((gainOp S p)† - (2 : ℝ)⁻¹ • 1) =
    continuationOp S p)

include hV



theorem solution_integral : V = expIntegral (gainOp S p - (2 : ℝ)⁻¹ • 1) (continuationOp S p)
    ((gainOp S p)† - (2 : ℝ)⁻¹ • 1) := by
  obtain ⟨U, hU, hP⟩ := exists_tangentBasis E
  have h1 := lyapunov_solution_integral (spectrum_of_eigenvalue S p hU hP hA)
    (coordinates_of_solution S p hU hP hV)
  have h2 := congrArg (coordOp hU hP) h1
  have h3 : coordOp hU hP (tangentGain (S.kernel p) U *
      tangentCovariance (p : EuclideanSpace ℝ E) U * (tangentGain (S.kernel p) U)ᵀ) =
        continuationOp S p := coordOp_continuation S p hU hP
  rw [StarAlgEquiv.apply_symm_apply, starAlgEquiv_integral, coordOp_lyapunovShift,
    coordOp_transpose_lyapunovShift, coordOp_gain, h3] at h2
  exact h2




theorem excess_integral : V - multinomialOp p = expIntegral (gainOp S p - (2 : ℝ)⁻¹ • 1)
    ((gainOp S p - 1) * multinomialOp p * ((gainOp S p)† - 1))
      ((gainOp S p)† - (2 : ℝ)⁻¹ • 1) := by
  obtain ⟨U, hU, hP⟩ := exists_tangentBasis E
  have h1 := excessCovariance_integral_of_gain_stable (spectrum_of_eigenvalue S p hU hP hA)
    (coordinates_of_solution S p hU hP hV)
  have h2 := congrArg (coordOp hU hP) h1
  have h3 : coordOp hU hP (excessCovariance (tangentGain (S.kernel p) U)
      (tangentCovariance (p : EuclideanSpace ℝ E) U)) =
        (gainOp S p - 1) * multinomialOp p * ((gainOp S p)† - 1) := by
    rw [excessCovariance, map_mul, map_mul, map_sub, map_sub, map_one, coordOp_transpose,
      coordOp_gain, coordOp_multinomial]
  rw [map_sub, StarAlgEquiv.apply_symm_apply, coordOp_multinomial, starAlgEquiv_integral,
    coordOp_lyapunovShift, coordOp_transpose_lyapunovShift, coordOp_gain, h3] at h2
  exact h2

 
theorem covariance_order_tangent :
    continuationOp S p ≤ multinomialOp p ∧ multinomialOp p ≤ V ∧
      (V = continuationOp S p ↔ S.kernel p = 1) ∧ (V = multinomialOp p ↔ S.kernel p = 1) := by
  obtain ⟨U, hU, hP⟩ := exists_tangentBasis E
  have hm := nonempty_tangentIndex E
  have hK := S.rowStochastic p
  obtain ⟨hVS, hSG, h1, h2, h3⟩ := sampling_resampling_covariance_order_simplex p.2.1 p.2.2
    (fun i j => nonneg_of_mem_rowStochastic hK) (sum_row_of_mem_rowStochastic hK) (S.invariant p)
    hU hP (spectrum_of_eigenvalue S p hU hP hA) (coordinates_of_solution S p hU hP hV)
  have h4 : coordOp hU hP ((coordOp hU hP).symm V) = V := StarAlgEquiv.apply_symm_apply _ V
  rw [← coordOp_continuation S p hU hP, ← coordOp_multinomial p hU hP]
  refine ⟨(coordOp_le_iff hU hP).2 hSG, ?_, ?_, ?_⟩
  · conv_rhs => rw [← h4]
    exact (coordOp_le_iff hU hP).2 hVS
  · conv_lhs => rw [← h4]
    exact (coordOp hU hP).injective.eq_iff.trans (h1.trans (h2.trans h3))
  · conv_lhs => rw [← h4]
    exact (coordOp hU hP).injective.eq_iff.trans (h2.trans h3)

 
theorem inner_solution_pos {v : tangentSpace E} (hv : v ≠ 0) : 0 < ⟪v, V v⟫ := by
  have h1 := ContinuousLinearMap.le_def.1 (covariance_order_tangent S p hA hV).2.1
  have h2 := h1.inner_nonneg_right v
  rw [sub_apply, inner_sub_right] at h2
  linarith [inner_multinomialOp_pos p hv]

end Stable

end Operators

section Theorem

variable {E : Type u} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]
  (S : PersistentSmoother E) {a : ℝ} (ha : 0 < a) (q₀ p : openSimplex E)

 
noncomputable def samplingError (n : ℕ) (ω : ℕ → E) : tangentSpace E :=
  √n • ⟨(S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - p, sum_sub_openSimplex _ p⟩



noncomputable def continuationLaw (n : ℕ) (x : Fin n → E) : Measure (tangentSpace E) :=
  (continuation ((S.rule ha q₀).future n) x).map fun y =>
    √n • (tangentSpace E).orthogonalProjectionOnto
      (terminalVec (S.rule ha q₀) n x y - S.state ha q₀ n x)

 
theorem ae_coe_projection_terminalVec (n : ℕ) (x : Fin n → E) :
    ∀ᵐ y ∂(continuation ((S.rule ha q₀).future n) x),
      ((tangentSpace E).orthogonalProjectionOnto
        (terminalVec (S.rule ha q₀) n x y - S.state ha q₀ n x) : EuclideanSpace ℝ E) =
          terminalVec (S.rule ha q₀) n x y - S.state ha q₀ n x := by
  have : Nonempty E := nonempty_of_openSimplex q₀
  filter_upwards [ae_terminalVec (S.rule ha q₀) ha (1 : Matrix E E ℝ) n x] with y hy
  refine Submodule.starProjection_eq_self_iff.2 ?_
  rw [mem_tangentSpace]
  simp only [PiLp.sub_apply, Finset.sum_sub_distrib, hy.2.1, (S.state ha q₀ n x).2.2, sub_self]

section Coordinates

variable {m : Type*} [Fintype m] [DecidableEq m] [Nonempty E] {U : Matrix E m ℝ} (hU : Uᵀ * U = 1)
  (hP : U * Uᵀ = simplexProjector E)

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem samplingError_eq (n : ℕ) (ω : ℕ → E) : samplingError S ha q₀ p n ω =
    (tangentIso hU hP).symm (√n • tangentCoord U
      ((S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - p)) := by
  rw [LinearIsometryEquiv.map_smul]
  refine congrArg _ ((LinearIsometryEquiv.symm_apply_apply (tangentIso hU hP) _).symm.trans ?_)
  rfl

theorem continuationLaw_eq (n : ℕ) (x : Fin n → E) : continuationLaw S ha q₀ n x =
    ((continuation ((S.rule ha q₀).future n) x).map fun y =>
      √n • tangentCoord U (terminalVec (S.rule ha q₀) n x y - S.state ha q₀ n x)).map
        ((tangentIso hU hP).symm : EuclideanSpace ℝ m →L[ℝ] tangentSpace E) := by
  have h1 : Measurable fun y =>
      √n • tangentCoord U (terminalVec (S.rule ha q₀) n x y - S.state ha q₀ n x) :=
    ((tangentCoord U).continuous.measurable.comp
      ((measurable_terminalVec (S.rule ha q₀) n x).sub_const _)).const_smul (√(n : ℝ))
  rw [Measure.map_map (by fun_prop) h1, continuationLaw]
  refine congrArg (fun g => Measure.map g _) (funext fun y => ?_)
  change _ = (tangentIso hU hP).symm (√n • tangentCoord U _)
  rw [LinearIsometryEquiv.map_smul, ← tangentIso_orthogonalProjectionOnto hU hP,
    LinearIsometryEquiv.symm_apply_apply]

end Coordinates



theorem sampling_resampling_covariance [Nontrivial E] (hcont : ContinuousAt S.kernel p)
    (hA : ∀ z : ℂ, IsTangentEigenvalue (S.kernel p) z → 1 / 2 < z.re)
    (hq : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
      Tendsto (fun n => (S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E)) atTop (𝓝 p)) :
    ∃ V : tangentSpace E →L[ℝ] tangentSpace E,
      (∀ W : tangentSpace E →L[ℝ] tangentSpace E,
        (gainOp S p - (2 : ℝ)⁻¹ • 1) * W + W * ((gainOp S p)† - (2 : ℝ)⁻¹ • 1) =
          continuationOp S p ↔ W = V) ∧
      (∃ (N : Measure (tangentSpace E)) (_ : IsProbabilityMeasure N), IsCenteredGaussian N V ∧
        TendstoInDistribution (samplingError S ha q₀ p) atTop id
          (fun _ => Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)) N) ∧
      (∃ G : Measure (tangentSpace E), IsCenteredGaussian G (continuationOp S p) ∧
        ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => vecLaw (p : EuclideanSpace ℝ E)),
          Tendsto (fun n => wassersteinTwo (continuationLaw S ha q₀ n (samplePrefix n ω)) G)
            atTop (𝓝 0)) ∧
      continuationOp S p ≤ multinomialOp p ∧ multinomialOp p ≤ V ∧
      (V = continuationOp S p ↔ S.kernel p = 1) ∧ (V = multinomialOp p ↔ S.kernel p = 1) := by
  have hm := nonempty_tangentIndex E
  obtain ⟨U, hU, hP⟩ := exists_tangentBasis E
  have hA' := spectrum_of_eigenvalue S p hU hP hA
  obtain ⟨V, hV, hVu⟩ := existsUnique_solution S p hA
  have hV' := coordinates_of_solution S p hU hP hV
  have hVeq : coordOp hU hP ((coordOp hU hP).symm V) = V := StarAlgEquiv.apply_symm_apply _ V
  have hcov := coordOp_continuation S p hU hP
  obtain ⟨hSG, hVS, h1, h2⟩ := covariance_order_tangent S p hA hV
  have hVpos : ((coordOp hU hP).symm V).PosSemidef := by
    refine (isPositive_coordOp_iff hU hP).1 ?_
    rw [hVeq]
    refine ContinuousLinearMap.nonneg_iff_isPositive.1 (le_trans ?_ hVS)
    rw [← coordOp_multinomial p hU hP]
    exact ContinuousLinearMap.nonneg_iff_isPositive.2 ((isPositive_coordOp_iff hU hP).2
      (tangentCovariance_posDef_openSimplex p hU hP).posSemidef)
  have hG := (continuation_order S hU hP hA' hV').1.posSemidef
  have hN := isCenteredGaussian_map hU hP hVpos
  rw [hVeq] at hN
  refine ⟨V, fun W => ⟨fun h => hVu W h, fun h => h ▸ hV⟩,
    ⟨_, hN.isGaussian.toIsProbabilityMeasure, hN, ?_⟩,
    ⟨_, hcov ▸ isCenteredGaussian_map hU hP hG, ?_⟩, hSG, hVS, h1, h2⟩
  · have h4 := (tendstoInDistribution_sampling S ha q₀ p hcont hU hP hA' hV' hq).continuous_comp
      (tangentIso hU hP).symm.continuous
    have h5 : (fun n : ℕ => (tangentIso hU hP).symm ∘ fun ω : ℕ → E => √n • tangentCoord U
        ((S.state ha q₀ n (samplePrefix n ω) : EuclideanSpace ℝ E) - p)) =
          samplingError S ha q₀ p :=
      funext fun n => funext fun ω => (samplingError_eq S ha q₀ p hU hP n ω).symm
    rw [h5] at h4
    refine ⟨h4.forall_aemeasurable, aemeasurable_id, ?_⟩
    have h6 := h4.tendsto
    simp only [Function.comp_id] at h6
    simp only [Measure.map_id]
    exact h6
  · filter_upwards [conditional_continuation_limit S ha q₀ hcont hP hq] with ω hω
    have h4 := tendsto_wassersteinTwo_clm
      ((tangentIso hU hP).symm : EuclideanSpace ℝ _ →L[ℝ] tangentSpace E) hω
    refine h4.congr fun n => ?_
    rw [continuationLaw_eq S ha q₀ hU hP]
    rfl

end Theorem

end CovarianceLoss.PersistentCoverage
