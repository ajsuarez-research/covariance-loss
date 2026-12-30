import CovarianceLoss.CollapseRate.OneStep
import CovarianceLoss.CollapseRate.WeightForms










namespace CovarianceLoss.CollapseRate

open MeasureTheory Filter Matrix CovarianceLoss.CovarianceOrder CovarianceLoss.GaussianInterval
  CovarianceLoss.SpectralCollapse CovarianceLoss.ExternalLimit CovarianceLoss.LocalizedSampling
open scoped RealInnerProductSpace Topology

section Forms

variable {m : Type*} [Fintype m] [DecidableEq m]

 
noncomputable def weight (W : Matrix m m ℝ) (s N : ℝ) (θ : EuclideanSpace ℝ m) : ℝ :=
  Real.exp (-(s / 2) * (N * ⟪θ, toEuclideanCLM (n := m) (𝕜 := ℝ) W θ⟫))

theorem toEuclideanCLM_mul_apply (A B : Matrix m m ℝ) (x : EuclideanSpace ℝ m) :
    toEuclideanCLM (n := m) (𝕜 := ℝ) (A * B) x =
      toEuclideanCLM (n := m) (𝕜 := ℝ) A (toEuclideanCLM (n := m) (𝕜 := ℝ) B x) := by
  rw [map_mul]
  rfl

theorem toEuclideanCLM_sub_apply (A B : Matrix m m ℝ) (x : EuclideanSpace ℝ m) :
    toEuclideanCLM (n := m) (𝕜 := ℝ) (A - B) x =
      toEuclideanCLM (n := m) (𝕜 := ℝ) A x - toEuclideanCLM (n := m) (𝕜 := ℝ) B x := by
  rw [map_sub]
  rfl

theorem inner_toEuclideanCLM_transpose (B : Matrix m m ℝ) (x y : EuclideanSpace ℝ m) :
    ⟪x, toEuclideanCLM (n := m) (𝕜 := ℝ) Bᵀ y⟫ = ⟪toEuclideanCLM (n := m) (𝕜 := ℝ) B x, y⟫ := by
  rw [toEuclideanCLM_transpose]
  exact ContinuousLinearMap.adjoint_inner_right _ x y

 
theorem weight_identity {A W Γ : Matrix m m ℝ} (hW : W.PosDef)
    (h : W * Γ * W = W - W * A - Aᵀ * W) (x : EuclideanSpace ℝ m) :
    ⟪x, toEuclideanCLM (n := m) (𝕜 := ℝ) W x⟫ -
      2 * ⟪toEuclideanCLM (n := m) (𝕜 := ℝ) W x, toEuclideanCLM (n := m) (𝕜 := ℝ) A x⟫ =
      ⟪toEuclideanCLM (n := m) (𝕜 := ℝ) W x, toEuclideanCLM (n := m) (𝕜 := ℝ) Γ
        (toEuclideanCLM (n := m) (𝕜 := ℝ) W x)⟫ := by
  rw [inner_symm_of_posDef hW x (toEuclideanCLM (n := m) (𝕜 := ℝ) Γ
    (toEuclideanCLM (n := m) (𝕜 := ℝ) W x)), ← toEuclideanCLM_mul_apply,
    ← toEuclideanCLM_mul_apply, h, toEuclideanCLM_sub_apply,
    toEuclideanCLM_sub_apply, inner_sub_right, inner_sub_right, toEuclideanCLM_mul_apply W A,
    toEuclideanCLM_mul_apply Aᵀ W, inner_toEuclideanCLM_transpose,
    ← inner_symm_of_posDef hW x (toEuclideanCLM (n := m) (𝕜 := ℝ) A x),
    real_inner_comm (toEuclideanCLM (n := m) (𝕜 := ℝ) W x)
      (toEuclideanCLM (n := m) (𝕜 := ℝ) A x)]
  ring

end Forms

 
theorem far_weight_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H →L[ℝ] H}
    {c M δ s N : ℝ} {θ v : H} (hc : ∀ x, c * ‖x‖ ^ 2 ≤ ⟪x, T x⟫) (hc0 : 0 < c) (hs : 0 < s)
    (hδ : 0 < δ) (hθ : δ < ‖θ‖) (hv : ‖v‖ ≤ 4 * M) (hN : 0 < N) (h8 : 8 * M ≤ δ * N) :
    Real.exp (-(s / 2) * (N * ⟪θ + N⁻¹ • v, T (θ + N⁻¹ • v)⟫)) ≤
      Real.exp (-(s * c * δ ^ 2 / 8) * N) := by
  have h1 : δ / 2 ≤ ‖θ + N⁻¹ • v‖ := by
    have h2 : ‖N⁻¹ • v‖ ≤ δ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hN).le, inv_mul_le_iff₀ hN]
      linarith
    have h3 := norm_sub_norm_le θ (-(N⁻¹ • v))
    rw [norm_neg, sub_neg_eq_add] at h3
    linarith
  have h4 : (δ / 2) ^ 2 ≤ ‖θ + N⁻¹ • v‖ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h6 := (mul_le_mul_of_nonneg_left h4 hc0.le).trans (hc (θ + N⁻¹ • v))
  have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6 hN.le) (half_pos hs).le
  refine Real.exp_le_exp.2 ?_
  calc -(s / 2) * (N * ⟪θ + N⁻¹ • v, T (θ + N⁻¹ • v)⟫)
      = -(s / 2 * (N * ⟪θ + N⁻¹ • v, T (θ + N⁻¹ • v)⟫)) := by ring
    _ ≤ -(s / 2 * (N * (c * (δ / 2) ^ 2))) := neg_le_neg h7
    _ = -(s * c * δ ^ 2 / 8) * N := by ring

section Paper

variable {E : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]
  {m : Type*} [Fintype m] [DecidableEq m] {a : ℝ} {U : Matrix E m ℝ} (S : PersistentSmoother E)
  {p : openSimplex E}

 
noncomputable def drift (U : Matrix E m ℝ) (S : PersistentSmoother E) (q : openSimplex E) :
    EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m :=
  toEuclideanCLM (n := m) (𝕜 := ℝ) (tangentGain (S.kernel q) U)

 
noncomputable def nextState (U : Matrix E m ℝ) (S : PersistentSmoother E) (p q : openSimplex E)
    (N : ℝ) (y : E) : EuclideanSpace ℝ m :=
  tangentCoord U ((q : EuclideanSpace ℝ E) - p) + N⁻¹ • (drift U S q (noise U p y) -
    drift U S q (tangentCoord U ((q : EuclideanSpace ℝ E) - p)))

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem exists_drift_near (hcont : ContinuousAt S.kernel p) {d : ℝ} (hd : 0 < d) :
    ∃ δ, 0 < δ ∧ ∀ q : openSimplex E, ‖(q : EuclideanSpace ℝ E) - p‖ ≤ δ →
      ‖drift U S q - drift U S p‖ ≤ d := by
  have h1 : Continuous (toEuclideanCLM (n := m) (𝕜 := ℝ)) :=
    (toEuclideanCLM (n := m) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have h2 : Continuous fun M : Matrix E E ℝ => tangentGain M U := by
    unfold tangentGain
    fun_prop
  have h3 : ContinuousAt (fun q => drift U S q) p :=
    ContinuousAt.comp (f := S.kernel) (x := p) (h1.comp h2).continuousAt hcont
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 h3 d hd
  refine ⟨δ / 2, by positivity, fun q hq => ?_⟩
  have h4 := h (x := q) (by
    rw [Subtype.dist_eq, dist_eq_norm]
    linarith)
  rw [dist_eq_norm] at h4
  exact h4.le

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
 
theorem posDef_innovation (p : openSimplex E) (hU : Uᵀ * U = 1)
    (hP : U * Uᵀ = simplexProjector E) (h0 : (tangentGain (S.kernel p) U).det ≠ 0) :
    (Uᵀ * (S.kernel p)ᵀ * probabilityCovariance (p : EuclideanSpace ℝ E) *
      S.kernel p * U).PosDef := by
  have h := (tangentCovariance_posDef_openSimplex p hU hP).mul_mul_conjTranspose_same
    (B := tangentGain (S.kernel p) U)
    (vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h0)))
  rw [conjTranspose_eq_transpose_of_trivial] at h
  rw [← tangentContinuationCovariance_eq p _ hP]
  exact h

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem norm_drift_sub_le {M : ℝ} (hP : U * Uᵀ = simplexProjector E) {q : openSimplex E}
    (hM : ‖drift U S q‖ ≤ M) (y : E) :
    ‖drift U S q (noise U p y) - drift U S q (tangentCoord U ((q : EuclideanSpace ℝ E) - p))‖ ≤
      4 * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have h1 : ‖tangentCoord U ((q : EuclideanSpace ℝ E) - p)‖ ≤ 2 := by
    rw [norm_tangentCoord hP (sum_sub_openSimplex q p)]
    linarith [norm_sub_le (q : EuclideanSpace ℝ E) p, norm_openSimplex_le_one q,
      norm_openSimplex_le_one p]
  have h2 := (drift U S q).le_of_opNorm_le_of_le hM (norm_noise_le hP p y)
  have h3 := (drift U S q).le_of_opNorm_le_of_le hM h1
  linarith [norm_sub_le (drift U S q (noise U p y))
    (drift U S q (tangentCoord U ((q : EuclideanSpace ℝ E) - p)))]

end Paper

end CovarianceLoss.CollapseRate
