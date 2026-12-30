import CovarianceLoss.CollapseRate.Weight
import CovarianceLoss.LocalizedSampling.PathMoments








namespace CovarianceLoss.CollapseRate

open MeasureTheory Matrix CovarianceLoss.CovarianceOrder CovarianceLoss.GaussianInterval
  CovarianceLoss.SpectralCollapse CovarianceLoss.ExternalLimit CovarianceLoss.LocalizedSampling
open scoped RealInnerProductSpace

section Forms

variable {m : Type*} [Fintype m] [DecidableEq m]

 
theorem exists_pos_le_inner {W : Matrix m m ℝ} (hW : W.PosDef) :
    ∃ c, 0 < c ∧ ∀ x : EuclideanSpace ℝ m,
      c * ‖x‖ ^ 2 ≤ ⟪x, toEuclideanCLM (n := m) (𝕜 := ℝ) W x⟫ := by
  set T := toEuclideanCLM (n := m) (𝕜 := ℝ) W with hT
  have hpos (x : EuclideanSpace ℝ m) (hx : x ≠ 0) : 0 < ⟪x, T x⟫ := by
    have h := hW.dotProduct_mulVec_pos (x := x.ofLp) (fun h => hx (by ext i; exact congrFun h i))
    rw [hT, inner_toEuclideanCLM]
    simpa using h
  rcases isEmpty_or_nonempty (Metric.sphere (0 : EuclideanSpace ℝ m) 1) with he | hne
  · refine ⟨1, one_pos, fun x => ?_⟩
    have hx : x = 0 := by
      by_contra hx
      exact he.elim ⟨‖x‖⁻¹ • x, by simp [norm_smul, hx]⟩
    simp [hx]
  · obtain ⟨⟨x₀, hx₀⟩⟩ := hne
    obtain ⟨y, hy, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ m) 1).exists_isMinOn ⟨x₀, hx₀⟩
      (f := fun x => ⟪x, T x⟫) (by fun_prop)
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hy
    refine ⟨⟪y, T y⟫, hpos y hy0, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    have h := isMinOn_iff.1 hmin (‖x‖⁻¹ • x) (by simp [norm_smul, hx])
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right] at h
    calc ⟪y, T y⟫ * ‖x‖ ^ 2 ≤ ‖x‖⁻¹ * (‖x‖⁻¹ * ⟪x, T x⟫) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = ⟪x, T x⟫ := by field_simp

 
theorem inner_symm_of_posDef {W : Matrix m m ℝ} (hW : W.PosDef) (x y : EuclideanSpace ℝ m) :
    ⟪toEuclideanCLM (n := m) (𝕜 := ℝ) W x, y⟫ = ⟪x, toEuclideanCLM (n := m) (𝕜 := ℝ) W y⟫ := by
  have h : Wᵀ = W := by
    have h1 := hW.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h1
  have h2 := toEuclideanCLM_transpose W
  rw [h] at h2
  nth_rw 1 [h2]
  exact ContinuousLinearMap.adjoint_inner_left _ y x

end Forms

section Paper

variable {E : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E]
  {m : Type*} [Fintype m] [DecidableEq m] {U : Matrix E m ℝ}

 
noncomputable def noise (U : Matrix E m ℝ) (p : openSimplex E) (y : E) : EuclideanSpace ℝ m :=
  tangentCoord U (EuclideanSpace.single y (1 : ℝ) - (p : EuclideanSpace ℝ E))

omit [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq m] in
theorem norm_noise_le (hP : U * Uᵀ = simplexProjector E) (p : openSimplex E) (y : E) :
    ‖noise U p y‖ ≤ 2 := by
  rw [noise, norm_tangentCoord hP (sum_single_sub_openSimplex y p)]
  exact norm_single_sub_openSimplex_le y p

omit [DecidableEq m] in
theorem integral_inner_noise (p : openSimplex E) (x : EuclideanSpace ℝ m) :
    ∫ y, ⟪x, noise U p y⟫ ∂(vecLaw (p : EuclideanSpace ℝ E)) = 0 := by
  have h := ((innerSL ℝ x).comp (tangentCoord U)).integral_comp_comm
    (μ := vecLaw (p : EuclideanSpace ℝ E))
    (φ := fun y => EuclideanSpace.single y (1 : ℝ) - (p : EuclideanSpace ℝ E)) Integrable.of_finite
  rw [integral_single_sub, map_zero] at h
  exact h

 
theorem integral_innovation_form (S : PersistentSmoother E) (hU : Uᵀ * U = 1)
    (hP : U * Uᵀ = simplexProjector E) (p q : openSimplex E) (W : Matrix m m ℝ) :
    ∫ y, ⟪innovation U S p q y, toEuclideanCLM (n := m) (𝕜 := ℝ) W (innovation U S p q y)⟫
      ∂(vecLaw (p : EuclideanSpace ℝ E)) =
      (W * (Uᵀ * (S.kernel q)ᵀ * probabilityCovariance (p : EuclideanSpace ℝ E) *
        S.kernel q * U)).trace := by
  have h1 (y : E) : ⟪innovation U S p q y,
      toEuclideanCLM (n := m) (𝕜 := ℝ) W (innovation U S p q y)⟫ =
        ∑ i, ∑ j, W i j * (innovation U S p q y j * innovation U S p q y i) := by
    rw [inner_toEuclideanCLM]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [h1]
  rw [integral_finsetSum _ fun i _ => Integrable.of_finite]
  simp only [trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => Integrable.of_finite]
  refine Eq.trans ?_ (Matrix.mul_apply (M := W)).symm
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_innovation_mul S hU hP p q j i]

end Paper

end CovarianceLoss.CollapseRate
