import CovarianceLoss.FabianLimit.PowerRecursion
import CovarianceLoss.LocalizedSampling.FabianHypotheses












namespace CovarianceLoss.FabianLimit

open Matrix
open CovarianceLoss.LocalizedSampling CovarianceLoss.CovarianceOrder
open scoped RealInnerProductSpace

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]



theorem nonneg_of_lyapunov {B M S : H →L[ℝ] H} {b : ℝ} (hb : 0 < b)
    (hB : ∀ x, b * ‖x‖ ^ 2 ≤ ⟪x, B x⟫) (hM : ∀ x y, ⟪M x, y⟫ = ⟪x, M y⟫)
    (hS : ∀ v, 0 ≤ ⟪v, S v⟫)
    (hlyap : ∀ v, ⟪v, M (ContinuousLinearMap.adjoint B v)⟫ +
      ⟪ContinuousLinearMap.adjoint B v, M v⟫ = ⟪v, S v⟫) (v : H) : 0 ≤ ⟪v, M v⟫ := by
  have hT : (M : H →ₗ[ℝ] H).IsSymmetric := hM
  set e := hT.eigenvectorBasis rfl
  have he (i) : M (e i) = hT.eigenvalues rfl i • e i := hT.apply_eigenvectorBasis rfl i
  have hl (i) : 0 ≤ hT.eigenvalues rfl i := by
    have h1 := hlyap (e i)
    rw [← hM, he, real_inner_smul_left, real_inner_smul_right,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
      real_inner_comm (e i) (B (e i)), ← two_mul, ← mul_assoc] at h1
    have h2 := hB (e i)
    rw [e.orthonormal.1 i, one_pow, mul_one] at h2
    have h3 := hS (e i)
    rw [← h1] at h3
    by_contra hneg
    have h4 : 0 < -hT.eigenvalues rfl i := by linarith [not_le.mp hneg]
    nlinarith [mul_pos h4 (hb.trans_le h2)]
  rw [← e.sum_inner_mul_inner v (M v)]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [← hM, he, real_inner_smul_left, real_inner_comm (e i) v]
  have h4 := mul_nonneg (hl i) (mul_self_nonneg ⟪e i, v⟫)
  linarith

end Hilbert

variable {m : Type*} [Fintype m] [DecidableEq m]

 
noncomputable def fabianCovariance (c : ℝ) (S P : Matrix m m ℝ) (d : m → ℝ) : Matrix m m ℝ :=
  P * Matrix.of (fun i j => (Pᵀ * S * P) i j / (d i + d j - c)) * Pᵀ

omit [DecidableEq m] in
theorem fabianCovariance_transpose {S : Matrix m m ℝ} (hS : Sᵀ = S) (c : ℝ) (P : Matrix m m ℝ)
    (d : m → ℝ) : (fabianCovariance c S P d)ᵀ = fabianCovariance c S P d := by
  have h1 : (Pᵀ * S * P)ᵀ = Pᵀ * S * P := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hS, Matrix.mul_assoc]
  have h2 : (Matrix.of fun i j => (Pᵀ * S * P) i j / (d i + d j - c))ᵀ =
      Matrix.of fun i j => (Pᵀ * S * P) i j / (d i + d j - c) := by
    ext i j
    rw [transpose_apply, Matrix.of_apply, Matrix.of_apply, ← transpose_apply (Pᵀ * S * P), h1,
      add_comm (d j)]
  rw [fabianCovariance, transpose_mul, transpose_mul, transpose_transpose, h2, ← Matrix.mul_assoc]

 
theorem diagonal_shift {Γ P : Matrix m m ℝ} {d : m → ℝ} (hP : Pᵀ * P = 1)
    (hd : Pᵀ * Γ * P = Matrix.diagonal d) (s : ℝ) :
    Pᵀ * (Γ - s • (1 : Matrix m m ℝ)) * P = Matrix.diagonal fun i => d i - s := by
  rw [Matrix.mul_sub, Matrix.sub_mul, hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hP,
    smul_one_eq_diagonal, diagonal_sub]

 
theorem fabianCovariance_lyapunov {Γ P : Matrix m m ℝ} {d : m → ℝ} {c : ℝ} (S : Matrix m m ℝ)
    (hP : Pᵀ * P = 1) (hd : Pᵀ * Γ * P = Matrix.diagonal d) (hgap : ∀ i, c < 2 * d i) :
    (Γ - (c / 2) • (1 : Matrix m m ℝ)) * fabianCovariance c S P d +
      fabianCovariance c S P d * (Γ - (c / 2) • (1 : Matrix m m ℝ))ᵀ = S := by
  set A : Matrix m m ℝ := Γ - ((c - 1) / 2) • 1 with hA
  set d' : m → ℝ := fun i => d i - (c - 1) / 2 with hd'
  have h1 : Pᵀ * A * P = Matrix.diagonal d' := diagonal_shift hP hd _
  have h2 (i : m) : 1 < 2 * d' i := by
    have := hgap i
    simp only [hd']
    linarith
  have h3 := fabian_covariance (Γ := S) hP h1 h2
  have h4 : lyapunovShift A = Γ - (c / 2) • 1 := by
    rw [lyapunovShift, hA, sub_sub, ← add_smul]
    congr 2
    ring
  have h5 : P * Matrix.of (fun i j => (Pᵀ * S * P) i j / (d' i + d' j - 1)) * Pᵀ =
      fabianCovariance c S P d := by
    rw [fabianCovariance]
    congr 3
    funext i j
    congr 1
    simp only [hd']
    ring
  rwa [h4, h5] at h3

 
theorem coercive_of_diagonalization {Γ P : Matrix m m ℝ} {d : m → ℝ} {c : ℝ} (hP : Pᵀ * P = 1)
    (hd : Pᵀ * Γ * P = Matrix.diagonal d) (hgap : ∀ i, c < 2 * d i) :
    ∃ b > 0, ∀ x : EuclideanSpace ℝ m,
      (b + c / 2) * ‖x‖ ^ 2 ≤ ⟪x, toEuclideanCLM (n := m) (𝕜 := ℝ) Γ x⟫ := by
  obtain ⟨b, hb, hbd⟩ : ∃ b > 0, ∀ i, b + c / 2 < d i := by
    rcases isEmpty_or_nonempty m with hm | hm
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
      refine ⟨(d i₀ - c / 2) / 2, by linarith [hgap i₀], fun i => ?_⟩
      linarith [hgap i₀, hi₀ i (Finset.mem_univ i)]
  refine ⟨b, hb, fun x => ?_⟩
  have h2 := (posDef_of_diagonalization hP (diagonal_shift hP hd (b + c / 2)) fun i => by
    linarith [hbd i]).posSemidef
  have h3 := h2.dotProduct_mulVec_nonneg x.ofLp
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul, ← inner_toEuclideanCLM] at h3
  have h4 : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [h4] at h3
  linarith

end CovarianceLoss.FabianLimit
