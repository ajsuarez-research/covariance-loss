import Mathlib.LinearAlgebra.Matrix.Gershgorin
import CovarianceLoss.PersistentCoverage.SymmetricProposal















namespace CovarianceLoss.PersistentCoverage

open Finset Matrix CovarianceLoss.GaussianInterval
open CovarianceLoss.GaussianInterval.PersistentSmoother

universe u

variable {E : Type u} [Fintype E] [DecidableEq E]




theorem eigenvalue_symmetrized_ge {K : Matrix E E ℝ} {ρ μ : ℝ} (h0 : ∀ i j, i ≠ j → 0 ≤ K i j)
    (hsum : ∀ i, ∑ j, K i j = 1) (hrow : ∀ i, ∑ j ∈ univ.erase i, K i j ≤ ρ)
    (hcol : ∀ j, ∑ i ∈ univ.erase j, K i j ≤ ρ)
    (hμ : Module.End.HasEigenvalue (K + Kᵀ).mulVecLin μ) : 2 * (1 - 2 * ρ) ≤ μ := by
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hμ
  have h1 : ∑ j ∈ univ.erase k, ‖(K + Kᵀ) k j‖ =
      ∑ j ∈ univ.erase k, K k j + ∑ j ∈ univ.erase k, K j k := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have h2 := (ne_of_mem_erase hj).symm
    rw [Matrix.add_apply, transpose_apply,
      Real.norm_of_nonneg (add_nonneg (h0 k j h2) (h0 j k h2.symm))]
  have h3 : K k k = 1 - ∑ j ∈ univ.erase k, K k j := by
    rw [← hsum k, ← add_sum_erase univ _ (mem_univ k)]
    ring
  rw [Metric.mem_closedBall, Real.dist_eq, h1, Matrix.add_apply, transpose_apply, h3] at hk
  have h4 := (abs_le.1 hk).1
  linarith [hrow k, hcol k]



theorem quadraticForm_ge_of_gershgorin {K : Matrix E E ℝ} {ρ : ℝ}
    (h0 : ∀ i j, i ≠ j → 0 ≤ K i j) (hsum : ∀ i, ∑ j, K i j = 1)
    (hrow : ∀ i, ∑ j ∈ univ.erase i, K i j ≤ ρ) (hcol : ∀ j, ∑ i ∈ univ.erase j, K i j ≤ ρ)
    (v : E → ℝ) : 2 * (1 - 2 * ρ) * ∑ i, v i ^ 2 ≤ v ⬝ᵥ ((K + Kᵀ) *ᵥ v) := by
  set c := 2 * (1 - 2 * ρ) with hc
  have hN : (K + Kᵀ - c • (1 : Matrix E E ℝ)).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_add,
      transpose_transpose, transpose_smul, transpose_one, add_comm Kᵀ]
  have hpos : (K + Kᵀ - c • (1 : Matrix E E ℝ)).PosSemidef := by
    rw [hN.posSemidef_iff_eigenvalues_nonneg]
    intro j
    have h1 := hN.mulVec_eigenvectorBasis j
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_iff_eq_add, ← add_smul] at h1
    have h2 : Module.End.HasEigenvalue (K + Kᵀ).mulVecLin (hN.eigenvalues j + c) := by
      refine Module.End.hasEigenvalue_of_hasEigenvector
        (x := (hN.eigenvectorBasis j).ofLp) ⟨Module.End.mem_eigenspace_iff.2 h1, fun h3 => ?_⟩
      have h4 : hN.eigenvectorBasis j = 0 := by
        ext i
        exact congrFun h3 i
      have h5 := hN.eigenvectorBasis.orthonormal.1 j
      rw [h4, norm_zero] at h5
      exact zero_ne_one h5
    have h6 := eigenvalue_symmetrized_ge h0 hsum hrow hcol h2
    simp only [Pi.zero_apply]
    linarith
  have h7 := hpos.dotProduct_mulVec_nonneg v
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul, sub_nonneg] at h7
  refine le_trans (le_of_eq ?_) h7
  congr 1
  exact sum_congr rfl fun i _ => sq (v i)

 
theorem isTangentCoercive_metropolis_of_gershgorin {H : Matrix E E ℝ}
    (hH : H ∈ Matrix.rowStochastic ℝ E) (hsymm : Hᵀ = H) :
    IsTangentCoercive (metropolis H hH hsymm) (1 - 2 * maxOffDiagonal H) := by
  intro q v _
  have h1 := quadraticForm_ge_of_gershgorin (K := metropolisMatrix H (q : EuclideanSpace ℝ E))
    (fun i j hij => by
      rw [metropolisMatrix_of_ne H _ hij]
      exact accepted_nonneg (fun i j => nonneg_of_mem_rowStochastic hH) q i j)
    (sum_metropolisMatrix H _) (offDiagonal_row_le hH q) (offDiagonal_col_le hH hsymm q) v.ofLp
  rw [EuclideanSpace.norm_sq_eq]
  simpa only [Real.norm_eq_abs, sq_abs, kernel_metropolis] using h1

end CovarianceLoss.PersistentCoverage
