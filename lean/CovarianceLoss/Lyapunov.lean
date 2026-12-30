import CovarianceLoss.CovarianceOrder
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Star.Real
import Mathlib.Algebra.Order.Star.Real

namespace CovarianceLoss.CovarianceOrder

open Matrix Filter
open scoped Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

set_option maxHeartbeats 800000 in
theorem discrete_lyapunov_posSemidef {C X Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (hC : Tendsto (fun k : ℕ => C ^ k) atTop (𝓝 0))
    (hX : X - C * X * Cᵀ = Q) : X.PosSemidef := by
  have hCt : Tendsto (fun k : ℕ => Cᵀ ^ k) atTop (𝓝 0) := by
    have h := (continuous_id.matrix_transpose.tendsto (0 : Matrix n n ℝ)).comp hC
    simpa [Function.comp_def] using h
  have hboundary : Tendsto (fun k : ℕ => C ^ k * X * Cᵀ ^ k) atTop (𝓝 0) := by
    simpa using (hC.mul_const X).mul hCt
  have hterm (k : ℕ) : C ^ k * Q * Cᵀ ^ k =
      C ^ k * X * Cᵀ ^ k - C ^ (k + 1) * X * Cᵀ ^ (k + 1) := by
    rw [← hX, pow_succ C k, pow_succ' Cᵀ k]
    noncomm_ring
  have htelescope (N : ℕ) : (∑ k ∈ Finset.range N, C ^ k * Q * Cᵀ ^ k) =
      X - C ^ N * X * Cᵀ ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hterm]
      abel
  have hlim : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, C ^ k * Q * Cᵀ ^ k)
      atTop (𝓝 (X - 0)) := by
    simp_rw [htelescope]
    exact tendsto_const_nhds.sub hboundary
  have hfinite (N : ℕ) : (∑ k ∈ Finset.range N, C ^ k * Q * Cᵀ ^ k).PosSemidef := by
    apply Matrix.posSemidef_sum
    intro k hk
    have h := hQ.mul_mul_conjTranspose_same (C ^ k)
    simpa [Matrix.conjTranspose, map_star_real, Matrix.transpose_pow] using h
  have hclosed := isClosed_setOfPred_posSemidef.mem_of_tendsto hlim
    (Filter.Eventually.of_forall hfinite)
  simpa using hclosed

theorem cayley_lyapunov_gap {B R X Q : Matrix n n ℝ}
    (hRr : (B + 1) * R = 1) (hRl : R * (B + 1) = 1)
    (hX : B * X + X * Bᵀ = Q) :
    X - (B - 1) * R * X * ((B - 1) * R)ᵀ = 2 * R * Q * Rᵀ := by
  have hC : (B - 1) * R = 1 - 2 * R := by
    calc
      (B - 1) * R = (B + 1) * R - 2 * R := by noncomm_ring
      _ = 1 - 2 * R := by rw [hRr]
  have hRrt : Rᵀ * (Bᵀ + 1) = 1 := by
    have h := congrArg Matrix.transpose hRr
    simpa [Matrix.transpose_mul] using h
  have hRlt : (Bᵀ + 1) * Rᵀ = 1 := by
    have h := congrArg Matrix.transpose hRl
    simpa [Matrix.transpose_mul] using h
  have hCt : ((B - 1) * R)ᵀ = 1 - 2 * Rᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one]
    calc
      Rᵀ * (Bᵀ - 1) = Rᵀ * (Bᵀ + 1) - 2 * Rᵀ := by noncomm_ring
      _ = 1 - 2 * Rᵀ := by rw [hRrt]
  have hRB : R * B = 1 - R := by
    calc
      R * B = R * (B + 1) - R := by noncomm_ring
      _ = 1 - R := by rw [hRl]
  have hBRt : Bᵀ * Rᵀ = 1 - Rᵀ := by
    calc
      Bᵀ * Rᵀ = (Bᵀ + 1) * Rᵀ - Rᵀ := by noncomm_ring
      _ = 1 - Rᵀ := by rw [hRlt]
  have hLyap : 2 * R * (B * X + X * Bᵀ) * Rᵀ =
      2 * R * X + 2 * X * Rᵀ - 4 * R * X * Rᵀ := by
    calc
      2 * R * (B * X + X * Bᵀ) * Rᵀ =
          2 * (R * B) * X * Rᵀ + 2 * R * X * (Bᵀ * Rᵀ) := by noncomm_ring
      _ = 2 * (1 - R) * X * Rᵀ + 2 * R * X * (1 - Rᵀ) := by rw [hRB, hBRt]
      _ = 2 * R * X + 2 * X * Rᵀ - 4 * R * X * Rᵀ := by noncomm_ring
  calc
    X - (B - 1) * R * X * ((B - 1) * R)ᵀ =
        X - (1 - 2 * R) * X * (1 - 2 * Rᵀ) := by rw [hCt, hC]
    _ = 2 * R * X + 2 * X * Rᵀ - 4 * R * X * Rᵀ := by noncomm_ring
    _ = 2 * R * (B * X + X * Bᵀ) * Rᵀ := hLyap.symm
    _ = 2 * R * Q * Rᵀ := by rw [hX]

theorem continuous_lyapunov_posSemidef_of_cayley {B R X Q : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hRr : (B + 1) * R = 1) (hRl : R * (B + 1) = 1)
    (hC : Tendsto (fun k : ℕ => ((B - 1) * R) ^ k) atTop (𝓝 0))
    (hX : B * X + X * Bᵀ = Q) : X.PosSemidef := by
  have hRQR : (R * Q * Rᵀ).PosSemidef := by
    have h := hQ.mul_mul_conjTranspose_same R
    simpa [Matrix.conjTranspose, map_star_real] using h
  have hQ' : (2 * R * Q * Rᵀ).PosSemidef := by
    have heq : (2 : Matrix n n ℝ) * R * Q * Rᵀ = R * Q * Rᵀ + R * Q * Rᵀ := by
      noncomm_ring
    rw [heq]
    exact hRQR.add hRQR
  exact discrete_lyapunov_posSemidef hQ' hC (cayley_lyapunov_gap hRr hRl hX)

end CovarianceLoss.CovarianceOrder
