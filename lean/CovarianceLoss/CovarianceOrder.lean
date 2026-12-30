import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.NoncommRing

namespace CovarianceLoss.CovarianceOrder

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def lyapunovShift (A : Matrix n n ℝ) : Matrix n n ℝ :=
  A - (2 : ℝ)⁻¹ • 1

def excessCovariance (A S : Matrix n n ℝ) : Matrix n n ℝ :=
  (A - 1) * S * (Aᵀ - 1)

theorem map_star_real {m n : Type*} (M : Matrix m n ℝ) : M.map star = M := by
  ext i j
  simp

theorem lyapunovShift_mul_add_mul_transpose (A M : Matrix n n ℝ) :
    lyapunovShift A * M + M * (lyapunovShift A)ᵀ = A * M + M * Aᵀ - M := by
  simp only [lyapunovShift, sub_mul, mul_sub, transpose_sub, transpose_smul, transpose_one,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

theorem centered_excess_identity (A S V : Matrix n n ℝ)
    (hV : A * V + V * Aᵀ - V = A * S * Aᵀ) :
    A * (V - S) + (V - S) * Aᵀ - (V - S) = excessCovariance A S := by
  rw [excessCovariance]
  calc
    A * (V - S) + (V - S) * Aᵀ - (V - S) =
        (A * V + V * Aᵀ - V) - (A * S + S * Aᵀ - S) := by noncomm_ring
    _ = (A - 1) * S * (Aᵀ - 1) := by rw [hV]; noncomm_ring

theorem lyapunov_excess_identity (A S V : Matrix n n ℝ)
    (hV : lyapunovShift A * V + V * (lyapunovShift A)ᵀ = A * S * Aᵀ) :
    lyapunovShift A * (V - S) + (V - S) * (lyapunovShift A)ᵀ = excessCovariance A S := by
  rw [lyapunovShift_mul_add_mul_transpose]
  apply centered_excess_identity
  rw [← lyapunovShift_mul_add_mul_transpose]
  exact hV

theorem excessCovariance_posSemidef {A S : Matrix n n ℝ} (hS : S.PosSemidef) :
    (excessCovariance A S).PosSemidef := by
  have h := hS.mul_mul_conjTranspose_same (A - 1)
  simpa [excessCovariance, Matrix.conjTranspose, map_star_real] using h

theorem eq_zero_of_mul_posDef_mul_transpose_eq_zero {D S : Matrix n n ℝ}
    (hS : S.PosDef) (h : D * S * Dᵀ = 0) : D = 0 := by
  have h' : (Dᵀ)ᴴ * S * Dᵀ = 0 := by
    simpa [Matrix.conjTranspose, map_star_real] using h
  have hvec (x : n → ℝ) : Dᵀ *ᵥ x = 0 := by
    by_contra hx
    have hpos := hS.dotProduct_mulVec_pos hx
    have hzero : star (Dᵀ *ᵥ x) ⬝ᵥ S *ᵥ (Dᵀ *ᵥ x) = 0 := by
      calc
        star (Dᵀ *ᵥ x) ⬝ᵥ S *ᵥ (Dᵀ *ᵥ x) =
            star x ⬝ᵥ ((Dᵀ)ᴴ * S * Dᵀ) *ᵥ x := by
              simp only [star_mulVec, dotProduct_mulVec, vecMul_vecMul]
        _ = 0 := by rw [h']; simp
    exact hpos.ne' hzero
  have ht : Dᵀ = 0 := by
    ext i j
    have hij := congrFun (hvec (Pi.single j 1)) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hij
  simpa using congrArg Matrix.transpose ht

theorem excessCovariance_eq_zero_iff {A S : Matrix n n ℝ} (hS : S.PosDef) :
    excessCovariance A S = 0 ↔ A = 1 := by
  constructor
  · intro h
    apply sub_eq_zero.mp
    exact eq_zero_of_mul_posDef_mul_transpose_eq_zero hS (by simpa [excessCovariance] using h)
  · rintro rfl
    simp [excessCovariance]

theorem v_eq_sigma_iff_gain_eq_one {A S V : Matrix n n ℝ} (hS : S.PosDef)
    (hV : A * V + V * Aᵀ - V = A * S * Aᵀ) : V = S ↔ A = 1 := by
  constructor
  · intro hVS
    apply (excessCovariance_eq_zero_iff hS).mp
    have h := centered_excess_identity A S V hV
    simpa [hVS] using h.symm
  · intro hA
    subst A
    simpa using hV

theorem eq_zero_of_posSemidef_add_posSemidef_eq_zero {X Y : Matrix n n ℝ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (h : X + Y = 0) : X = 0 := by
  have hmul (x : n → ℝ) : X *ᵥ x = 0 := by
    apply hX.dotProduct_mulVec_zero_iff.mp
    have hx := hX.dotProduct_mulVec_nonneg x
    have hy := hY.dotProduct_mulVec_nonneg x
    have hsum : star x ⬝ᵥ X *ᵥ x + star x ⬝ᵥ Y *ᵥ x = 0 := by
      have h' := congrArg (fun M : Matrix n n ℝ => star x ⬝ᵥ M *ᵥ x) h
      simpa [Matrix.add_mulVec, dotProduct_add] using h'
    exact le_antisymm (by linarith) hx
  ext i j
  have hij := congrFun (hmul (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hij

theorem v_eq_gamma_iff_gain_eq_one {A S V G : Matrix n n ℝ} (hS : S.PosDef)
    (hV : A * V + V * Aᵀ - V = A * S * Aᵀ) (hG : G = A * S * Aᵀ)
    (hVS : (V - S).PosSemidef) (hSG : (S - G).PosSemidef) : V = G ↔ A = 1 := by
  constructor
  · intro hVG
    apply (v_eq_sigma_iff_gain_eq_one hS hV).mp
    apply sub_eq_zero.mp
    apply eq_zero_of_posSemidef_add_posSemidef_eq_zero hVS hSG
    calc
      (V - S) + (S - G) = V - G := by abel
      _ = 0 := sub_eq_zero.mpr hVG
  · intro hA
    have hVSigma := (v_eq_sigma_iff_gain_eq_one hS hV).mpr hA
    rw [hVSigma]
    subst A
    simpa using hG.symm

theorem v_eq_gamma_iff_v_eq_sigma {A S V G : Matrix n n ℝ} (hS : S.PosDef)
    (hV : A * V + V * Aᵀ - V = A * S * Aᵀ) (hG : G = A * S * Aᵀ)
    (hVS : (V - S).PosSemidef) (hSG : (S - G).PosSemidef) : V = G ↔ V = S :=
  (v_eq_gamma_iff_gain_eq_one hS hV hG hVS hSG).trans (v_eq_sigma_iff_gain_eq_one hS hV).symm

theorem kernel_eq_one_of_tangent_gain_eq_one {m : Type*} [Fintype m] [DecidableEq m]
    {p : n → ℝ} {K : Matrix n n ℝ} {U : Matrix n m ℝ}
    (hstationary : Kᵀ *ᵥ p = p) (hgainRange : Kᵀ * U = U * (Uᵀ * Kᵀ * U))
    (hA : Uᵀ * Kᵀ * U = 1)
    (hdecomp : ∀ x : n → ℝ, ∃ a : m → ℝ, ∃ c : ℝ, x = U *ᵥ a + c • p) : K = 1 := by
  have hKU : Kᵀ * U = U := by rw [hgainRange, hA, Matrix.mul_one]
  have hfix (x : n → ℝ) : Kᵀ *ᵥ x = x := by
    obtain ⟨a, c, rfl⟩ := hdecomp x
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hKU, hstationary]
  have ht : Kᵀ = 1 := by
    ext i j
    have hij := congrFun (hfix (Pi.single j 1)) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using hij
  simpa using congrArg Matrix.transpose ht

end CovarianceLoss.CovarianceOrder
