import CovarianceLoss.StationaryCovariance
import CovarianceLoss.SpectralLyapunov

namespace CovarianceLoss.CovarianceOrder

open Matrix

def tangentGain {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (K : Matrix n n ℝ) (U : Matrix n m ℝ) : Matrix m m ℝ :=
  Uᵀ * Kᵀ * U

def tangentCovariance {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (p : n → ℝ) (U : Matrix n m ℝ) : Matrix m m ℝ :=
  Uᵀ * probabilityCovariance p * U

def tangentContinuationCovariance {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (p : n → ℝ) (K : Matrix n n ℝ) (U : Matrix n m ℝ) :
    Matrix m m ℝ :=
  tangentGain K U * tangentCovariance p U * (tangentGain K U)ᵀ

theorem sampling_resampling_covariance_order {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Nonempty m] {p : n → ℝ} {K : Matrix n n ℝ}
    {U : Matrix n m ℝ} {V : Matrix m m ℝ}
    (hp : ∀ i, 0 ≤ p i) (hK : ∀ i j, 0 ≤ K i j) (hrow : ∀ i, ∑ j, K i j = 1)
    (hstationary : Kᵀ *ᵥ p = p)
    (hfactor : probabilityCovariance p = U * (Uᵀ * probabilityCovariance p * U) * Uᵀ)
    (hS : (tangentCovariance p U).PosDef)
    (hA : ∀ z ∈ spectrum ℂ ((tangentGain K U).map Complex.ofRealHom), (2 : ℝ)⁻¹ < z.re)
    (hV : lyapunovShift (tangentGain K U) * V + V * (lyapunovShift (tangentGain K U))ᵀ =
      tangentContinuationCovariance p K U) :
    (V - tangentCovariance p U).PosSemidef ∧
      (tangentCovariance p U - tangentContinuationCovariance p K U).PosSemidef ∧
      (V = tangentContinuationCovariance p K U ↔ V = tangentCovariance p U) ∧
      (V = tangentCovariance p U ↔ tangentGain K U = 1) := by
  have hV' : lyapunovShift (tangentGain K U) * V + V * (lyapunovShift (tangentGain K U))ᵀ =
      tangentGain K U * tangentCovariance p U * (tangentGain K U)ᵀ := hV
  have hVS := excessCovariance_posSemidef_of_gain_stable hA hS.posSemidef hV'
  have hSG : (tangentCovariance p U -
      tangentGain K U * tangentCovariance p U * (tangentGain K U)ᵀ).PosSemidef := by
    simpa [tangentCovariance, tangentGain, Matrix.transpose_mul, Matrix.mul_assoc] using
      tangent_covariance_order hp hK hrow hstationary hfactor
  have hc : tangentGain K U * V + V * (tangentGain K U)ᵀ - V =
      tangentGain K U * tangentCovariance p U * (tangentGain K U)ᵀ := by
    rw [← lyapunovShift_mul_add_mul_transpose]
    exact hV'
  have hGamma : V = tangentContinuationCovariance p K U ↔ V = tangentCovariance p U :=
    v_eq_gamma_iff_v_eq_sigma hS hc rfl hVS hSG
  have hSigma : V = tangentCovariance p U ↔ tangentGain K U = 1 :=
    v_eq_sigma_iff_gain_eq_one hS hc
  exact ⟨hVS, hSG, hGamma, hSigma⟩

end CovarianceLoss.CovarianceOrder
