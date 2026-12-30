import CovarianceLoss.CovarianceOrder
import Mathlib.Algebra.Order.Star.Real

namespace CovarianceLoss.CovarianceOrder

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

def probabilityCovariance (q : n → ℝ) : Matrix n n ℝ :=
  diagonal q - vecMulVec q q

omit [DecidableEq n] in
theorem weighted_variance_identity (q x : n → ℝ) (hq : ∑ i, q i = 1) :
    (∑ i, q i * x i ^ 2) - (∑ i, q i * x i) ^ 2 =
      ∑ i, q i * (x i - ∑ j, q j * x j) ^ 2 := by
  let m := ∑ i, q i * x i
  have hsum₁ : ∑ i, 2 * m * (q i * x i) = 2 * m ^ 2 := by
    rw [← Finset.mul_sum]
    change 2 * m * m = 2 * m ^ 2
    ring
  have hsum₂ : ∑ i, m ^ 2 * q i = m ^ 2 := by
    rw [← Finset.mul_sum, hq, mul_one]
  symm
  calc
    ∑ i, q i * (x i - m) ^ 2 =
        ∑ i, (q i * x i ^ 2 - 2 * m * (q i * x i) + m ^ 2 * q i) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = (∑ i, q i * x i ^ 2) - (∑ i, 2 * m * (q i * x i)) + ∑ i, m ^ 2 * q i := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = (∑ i, q i * x i ^ 2) - m ^ 2 := by rw [hsum₁, hsum₂]; ring
    _ = (∑ i, q i * x i ^ 2) - (∑ i, q i * x i) ^ 2 := rfl

theorem probabilityCovariance_quadratic (q x : n → ℝ) (hq : ∑ i, q i = 1) :
    star x ⬝ᵥ probabilityCovariance q *ᵥ x =
      ∑ i, q i * (x i - ∑ j, q j * x j) ^ 2 := by
  rw [← weighted_variance_identity q x hq]
  simp [probabilityCovariance, Matrix.sub_mulVec, Matrix.mulVec_diagonal,
    Matrix.vecMulVec_mulVec, dotProduct]
  let m := ∑ i, q i * x i
  change (∑ i, x i * (q i * x i - q i * m)) = (∑ i, q i * x i ^ 2) - m ^ 2
  calc
    (∑ i, x i * (q i * x i - q i * m)) =
        (∑ i, q i * x i ^ 2) - ∑ i, m * (q i * x i) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = (∑ i, q i * x i ^ 2) - m * m := by rw [← Finset.mul_sum]
    _ = (∑ i, q i * x i ^ 2) - m ^ 2 := by ring

theorem probabilityCovariance_posSemidef {q : n → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hqsum : ∑ i, q i = 1) : (probabilityCovariance q).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    by_cases h : i = j
    · subst j
      simp [Matrix.conjTranspose, probabilityCovariance, Matrix.diagonal, Matrix.vecMulVec,
        Function.swap]
    · simp [Matrix.conjTranspose, probabilityCovariance, Matrix.diagonal, Matrix.vecMulVec,
        Function.swap, h, Ne.symm h, mul_comm]
  · intro x
    rw [probabilityCovariance_quadratic q x hqsum]
    exact Finset.sum_nonneg fun i hi => mul_nonneg (hq i) (sq_nonneg _)

theorem stationary_diagonal_sum {p : n → ℝ} {K : Matrix n n ℝ}
    (hstationary : Kᵀ *ᵥ p = p) :
    (∑ i, p i • diagonal (K.row i)) = diagonal p := by
  ext j k
  by_cases h : j = k
  · subst k
    have hj := congrFun hstationary j
    simpa [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal, Matrix.mulVec, dotProduct,
      mul_comm] using hj
  · simp [Matrix.sum_apply, Matrix.diagonal, h]

theorem stationary_outer_sum (p : n → ℝ) (K : Matrix n n ℝ) :
    (∑ i, p i • vecMulVec (K.row i) (K.row i)) = Kᵀ * diagonal p * K := by
  ext j k
  simp [Matrix.mul_apply, Matrix.diagonal, Matrix.vecMulVec, Matrix.sum_apply,
    mul_comm, mul_left_comm]

theorem markov_covariance_gap_eq_sum {p : n → ℝ} {K : Matrix n n ℝ}
    (hstationary : Kᵀ *ᵥ p = p) :
    probabilityCovariance p - Kᵀ * probabilityCovariance p * K =
      ∑ i, p i • probabilityCovariance (K.row i) := by
  have hstationary' : p ᵥ* K = p := by
    ext j
    have hj := congrFun hstationary j
    simpa [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm] using hj
  have houter : Kᵀ * vecMulVec p p * K = vecMulVec p p := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hstationary, hstationary']
  calc
    probabilityCovariance p - Kᵀ * probabilityCovariance p * K =
        (diagonal p - vecMulVec p p) - (Kᵀ * diagonal p * K - vecMulVec p p) := by
      rw [probabilityCovariance, Matrix.mul_sub, Matrix.sub_mul, houter]
    _ = diagonal p - Kᵀ * diagonal p * K := by abel
    _ = (∑ i, p i • diagonal (K.row i)) - ∑ i, p i • vecMulVec (K.row i) (K.row i) := by
      rw [stationary_diagonal_sum hstationary, stationary_outer_sum]
    _ = ∑ i, p i • probabilityCovariance (K.row i) := by
      simp only [probabilityCovariance, smul_sub, Finset.sum_sub_distrib]

theorem markov_covariance_gap_posSemidef {p : n → ℝ} {K : Matrix n n ℝ}
    (hp : ∀ i, 0 ≤ p i) (hK : ∀ i j, 0 ≤ K i j) (hrow : ∀ i, ∑ j, K i j = 1)
    (hstationary : Kᵀ *ᵥ p = p) :
    (probabilityCovariance p - Kᵀ * probabilityCovariance p * K).PosSemidef := by
  rw [markov_covariance_gap_eq_sum hstationary]
  apply Matrix.posSemidef_sum
  intro i hi
  exact (probabilityCovariance_posSemidef (hK i) (hrow i)).smul (hp i)

theorem tangent_covariance_order {m : Type*} [Fintype m] [DecidableEq m]
    {p : n → ℝ} {K : Matrix n n ℝ} {U : Matrix n m ℝ}
    (hp : ∀ i, 0 ≤ p i) (hK : ∀ i j, 0 ≤ K i j) (hrow : ∀ i, ∑ j, K i j = 1)
    (hstationary : Kᵀ *ᵥ p = p)
    (hfactor : probabilityCovariance p =
      U * (Uᵀ * probabilityCovariance p * U) * Uᵀ) :
    (Uᵀ * probabilityCovariance p * U -
      (Uᵀ * Kᵀ * U) * (Uᵀ * probabilityCovariance p * U) * (Uᵀ * K * U)).PosSemidef := by
  have h := (markov_covariance_gap_posSemidef hp hK hrow hstationary).conjTranspose_mul_mul_same U
  have hreal : (Uᵀ * (probabilityCovariance p - Kᵀ * probabilityCovariance p * K) * U).PosSemidef := by
    simpa [Matrix.conjTranspose, map_star_real] using h
  have hfactor' : Uᵀ * (Kᵀ * probabilityCovariance p * K) * U =
      (Uᵀ * Kᵀ * U) * (Uᵀ * probabilityCovariance p * U) * (Uᵀ * K * U) := by
    conv_lhs => rw [hfactor]
    simp only [Matrix.mul_assoc]
  have heq : Uᵀ * (probabilityCovariance p - Kᵀ * probabilityCovariance p * K) * U =
      Uᵀ * probabilityCovariance p * U -
        (Uᵀ * Kᵀ * U) * (Uᵀ * probabilityCovariance p * U) * (Uᵀ * K * U) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hfactor']
  rwa [heq] at hreal

end CovarianceLoss.CovarianceOrder
