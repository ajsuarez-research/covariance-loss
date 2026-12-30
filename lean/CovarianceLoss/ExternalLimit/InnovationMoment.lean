import CovarianceLoss.ExternalLimit.SamplingLimit

open MeasureTheory ProbabilityTheory Filter Matrix CovarianceLoss.GaussianInterval
  CovarianceLoss.SpectralCollapse CovarianceLoss.CovarianceOrder
open scoped Topology RealInnerProductSpace NNReal Matrix.Norms.Elementwise

namespace CovarianceLoss.ExternalLimit

universe u

variable {E : Type u} [Fintype E] [DecidableEq E] {m : Type*} [Fintype m] [DecidableEq m]
  {a : ℝ} {U : Matrix E m ℝ} [MeasurableSpace E] [MeasurableSingletonClass E]
  (S : PersistentSmoother E) (ha : 0 < a) (q₀ p : openSimplex E)

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
theorem categorical_second (v : E → ℝ) (hv : ∑ i, v i = 1) :
    let d := fun y : E ↦ Pi.single y (1 : ℝ) - v
    ∑ y, v y • vecMulVec (d y) (d y) = probabilityCovariance v := by
  intro d
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
    probabilityCovariance, Matrix.sub_apply, diagonal_apply, d, Pi.sub_apply]
  have he (y : E) : v y * (((Pi.single y (1 : ℝ) : E → ℝ) i - v i) *
      ((Pi.single y (1 : ℝ) : E → ℝ) j - v j)) =
      (if i = y then v y * (Pi.single y (1 : ℝ) : E → ℝ) j else 0) -
      (if i = y then v y * v j else 0) -
      (if j = y then v y * v i else 0) + v y * (v i * v j) := by
    simp only [Pi.single_apply]
    split_ifs <;> ring
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hv]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.single_apply]
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij, Ne.symm hij]
    ring

omit [DecidableEq m] in
theorem integral_innovation_outer (q : openSimplex E) :
    (∫ y, vecMulVec (innovation U S p q y).ofLp (innovation U S p q y).ofLp
      ∂vecLaw (p : EuclideanSpace ℝ E)) =
      Uᵀ * (S.kernel q)ᵀ * probabilityCovariance (p : EuclideanSpace ℝ E) * S.kernel q * U := by
  rw [integral_eq_sum_massVec, massVec_vecLaw fun j ↦ (p.2.1 j).le,
    ← categorical_second _ p.2.2, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul,
    ← mulVec_transpose, ← mulVec_mulVec, innovation, ofLp_tangentCoord]
  rfl

end CovarianceLoss.ExternalLimit
