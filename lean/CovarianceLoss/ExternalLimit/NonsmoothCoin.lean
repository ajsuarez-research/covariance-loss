import CovarianceLoss.ExternalLimit.NonsmoothExample
import CovarianceLoss.FixedPartition.BinaryEndpoint




















namespace CovarianceLoss.ExternalLimit

open MeasureTheory ProbabilityTheory Filter Matrix FixedPartition GaussianInterval
open scoped Topology RealInnerProductSpace

 
noncomputable def signVector (b : Bool) : EuclideanSpace ℝ (Fin 1) :=
  signFeature b • EuclideanSpace.single 0 1

theorem measurable_signVector : Measurable signVector := measurable_of_countable _

theorem norm_signVector_le (b : Bool) : ‖signVector b‖ ≤ 1 := by
  have he : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp
  rw [signVector, norm_smul, he, mul_one, Real.norm_eq_abs]
  exact abs_signFeature_le b

theorem integral_signVector : ∫ b, signVector b ∂fairCoin = 0 := by
  have h1 : ∫ b, signVector b ∂fairCoin =
      ∫ b, signFeature b • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∂fairCoin := rfl
  rw [h1, integral_smul_const, integral_signFeature, zero_smul]

theorem integral_inner_signVector_sq (w : EuclideanSpace ℝ (Fin 1)) :
    ∫ b, ⟪w, signVector b⟫ ^ 2 ∂fairCoin =
      ⟪w, toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) 1 w⟫ := by
  have h1 (b : Bool) : ⟪w, signVector b⟫ ^ 2 = w 0 ^ 2 := by
    rw [signVector, real_inner_smul_right, mul_pow, signFeature_sq, one_mul,
      EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  simp only [h1]
  rw [integral_const, probReal_univ, one_smul, map_one]
  show w 0 ^ 2 = ⟪w, w⟫
  rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs,
    sq_abs]




theorem weakFortConditions_kinkState_signVector {a : ℝ} (ha : 0 ≤ a) :
    WeakFortConditions (Measure.infinitePi fun _ : ℕ => fairCoin) (prefixFiltration Bool)
      (fun k : ℕ => (a + (k : ℝ))⁻¹) (kinkState a signVector) (fun k ω => signVector (ω (k - 1)))
      (fun _ _ => 0) (fun _ _ => 0) kinkField 0 (-1) 1 (fun _ _ => 0) (fun _ _ => 0)
      (fun _ _ => Set.univ) (fun _ => Set.univ) 1 :=
  weakFortConditions_kinkState ha measurable_signVector norm_signVector_le integral_signVector
    integral_inner_signVector_sq Matrix.PosDef.one






theorem tendstoInDistribution_kinkState_signVector {a : ℝ} (ha : 0 ≤ a) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → Bool) => (√((a + (n : ℝ))⁻¹))⁻¹ • kinkState a signVector n ω) atTop id
      (fun _ => Measure.infinitePi fun _ : ℕ => fairCoin)
      (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) :=
  tendstoInDistribution_kinkState ha measurable_signVector norm_signVector_le integral_signVector
    integral_inner_signVector_sq Matrix.PosDef.one

end CovarianceLoss.ExternalLimit
