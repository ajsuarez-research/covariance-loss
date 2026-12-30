import CovarianceLoss.AveragedLimit.OptimalGain









namespace CovarianceLoss.AveragedLimit

open MeasureTheory Finset Matrix
open scoped RealInnerProductSpace

section Forms

variable {m : Type*} [Fintype m] [DecidableEq m] {X Y : Matrix m m ℝ}

 
theorem entry_eq_quadForm (hX : Xᵀ = X) (i j : m) :
    X i j = 2⁻¹ * (quadForm (Pi.single i 1 + Pi.single j 1) X - quadForm (Pi.single i 1) X -
      quadForm (Pi.single j 1) X) := by
  have h1 (k l : m) : (Pi.single k 1 : m → ℝ) ⬝ᵥ X *ᵥ Pi.single l 1 = X k l := by simp
  have h2 : X j i = X i j := congrFun (congrFun hX i) j
  simp only [quadForm_apply, mulVec_add, dotProduct_add, add_dotProduct, h1, h2]
  ring

theorem eq_of_quadForm_eq (hX : Xᵀ = X) (hY : Yᵀ = Y) (h : ∀ u, quadForm u X = quadForm u Y) :
    X = Y := by
  ext i j
  rw [entry_eq_quadForm hX, entry_eq_quadForm hY, h, h, h]

end Forms

section Moments

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {m : Type*} [Fintype m]

 
noncomputable def secondMoment (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ m) : Matrix m m ℝ :=
  Matrix.of fun i j => ∫ ω, X ω i * X ω j ∂μ

omit [Fintype m] in
theorem secondMoment_transpose (X : Ω → EuclideanSpace ℝ m) :
    (secondMoment μ X)ᵀ = secondMoment μ X := by
  ext i j
  simp only [secondMoment, transpose_apply, of_apply, mul_comm]

 
theorem quadForm_secondMoment {X : Ω → EuclideanSpace ℝ m} (hX : MemLp X 2 μ) (u : m → ℝ) :
    quadForm u (secondMoment μ X) = ∫ ω, ⟪WithLp.toLp 2 u, X ω⟫ ^ 2 ∂μ := by
  have h1 (i : m) : MemLp (fun ω => X ω i) 2 μ := hX.eval_piLp i
  have h2 (i j : m) : Integrable (fun ω => u i * u j * (X ω i * X ω j)) μ :=
    ((h1 i).integrable_mul (h1 j)).const_mul _
  have e (ω : Ω) : ⟪WithLp.toLp 2 u, X ω⟫ ^ 2 = ∑ i, ∑ j, u i * u j * (X ω i * X ω j) := by
    rw [sq, PiLp.inner_apply, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h2 i j]
  simp_rw [integral_finsetSum _ fun j _ => h2 _ j, integral_const_mul]
  simp only [quadForm_apply, dotProduct, mulVec, secondMoment, of_apply, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem secondMoment_posSemidef {X : Ω → EuclideanSpace ℝ m} (hX : MemLp X 2 μ) :
    (secondMoment μ X).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, secondMoment_transpose]
  · rw [star_trivial, ← quadForm_apply, quadForm_secondMoment hX]
    exact integral_nonneg fun ω => sq_nonneg _

end Moments

end CovarianceLoss.AveragedLimit
