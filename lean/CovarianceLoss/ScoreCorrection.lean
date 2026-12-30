import Mathlib.Analysis.InnerProductSpace.Positive

open InnerProductSpace
open scoped RealInnerProductSpace Real

namespace CovarianceLoss.HilbertCoupling.RandomDesign

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def correction (V : H →L[ℝ] H) (x : H) (w d : ℝ) : ℝ :=
  √(w / d * (1 + w * ⟪x, V x⟫))

noncomputable def scoreScale (V W : H →L[ℝ] H) (x u : H) (w : ℝ) : ℝ :=
  √(w * (1 + w * ⟪x, V x⟫)) * ⟪u, W x⟫

theorem normalized_step (V W : H →L[ℝ] H) (x u : H) {d : ℝ} (hd : 0 < d)
    (w r : ℝ) :
    ⟪u, correction V x w d • W (r • x)⟫ = scoreScale V W x u w * (r / √d) := by
  rw [map_smul, real_inner_smul_right, real_inner_smul_right, scoreScale, correction,
    div_mul_eq_mul_div, Real.sqrt_div' _ hd.le]
  ring

theorem inverse_difference {A V W : H →L[ℝ] H} (hV : A * V = 1)
    (x : H) (w : ℝ) (hW : W * (A + w • rankOne ℝ x x) = 1) (y : H) :
    V y - W y = (w * ⟪x, V y⟫) • W x := by
  have h1 : A (V y) = y := DFunLike.congr_fun hV y
  have h2 : W (A (V y) + w • (⟪x, V y⟫ • x)) = V y := DFunLike.congr_fun hW (V y)
  rw [h1, map_add, map_smul, map_smul, smul_smul] at h2
  exact sub_eq_iff_eq_add'.2 h2.symm

theorem scoreScale_sq {A V W : H →L[ℝ] H} (hp : V.IsPositive) (hV : A * V = 1)
    (x u : H) {w : ℝ} (hw : 0 < w) (hW : W * (A + w • rankOne ℝ x x) = 1) :
    scoreScale V W x u w ^ 2 = ⟪u, V u⟫ - ⟪u, W u⟫ := by
  have hd := inverse_difference hV x w hW
  have he : ⟪x, V u⟫ = (1 + w * ⟪x, V x⟫) * ⟪u, W x⟫ := by
    rw [← hp.isSymmetric.apply_clm, real_inner_comm u (V x)]
    have hh := congrArg (fun z ↦ ⟪u, z⟫) (hd x)
    simp only [inner_sub_right, real_inner_smul_right] at hh
    linarith
  have hnn := hp.inner_nonneg_right x
  rw [scoreScale, mul_pow, Real.sq_sqrt (by positivity), ← inner_sub_right, hd,
    real_inner_smul_right, he]
  ring

end CovarianceLoss.HilbertCoupling.RandomDesign
