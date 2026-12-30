import CovarianceLoss.RegressionUpdate
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Ring.Units

open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open scoped NNReal ENNReal RealInnerProductSpace

namespace CovarianceLoss.HilbertCoupling.FixedDesign

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem gain_pos {V : H →L[ℝ] H} (h : V.IsPositive) (x : H) : 0 < gain V x :=
  inv_pos.2 (add_pos_of_pos_of_nonneg one_pos (h.inner_nonneg_right x))

theorem gain_le_one {V : H →L[ℝ] H} (h : V.IsPositive) (x : H) : gain V x ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (h.inner_nonneg_right x))

theorem gain_identity {V : H →L[ℝ] H} (h : V.IsPositive) (x : H) :
    (1 + ⟪x, V x⟫) * gain V x = 1 :=
  mul_inv_cancel₀ (add_pos_of_pos_of_nonneg one_pos (h.inner_nonneg_right x)).ne'

theorem update_positive {V : H →L[ℝ] H} (h : V.IsPositive) (x : H) :
    (V - gain V x • rankOne ℝ (V x) (V x)).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  constructor
  · intro y z
    change ⟪V y - gain V x • (⟪V x, y⟫ • V x), z⟫ =
      ⟪y, V z - gain V x • (⟪V x, z⟫ • V x)⟫
    rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, h.isSymmetric.apply_clm,
      real_inner_comm y (V x)]
    ring
  · intro y
    let b := gain V x * ⟪V x, y⟫
    have hp := h.inner_nonneg_left (y - b • x)
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm x (V y), h.isSymmetric.apply_clm x y,
      real_inner_comm x (V x)] at hp
    change 0 ≤ ⟪V y - gain V x • (⟪V x, y⟫ • V x), y⟫
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      h.isSymmetric.apply_clm x y]
    dsimp [b] at hp
    rw [h.isSymmetric.apply_clm x y] at hp
    have hg := gain_identity h x
    linear_combination hp + sq_nonneg (gain V x * ⟪x, V y⟫) +
      gain V x * ⟪x, V y⟫ ^ 2 * hg

theorem precision_step {A V : H →L[ℝ] H} (h : V.IsPositive) (ha : A * V = 1) (x : H) :
    (A + rankOne ℝ x x) * (V - gain V x • rankOne ℝ (V x) (V x)) = 1 := by
  have hi (y : H) : A (V y) = y := DFunLike.congr_fun ha y
  ext y
  let d := gain V x * ⟪V x, y⟫
  change A (V y - gain V x • (⟪V x, y⟫ • V x)) +
    ⟪x, V y - gain V x • (⟪V x, y⟫ • V x)⟫ • x = y
  rw [map_sub, map_smul, map_smul, hi, hi, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right, smul_smul]
  have he : ⟪x, V y⟫ - gain V x * (⟪V x, y⟫ * ⟪x, V x⟫) = d := by
    dsimp [d]
    rw [← h.isSymmetric.apply_clm x y]
    linear_combination -⟪V x, y⟫ * gain_identity h x
  rw [he]
  exact sub_add_cancel _ _

variable {V : ℕ → H →L[ℝ] H} {x : ℕ → H}

theorem Updates.positive (h : Updates V x) (h0 : (V 0).IsPositive) (n : ℕ) :
    (V n).IsPositive := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [h n]
    exact update_positive ih _

theorem Updates.precision (h : Updates V x) (h0 : (V 0).IsPositive)
    {A : H →L[ℝ] H} (ha : A * V 0 = 1) (n : ℕ) :
    (A + ∑ i ∈ Finset.range n, rankOne ℝ (x i) (x i)) * V n = 1 := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, h n]
    exact precision_step (h.positive h0 n) ih _

end CovarianceLoss.HilbertCoupling.FixedDesign
