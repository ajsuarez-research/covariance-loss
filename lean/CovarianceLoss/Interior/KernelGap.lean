import Mathlib.Analysis.Matrix.Normed
import CovarianceLoss.Interior.Centering
import CovarianceLoss.Interior.WindowMoments












namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology

universe u

section Gaps

variable {E : Type u} [MeasurableSpace E] [Fintype E] {a : ℝ} (R : HarmonicRule E a)



noncomputable def kernelGap [DecidableEq E] (n : ℕ) (x : Fin n → E) : ℝ :=
  ∑ i, ∑ j, (R.kernelMatrix n x i j - (1 : Matrix E E ℝ) i j) ^ 2

 
noncomputable def diagonalGap (n : ℕ) (x : Fin n → E) : ℝ :=
  1 - ⨅ y, R.kernelMatrix n x y y

open scoped Matrix.Norms.Frobenius in
 
theorem kernelGap_eq_frobenius [DecidableEq E] (n : ℕ) (x : Fin n → E) :
    kernelGap R n x = ‖R.kernelMatrix n x - 1‖ ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity), kernelGap]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply, Real.rpow_two, Real.norm_eq_abs, sq_abs]

theorem kernelGap_nonneg [DecidableEq E] (n : ℕ) (x : Fin n → E) : 0 ≤ kernelGap R n x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype E] in
theorem kernelMatrix_nonneg (n : ℕ) (x : Fin n → E) (i j : E) : 0 ≤ R.kernelMatrix n x i j :=
  measureReal_nonneg

variable [MeasurableSingletonClass E]

theorem sum_kernelMatrix (n : ℕ) (x : Fin n → E) (i : E) : ∑ j, R.kernelMatrix n x i j = 1 :=
  sum_massVec _

omit [Fintype E] [MeasurableSingletonClass E] in
theorem kernelMatrix_le_one (n : ℕ) (x : Fin n → E) (i j : E) : R.kernelMatrix n x i j ≤ 1 :=
  measureReal_le_one

 
theorem sum_row_gap_le [DecidableEq E] (n : ℕ) (x : Fin n → E) (i : E) :
    ∑ j, (R.kernelMatrix n x i j - (1 : Matrix E E ℝ) i j) ^ 2 ≤
      2 * (1 - R.kernelMatrix n x i i) ^ 2 := by
  have h1 := add_sum_erase univ (fun j => R.kernelMatrix n x i j) (mem_univ i)
  rw [sum_kernelMatrix] at h1
  have h2 : ∑ j ∈ univ.erase i, (R.kernelMatrix n x i j - (1 : Matrix E E ℝ) i j) ^ 2 ≤
      ∑ j ∈ univ.erase i, R.kernelMatrix n x i j * (1 - R.kernelMatrix n x i i) := by
    refine sum_le_sum fun j hj => ?_
    rw [Matrix.one_apply_ne' (ne_of_mem_erase hj), sub_zero, pow_two]
    refine mul_le_mul_of_nonneg_left ?_ (kernelMatrix_nonneg R n x i j)
    have h3 := single_le_sum (f := fun j => R.kernelMatrix n x i j)
      (fun j _ => kernelMatrix_nonneg R n x i j) hj
    linarith
  rw [← sum_mul] at h2
  rw [← add_sum_erase univ _ (mem_univ i), Matrix.one_apply_eq]
  have h4 : ∑ j ∈ univ.erase i, R.kernelMatrix n x i j = 1 - R.kernelMatrix n x i i := by linarith
  rw [h4] at h2
  nlinarith

variable [Nonempty E]

omit [MeasurableSingletonClass E] in
theorem diagonalGap_nonneg (n : ℕ) (x : Fin n → E) : 0 ≤ diagonalGap R n x := by
  obtain ⟨y⟩ := ‹Nonempty E›
  have h := ciInf_le (Finite.bddBelow_range fun y => R.kernelMatrix n x y y) y
  have h1 := kernelMatrix_le_one R n x y y
  rw [diagonalGap]
  linarith

omit [Fintype E] [MeasurableSingletonClass E] in
theorem diagonalGap_le_one (n : ℕ) (x : Fin n → E) : diagonalGap R n x ≤ 1 := by
  have h := le_ciInf fun y => kernelMatrix_nonneg R n x y y
  rw [diagonalGap]
  linarith

variable [DecidableEq E]

omit [MeasurableSingletonClass E] in
 
theorem diagonalGap_sq_le (n : ℕ) (x : Fin n → E) : diagonalGap R n x ^ 2 ≤ kernelGap R n x := by
  obtain ⟨y, hy⟩ := exists_eq_ciInf_of_finite (f := fun y => R.kernelMatrix n x y y)
  have h1 : diagonalGap R n x ^ 2 = (R.kernelMatrix n x y y - (1 : Matrix E E ℝ) y y) ^ 2 := by
    rw [diagonalGap, ← hy, Matrix.one_apply_eq]
    ring
  rw [h1]
  refine (single_le_sum (f := fun j => (R.kernelMatrix n x y j - (1 : Matrix E E ℝ) y j) ^ 2)
    (fun j _ => sq_nonneg _) (mem_univ y)).trans ?_
  exact single_le_sum (f := fun i => ∑ j, (R.kernelMatrix n x i j - (1 : Matrix E E ℝ) i j) ^ 2)
    (fun i _ => sum_nonneg fun j _ => sq_nonneg _) (mem_univ y)

omit [Nonempty E] in
 
theorem kernelGap_le (n : ℕ) (x : Fin n → E) :
    kernelGap R n x ≤ 2 * Fintype.card E * diagonalGap R n x ^ 2 := by
  have h1 (i : E) : ∑ j, (R.kernelMatrix n x i j - (1 : Matrix E E ℝ) i j) ^ 2 ≤
      2 * diagonalGap R n x ^ 2 := by
    refine (sum_row_gap_le R n x i).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith [kernelMatrix_le_one R n x i i]) ?_ 2) zero_le_two)
    have h := ciInf_le (Finite.bddBelow_range fun y => R.kernelMatrix n x y y) i
    rw [diagonalGap]
    linarith
  refine (sum_le_card_nsmul univ _ _ fun i _ => h1 i).trans_eq ?_
  rw [card_univ, nsmul_eq_mul]
  ring

theorem kernelGap_le_card (n : ℕ) (x : Fin n → E) : kernelGap R n x ≤ 2 * Fintype.card E := by
  refine (kernelGap_le R n x).trans (mul_le_of_le_one_right (by positivity) ?_)
  exact pow_le_one₀ (diagonalGap_nonneg R n x) (diagonalGap_le_one R n x)

 
theorem kernelGap_le_linear (n : ℕ) (x : Fin n → E) :
    kernelGap R n x ≤ 2 * Fintype.card E * diagonalGap R n x := by
  refine (kernelGap_le R n x).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [pow_two]
  exact mul_le_of_le_one_left (diagonalGap_nonneg R n x) (diagonalGap_le_one R n x)

end Gaps

section Coordinate

 
noncomputable def coordinate (E : Type*) [DecidableEq E] (y : E) : EuclideanSpace ℝ E :=
  EuclideanSpace.single y 1

 
noncomputable def empiricalVec {E : Type*} [Fintype E] [DecidableEq E] (n : ℕ) (x : Fin n → E) :
    EuclideanSpace ℝ E :=
  empiricalMean (coordinate E) n x

variable {E : Type u} [Fintype E] [DecidableEq E]

theorem norm_coordinate (y : E) : ‖coordinate E y‖ = 1 := by
  simp [coordinate]

omit [Fintype E] in
theorem coordinate_apply (y j : E) : coordinate E y j = (1 : Matrix E E ℝ) y j := by
  simp [coordinate, Matrix.one_apply, eq_comm]

variable [MeasurableSpace E] [MeasurableSingletonClass E]

theorem integral_coordinate (μ : Measure E) [IsProbabilityMeasure μ] :
    ∫ y, coordinate E y ∂μ = massVec μ :=
  (massVec_eq_integral μ).symm

variable {a : ℝ} (R : HarmonicRule E a)

 
theorem displacement_coordinate (n : ℕ) (x : Fin n → E) (y : E) :
    R.displacement (coordinate E) n x y = R.kernelRow n x y - coordinate E y := by
  rw [HarmonicRule.displacement, integral_coordinate]
  rfl

theorem norm_sq_displacement_coordinate (n : ℕ) (x : Fin n → E) (y : E) :
    ‖R.displacement (coordinate E) n x y‖ ^ 2 =
      ∑ j, (R.kernelMatrix n x y j - (1 : Matrix E E ℝ) y j) ^ 2 := by
  rw [displacement_coordinate, EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun j _ => ?_
  rw [PiLp.sub_apply, R.kernelRow_apply, coordinate_apply, Real.norm_eq_abs, sq_abs]

 
theorem kernelGap_eq_sum_displacement (n : ℕ) (x : Fin n → E) :
    kernelGap R n x = ∑ y, ‖R.displacement (coordinate E) n x y‖ ^ 2 := by
  simp only [norm_sq_displacement_coordinate]
  rfl

 
theorem displacementSq_coordinate (n : ℕ) (x : Fin n → E) :
    displacementSq R (coordinate E) n x =
      ∑ y, R.stateVec n x y * ‖R.displacement (coordinate E) n x y‖ ^ 2 := by
  rw [displacementSq, integral_eq_sum_massVec]
  rfl



theorem mul_kernelGap_le {c : ℝ} (n : ℕ) (x : Fin n → E) (hc : ∀ y, c ≤ R.stateVec n x y) :
    c * kernelGap R n x ≤ displacementSq R (coordinate E) n x := by
  rw [kernelGap_eq_sum_displacement, displacementSq_coordinate, mul_sum]
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hc y) (sq_nonneg _)

variable (P : Measure E) [IsProbabilityMeasure P]

 
theorem nextVariance_displacement_le (n : ℕ) (x : Fin n → E) :
    nextVariance P (R.displacement (coordinate E)) n x ≤ kernelGap R n x := by
  have hm : StronglyMeasurable (coordinate E) := .of_discrete
  have h1 : MemLp (R.displacement (coordinate E) n x) 2 P :=
    MemLp.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable (2 * 1)
      (ae_of_all _ fun y => R.norm_displacement_le (fun y => (norm_coordinate y).le) n x y)
  have h2 := featureVariance_eq h1
  rw [nextVariance, nextMean, ← h2, featureVariance, integral_eq_sum_massVec P,
    kernelGap_eq_sum_displacement]
  refine (sub_le_self _ (sq_nonneg _)).trans (sum_le_sum fun y _ => ?_)
  rw [smul_eq_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) measureReal_le_one

 
theorem norm_nextMean_displacement_le (n : ℕ) (x : Fin n → E) :
    ‖nextMean P (R.displacement (coordinate E)) n x‖ ≤
      √(stateError R P n x) * √(kernelGap R n x) := by
  have hm : StronglyMeasurable (coordinate E) := .of_discrete
  have h1 := R.integral_displacement_opinion hm (fun y => (norm_coordinate y).le) n x
  rw [integral_eq_sum_massVec] at h1
  have h2 : nextMean P (R.displacement (coordinate E)) n x =
      ∑ y, (massVec P y - R.stateVec n x y) • R.displacement (coordinate E) n x y := by
    simp only [sub_smul, sum_sub_distrib]
    rw [nextMean, integral_eq_sum_massVec]
    exact (sub_eq_self.mpr h1).symm
  rw [h2]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul]
  refine (Real.sum_mul_le_sqrt_mul_sqrt univ (fun y => ‖massVec P y - R.stateVec n x y‖)
    fun y => ‖R.displacement (coordinate E) n x y‖).trans (le_of_eq ?_)
  rw [← kernelGap_eq_sum_displacement, stateError, norm_sub_rev, EuclideanSpace.norm_sq_eq]
  simp only [PiLp.sub_apply]

end Coordinate

end CovarianceLoss.Interior
