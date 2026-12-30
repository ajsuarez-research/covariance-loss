import CovarianceLoss.BracketDeficit

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.Dirichlet CovarianceLoss.HilbertCoupling
open CovarianceLoss.ContinuationLimit CovarianceLoss.GaussianInterval
open CovarianceLoss.TraceClass CovarianceLoss.TraceClass.Operator
open scoped ENNReal Topology Real RealInnerProductSpace

namespace CovarianceLoss.GaussianInterval.HarmonicRule

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {a : ℝ} (R : HarmonicRule E a) (ha : 0 < a)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Φ : E → H} {B : ℝ}

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [CompleteSpace H] in
theorem bracket_coordinate_le (u : H) (C D : ℕ → Operator H) (c : ℝ)
    {g : ℕ → ℝ} (hg : ∀ j, 0 ≤ g j) {K : ℕ} (hs : ∑ j ∈ range K, g j ≤ 1) :
    |coeff u u (∑ j ∈ range K, g j • (C j - D j)) - (∑ j ∈ range K, g j) * c| ≤
      partialSups (fun j ↦ |coeff u u (C j) - c|) K +
        ‖u‖ ^ 2 * ∑ j ∈ range K, g j * ‖D j‖ := by
  let V := partialSups (fun j ↦ |coeff u u (C j) - c|) K
  have hv : 0 ≤ V :=
    (abs_nonneg _).trans (le_partialSups_of_le (fun i ↦ |coeff u u (C i) - c|) (le_refl K))
  have hd (j : ℕ) : |coeff u u (D j)| ≤ ‖u‖ ^ 2 * ‖D j‖ := by
    rw [coeff_apply]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h := ((D j : H →L[ℝ] H).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (norm_coe_le _) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq (by ring)
  rw [map_sum, sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range K, (g j * V + ‖u‖ ^ 2 * (g j * ‖D j‖)) := by
      refine sum_le_sum fun j hj ↦ ?_
      have hc : |coeff u u (C j) - c| ≤ V :=
        le_partialSups_of_le (fun i ↦ |coeff u u (C i) - c|) (mem_range.mp hj).le
      rw [map_smul, smul_eq_mul, map_sub, ← mul_sub, abs_mul, abs_of_nonneg (hg j),
        sub_right_comm]
      refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hc (hd j)))
        (hg j)).trans_eq ?_
      ring
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum]
      exact add_le_add_left ((mul_le_mul_of_nonneg_right hs hv).trans_eq (one_mul _)) _

include ha

theorem integrable_horizonBracket (n : ℕ) (x : Fin n → E) (hΦ : StronglyMeasurable Φ)
    (hi : MemLp Φ 2 (R.opinion n x)) (K : ℕ) :
    Integrable (R.horizonBracket Φ n x K) (continuation (R.future n) x) := by
  unfold horizonBracket
  refine integrable_finsetSum _ fun j _ ↦ ?_
  have h := (integrable_pathCovariance R ha n x hΦ hi j).sub
    (integrable_pathDeficit R ha n x hΦ hi j)
  exact h.smul ((n : ℝ) * ((a + n + j + 1) ^ 2)⁻¹)

end CovarianceLoss.GaussianInterval.HarmonicRule
