import CovarianceLoss.KernelVariance

open MeasureTheory
open CovarianceLoss.HilbertCoupling
open scoped RealInnerProductSpace

namespace CovarianceLoss.Dirichlet

variable {E H : Type*} [MeasurableSpace E] {q : Measure E} [IsProbabilityMeasure q]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {X : E → H} {B : ℝ}

omit [CompleteSpace H] [IsProbabilityMeasure q] in
theorem inner_second_le (hi : MemLp X 2 q) (z : H) :
    (∫ x, ⟪z, X x⟫ ^ 2 ∂q) ≤ ‖z‖ ^ 2 * ∫ x, ‖X x‖ ^ 2 ∂q := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all q fun _ ↦ sq_nonneg _)
    (hi.norm.integrable_sq.const_mul _) (ae_of_all q fun x ↦ ?_)
  change ⟪z, X x⟫ ^ 2 ≤ ‖z‖ ^ 2 * ‖X x‖ ^ 2
  rw [← mul_pow, ← sq_abs ⟪z, X x⟫]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _

omit [CompleteSpace H] [IsProbabilityMeasure q] in
theorem pair_second_le (hi : MemLp X 2 q) :
    (∫ x, ∫ y, ⟪X x, X y⟫ ^ 2 ∂q ∂q) ≤ (∫ x, ‖X x‖ ^ 2 ∂q) ^ 2 := by
  rw [sq (∫ x, ‖X x‖ ^ 2 ∂q), ← integral_mul_const]
  exact integral_mono_of_nonneg
    (ae_of_all q fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (hi.norm.integrable_sq.mul_const _) (ae_of_all q fun x ↦ inner_second_le hi (X x))

theorem centered_fourth_le (hi : MemLp X 2 q) (hc : ∫ x, X x ∂q = 0)
    (m : H) (hb : ∀ x, ‖m + X x‖ ≤ B) :
    (∫ x, ‖X x‖ ^ 4 ∂q) ≤
      (B ^ 2 - ‖m‖ ^ 2) ^ 2 + 4 * ‖m‖ ^ 2 * ∫ x, ‖X x‖ ^ 2 ∂q := by
  let u := B ^ 2 - ‖m‖ ^ 2
  have hm := hi.const_inner (𝕜 := ℝ) m
  have h₁ : Integrable (fun x ↦ u ^ 2 - 4 * u * ⟪m, X x⟫) q :=
    (integrable_const (μ := q) (u ^ 2)).sub
      ((hm.integrable (by norm_num)).const_mul (4 * u))
  have h₂ := hm.integrable_sq.const_mul 4
  calc
    _ ≤ ∫ x, u ^ 2 - 4 * u * ⟪m, X x⟫ + 4 * ⟪m, X x⟫ ^ 2 ∂q := by
      refine integral_mono_of_nonneg (ae_of_all q fun _ ↦ by positivity)
        (h₁.add h₂) (ae_of_all q fun x ↦ ?_)
      have h := pow_le_pow_left₀ (norm_nonneg _) (hb x) 2
      rw [norm_add_sq_real] at h
      have hx : ‖X x‖ ^ 2 ≤ u - 2 * ⟪m, X x⟫ := by unfold u; linarith
      dsimp
      nlinarith only [pow_le_pow_left₀ (sq_nonneg _) hx 2]
    _ ≤ _ := by
      rw [integral_add h₁ h₂, integral_sub (integrable_const _) ((hm.integrable
        (by norm_num)).const_mul _), integral_const, probReal_univ, one_smul,
        integral_const_mul, integral_const_mul, integral_inner (hi.integrable (by norm_num)),
        hc, inner_zero_right, mul_zero, sub_zero]
      unfold u
      linarith only [inner_second_le hi m]

end CovarianceLoss.Dirichlet
