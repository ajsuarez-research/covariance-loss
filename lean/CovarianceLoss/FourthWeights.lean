import CovarianceLoss.BetaRefresh

open MeasureTheory ProbabilityTheory

namespace CovarianceLoss.Dirichlet

variable {s : ℝ}

theorem mixCoeff_next (hs : 0 < s) {j n : ℕ} (hj : j ≤ n) :
    mixCoeff s (n + 1) j = (↑(n + 1 : ℕ) : ℝ) * mixCoeff s n j / (s + (n + 1 : ℕ)) := by
  rw [eq_div_iff (by positivity), mul_comm]
  exact mixCoeff_step hs hj

theorem beta_fourth_complement (hs : 0 < s) :
    (∫ x, (1 - x) ^ 4 ∂betaMeasure s 1) =
      24 / ((s + 1) * (s + 2) * (s + 3) * (s + 4)) := by
  have h : (∫ x, (1 - x) ^ 4 ∂betaMeasure s 1) = mixCoeff s 4 0 := by
    have h := HilbertCoupling.beta_mixed_moment hs (by norm_num : (0 : ℝ) < 1) 0 4
    simpa [mixCoeff] using h
  rw [h, mixCoeff_next hs (n := 3) (by decide), mixCoeff_next hs (n := 2) (by decide),
    mixCoeff_next hs (n := 1) (by decide), mixCoeff_next hs (n := 0) (by decide),
    mixCoeff_diag hs]
  push_cast
  field_simp
  ring

theorem beta_second_pair (hs : 0 < s) :
    (∫ x, x ^ 2 * (1 - x) ^ 2 ∂betaMeasure s 1) =
      2 * s / ((s + 2) * (s + 3) * (s + 4)) := by
  have h : 6 * (∫ x, x ^ 2 * (1 - x) ^ 2 ∂betaMeasure s 1) = mixCoeff s 4 2 := by
    rw [HilbertCoupling.beta_mixed_moment hs (by norm_num : (0 : ℝ) < 1)]
    norm_num [mixCoeff, Nat.choose]
  rw [← mul_right_inj' (by norm_num : (6 : ℝ) ≠ 0), h,
    mixCoeff_next hs (n := 3) (by decide), mixCoeff_next hs (n := 2) (by decide),
    mixCoeff_diag hs]
  push_cast
  field_simp
  ring

theorem fourth_fixed_point (hs : 0 < s) {m v w c : ℝ}
    (hf : m = ∫ x, x ^ 4 * m + (1 - x) ^ 4 * w +
      x ^ 2 * (1 - x) ^ 2 * (2 * (v / (s + 1)) * v + 4 * (c / (s + 1))) ∂betaMeasure s 1) :
    (s + 1) * (s + 2) * (s + 3) * m = s * (v ^ 2 + 2 * c) + 6 * w := by
  have h₁ : Integrable (fun x ↦ x ^ 4) (betaMeasure s 1) := by
    simpa using beta_power_integrable hs 4 0
  have h₂ : Integrable (fun x ↦ (1 - x) ^ 4) (betaMeasure s 1) := by
    simpa using beta_power_integrable hs 0 4
  have h₃ := beta_power_integrable hs 2 2
  rw [integral_add, integral_add, integral_mul_const, integral_mul_const, integral_mul_const,
    beta_power hs, beta_fourth_complement hs, beta_second_pair hs] at hf
  · push_cast at hf
    field_simp at hf
    linarith only [hf]
  · exact h₁.mul_const _
  · exact h₂.mul_const _
  · exact (h₁.mul_const _).add (h₂.mul_const _)
  · exact h₃.mul_const _

end CovarianceLoss.Dirichlet
