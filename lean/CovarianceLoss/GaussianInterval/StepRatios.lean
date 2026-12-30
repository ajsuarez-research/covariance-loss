import CovarianceLoss.SpectralCollapse.PowerSteps













namespace CovarianceLoss.GaussianInterval

open Filter
open CovarianceLoss.SpectralCollapse
open scoped Topology

variable {a ζ : ℝ}



theorem power_ratio_bounds (ha : 0 ≤ a) (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1) (i : ℕ) :
    1 ≤ StepWeights.power ha h0 i / StepWeights.power ha h0 (i + 1) ∧
      StepWeights.power ha h0 i / StepWeights.power ha h0 (i + 1) ≤ 1 + (a + i + 1)⁻¹ := by
  have hN (i : ℕ) : (0 : ℝ) < a + i + 1 := by positivity
  have h2 : StepWeights.power ha h0 i / StepWeights.power ha h0 (i + 1) =
      (1 + (a + i + 1)⁻¹) ^ ζ := by
    rw [StepWeights.power_apply, StepWeights.power_apply, Real.rpow_neg (hN i).le,
      Real.rpow_neg (hN (i + 1)).le, div_eq_mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv,
      ← Real.div_rpow (hN (i + 1)).le (hN i).le]
    congr 1
    have := (hN i).ne'
    push_cast
    field_simp
    ring
  have h3 : (0 : ℝ) ≤ (a + i + 1)⁻¹ := inv_nonneg.2 (hN i).le
  rw [h2]
  refine ⟨Real.one_le_rpow (by linarith) h0, ?_⟩
  refine (rpow_one_add_le_one_add_mul_self (by linarith) h0 h1).trans ?_
  nlinarith

 
theorem tendsto_inv_div_power (ha : 0 ≤ a) (h0 : 0 ≤ ζ) (h1 : ζ < 1) :
    Tendsto (fun i : ℕ => (a + i + 1)⁻¹ / StepWeights.power ha h0 i) atTop (𝓝 0) := by
  have hN : Tendsto (fun i : ℕ => a + (i : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  refine ((tendsto_rpow_neg_atTop (sub_pos.2 h1)).comp hN).congr fun i => ?_
  have hi : (0 : ℝ) < a + i + 1 := by positivity
  rw [Function.comp_apply, StepWeights.power_apply, ← Real.rpow_neg_one, ← Real.rpow_sub hi]
  congr 1
  ring

 
theorem tendsto_power_ratio_sub_one_div (ha : 0 ≤ a) (h0 : 0 ≤ ζ) (h1 : ζ < 1) :
    Tendsto (fun i : ℕ => (StepWeights.power ha h0 i / StepWeights.power ha h0 (i + 1) - 1) /
      StepWeights.power ha h0 i) atTop (𝓝 0) := by
  refine squeeze_zero (fun i => div_nonneg (sub_nonneg.2 (power_ratio_bounds ha h0 h1.le i).1)
    ((StepWeights.power ha h0).nonneg i)) (fun i => ?_) (tendsto_inv_div_power ha h0 h1)
  exact div_le_div_of_nonneg_right (by linarith [(power_ratio_bounds ha h0 h1.le i).2])
    ((StepWeights.power ha h0).nonneg i)

end CovarianceLoss.GaussianInterval
