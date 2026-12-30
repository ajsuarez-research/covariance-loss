import CovarianceLoss.FabianLimit.PowerSteps
import CovarianceLoss.PersistentCoverage.ScoreIdentities
















namespace CovarianceLoss.AveragedLimit

open Filter Finset CovarianceLoss.FabianLimit
open scoped Topology



structure SlowSteps (γ : ℕ → ℝ) : Prop where
  pos : ∀ n, 0 < γ n
  tendsto_zero : Tendsto γ atTop (𝓝 0)
  tendsto_ratio : Tendsto (fun n => (γ n - γ (n + 1)) / γ n ^ 2) atTop (𝓝 0)

variable {γ : ℕ → ℝ}

 
theorem SlowSteps.tendsto_inv_sub (h : SlowSteps γ) :
    Tendsto (fun n => (γ (n + 1))⁻¹ - (γ n)⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => γ (n + 1) / γ n) atTop (𝓝 1) := by
    have h2 : Tendsto (fun n => 1 - γ n * ((γ n - γ (n + 1)) / γ n ^ 2)) atTop (𝓝 1) := by
      simpa using (h.tendsto_zero.mul h.tendsto_ratio).const_sub 1
    refine h2.congr fun n => ?_
    have := (h.pos n).ne'
    field_simp
    ring
  have h3 := h.tendsto_ratio.div h1 one_ne_zero
  rw [zero_div] at h3
  refine h3.congr fun n => ?_
  have h4 := (h.pos n).ne'
  have h5 := (h.pos (n + 1)).ne'
  simp only [Pi.div_apply]
  field_simp

 
theorem tendsto_inv_div (h : Tendsto (fun n => (γ (n + 1))⁻¹ - (γ n)⁻¹) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (γ n)⁻¹) atTop (𝓝 0) := by
  have h1 := h.cesaro.add
    ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (γ 0)⁻¹)
  rw [zero_mul, add_zero] at h1
  refine h1.congr fun n => ?_
  rw [sum_range_sub fun n => (γ n)⁻¹]
  simp only [Function.comp_apply]
  ring

 
theorem tendsto_sum_of_inv_sub (h0 : ∀ n, 0 < γ n)
    (h : Tendsto (fun n => (γ (n + 1))⁻¹ - (γ n)⁻¹) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ i ∈ range n, γ i) atTop atTop := by
  refine (not_summable_iff_tendsto_nat_atTop_of_nonneg fun n => (h0 n).le).1 fun hs => ?_
  refine Real.not_summable_natCast_inv (Summable.of_norm_bounded_eventually_nat hs ?_)
  filter_upwards [(tendsto_inv_div h).eventually_le_const one_pos, eventually_gt_atTop 0]
    with n hn hn0
  have h1 : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [Real.norm_of_nonneg (inv_nonneg.2 h1.le)]
  refine inv_le_of_inv_le₀ (h0 n) ?_
  have h2 := mul_le_mul_of_nonneg_left hn h1.le
  rwa [← mul_assoc, mul_inv_cancel₀ h1.ne', one_mul, mul_one] at h2

theorem SlowSteps.stepSizes (h : SlowSteps γ) : StepSizes γ where
  nonneg n := (h.pos n).le
  tendsto_zero := h.tendsto_zero
  tendsto_sum := tendsto_sum_of_inv_sub h.pos h.tendsto_inv_sub

 
theorem slowSteps_powerStep {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : SlowSteps (powerStep α) where
  pos := powerStep_pos α
  tendsto_zero := (stepSizes_powerStep h0 h1.le).tendsto_zero
  tendsto_ratio := by
    refine (PersistentCoverage.tendsto_gain_ratio_rpow h0.le h1).congr fun n => ?_
    simp only [powerStep, Nat.cast_add, Nat.cast_one]



theorem not_slowSteps_harmonic {a : ℝ} (ha : 0 < a) :
    ¬ SlowSteps fun n : ℕ => 1 / (a + n + 1) := fun h =>
  one_ne_zero (tendsto_nhds_unique (PersistentCoverage.tendsto_gain_ratio ha) h.tendsto_ratio)

end CovarianceLoss.AveragedLimit
