import CovarianceLoss.GeneralGains.KernelRuleCases
import CovarianceLoss.ParametricLimit.GaussianLimit











namespace CovarianceLoss.ParametricLimit

open Filter
open CovarianceLoss.GeneralGains CovarianceLoss.FixedKernel
open scoped Topology

 
noncomputable def harmonicStep (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹

theorem harmonicStep_pos (k : ℕ) : 0 < harmonicStep k := by
  unfold harmonicStep
  positivity



noncomputable def tailNorm (α : ℕ → ℝ) (n : ℕ) : ℝ := √(∑' k, laterSteps α n k ^ 2)

variable {α b : ℕ → ℝ} {c : ℝ}



theorem isScale_inv_tailNorm (h : IsScale α b c) (hc : 0 < c) :
    IsScale α (fun n => (tailNorm α n)⁻¹) 1 := by
  have h1 : ∀ᶠ n in atTop, 0 < b n ^ 2 * ∑' k, laterSteps α n k ^ 2 :=
    h.variance.eventually_const_lt hc
  have hT (n : ℕ) : 0 ≤ ∑' k, laterSteps α n k ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  refine ⟨h.summable, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [h1] with n hn
    have h2 : (∑' k, laterSteps α n k ^ 2) ≠ 0 := fun h0 => by simp [h0] at hn
    change 1 = ((√(∑' k, laterSteps α n k ^ 2))⁻¹) ^ 2 * ∑' k, laterSteps α n k ^ 2
    rw [inv_pow, Real.sq_sqrt (hT n), inv_mul_cancel₀ h2]
  · have h2 : Tendsto (fun n => (√(b n ^ 2 * ∑' k, laterSteps α n k ^ 2))⁻¹) atTop (𝓝 (√c)⁻¹) :=
      (h.variance.sqrt).inv₀ (Real.sqrt_pos.2 hc).ne'
    have h3 := h.negligible.mul h2
    rw [zero_mul] at h3
    refine h3.congr' ?_
    filter_upwards [h1] with n hn
    have h4 : b n ≠ 0 := fun h0 => by simp [h0] at hn
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, tailNorm,
      abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), mul_inv]
    have h5 : |b n| * |b n|⁻¹ = 1 := mul_inv_cancel₀ (abs_ne_zero.2 h4)
    calc |b n| * (⨆ k, α (n + k)) * (|b n|⁻¹ * (√(∑' k, laterSteps α n k ^ 2))⁻¹)
        = (|b n| * |b n|⁻¹) * ((√(∑' k, laterSteps α n k ^ 2))⁻¹ * ⨆ k, α (n + k)) := by ring
      _ = _ := by rw [h5, one_mul]

 
theorem isScale_const_mul (h : IsScale α b c) {a : ℝ} (ha : 0 ≤ a) :
    IsScale (fun k => a * α k) b (a ^ 2 * c) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [mul_pow] using h.summable.mul_left (a ^ 2)
  · refine (h.variance.const_mul (a ^ 2)).congr fun n => ?_
    simp only [mul_pow]
    rw [tsum_mul_left]
    ring
  · have h1 := h.negligible.const_mul a
    rw [mul_zero] at h1
    refine h1.congr fun n => ?_
    rw [← Real.mul_iSup_of_nonneg ha]
    ring

 
theorem isScale_harmonicStep_sqrt : IsScale harmonicStep (fun n : ℕ => √(n : ℝ)) 1 := by
  have h1 := isScale_sqrt (gainCondition_harmonic 0) fun n => by
    simp only [sub_le_self_iff]
    positivity
  have h2 : harmonicStep = fun n : ℕ => ((n : ℝ) + 1)⁻¹ := rfl
  rw [h2]
  simpa only [sub_sub_cancel, zero_add, one_pow] using h1

 
theorem isScale_harmonicStep : IsScale harmonicStep (fun n => (tailNorm harmonicStep n)⁻¹) 1 :=
  isScale_inv_tailNorm isScale_harmonicStep_sqrt one_pos

theorem tailNorm_harmonicStep_pos (n : ℕ) : 0 < tailNorm harmonicStep n := by
  refine Real.sqrt_pos.2 (Summable.tsum_pos ?_ (fun _ => sq_nonneg _) 0 ?_)
  · have h1 := (summable_nat_add_iff n).2 isScale_harmonicStep_sqrt.summable
    simpa only [laterSteps, add_comm n] using h1
  · exact pow_pos (harmonicStep_pos _) 2

end CovarianceLoss.ParametricLimit
