import CovarianceLoss.FabianLimit.ScaledLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv










namespace CovarianceLoss.FabianLimit

open Filter Finset
open scoped Topology

 
noncomputable def betaPlus (α β : ℝ) : ℝ := if α = 1 then β else 0

@[simp] theorem betaPlus_one (β : ℝ) : betaPlus 1 β = β := ite_eq_left rfl

 
noncomputable def powerStep (α : ℝ) (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ (-α)

theorem powerStep_pos (α : ℝ) (k : ℕ) : 0 < powerStep α k := Real.rpow_pos_of_pos (by positivity) _

theorem powerStep_one (k : ℕ) : powerStep 1 k = ((k : ℝ) + 1)⁻¹ := Real.rpow_neg_one _

theorem tendsto_natCast_add_one : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

 
theorem stepSizes_powerStep {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) : StepSizes (powerStep α) where
  nonneg k := (powerStep_pos α k).le
  tendsto_zero := (tendsto_rpow_neg_atTop h0).comp tendsto_natCast_add_one
  tendsto_sum := by
    refine tendsto_atTop_mono (fun n => sum_le_sum fun i _ => ?_) ExternalLimit.tendsto_harmonicSum
    rw [← powerStep_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
      (by linarith)

 
noncomputable def stepRatio (s : ℝ) (k : ℕ) : ℝ := (((k : ℝ) + 2) / (k + 1)) ^ s

theorem stepRatio_pos (s : ℝ) (k : ℕ) : 0 < stepRatio s k :=
  Real.rpow_pos_of_pos (by positivity) _

theorem stepRatio_eq (s : ℝ) (k : ℕ) : stepRatio s k = (1 + ((k : ℝ) + 1)⁻¹) ^ s := by
  rw [stepRatio]
  congr 1
  field_simp
  ring

theorem tendsto_stepRatio (s : ℝ) : Tendsto (stepRatio s) atTop (𝓝 1) := by
  have h1 : Tendsto (fun k : ℕ => 1 + ((k : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_add_one).const_add (1 : ℝ)
  have h2 := h1.rpow_const (p := s) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at h2
  exact h2.congr fun k => (stepRatio_eq s k).symm

 
theorem tendsto_mul_stepRatio_sub_one (s : ℝ) :
    Tendsto (fun k : ℕ => ((k : ℝ) + 1) * (stepRatio s k - 1)) atTop (𝓝 s) := by
  have hd : HasDerivAt (fun x : ℝ => x ^ s) s 1 := by
    simpa using Real.hasDerivAt_rpow_const (x := 1) (p := s) (Or.inl one_ne_zero)
  have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_add_one,
      .of_forall fun k => ?_⟩
    have : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    exact this.ne'
  refine (hd.tendsto_slope_zero.comp h1).congr fun k => ?_
  simp only [Function.comp_apply, inv_inv, smul_eq_mul, Real.one_rpow, stepRatio_eq]

 
theorem tendsto_drift_shift {α : ℝ} (h1 : α ≤ 1) (β : ℝ) :
    Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ α * (stepRatio (β / 2) k - 1)) atTop
      (𝓝 (betaPlus α β / 2)) := by
  rcases h1.eq_or_lt with rfl | h
  · simpa using tendsto_mul_stepRatio_sub_one (β / 2)
  · have e : betaPlus α β / 2 = 0 * (β / 2) := by simp [betaPlus, h.ne]
    rw [e]
    have h2 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ (-(1 - α))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - α)).comp tendsto_natCast_add_one
    refine (h2.mul (tendsto_mul_stepRatio_sub_one (β / 2))).congr fun k => ?_
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [← mul_assoc]
    congr 1
    calc ((k : ℝ) + 1) ^ (-(1 - α)) * ((k : ℝ) + 1)
        = ((k : ℝ) + 1) ^ (-(1 - α)) * ((k : ℝ) + 1) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ((k : ℝ) + 1) ^ α := by
        rw [← Real.rpow_add hk]
        congr 1
        ring

 
theorem rpow_succ_eq (s : ℝ) (k : ℕ) :
    ((k : ℝ) + 2) ^ s = stepRatio s k * ((k : ℝ) + 1) ^ s := by
  rw [stepRatio, ← Real.mul_rpow (by positivity) (by positivity), div_mul_cancel₀ _ (by positivity)]

theorem rpow_mul_powerStep (α : ℝ) (k : ℕ) : powerStep α k * ((k : ℝ) + 1) ^ α = 1 := by
  rw [powerStep, ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]

 
theorem rpow_mul_noise_weight (α β : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) ^ (β / 2) * ((k : ℝ) + 1) ^ (-(α + β) / 2) = √(powerStep α k) := by
  rw [powerStep, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    ← Real.rpow_add (by positivity)]
  congr 1
  ring

 
theorem rpow_mul_remainder_weight (α β : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) ^ (β / 2) * ((k : ℝ) + 1) ^ (-α - β / 2) = powerStep α k := by
  rw [powerStep, ← Real.rpow_add (by positivity)]
  congr 1
  ring

end CovarianceLoss.FabianLimit
