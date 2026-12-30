import CovarianceLoss.FabianLimit.ScalarLimit
import CovarianceLoss.Intervention.FairCoin















namespace CovarianceLoss.FabianLimit

open Filter MeasureTheory ProbabilityTheory Topology
open CovarianceLoss.Intervention (fairCoin)

 
def coinSign (b : Bool) : ℝ := if b then 1 else -1

theorem coinSign_mul_self (b : Bool) : coinSign b * coinSign b = 1 := by
  cases b <;> simp [coinSign]

theorem integral_fairCoin (h : Bool → ℝ) : ∫ b, h b ∂fairCoin = (h true + h false) / 2 := by
  have h1 (b : Bool) : Integrable h ((2⁻¹ : ENNReal) • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [fairCoin, integral_add_measure (h1 _) (h1 _), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

theorem integral_coinSign : ∫ b, coinSign b ∂fairCoin = 0 := by
  rw [integral_fairCoin]
  simp [coinSign]

theorem variance_coinSign : Var[coinSign; fairCoin] = 1 := by
  rw [variance_eq_integral (measurable_of_countable _).aemeasurable, integral_coinSign,
    integral_fairCoin]
  norm_num [coinSign]

 
noncomputable def currentMultiplier (k : ℕ) (ω : ℕ → Bool) : ℝ :=
  1 + (√((k : ℝ) + 1))⁻¹ * coinSign (ω k)

 
noncomputable def currentState : ℕ → (ℕ → Bool) → ℝ
  | 0, _ => 0
  | k + 1, ω => currentState k ω - ((k : ℝ) + 1)⁻¹ * currentState k ω +
      ((k : ℝ) + 1)⁻¹ * (currentMultiplier k ω * coinSign (ω k))

theorem measurable_currentState (k : ℕ) : Measurable (currentState k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have h1 : Measurable fun ω : ℕ → Bool => coinSign (ω k) :=
      (measurable_of_countable coinSign).comp (measurable_pi_apply k)
    exact (ih.sub (ih.const_mul _)).add
      ((((h1.const_mul _).const_add 1).mul h1).const_mul _)

 
theorem abs_currentMultiplier_sub_one (k : ℕ) (ω : ℕ → Bool) :
    |currentMultiplier k ω - 1| = (√((k : ℝ) + 1))⁻¹ := by
  have h1 : |coinSign (ω k)| = 1 := by cases ω k <;> simp [coinSign]
  rw [currentMultiplier, add_sub_cancel_left, abs_mul, h1, mul_one,
    abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]

 
theorem currentState_tendstoInDistribution :
    TendstoInDistribution (fun (n : ℕ) ω => √n * currentState n ω) atTop id
      (fun _ => Measure.infinitePi fun _ : ℕ => fairCoin) (gaussianReal 2 1) := by
  have h := tendstoInDistribution_iid (P := fairCoin) (f := coinSign) (x := currentState)
    (r := fun _ => 1) (p := fun _ => 1) (e := fun k => (√((k : ℝ) + 1))⁻¹) (g := 1) (c := 1)
    (t := 1) (measurable_of_countable _)
    (MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 1 (.of_forall fun b => by
      cases b <;> simp [coinSign])) (by norm_num) tendsto_const_nhds tendsto_const_nhds
    (tendsto_const_nhds.congr fun k => (mul_inv_cancel₀ (by positivity)).symm)
    (fun k => (measurable_currentState k).aestronglyMeasurable)
    fun k => .of_forall fun ω => by
      have h1 := coinSign_mul_self (ω k)
      rw [integral_coinSign, currentState, currentMultiplier]
      linear_combination ((k : ℝ) + 1)⁻¹ * (√((k : ℝ) + 1))⁻¹ * h1
  have h2 : ((1 : ℝ) ^ 2 * Var[coinSign; fairCoin] / (2 * 1 - 1)).toNNReal = 1 := by
    rw [variance_coinSign]
    norm_num
  have h3 : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
  rwa [h2, h3] at h



theorem not_tendstoInDistribution_printed :
    ¬ TendstoInDistribution (fun (n : ℕ) ω => √n * currentState n ω) atTop id
      (fun _ => Measure.infinitePi fun _ : ℕ => fairCoin) (gaussianReal 0 1) := by
  intro h
  have h1 := tendstoInDistribution_unique _ h currentState_tendstoInDistribution
  rw [Measure.map_id, Measure.map_id] at h1
  have h2 := congrArg (fun ν : Measure ℝ => ∫ y, y ∂ν) h1
  simp only [integral_id_gaussianReal] at h2
  norm_num at h2

end CovarianceLoss.FabianLimit
