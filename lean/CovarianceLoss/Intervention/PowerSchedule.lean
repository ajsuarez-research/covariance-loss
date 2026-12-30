import CovarianceLoss.Intervention.GridDensity
import CovarianceLoss.Intervention.Overlap
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Base













namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset Asymptotics
open scoped ENNReal Topology

 
theorem tendsto_sum_div_sqrt {u : ℕ → ℝ}
    (h : Tendsto (fun i : ℕ => u i * √(i + 1)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, u i) / √n) atTop (𝓝 0) := by
  have h1 : u =o[atTop] fun i : ℕ => (√((i : ℝ) + 1))⁻¹ := by
    refine (isLittleO_iff_tendsto fun i hi => ?_).2 (h.congr fun i => by rw [div_inv_eq_mul])
    exact absurd hi (inv_ne_zero (Real.sqrt_ne_zero'.2 (by positivity)))
  have hlow (n : ℕ) : √n ≤ ∑ i ∈ range n, (√((i : ℝ) + 1))⁻¹ := by
    have h2 : ∀ i ∈ range n, (√(n : ℝ))⁻¹ ≤ (√((i : ℝ) + 1))⁻¹ := fun i hi =>
      inv_anti₀ (Real.sqrt_pos.2 (by positivity))
        (Real.sqrt_le_sqrt (by exact_mod_cast mem_range.1 hi))
    have h3 := card_nsmul_le_sum _ _ _ h2
    rw [card_range, nsmul_eq_mul] at h3
    refine le_trans (le_of_eq ?_) h3
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · rw [← div_eq_mul_inv, Real.div_sqrt]
  have hup (n : ℕ) : ∑ i ∈ range n, (√((i : ℝ) + 1))⁻¹ ≤ 6 * √n := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    have h2 := sum_inv_sqrt_le (a := 1) (p := 0) (q := n) (by simp) (Nat.zero_le n)
    rw [← range_eq_Ico] at h2
    simp_rw [add_comm (1 : ℝ)] at h2
    have h3 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h4 : √((n : ℝ) + 1) ≤ 2 * √n := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
        ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have h2 : Tendsto (fun n : ℕ => ∑ i ∈ range n, (√((i : ℝ) + 1))⁻¹) atTop atTop :=
    tendsto_atTop_mono hlow (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h3 := h1.sum_range (fun i => inv_nonneg.2 (Real.sqrt_nonneg _)) h2
  have h4 : (fun n : ℕ => ∑ i ∈ range n, (√((i : ℝ) + 1))⁻¹) =O[atTop] fun n : ℕ => √(n : ℝ) := by
    refine IsBigO.of_bound 6 (Eventually.of_forall fun n => ?_)
    rw [Real.norm_of_nonneg (sum_nonneg fun i _ => inv_nonneg.2 (Real.sqrt_nonneg _)),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact hup n
  exact (h3.trans_isBigO h4).tendsto_div_nhds_zero

 
def PowerLaw (J : ℕ → ℕ) (γ c C : ℝ) : Prop :=
  ∀ i : ℕ, c * ((i : ℝ) + 1) ^ (-γ) ≤ cellWidth J i ∧ cellWidth J i ≤ C * ((i : ℝ) + 1) ^ (-γ)

 
theorem tendsto_succ_rpow_neg {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun i : ℕ => ((i : ℝ) + 1) ^ (-δ)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hδ).comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

namespace PowerLaw

variable {J : ℕ → ℕ} {γ c C : ℝ}

theorem tendsto_cellWidth (h : PowerLaw J γ c C) (hγ : 0 < γ) :
    Tendsto (cellWidth J) atTop (𝓝 0) := by
  have h1 := (tendsto_succ_rpow_neg hγ).const_mul C
  rw [mul_zero] at h1
  exact squeeze_zero (fun i => (cellWidth_pos J i).le) (fun i => (h i).2) h1

 
theorem tendsto_sum_cellWidth (h : PowerLaw J γ c C) (hγ : 1 / 2 < γ) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, cellWidth J i) / √n) atTop (𝓝 0) := by
  refine tendsto_sum_div_sqrt ?_
  have h1 := (tendsto_succ_rpow_neg (δ := γ - 1 / 2) (by linarith)).const_mul C
  rw [mul_zero] at h1
  refine squeeze_zero (fun i => mul_nonneg (cellWidth_pos J i).le (Real.sqrt_nonneg _))
    (fun i => ?_) h1
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  refine (mul_le_mul_of_nonneg_right (h i).2 (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hi]
  congr 2
  ring

 
theorem tendsto_sum_cellWidth_sq (h : PowerLaw J γ c C) (hγ : 1 / 4 < γ) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, cellWidth J i ^ 2) / √n) atTop (𝓝 0) := by
  refine tendsto_sum_div_sqrt ?_
  have h1 := (tendsto_succ_rpow_neg (δ := 2 * γ - 1 / 2) (by linarith)).const_mul (C ^ 2)
  rw [mul_zero] at h1
  refine squeeze_zero (fun i => mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)) (fun i => ?_) h1
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (cellWidth_pos J i).le (h i).2 2)
    (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_eq_rpow, mul_pow, ← Real.rpow_natCast (_ ^ (-γ)), ← Real.rpow_mul hi.le, mul_assoc,
    ← Real.rpow_add hi]
  congr 2
  push_cast
  ring

 
theorem summable_cellWidth (h : PowerLaw J γ c C) (hc : 0 < c) (hγ : γ < 1) {a : ℝ} (ha : 0 < a) :
    Summable fun i : ℕ => (cellWidth J i * (a + i + 1) ^ 2)⁻¹ := by
  have h1 : Summable fun i : ℕ => ((i : ℝ) + 1) ^ (γ - 2) := by
    have h2 := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith : γ - 2 < -1))
    exact h2.congr fun i => by push_cast; rfl
  refine (h1.mul_left c⁻¹).of_nonneg_of_le
    (fun i => inv_nonneg.2 (mul_nonneg (cellWidth_pos J i).le (sq_nonneg _))) fun i => ?_
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have h3 : c⁻¹ * ((i : ℝ) + 1) ^ (γ - 2) = (c * ((i : ℝ) + 1) ^ (-γ) * ((i : ℝ) + 1) ^ 2)⁻¹ := by
    rw [mul_assoc, mul_inv, ← Real.rpow_natCast _ 2, ← Real.rpow_add hi, ← Real.rpow_neg hi.le]
    congr 2
    push_cast
    ring
  rw [h3]
  refine inv_anti₀ (by positivity) ?_
  exact mul_le_mul (h i).1 (pow_le_pow_left₀ hi.le (by linarith) 2) (by positivity)
    (cellWidth_pos J i).le

end PowerLaw

 
noncomputable def powerSchedule (γ : ℝ) (i : ℕ) : ℕ :=
  ⌊γ * Real.logb 2 ((i : ℝ) + 1)⌋₊

theorem monotone_powerSchedule {γ : ℝ} (hγ : 0 ≤ γ) :
    Monotone (powerSchedule γ) := fun i m him => by
  refine Nat.floor_mono (mul_le_mul_of_nonneg_left ?_ hγ)
  exact Real.logb_le_logb_of_le one_lt_two (by positivity) (by exact_mod_cast Nat.succ_le_succ him)



theorem powerLaw_powerSchedule {γ : ℝ} (hγ : 0 ≤ γ) : PowerLaw (powerSchedule γ) γ 1 2 := by
  intro i
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have h1 : ((i : ℝ) + 1) ^ (-γ) = 2 ^ (-(γ * Real.logb 2 ((i : ℝ) + 1))) := by
    rw [mul_comm, ← mul_neg, Real.rpow_mul zero_le_two, Real.rpow_logb two_pos (by norm_num) hi]
  have h2 : 0 ≤ γ * Real.logb 2 ((i : ℝ) + 1) :=
    mul_nonneg hγ (Real.logb_nonneg one_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) i]))
  have h3 : cellWidth (powerSchedule γ) i = 2 ^ (-(powerSchedule γ i : ℝ)) := by
    rw [cellWidth, Real.rpow_neg zero_le_two, Real.rpow_natCast]
  rw [h1, h3, one_mul]
  constructor
  · exact Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (Nat.floor_le h2))
  · rw [show (2 : ℝ) * 2 ^ (-(γ * Real.logb 2 ((i : ℝ) + 1))) =
      2 ^ (1 + -(γ * Real.logb 2 ((i : ℝ) + 1))) by rw [Real.rpow_add two_pos, Real.rpow_one]]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have h4 := (Nat.lt_floor_add_one (γ * Real.logb 2 ((i : ℝ) + 1))).le
    rw [powerSchedule]
    linarith

end CovarianceLoss.Intervention
