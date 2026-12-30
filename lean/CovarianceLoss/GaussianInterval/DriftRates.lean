import CovarianceLoss.GaussianInterval.HarmonicLimit
import CovarianceLoss.GaussianInterval.PowerLaw
import CovarianceLoss.Intervention.PowerSchedule










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

section Numbers

variable {d : ℕ → ℝ}

theorem rpow_three_halves_mul {x : ℝ} (hx : 0 < x) :
    x ^ (-(1 + 1 / 2) : ℝ) * (x * √x) = 1 := by
  have h1 : x * √x = x ^ (1 + 1 / 2 : ℝ) := by
    rw [Real.rpow_add hx, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [h1, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]

 
theorem exists_tail_le (hd : Tendsto (fun i : ℕ => ((i : ℝ) + 1) * √((i : ℝ) + 1) * d i) atTop
    (𝓝 0)) {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, 1 ≤ N ∧ ∀ n, N ≤ n →
      ∑' j, ENNReal.ofReal (d (n + j)) ≤ ENNReal.ofReal (2 * ε * (√(n : ℝ))⁻¹) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hd.eventually (ge_mem_nhds hε))
  refine ⟨max N 1, le_max_right _ _, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (le_max_right N 1).trans hn
  have h1 (j : ℕ) : d (n + j) ≤ ε * ((n : ℝ) + j + 1) ^ (-(1 + 1 / 2) : ℝ) := by
    have h2 := hN (n + j) (((le_max_left N 1).trans hn).trans (Nat.le_add_right n j))
    push_cast at h2
    have h3 : (0 : ℝ) < (n : ℝ) + j + 1 := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg h3.le (-(1 + 1 / 2) : ℝ))
    rw [← mul_assoc, rpow_three_halves_mul h3, one_mul] at h4
    rwa [mul_comm ε]
  have h2 := summable_rpow_shift (s := 1 / 2) (by norm_num) hn0
  have h3 := tsum_rpow_shift_le (s := 1 / 2) (by norm_num) hn0
  refine (tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal (h1 j)).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (h2.mul_left ε), tsum_mul_left]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (mul_le_mul_of_nonneg_left h3 hε.le).trans (le_of_eq ?_)
  rw [Real.rpow_neg hn0.le, ← Real.sqrt_eq_rpow]
  ring

 
theorem tsum_ofReal_ne_top_of_rate
    (hd : Tendsto (fun i : ℕ => ((i : ℝ) + 1) * √((i : ℝ) + 1) * d i) atTop (𝓝 0)) :
    ∑' i, ENNReal.ofReal (d i) ≠ ∞ := by
  obtain ⟨N, -, hN⟩ := exists_tail_le hd one_pos
  have h1 : ∑ i ∈ range N, ENNReal.ofReal (d i) + ∑' j, ENNReal.ofReal (d (j + N)) =
      ∑' i, ENNReal.ofReal (d i) :=
    CompleteLattice.summable.sum_add_tsum_nat_add' (f := fun i => ENNReal.ofReal (d i))
  rw [← h1]
  refine ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun i _ => ENNReal.ofReal_ne_top, ?_⟩
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans (le_of_eq ?_) (hN N le_rfl))
  exact tsum_congr fun j => by rw [add_comm]

 
theorem tendsto_sqrt_mul_tail_of_rate
    (hd : Tendsto (fun i : ℕ => ((i : ℝ) + 1) * √((i : ℝ) + 1) * d i) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ENNReal.ofReal √(n : ℝ) * ∑' j, ENNReal.ofReal (d (n + j))) atTop
      (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have h0 : min ε 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have h1 : 0 < (min ε 1).toReal := ENNReal.toReal_pos (lt_min hε one_pos).ne' h0
  obtain ⟨N, hN1, hN⟩ := exists_tail_le hd (half_pos h1)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hN1.trans hn
  refine (mul_le_mul_right (hN n hn) _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_div_cancel₀ _ (two_ne_zero), mul_comm,
    inv_mul_cancel_right₀ (Real.sqrt_pos.2 hn0).ne', ENNReal.ofReal_toReal h0]
  exact min_le_left _ _

 
theorem tendsto_weighted_sum_of_rate
    (hd : Tendsto (fun i : ℕ => ((i : ℝ) + 1) * √((i : ℝ) + 1) * d i) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, ((i : ℝ) + 1) * d i) / √(n : ℝ)) atTop (𝓝 0) :=
  Intervention.tendsto_sum_div_sqrt (hd.congr fun i => by ring)

end Numbers

 
theorem tendsto_rate_of_sq {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {δ : ℕ → Ω → ℝ} (h2 : ∀ k, MemLp (δ k) 2 μ)
    (h : Tendsto (fun k : ℕ => (k : ℝ) ^ 3 * ∫ ω, δ k ω ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => ((k : ℝ) + 1) * √((k : ℝ) + 1) * ∫ ω, |δ k ω| ∂μ) atTop (𝓝 0) := by
  have h1 := (Real.continuous_sqrt.tendsto _).comp (h.const_mul 8)
  rw [mul_zero, Real.sqrt_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun k => mul_nonneg (by positivity)
    (integral_nonneg fun ω => abs_nonneg _)) ?_ h1
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h3 := integral_abs_le_sqrt (h2 k) le_rfl
  have h4 : 0 ≤ ∫ ω, δ k ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
  rw [Function.comp_apply]
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt h4, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ h4
  nlinarith [sq_nonneg ((k : ℝ) - 1), mul_nonneg (sub_nonneg.2 hk1) (sub_nonneg.2 hk1),
    mul_nonneg (sub_nonneg.2 hk1) (mul_nonneg (by linarith : (0 : ℝ) ≤ k) (by linarith :
      (0 : ℝ) ≤ k))]

end CovarianceLoss.GaussianInterval
