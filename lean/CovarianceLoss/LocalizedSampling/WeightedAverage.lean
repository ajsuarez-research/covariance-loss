import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics










namespace CovarianceLoss.LocalizedSampling

open Finset Filter
open scoped Topology

variable {s : ℝ}

 
theorem mul_rpow_sub_one_le (hs : 0 ≤ s) (hs1 : s ≤ 1) (k : ℕ) :
    s * ((k : ℝ) + 1) ^ (s - 1) ≤ ((k : ℝ) + 1) ^ s - (k : ℝ) ^ s := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have h1 := rpow_one_add_le_one_add_mul_self (s := -((k : ℝ) + 1)⁻¹) (p := s)
    (by
      rw [neg_le_neg_iff]
      exact inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])) hs hs1
  have h2 : 1 + -((k : ℝ) + 1)⁻¹ = k / (k + 1) := by
    field_simp
    ring
  rw [h2, Real.div_rpow k.cast_nonneg hk.le, div_le_iff₀ (Real.rpow_pos_of_pos hk s)] at h1
  have h3 : ((k : ℝ) + 1) ^ (s - 1) = ((k : ℝ) + 1) ^ s * ((k : ℝ) + 1)⁻¹ := by
    rw [Real.rpow_sub_one hk.ne', div_eq_mul_inv]
  rw [h3]
  linarith

 
theorem rpow_sub_one_le (hs : 0 ≤ s) (hs1 : s ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ (s - 1) ≤ 2 * ((k : ℝ) + 1) ^ (s - 1) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (2 * (k : ℝ)) ^ (s - 1) ≤ ((k : ℝ) + 1) ^ (s - 1) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  rw [Real.mul_rpow (by norm_num) hk0.le] at h1
  have h2 : (2 : ℝ)⁻¹ ≤ 2 ^ (s - 1) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hk0.le (s - 1))
  linarith

 
theorem sum_rpow_le (hs : 0 < s) (hs1 : s ≤ 1) {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    ∑ k ∈ Ico N n, (k : ℝ) ^ (s - 1) ≤ 2 / s * (n : ℝ) ^ s := by
  rcases le_or_gt n N with h | h
  · rw [Ico_eq_empty_of_le h, sum_empty]
    positivity
  · have h1 (k : ℕ) (hk : k ∈ Ico N n) :
        (k : ℝ) ^ (s - 1) ≤ 2 / s * (((k + 1 : ℕ) : ℝ) ^ s - (k : ℝ) ^ s) := by
      have h2 := rpow_sub_one_le hs.le hs1 (hN.trans (mem_Ico.1 hk).1)
      have h3 := mul_rpow_sub_one_le hs.le hs1 k
      have h4 : ((k : ℝ) + 1) ^ (s - 1) ≤ (((k : ℝ) + 1) ^ s - (k : ℝ) ^ s) / s := by
        rw [le_div_iff₀ hs]
        linarith
      push_cast
      calc (k : ℝ) ^ (s - 1) ≤ 2 * ((((k : ℝ) + 1) ^ s - (k : ℝ) ^ s) / s) :=
            h2.trans (mul_le_mul_of_nonneg_left h4 (by norm_num))
        _ = _ := by ring
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum, sum_Ico_sub (fun k : ℕ => (k : ℝ) ^ s) h.le]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := Real.rpow_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) s
    linarith

 
theorem tendsto_weighted_average (hs : 0 < s) (hs1 : s ≤ 1) {N : ℕ} (hN : 1 ≤ N) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-s) * ∑ k ∈ Ico N n, (k : ℝ) ^ (s - 1) * ε k) atTop
      (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have hc : 0 < η * s / 4 := by positivity
  obtain ⟨L₀, hL₀⟩ := Metric.tendsto_atTop.1 hε _ hc
  set L := max L₀ N with hL
  have hNL : N ≤ L := le_max_right _ _
  have hsmall (k : ℕ) (hk : L ≤ k) : |ε k| ≤ η * s / 4 := by
    have h := hL₀ k ((le_max_left _ _).trans hk)
    rw [Real.dist_eq, sub_zero] at h
    exact h.le
  set K := ∑ k ∈ Ico N L, (k : ℝ) ^ (s - 1) * ε k with hK
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-s) * |K|) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop hs).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const |K|
    rw [zero_mul] at h
    exact h
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    ((h1.eventually (eventually_lt_nhds (show (0 : ℝ) < η / 2 by positivity))).and
      (eventually_ge_atTop (max L 1)))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨h2, h3⟩ := hn₀ n hn
  have hLn : L ≤ n := (le_max_left _ _).trans h3
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (le_max_right L 1).trans h3
  have h4 : |∑ k ∈ Ico L n, (k : ℝ) ^ (s - 1) * ε k| ≤ η / 2 * (n : ℝ) ^ s := by
    calc |∑ k ∈ Ico L n, (k : ℝ) ^ (s - 1) * ε k|
        ≤ ∑ k ∈ Ico L n, |(k : ℝ) ^ (s - 1) * ε k| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Ico L n, (k : ℝ) ^ (s - 1) * (η * s / 4) := by
          refine sum_le_sum fun k hk => ?_
          have h5 := Real.rpow_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (s - 1)
          rw [abs_mul, abs_of_nonneg h5]
          exact mul_le_mul_of_nonneg_left (hsmall k (mem_Ico.1 hk).1) h5
      _ ≤ (2 / s * (n : ℝ) ^ s) * (η * s / 4) := by
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (sum_rpow_le hs hs1 (hN.trans hNL) n) hc.le
      _ = η / 2 * (n : ℝ) ^ s := by
          field_simp
          ring
  have h6 : 0 < (n : ℝ) ^ (-s) := Real.rpow_pos_of_pos hn0 _
  have h7 : (n : ℝ) ^ (-s) * (n : ℝ) ^ s = 1 := by
    rw [← Real.rpow_add hn0, neg_add_cancel, Real.rpow_zero]
  rw [Real.dist_eq, sub_zero, ← sum_Ico_consecutive _ hNL hLn, ← hK, mul_add]
  calc |(n : ℝ) ^ (-s) * K + (n : ℝ) ^ (-s) * ∑ k ∈ Ico L n, (k : ℝ) ^ (s - 1) * ε k|
      ≤ (n : ℝ) ^ (-s) * |K| + (n : ℝ) ^ (-s) * |∑ k ∈ Ico L n, (k : ℝ) ^ (s - 1) * ε k| := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_pos h6]
    _ ≤ (n : ℝ) ^ (-s) * |K| + (n : ℝ) ^ (-s) * (η / 2 * (n : ℝ) ^ s) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 h6.le)
    _ = (n : ℝ) ^ (-s) * |K| + η / 2 := by
        have e : (n : ℝ) ^ (-s) * (η / 2 * (n : ℝ) ^ s) =
            η / 2 * ((n : ℝ) ^ (-s) * (n : ℝ) ^ s) := by ring
        rw [e, h7, mul_one]
    _ < η := by linarith

end CovarianceLoss.LocalizedSampling
