import Mathlib.Analysis.SpecificLimits.Basic










namespace CovarianceLoss.Interior

open Filter Finset
open scoped Topology

variable {c : ℕ → ℝ}

theorem sum_range_le_of_window (h0 : ∀ i, 0 ≤ c i) {ε : ℝ} (hε : 0 ≤ ε) {N : ℕ} (hN : 0 < N)
    (h : ∀ m, N ≤ m → ∑ i ∈ Icc m (2 * m), c i ≤ ε * m) (n : ℕ) :
    ∑ i ∈ range n, c i ≤ ∑ i ∈ range (2 * N), c i + 2 * ε * n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n (2 * N) with hn | hn
    · have h1 := sum_le_sum_of_subset_of_nonneg (range_mono hn.le) fun i _ _ => h0 i
      have h2 : 0 ≤ 2 * ε * n := by positivity
      linarith
    · have hm : N ≤ n / 2 := by omega
      have hsub : range n ⊆ range (n / 2) ∪ Icc (n / 2) (2 * (n / 2)) := by
        intro i hi
        rw [mem_union, mem_range, mem_Icc]
        rw [mem_range] at hi
        omega
      have h1 := sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => h0 i
      have h7 := sum_union_inter (s₁ := range (n / 2)) (s₂ := Icc (n / 2) (2 * (n / 2))) (f := c)
      have h8 := sum_nonneg fun i (_ : i ∈ range (n / 2) ∩ Icc (n / 2) (2 * (n / 2))) => h0 i
      have h2 := ih (n / 2) (by omega)
      have h3 := h _ hm
      have h4 : ((n / 2 : ℕ) : ℝ) ≤ n / 2 := Nat.cast_div_le
      have h5 : 0 ≤ ε * (n / 2 - (n / 2 : ℕ)) := mul_nonneg hε (by linarith)
      have h6 : 0 ≤ ε * n := by positivity
      nlinarith

 
theorem tendsto_average_of_window (h0 : ∀ i, 0 ≤ c i)
    (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Icc n (2 * n), c i) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, c i) atTop (𝓝 0) := by
  refine tendsto_order.mpr
    ⟨fun u hu => Eventually.of_forall fun n => hu.trans_le ?_, fun u hu => ?_⟩
  · exact mul_nonneg (by positivity) (sum_nonneg fun i _ => h0 i)
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventually_lt_const (show 0 < u / 4 by positivity))
    set C := ∑ i ∈ range (2 * (N + 1)), c i with hC
    have h1 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * C) atTop (𝓝 0) := by
      simpa using tendsto_natCast_atTop_atTop.inv_tendsto_atTop.mul_const C
    filter_upwards [h1.eventually_lt_const (show 0 < u / 4 by positivity), eventually_gt_atTop 0]
      with n hn hpos
    have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
    have h2 := sum_range_le_of_window h0 (show 0 ≤ u / 4 by positivity) N.succ_pos (fun m hm => by
      have hm' : (0 : ℝ) < m := by exact_mod_cast (Nat.succ_pos N).trans_le hm
      exact ((inv_mul_le_iff₀ hm').mp (hN m (by omega)).le).trans_eq (mul_comm _ _)) n
    calc (n : ℝ)⁻¹ * ∑ i ∈ range n, c i ≤ (n : ℝ)⁻¹ * (C + 2 * (u / 4) * n) := by gcongr
      _ = (n : ℝ)⁻¹ * C + u / 2 := by field_simp; ring
      _ < u := by linarith

end CovarianceLoss.Interior
