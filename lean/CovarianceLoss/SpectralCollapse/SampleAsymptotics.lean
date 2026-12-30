import CovarianceLoss.SpectralCollapse.StepAsymptotics
import CovarianceLoss.SpectralCollapse.StepSampling











namespace CovarianceLoss.SpectralCollapse

open Filter Finset
open scoped Topology

section Budget

variable {a : ℝ} {u : ℕ → ℝ} (ha : 0 ≤ a) (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1)

 
theorem sq_mul_sampleFactor_succ (n : ℕ) :
    (a + (n + 1 : ℕ)) ^ 2 * (StepWeights.ofRefresh ha u h0 h1).sampleFactor (n + 1) =
      (a + n) ^ 2 * (StepWeights.ofRefresh ha u h0 h1).sampleFactor n + 1 +
        2 * u n * ((a + n) * (StepWeights.ofRefresh ha u h0 h1).sampleFactor n - 1) +
        u n ^ 2 * ((StepWeights.ofRefresh ha u h0 h1).sampleFactor n + 1) := by
  have h2 : (a + n + 1 : ℝ) ≠ 0 := by positivity
  rw [StepWeights.sampleFactor_succ, StepWeights.ofRefresh_apply]
  push_cast
  field_simp
  ring

 
theorem sq_mul_sampleFactor_bounds (n : ℕ) :
    n - 2 * ∑ i ∈ range n, u i ≤
        (a + n) ^ 2 * (StepWeights.ofRefresh ha u h0 h1).sampleFactor n ∧
      (a + n) ^ 2 * (StepWeights.ofRefresh ha u h0 h1).sampleFactor n ≤
        n + 2 * ∑ i ∈ range n,
          u i * ((a + i) * (StepWeights.ofRefresh ha u h0 h1).sampleFactor i) := by
  set w := StepWeights.ofRefresh ha u h0 h1
  induction n with
  | zero => simp [StepWeights.sampleFactor_zero]
  | succ n ih =>
    have h2 := w.sampleFactor_mem n
    have h3 := h0 n
    have h4 := h1 n
    have h5 : 0 ≤ (a + n) * w.sampleFactor n := mul_nonneg (by positivity) h2.1
    rw [sq_mul_sampleFactor_succ, sum_range_succ, sum_range_succ]
    push_cast
    constructor
    · nlinarith [mul_nonneg h3 h5, mul_nonneg (sq_nonneg (u n)) h2.1, sq_nonneg (u n)]
    · have h6 : u n ^ 2 ≤ u n := by nlinarith
      have h7 : u n ^ 2 * (w.sampleFactor n + 1) ≤ u n * 2 :=
        mul_le_mul h6 (by linarith) (by linarith) h3
      nlinarith

 
theorem exists_mul_sampleFactor_le (ha' : 0 < a)
    (hu : Tendsto (fun n : ℕ => (∑ i ∈ range n, u i) / n) atTop (𝓝 0)) :
    ∃ r, 0 ≤ r ∧ ∀ n : ℕ, (a + n) * (StepWeights.ofRefresh ha u h0 h1).sampleFactor n ≤ r := by
  set w := StepWeights.ofRefresh ha u h0 h1
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (Intervention.eventually_budget_le hu ha (ε := 1 / 4) (by norm_num))
  refine ⟨a + N + 2, by positivity, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n N with hn | hn
    · have h2 := w.sampleFactor_mem n
      have h3 : (n : ℝ) ≤ N := by exact_mod_cast hn.le
      have h4 : (0 : ℝ) ≤ a + n := by positivity
      nlinarith
    · have h2 := (sq_mul_sampleFactor_bounds ha h0 h1 n).2
      have h3 : ∑ i ∈ range n, u i * ((a + i) * w.sampleFactor i) ≤
          1 / 4 * (a + n) * (a + N + 2) := by
        calc ∑ i ∈ range n, u i * ((a + i) * w.sampleFactor i) ≤
              ∑ i ∈ range n, u i * (a + N + 2) :=
              sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ih i (mem_range.1 hi)) (h0 i)
          _ = (∑ i ∈ range n, u i) * (a + N + 2) := by rw [sum_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (hN n hn n le_rfl) (by positivity)
      have h4 : (0 : ℝ) < a + n := by positivity
      have h5 : (a + n) * ((a + n) * w.sampleFactor n) ≤ (a + n) * (a + N + 2) := by
        have h6 : (n : ℝ) ≤ a + n := by linarith
        have h7 : (0 : ℝ) ≤ (a + n) * (a + N) := by positivity
        calc (a + n) * ((a + n) * w.sampleFactor n) = (a + n) ^ 2 * w.sampleFactor n := by ring
          _ ≤ n + 2 * (1 / 4 * (a + n) * (a + N + 2)) :=
              h2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 zero_le_two))
          _ ≤ (a + n) * (a + N + 2) := by nlinarith
      exact le_of_mul_le_mul_left h5 h4

 
theorem exists_abs_sq_mul_sampleFactor_sub_le (ha' : 0 < a)
    (hu : Tendsto (fun n : ℕ => (∑ i ∈ range n, u i) / n) atTop (𝓝 0)) :
    ∃ C, 0 ≤ C ∧ ∀ n : ℕ, |(a + n) ^ 2 * (StepWeights.ofRefresh ha u h0 h1).sampleFactor n - n| ≤
      C * ∑ i ∈ range n, u i := by
  obtain ⟨r, hr0, hr⟩ := exists_mul_sampleFactor_le ha h0 h1 ha' hu
  refine ⟨2 * r + 2, by positivity, fun n => ?_⟩
  obtain ⟨h2, h3⟩ := sq_mul_sampleFactor_bounds ha h0 h1 n
  have h4 : 0 ≤ ∑ i ∈ range n, u i := sum_nonneg fun i _ => h0 i
  have h5 : ∑ i ∈ range n, u i * ((a + i) * (StepWeights.ofRefresh ha u h0 h1).sampleFactor i) ≤
      (∑ i ∈ range n, u i) * r := by
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr i) (h0 i)
  have h6 := mul_nonneg hr0 h4
  rw [abs_le]
  constructor <;> nlinarith

 
theorem tendsto_mul_sampleFactor_one (ha' : 0 < a)
    (hu : Tendsto (fun n : ℕ => (∑ i ∈ range n, u i) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => n * (StepWeights.ofRefresh ha u h0 h1).sampleFactor n) atTop (𝓝 1) := by
  set w := StepWeights.ofRefresh ha u h0 h1
  obtain ⟨C, hC0, hC⟩ := exists_abs_sq_mul_sampleFactor_sub_le ha h0 h1 ha' hu
  have h2 : Tendsto (fun n : ℕ => (a + n) ^ 2 * w.sampleFactor n / n) atTop (𝓝 1) := by
    have h3 := hu.const_mul C
    rw [mul_zero] at h3
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun n =>
      norm_nonneg _) ?_ h3)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.norm_eq_abs, div_sub_one hn'.ne', abs_div, abs_of_pos hn', ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hC n) hn'.le
  have h3 : Tendsto (fun n : ℕ => (n / (a + n) : ℝ)) atTop (𝓝 1) := by
    have h4 : Tendsto (fun n : ℕ => a / (a + n)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
    have h5 := h4.const_sub 1
    rw [sub_zero] at h5
    refine h5.congr fun n => ?_
    have h6 : (a + n : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have h4 := (h3.pow 2).mul h2
  rw [one_pow, one_mul] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h6 : (a + n : ℝ) ≠ 0 := by positivity
  field_simp

end Budget

end CovarianceLoss.SpectralCollapse
