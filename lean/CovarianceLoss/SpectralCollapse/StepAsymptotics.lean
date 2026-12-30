import CovarianceLoss.Intervention.FutureLoss
import CovarianceLoss.SpectralCollapse.RadiusMoment
import CovarianceLoss.SpectralCollapse.RefreshDecay
import CovarianceLoss.SpectralCollapse.StepWeights











namespace CovarianceLoss.SpectralCollapse

open Filter Finset
open scoped Topology

namespace StepWeights

variable (w : StepWeights)

 
noncomputable def tailSum (n : ℕ) : ℝ := ∑' k, w (n + k) ^ 2

theorem prod_mem (n K : ℕ) :
    0 ≤ ∏ j ∈ range K, (1 - w (n + j) ^ 2) ∧ ∏ j ∈ range K, (1 - w (n + j) ^ 2) ≤ 1 :=
  ⟨prod_nonneg fun _ _ => (w.sq_mem _).1, prod_le_one₀ (fun _ _ => (w.sq_mem _).1)
    fun _ _ => (w.sq_mem _).2⟩

 
theorem one_sub_prod_le_sum (n K : ℕ) :
    1 - ∏ j ∈ range K, (1 - w (n + j) ^ 2) ≤ ∑ k ∈ range K, w (n + k) ^ 2 := by
  rw [← w.sum_sq_mul_prod n K]
  exact sum_le_sum fun k _ => mul_le_of_le_one_right (sq_nonneg _) (w.prod_mem n k).2

 
theorem sum_sub_sq_le (n K : ℕ) :
    ∑ k ∈ range K, w (n + k) ^ 2 - (∑ k ∈ range K, w (n + k) ^ 2) ^ 2 ≤
      1 - ∏ j ∈ range K, (1 - w (n + j) ^ 2) := by
  have h (k : ℕ) (hk : k ∈ range K) : w (n + k) ^ 2 * (1 - ∑ j ∈ range K, w (n + j) ^ 2) ≤
      w (n + k) ^ 2 * ∏ j ∈ range k, (1 - w (n + j) ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h1 := w.one_sub_prod_le_sum n k
    have h2 : ∑ j ∈ range k, w (n + j) ^ 2 ≤ ∑ j ∈ range K, w (n + j) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (mem_range.1 hk).le)
        fun _ _ _ => sq_nonneg _
    linarith
  rw [← w.sum_sq_mul_prod n K]
  refine le_trans (le_of_eq ?_) (sum_le_sum h)
  rw [← sum_mul]
  ring

 
theorem tailFactor_mem (n : ℕ) : 0 ≤ w.tailFactor n ∧ w.tailFactor n ≤ 1 := by
  have h1 := ge_of_tendsto' (w.tendsto_prod n) fun K => (w.prod_mem n K).1
  have h2 := le_of_tendsto' (w.tendsto_prod n) fun K => (w.prod_mem n K).2
  constructor <;> linarith

 
theorem tailFactor_bounds {n : ℕ} (hs : Summable fun k => w (n + k) ^ 2) :
    w.tailSum n - w.tailSum n ^ 2 ≤ w.tailFactor n ∧ w.tailFactor n ≤ w.tailSum n := by
  have h1 : Tendsto (fun K => ∑ k ∈ range K, w (n + k) ^ 2) atTop (𝓝 (w.tailSum n)) :=
    hs.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun K => 1 - ∏ j ∈ range K, (1 - w (n + j) ^ 2)) atTop
      (𝓝 (w.tailFactor n)) := by
    simpa using (w.tendsto_prod n).const_sub 1
  exact ⟨le_of_tendsto_of_tendsto' (h1.sub (h1.pow 2)) h2 (w.sum_sub_sq_le n),
    le_of_tendsto_of_tendsto' h2 h1 (w.one_sub_prod_le_sum n)⟩

theorem tailSum_nonneg (n : ℕ) : 0 ≤ w.tailSum n := tsum_nonneg fun _ => sq_nonneg _

section Harmonic

variable {w} {C : ℝ}

 
theorem exists_harmonic_bound (h : (fun i => w i) =O[atTop] fun i : ℕ => (i : ℝ)⁻¹) :
    ∃ C, 0 ≤ C ∧ ∀ i, w i ≤ C / (i + 1) := by
  obtain ⟨c, hc⟩ := h.bound
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc
  refine ⟨2 * |c| + N + 1, by positivity, fun i => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  rcases le_or_gt (max N 1) i with hi | hi
  · have h1 := hN i ((le_max_left _ _).trans hi)
    have h2 : (1 : ℝ) ≤ i := by exact_mod_cast (le_max_right N 1).trans hi
    rw [Real.norm_of_nonneg (w.nonneg i), Real.norm_of_nonneg (by positivity)] at h1
    have h3 : w i ≤ |c| * (i : ℝ)⁻¹ :=
      h1.trans (mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity))
    calc w i * (i + 1) ≤ |c| * (i : ℝ)⁻¹ * (i + i) :=
          mul_le_mul h3 (by linarith) (by positivity) (by positivity)
      _ = 2 * |c| := by field_simp; ring
      _ ≤ _ := by linarith [Nat.cast_nonneg (α := ℝ) N]
  · have h1 : (i : ℝ) + 1 ≤ N + 1 := by
      rcases lt_max_iff.1 hi with h2 | h2
      · exact_mod_cast Nat.succ_le_succ h2.le
      · have h3 : i = 0 := by omega
        simp [h3]
    calc w i * (i + 1) ≤ 1 * (i + 1) := mul_le_mul_of_nonneg_right (w.le_one i) (by positivity)
      _ ≤ _ := by linarith [abs_nonneg c]

 
theorem tailSum_le_of_harmonic (hC : ∀ i, w i ≤ C / (i + 1)) {n : ℕ} (hn : 0 < n) :
    Summable (fun k => w (n + k) ^ 2) ∧ w.tailSum n ≤ C ^ 2 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨h1, -, h2⟩ := tsum_inv_sq_bounds hn'
  have h3 (k : ℕ) : w (n + k) ^ 2 ≤ C ^ 2 * (((n : ℝ) + k + 1) ^ 2)⁻¹ := by
    have h4 := pow_le_pow_left₀ (w.nonneg (n + k)) (hC (n + k)) 2
    rwa [div_pow, Nat.cast_add, div_eq_mul_inv] at h4
  have h4 := Summable.of_nonneg_of_le (fun k => sq_nonneg _) h3 (h1.mul_left _)
  refine ⟨h4, (h4.tsum_le_tsum h3 (h1.mul_left _)).trans ?_⟩
  rw [tsum_mul_left, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left h2 (sq_nonneg C)

 
theorem abs_mul_tailFactor_sub_le (hC : ∀ i, w i ≤ C / (i + 1)) {n : ℕ} (hn : 0 < n) :
    |n * w.tailFactor n - n * w.tailSum n| ≤ C ^ 4 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hs, hT⟩ := tailSum_le_of_harmonic hC hn
  obtain ⟨h1, h2⟩ := w.tailFactor_bounds hs
  have h0 := w.tailSum_nonneg n
  rw [← mul_sub, abs_mul, abs_of_pos hn', abs_of_nonpos (by linarith)]
  calc (n : ℝ) * -(w.tailFactor n - w.tailSum n) ≤ n * w.tailSum n ^ 2 :=
        mul_le_mul_of_nonneg_left (by linarith) hn'.le
    _ ≤ n * (C ^ 2 / n) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hT 2) hn'.le
    _ = C ^ 4 / n := by field_simp

 
theorem tsum_pow_four_le (hC : ∀ i, w i ≤ C / (i + 1)) {n : ℕ} (hn : 0 < n) :
    Summable (fun k => w (n + k) ^ 4) ∧ ∑' k, w (n + k) ^ 4 ≤ C ^ 4 / n ^ 3 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hs, hT⟩ := tailSum_le_of_harmonic hC hn
  have h1 (k : ℕ) : w (n + k) ^ 4 ≤ C ^ 2 / n ^ 2 * w (n + k) ^ 2 := by
    have h2 : w (n + k) ^ 2 ≤ C ^ 2 / n ^ 2 := by
      rw [← div_pow]
      refine pow_le_pow_left₀ (w.nonneg _) ((hC _).trans ?_) 2
      have hC0 : 0 ≤ C := by
        have h3 := (w.nonneg 0).trans (hC 0)
        simpa using h3
      push_cast
      exact div_le_div_of_nonneg_left hC0 hn' (by linarith [Nat.cast_nonneg (α := ℝ) k])
    calc w (n + k) ^ 4 = w (n + k) ^ 2 * w (n + k) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have h4 := Summable.of_nonneg_of_le (fun k => pow_nonneg (w.nonneg _) 4) h1 (hs.mul_left _)
  refine ⟨h4, (h4.tsum_le_tsum h1 (hs.mul_left _)).trans ?_⟩
  rw [tsum_mul_left]
  calc C ^ 2 / (n : ℝ) ^ 2 * w.tailSum n ≤ C ^ 2 / n ^ 2 * (C ^ 2 / n) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
    _ = C ^ 4 / n ^ 3 := by field_simp



theorem neg_log_bounds {n : ℕ} (hs : Summable fun k => w (n + k) ^ 2)
    (h4 : Summable fun k => w (n + k) ^ 4) (hw : ∀ k, w (n + k) ^ 2 ≤ 1 / 2) :
    w.tailSum n ≤ -Real.log (1 - w.tailFactor n) ∧
      -Real.log (1 - w.tailFactor n) ≤ w.tailSum n + 2 * ∑' k, w (n + k) ^ 4 := by
  have hpos (k : ℕ) : 0 < 1 - w (n + k) ^ 2 := by linarith [hw k]
  have hle (k : ℕ) : w (n + k) ^ 2 ≤ -Real.log (1 - w (n + k) ^ 2) := by
    linarith [Real.log_le_sub_one_of_pos (hpos k)]
  have hge (k : ℕ) : -Real.log (1 - w (n + k) ^ 2) ≤ w (n + k) ^ 2 + 2 * w (n + k) ^ 4 := by
    have h1 := Real.one_sub_inv_le_log_of_pos (hpos k)
    have h2 : (1 - w (n + k) ^ 2)⁻¹ ≤ 1 + w (n + k) ^ 2 + 2 * w (n + k) ^ 4 := by
      rw [inv_le_iff_one_le_mul₀ (hpos k)]
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (w (n + k))) (sq_nonneg (w (n + k))))
        (sub_nonneg.2 (hw k))]
    linarith
  have hlog : Summable fun k => -Real.log (1 - w (n + k) ^ 2) :=
    Summable.of_nonneg_of_le (fun k => (sq_nonneg _).trans (hle k)) hge (hs.add (h4.mul_left 2))
  have hlim : Tendsto (fun K => ∏ j ∈ range K, (1 - w (n + j) ^ 2)) atTop
      (𝓝 (Real.exp (-∑' k, -Real.log (1 - w (n + k) ^ 2)))) := by
    have h1 := (Real.continuous_exp.tendsto _).comp hlog.hasSum.tendsto_sum_nat.neg
    refine h1.congr fun K => ?_
    simp only [Function.comp_apply]
    rw [sum_neg_distrib, neg_neg, Real.exp_sum]
    exact prod_congr rfl fun k _ => Real.exp_log (hpos k)
  have heq : -Real.log (1 - w.tailFactor n) = ∑' k, -Real.log (1 - w (n + k) ^ 2) := by
    rw [tendsto_nhds_unique (w.tendsto_prod n) hlim, Real.log_exp, neg_neg]
  rw [heq]
  refine ⟨hs.tsum_le_tsum hle hlog, (hlog.tsum_le_tsum hge (hs.add (h4.mul_left 2))).trans ?_⟩
  rw [hs.tsum_add (h4.mul_left 2), tsum_mul_left, tailSum]

end Harmonic

end StepWeights

 
theorem tendsto_mul_tsum_inv_sq {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∑' k : ℕ, ((a + n + k + 1) ^ 2)⁻¹) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (a + n + 1)⁻¹) atTop (𝓝 1) := by
    have h := (tendsto_const_div_add_atTop a (a + 1)).const_sub 1
    rw [sub_zero] at h
    refine h.congr fun n => ?_
    have h2 : (a + n + 1 : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) * (a + n)⁻¹) atTop (𝓝 1) := by
    have h3 : Tendsto (fun n : ℕ => a / (a + n)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
    have h := h3.const_sub 1
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h4 : (a + n : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact mul_le_mul_of_nonneg_left (tsum_inv_sq_bounds (b := a + n) (by positivity)).2.1 hn'.le
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact mul_le_mul_of_nonneg_left (tsum_inv_sq_bounds (b := a + n) (by positivity)).2.2 hn'.le

section Budget

variable {a : ℝ} {u : ℕ → ℝ}



theorem tendsto_mul_tsum_div_sq (ha : 0 ≤ a) (h0 : ∀ i, 0 ≤ u i)
    (hu : Tendsto (fun n : ℕ => (∑ i ∈ range n, u i) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∑' k : ℕ, u (n + k) / (a + n + k + 1) ^ 2) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 := Intervention.eventually_budget_le hu ha (ε := ε / 8) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  refine ⟨N, fun n hn => ?_⟩
  have hbd (K : ℕ) : ∑ k ∈ range K, u (n + k) ≤ ε / 8 * (a + n + K) := by
    have h2 := hN n hn (n + K) (Nat.le_add_right n K)
    rw [sum_range_add] at h2
    push_cast at h2
    linarith [sum_nonneg fun i (_ : i ∈ range n) => h0 i]
  have ht : (0 : ℝ) ≤ a + n := by positivity
  obtain ⟨h3, h4⟩ := Intervention.summable_div_of_sum_le ht (by positivity)
    (fun k => h0 (n + k)) hbd
  have h5 (k : ℕ) := Intervention.div_sq_le (h0 (n + k)) ht k
  have h6 (k : ℕ) : 0 ≤ u (n + k) / (a + n + k + 1) ^ 2 := div_nonneg (h0 _) (sq_nonneg _)
  have h7 := Summable.of_nonneg_of_le h6 h5 (h3.mul_left 2)
  have h8 := h7.tsum_le_tsum h5 (h3.mul_left 2)
  rw [tsum_mul_left] at h8
  have h9 : 0 ≤ ∑' k : ℕ, u (n + k) / (a + n + k + 1) ^ 2 := tsum_nonneg h6
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have h10 : (0 : ℝ) < a + n + 1 := by positivity
  calc (n : ℝ) * ∑' k : ℕ, u (n + k) / (a + n + k + 1) ^ 2
      ≤ (a + n + 1) * (2 * (2 * (ε / 8) / (a + n + 1))) :=
        mul_le_mul (by linarith) (h8.trans (mul_le_mul_of_nonneg_left h4 zero_le_two)) h9 h10.le
    _ = ε / 2 := by field_simp; ring
    _ < ε := half_lt_self hε

variable (ha : 0 ≤ a) (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1)

theorem ofRefresh_le_harmonic (i : ℕ) : StepWeights.ofRefresh ha u h0 h1 i ≤ 1 / (i + 1) := by
  rw [StepWeights.ofRefresh_apply]
  exact div_le_div₀ zero_le_one (by linarith [h0 i]) (by positivity) (by linarith)



theorem tailSum_ofRefresh {n : ℕ} (hn : 0 < n) :
    Summable (fun k : ℕ => (2 * u (n + k) - u (n + k) ^ 2) / (a + n + k + 1) ^ 2) ∧
      (StepWeights.ofRefresh ha u h0 h1).tailSum n = ∑' k : ℕ, ((a + n + k + 1) ^ 2)⁻¹ -
        ∑' k : ℕ, (2 * u (n + k) - u (n + k) ^ 2) / (a + n + k + 1) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := (tsum_inv_sq_bounds (b := a + n) (by positivity)).1
  have h3 := (StepWeights.tailSum_le_of_harmonic (C := 1) (fun i =>
    ofRefresh_le_harmonic ha h0 h1 i) hn).1
  have h4 (k : ℕ) : StepWeights.ofRefresh ha u h0 h1 (n + k) ^ 2 = ((a + n + k + 1) ^ 2)⁻¹ -
      (2 * u (n + k) - u (n + k) ^ 2) / (a + n + k + 1) ^ 2 := by
    rw [StepWeights.ofRefresh_apply, div_pow, inv_eq_one_div, ← sub_div]
    push_cast
    rw [← add_assoc a]
    congr 1
    ring
  have h5 : Summable fun k : ℕ => (2 * u (n + k) - u (n + k) ^ 2) / (a + n + k + 1) ^ 2 := by
    refine (h2.sub h3).congr fun k => ?_
    rw [h4, sub_sub_cancel]
  refine ⟨h5, ?_⟩
  rw [StepWeights.tailSum, ← h2.tsum_sub h5]
  exact tsum_congr h4



theorem tendsto_mul_tailFactor_sub :
    Tendsto (fun n : ℕ => n * (StepWeights.ofRefresh ha u h0 h1).tailFactor n -
      (1 - (n : ℝ) * ∑' k : ℕ, (2 * u (n + k) - u (n + k) ^ 2) / (a + n + k + 1) ^ 2)) atTop (𝓝 0) := by
  set w := StepWeights.ofRefresh ha u h0 h1
  have h2 : Tendsto (fun n : ℕ => n * w.tailFactor n - n * w.tailSum n) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ => (1 : ℝ) ^ 4 / n) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact StepWeights.abs_mul_tailFactor_sub_le (ofRefresh_le_harmonic ha h0 h1) hn
  have h3 := h2.add ((tendsto_mul_tsum_inv_sq ha).sub_const 1)
  rw [sub_self, add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [(tailSum_ofRefresh ha h0 h1 hn).2]
  ring

 
theorem tendsto_mul_tailFactor_one
    (hu : Tendsto (fun n : ℕ => (∑ i ∈ range n, u i) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => n * (StepWeights.ofRefresh ha u h0 h1).tailFactor n) atTop (𝓝 1) := by
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) * ∑' k : ℕ,
      (2 * u (n + k) - u (n + k) ^ 2) / (a + n + k + 1) ^ 2) atTop (𝓝 0) := by
    have h3 := (tendsto_mul_tsum_div_sq ha h0 hu).const_mul 2
    rw [mul_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 ?_ ?_
    · refine Eventually.of_forall fun n => mul_nonneg (Nat.cast_nonneg n) (tsum_nonneg fun k => ?_)
      have h4 := mul_nonneg (h0 (n + k)) (sub_nonneg.2 (h1 (n + k)))
      exact div_nonneg (by linarith [h0 (n + k)]) (sq_nonneg _)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h5 := (tailSum_ofRefresh ha h0 h1 hn).1
      have hsq := (tsum_inv_sq_bounds (b := a + n) (by positivity)).1
      have h6 : Summable fun k : ℕ => u (n + k) / (a + n + k + 1) ^ 2 := by
        refine Summable.of_nonneg_of_le (fun k => div_nonneg (h0 _) (sq_nonneg _))
          (fun k => ?_) hsq
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (by positivity) (h1 _)
      rw [mul_left_comm, ← tsum_mul_left (a := (2 : ℝ))]
      refine mul_le_mul_of_nonneg_left (h5.tsum_le_tsum (fun k => ?_) (h6.mul_left 2)) hn'.le
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith [sq_nonneg (u (n + k))]) (sq_nonneg _)
  have h3 := (tendsto_mul_tailFactor_sub ha h0 h1).add (h2.const_sub 1)
  rw [zero_add, sub_zero] at h3
  exact h3.congr fun n => by ring

end Budget

end CovarianceLoss.SpectralCollapse
