import CovarianceLoss.FixedKernel.SquareTails















namespace CovarianceLoss.GaussianInterval

open Filter Finset
open scoped Topology

variable {a : ℕ → ℝ} {v : ℝ}



theorem sum_succ_sq_mul_eq (ha : Summable a) (K : ℕ) :
    ∑ k ∈ range K, ((k : ℝ) + 1) ^ 2 * a k =
      ∑ k ∈ range K, (2 * (k : ℝ) + 1) * ∑' j, a (k + j) - (K : ℝ) ^ 2 * ∑' j, a (K + j) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h1 : ∑' j, a (K + j) = a K + ∑' j, a (K + 1 + j) := by
      have h2 : Summable fun j => a (K + j) :=
        ((summable_nat_add_iff K).2 ha).congr fun j => by rw [add_comm]
      rw [h2.tsum_eq_zero_add, add_zero]
      congr 1
      exact tsum_congr fun j => by rw [add_comm j 1, add_assoc]
    rw [sum_range_succ, sum_range_succ, ih, h1]
    push_cast
    ring

 
theorem tendsto_average_of_tail (ha : Summable a)
    (h : Tendsto (fun K : ℕ => (K : ℝ) * ∑' k, a (K + k)) atTop (𝓝 v)) :
    Tendsto (fun K : ℕ => (K : ℝ)⁻¹ * ∑ k ∈ range K, ((k : ℝ) + 1) ^ 2 * a k) atTop (𝓝 v) := by
  have h1 : Tendsto (fun K : ℕ => ∑' k, a (K + k)) atTop (𝓝 0) :=
    (tendsto_sum_nat_add a).congr fun K => tsum_congr fun k => by rw [add_comm]
  have h2 : Tendsto (fun K : ℕ => (2 * (K : ℝ) + 1) * ∑' k, a (K + k)) atTop (𝓝 (2 * v)) := by
    have h3 := (h.const_mul 2).add h1
    rw [add_zero] at h3
    exact h3.congr fun K => by ring
  have h3 := h2.cesaro.sub h
  rw [two_mul, add_sub_cancel_right] at h3
  refine h3.congr fun K => ?_
  rw [sum_succ_sq_mul_eq ha K, mul_sub]
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · have hK' : (K : ℝ) ≠ 0 := by positivity
    congr 1
    field_simp

 
theorem sum_eq_average_add (a : ℕ → ℝ) {b : ℕ → ℝ}
    (hb : ∀ K, b K = (K : ℝ)⁻¹ * ∑ k ∈ range K, ((k : ℝ) + 1) ^ 2 * a k) (K : ℕ) :
    ∑ k ∈ range K, a k = b K * (1 / (K : ℝ)) +
      ∑ k ∈ range K, 1 / ((k : ℝ) + 1) ^ 2 * (b k * (2 + 1 / (k : ℝ))) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h3 : b (K + 1) = ((K : ℝ) + 1)⁻¹ * ((K : ℝ) * b K + ((K : ℝ) + 1) ^ 2 * a K) := by
      rw [hb (K + 1), hb K, sum_range_succ]
      push_cast
      rcases Nat.eq_zero_or_pos K with rfl | hK
      · simp
      · have hK' : (K : ℝ) ≠ 0 := by positivity
        congr 2
        field_simp
    rw [sum_range_succ, sum_range_succ, ih, h3]
    push_cast
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp [hb 0]
    · have hK' : (K : ℝ) ≠ 0 := by positivity
      field_simp
      ring

 
theorem tendsto_sum_of_tendsto_average {b : ℕ → ℝ}
    (hb : ∀ K, b K = (K : ℝ)⁻¹ * ∑ k ∈ range K, ((k : ℝ) + 1) ^ 2 * a k)
    (h : Tendsto b atTop (𝓝 v)) :
    (Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 * (b k * (2 + 1 / (k : ℝ)))) ∧
      Tendsto (fun K : ℕ => ∑ k ∈ range K, a k) atTop
        (𝓝 (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 * (b k * (2 + 1 / (k : ℝ))))) ∧
      Tendsto (fun K : ℕ => (K : ℝ) * ∑' k,
        1 / (((K + k : ℕ) : ℝ) + 1) ^ 2 * (b (K + k) * (2 + 1 / ((K + k : ℕ) : ℝ)))) atTop
          (𝓝 (2 * v)) := by
  have hinv : Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have he : Tendsto (fun k => b k * (2 + 1 / (k : ℝ))) atTop (𝓝 (v * 2)) := by
    have h1 := h.mul (hinv.const_add 2)
    rwa [add_zero] at h1
  obtain ⟨h1, h2⟩ := SpectralCollapse.tendsto_mul_tsum_weighted (fun k => by positivity)
    FixedKernel.summable_one_div_succ_sq FixedKernel.tendsto_mul_tsum_one_div_succ_sq he
  refine ⟨h1, ?_, by rwa [one_mul, mul_comm v] at h2⟩
  have h3 := (h.mul hinv).add h1.hasSum.tendsto_sum_nat
  rw [mul_zero, zero_add] at h3
  exact h3.congr fun K => (sum_eq_average_add a hb K).symm

 
theorem tail_of_tendsto_average_of_summable (ha : Summable a)
    (h : Tendsto (fun K : ℕ => (K : ℝ)⁻¹ * ∑ k ∈ range K, ((k : ℝ) + 1) ^ 2 * a k) atTop (𝓝 v)) :
    Tendsto (fun K : ℕ => (K : ℝ) * ∑' k, a (K + k)) atTop (𝓝 v) := by
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, ∀ K, b K = (K : ℝ)⁻¹ * ∑ k ∈ range K, ((k : ℝ) + 1) ^ 2 * a k :=
    ⟨_, fun _ => rfl⟩
  simp only [← hb] at h
  obtain ⟨h1, h2, h3⟩ := tendsto_sum_of_tendsto_average hb h
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, ∀ k, e k = 1 / ((k : ℝ) + 1) ^ 2 * (b k * (2 + 1 / (k : ℝ))) :=
    ⟨_, fun _ => rfl⟩
  have hsum := sum_eq_average_add a hb
  simp only [← he] at h1 h2 h3 hsum
  have h0 : ∑' k, a k = ∑' k, e k := tendsto_nhds_unique ha.hasSum.tendsto_sum_nat h2
  have h4 := h3.sub h
  rw [two_mul, add_sub_cancel_right] at h4
  refine h4.congr fun K => ?_
  have h5 := ha.sum_add_tsum_nat_add K
  have h6 := h1.sum_add_tsum_nat_add K
  have h7 : ∑' k, a (K + k) = ∑' k, a (k + K) := tsum_congr fun k => by rw [add_comm]
  have h8 : ∑' k, e (K + k) = ∑' k, e (k + K) := tsum_congr fun k => by rw [add_comm]
  have h9 : ∑' k, a (k + K) = ∑' k, e (k + K) - b K * (1 / (K : ℝ)) := by
    rw [h0, hsum K] at h5
    linarith
  rw [h7, h8, h9, mul_sub]
  congr 1
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [hb 0]
  · have hK' : (K : ℝ) ≠ 0 := by positivity
    field_simp

 
theorem tail_of_tendsto_average (ha0 : ∀ k, 0 ≤ a k)
    (h : Tendsto (fun K : ℕ => (K : ℝ)⁻¹ * ∑ k ∈ range K, ((k : ℝ) + 1) ^ 2 * a k) atTop (𝓝 v)) :
    Summable a ∧ Tendsto (fun K : ℕ => (K : ℝ) * ∑' k, a (K + k)) atTop (𝓝 v) := by
  have ha : Summable a := ((hasSum_iff_tendsto_nat_of_nonneg ha0 _).2
    (tendsto_sum_of_tendsto_average (fun _ => rfl) h).2.1).summable
  exact ⟨ha, tail_of_tendsto_average_of_summable ha h⟩



theorem tendsto_average_iff_tail (ha0 : ∀ k, 0 ≤ a k) :
    Tendsto (fun K : ℕ => (K : ℝ)⁻¹ * ∑ k ∈ range K, ((k : ℝ) + 1) ^ 2 * a k) atTop (𝓝 v) ↔
      Summable a ∧ Tendsto (fun K : ℕ => (K : ℝ) * ∑' k, a (K + k)) atTop (𝓝 v) :=
  ⟨tail_of_tendsto_average ha0, fun h => tendsto_average_of_tail h.1 h.2⟩

end CovarianceLoss.GaussianInterval
