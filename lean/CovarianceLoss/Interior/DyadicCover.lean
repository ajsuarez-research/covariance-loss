import CovarianceLoss.Interior.Tracking
















namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.JointPath CovarianceLoss.GaussianInterval CovarianceLoss.HilbertCoupling
open scoped ENNReal Topology

universe u

section Sequence

variable {c : ℕ → ℝ} {C : ℝ}

 
noncomputable def windowAverage (c : ℕ → ℝ) (m : ℕ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i ∈ Icc m (2 * m), c i

theorem windowAverage_nonneg (h0 : ∀ i, 0 ≤ c i) (m : ℕ) : 0 ≤ windowAverage c m :=
  mul_nonneg (by positivity) (sum_nonneg fun i _ => h0 i)

 
theorem sum_range_le_dyadic (h0 : ∀ i, 0 ≤ c i) (K n : ℕ) :
    ∑ i ∈ range n, c i ≤ ∑ i ∈ range (n / 2 ^ K), c i +
      ∑ k ∈ Icc 1 K, ∑ i ∈ Icc (n / 2 ^ k) (2 * (n / 2 ^ k)), c i := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h1 : n / 2 ^ (K + 1) = n / 2 ^ K / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
    have hsub : range (n / 2 ^ K) ⊆
        range (n / 2 ^ (K + 1)) ∪ Icc (n / 2 ^ (K + 1)) (2 * (n / 2 ^ (K + 1))) := by
      intro i hi
      rw [mem_union, mem_range, mem_Icc, h1]
      rw [mem_range] at hi
      omega
    have h2 := sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => h0 i
    have h3 := sum_union_inter (s₁ := range (n / 2 ^ (K + 1)))
      (s₂ := Icc (n / 2 ^ (K + 1)) (2 * (n / 2 ^ (K + 1)))) (f := c)
    have h4 := sum_nonneg fun i (_ : i ∈ range (n / 2 ^ (K + 1)) ∩
      Icc (n / 2 ^ (K + 1)) (2 * (n / 2 ^ (K + 1)))) => h0 i
    rw [sum_Icc_succ_top (Nat.le_add_left 1 K)]
    linarith



theorem average_le_dyadic (h0 : ∀ i, 0 ≤ c i) (h1 : ∀ i, c i ≤ C) {K n : ℕ} (hn : 2 ^ K ≤ n) :
    (n : ℝ)⁻¹ * ∑ i ∈ range n, c i ≤
      C * 2⁻¹ ^ K + ∑ k ∈ Icc 1 K, 2⁻¹ ^ k * windowAverage c (n / 2 ^ k) := by
  have hn0 : 0 < n := (Nat.two_pow_pos K).trans_le hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hC : 0 ≤ C := (h0 0).trans (h1 0)
  have hdiv (k : ℕ) : ((n / 2 ^ k : ℕ) : ℝ) ≤ n * 2⁻¹ ^ k := by
    rw [inv_pow, ← div_eq_mul_inv]
    exact_mod_cast Nat.cast_div_le (α := ℝ) (m := n) (n := 2 ^ k)
  have h2 : ∑ i ∈ range (n / 2 ^ K), c i ≤ n * (C * 2⁻¹ ^ K) := by
    refine (sum_le_card_nsmul _ _ C fun i _ => h1 i).trans ?_
    rw [card_range, nsmul_eq_mul]
    calc ((n / 2 ^ K : ℕ) : ℝ) * C ≤ n * 2⁻¹ ^ K * C := mul_le_mul_of_nonneg_right (hdiv K) hC
      _ = n * (C * 2⁻¹ ^ K) := by ring
  have h3 : ∀ k ∈ Icc 1 K, ∑ i ∈ Icc (n / 2 ^ k) (2 * (n / 2 ^ k)), c i ≤
      n * (2⁻¹ ^ k * windowAverage c (n / 2 ^ k)) := by
    intro k hk
    have hm : 0 < n / 2 ^ k :=
      Nat.div_pos ((Nat.pow_le_pow_right two_pos (mem_Icc.1 hk).2).trans hn) (Nat.two_pow_pos k)
    have hm' : ((n / 2 ^ k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    calc ∑ i ∈ Icc (n / 2 ^ k) (2 * (n / 2 ^ k)), c i
        = ((n / 2 ^ k : ℕ) : ℝ) * windowAverage c (n / 2 ^ k) := by
          rw [windowAverage, mul_inv_cancel_left₀ hm']
      _ ≤ n * 2⁻¹ ^ k * windowAverage c (n / 2 ^ k) :=
          mul_le_mul_of_nonneg_right (hdiv k) (windowAverage_nonneg h0 _)
      _ = n * (2⁻¹ ^ k * windowAverage c (n / 2 ^ k)) := mul_assoc _ _ _
  rw [inv_mul_le_iff₀ hn', mul_add, mul_sum]
  exact (sum_range_le_dyadic h0 K n).trans (add_le_add h2 (sum_le_sum h3))



theorem tendsto_average_of_dyadic (h0 : ∀ i, 0 ≤ c i) (h1 : ∀ i, c i ≤ C)
    (h : Tendsto (windowAverage c) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, c i) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun u hu => Eventually.of_forall fun n => hu.trans_le
    (mul_nonneg (by positivity) (sum_nonneg fun i _ => h0 i)), fun u hu => ?_⟩
  have hK : Tendsto (fun K : ℕ => C * (2⁻¹ : ℝ) ^ K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num)
      (by norm_num)).const_mul C
  obtain ⟨K, hK⟩ := (hK.eventually_lt_const (half_pos hu)).exists
  have h2 : Tendsto (fun n : ℕ => ∑ k ∈ Icc 1 K, (2⁻¹ : ℝ) ^ k * windowAverage c (n / 2 ^ k))
      atTop (𝓝 0) := by
    have h3 (k : ℕ) : Tendsto (fun n : ℕ => (2⁻¹ : ℝ) ^ k * windowAverage c (n / 2 ^ k)) atTop
        (𝓝 0) := by
      simpa using (h.comp (Nat.tendsto_div_const_atTop (Nat.two_pow_pos k).ne')).const_mul
        ((2⁻¹ : ℝ) ^ k)
    simpa using tendsto_finsetSum (Icc 1 K) fun k _ => h3 k
  filter_upwards [h2.eventually_lt_const (half_pos hu), eventually_ge_atTop (2 ^ K)] with n hn hn'
  linarith [average_le_dyadic h0 h1 hn']

end Sequence

section Deficit

variable {E : Type u} [MeasurableSpace E] {a : ℝ} {R : HarmonicRule E a}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Φ : E → H} {B t : ℝ}
  {S : Measure (ℕ → E)} [IsProbabilityMeasure S]

theorem floor_two_mul (n : ℕ) : ⌊(2 : ℝ) * n⌋₊ = 2 * n := by
  rw [show (2 : ℝ) * n = ((2 * n : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]

theorem integrable_exceedance (hΦ : StronglyMeasurable Φ) (i : ℕ) :
    Integrable (fun ω : ℕ → E =>
      if t < deficit R Φ i (samplePrefix i ω) then (1 : ℝ) else 0) S := by
  refine Integrable.of_bound (StronglyMeasurable.ite (measurableSet_lt measurable_const
    ((stronglyMeasurable_deficit R hΦ i).measurable.comp (measurable_samplePrefix i)))
      stronglyMeasurable_const stronglyMeasurable_const).aestronglyMeasurable 1
        (ae_of_all _ fun ω => ?_)
  split_ifs <;> simp

 
theorem integral_windowOccupation_two (hΦ : StronglyMeasurable Φ) (m : ℕ) :
    ∫ ω, windowOccupation R Φ 2 t m ω ∂S = windowAverage (fun i =>
      ∫ ω, (if t < deficit R Φ i (samplePrefix i ω) then (1 : ℝ) else 0) ∂S) m := by
  unfold windowOccupation windowAverage
  rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_exceedance hΦ i,
    floor_two_mul]



theorem exceedance_le_dyadic (hΦ : StronglyMeasurable Φ) {K n : ℕ} (hn : 2 ^ K ≤ n) :
    (n : ℝ)⁻¹ * ∫ ω, ∑ i ∈ range n,
        (if t < deficit R Φ i (samplePrefix i ω) then (1 : ℝ) else 0) ∂S ≤
      2⁻¹ ^ K + ∑ k ∈ Icc 1 K, 2⁻¹ ^ k * ∫ ω, windowOccupation R Φ 2 t (n / 2 ^ k) ω ∂S := by
  simp only [integral_windowOccupation_two hΦ]
  rw [integral_finsetSum _ fun i _ => integrable_exceedance hΦ i]
  refine (average_le_dyadic (C := 1) (fun i => integral_nonneg fun ω => ?_) (fun i => ?_)
    hn).trans_eq (by rw [one_mul])
  · change (0 : ℝ) ≤ if t < deficit R Φ i (samplePrefix i ω) then (1 : ℝ) else 0
    split_ifs <;> norm_num
  · refine (integral_mono (integrable_exceedance hΦ i) (integrable_const (1 : ℝ))
      fun ω => ?_).trans_eq (by rw [integral_const, probReal_univ, one_smul])
    change (if t < deficit R Φ i (samplePrefix i ω) then (1 : ℝ) else 0) ≤ 1
    split_ifs <;> norm_num

 
theorem tendsto_average_exceedance (hΦ : StronglyMeasurable Φ)
    (h : Tendsto (fun n => ∫ ω, windowOccupation R Φ 2 t n ω ∂S) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∫ ω, ∑ i ∈ range n,
      (if t < deficit R Φ i (samplePrefix i ω) then (1 : ℝ) else 0) ∂S) atTop (𝓝 0) := by
  simp only [integral_windowOccupation_two hΦ] at h
  simp only [integral_finsetSum _ fun i _ => integrable_exceedance hΦ i]
  refine tendsto_average_of_dyadic (C := 1) (fun i => integral_nonneg fun ω => ?_) (fun i => ?_) h
  · change (0 : ℝ) ≤ if t < deficit R Φ i (samplePrefix i ω) then (1 : ℝ) else 0
    split_ifs <;> norm_num
  · refine (integral_mono (integrable_exceedance hΦ i) (integrable_const (1 : ℝ))
      fun ω => ?_).trans_eq (by rw [integral_const, probReal_univ, one_smul])
    change (if t < deficit R Φ i (samplePrefix i ω) then (1 : ℝ) else 0) ≤ 1
    split_ifs <;> norm_num

variable [CompleteSpace H]



theorem tendsto_average_deficit_of_dyadic (hΦ : StronglyMeasurable Φ) (hB : ∀ y, ‖Φ y‖ ≤ B)
    (h : ∀ t : ℝ, 0 < t →
      Tendsto (fun n => ∫ ω, windowOccupation R Φ 2 t n ω ∂S) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n,
      ∫ ω, deficit R Φ i (samplePrefix i ω) ∂S) atTop (𝓝 0) := by
  have hi (i : ℕ) : Integrable (fun ω : ℕ → E => deficit R Φ i (samplePrefix i ω)) S :=
    Integrable.of_bound ((stronglyMeasurable_deficit R hΦ i).comp_measurable
      (measurable_samplePrefix i)).aestronglyMeasurable (B ^ 2) (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (deficit_nonneg R hΦ hB i _)]
        exact deficit_le R hΦ hB i _)
  refine tendsto_order.mpr ⟨fun u hu => Eventually.of_forall fun n => hu.trans_le
    (mul_nonneg (by positivity) (sum_nonneg fun i _ => integral_nonneg fun ω =>
      deficit_nonneg R hΦ hB i _)), fun u hu => ?_⟩
  have h1 := (tendsto_average_exceedance hΦ (h (u / 2) (half_pos hu))).const_mul (B ^ 2)
  rw [mul_zero] at h1
  filter_upwards [h1.eventually_lt_const (half_pos hu), eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have h2 : ∑ i ∈ range n, ∫ ω, deficit R Φ i (samplePrefix i ω) ∂S ≤
      ∑ i ∈ range n, (u / 2 + B ^ 2 * ∫ ω,
        (if u / 2 < deficit R Φ i (samplePrefix i ω) then (1 : ℝ) else 0) ∂S) := by
    refine sum_le_sum fun i _ => ?_
    have h3 := integral_mono (hi i) ((integrable_const (u / 2)).add
      ((integrable_exceedance (R := R) (t := u / 2) (S := S) hΦ i).const_mul (B ^ 2))) fun ω => by
        simp only [Pi.add_apply]
        split_ifs with h4
        · linarith [deficit_le R hΦ hB i (samplePrefix i ω)]
        · linarith [not_lt.mp h4]
    simp only [Pi.add_apply] at h3
    rwa [integral_add (integrable_const _) ((integrable_exceedance hΦ i).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul] at h3
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at h2
  rw [integral_finsetSum _ fun i _ => integrable_exceedance hΦ i] at hn
  calc (n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω, deficit R Φ i (samplePrefix i ω) ∂S
      ≤ (n : ℝ)⁻¹ * (n * (u / 2) + B ^ 2 * ∑ i ∈ range n, ∫ ω,
        (if u / 2 < deficit R Φ i (samplePrefix i ω) then (1 : ℝ) else 0) ∂S) := by gcongr
    _ = u / 2 + B ^ 2 * ((n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω,
        (if u / 2 < deficit R Φ i (samplePrefix i ω) then (1 : ℝ) else 0) ∂S) := by
        field_simp
    _ < u := by linarith

end Deficit

section Frobenius

variable {E : Type u} [MeasurableSpace E] [Fintype E] [DecidableEq E] [MeasurableSingletonClass E]
  [Nonempty E] {a : ℝ} {R : HarmonicRule E a} {S : Measure (ℕ → E)} [IsProbabilityMeasure S]

theorem mean_kernelGap_mem (i : ℕ) :
    0 ≤ ∫ ω, kernelGap R i (samplePrefix i ω) ∂S ∧
      ∫ ω, kernelGap R i (samplePrefix i ω) ∂S ≤ 2 * Fintype.card E := by
  refine ⟨integral_nonneg fun ω => kernelGap_nonneg R i _, ?_⟩
  refine (integral_mono (integrable_kernelGap S i) (integrable_const (2 * (Fintype.card E : ℝ)))
    fun ω => kernelGap_le_card R i _).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]



theorem kernelGap_le_dyadic {K n : ℕ} (hn : 2 ^ K ≤ n) :
    (n : ℝ)⁻¹ * ∑ i ∈ range n, ∫ ω, kernelGap R i (samplePrefix i ω) ∂S ≤
      2 * Fintype.card E * 2⁻¹ ^ K + ∑ k ∈ Icc 1 K, 2⁻¹ ^ k *
        windowAverage (fun i => ∫ ω, kernelGap R i (samplePrefix i ω) ∂S) (n / 2 ^ k) :=
  average_le_dyadic (fun i => (mean_kernelGap_mem i).1) (fun i => (mean_kernelGap_mem i).2) hn

 
theorem tendsto_average_kernelGap_of_dyadic (h : Tendsto (windowAverage fun i =>
      ∫ ω, kernelGap R i (samplePrefix i ω) ∂S) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n,
      ∫ ω, kernelGap R i (samplePrefix i ω) ∂S) atTop (𝓝 0) :=
  tendsto_average_of_dyadic (fun i => (mean_kernelGap_mem i).1)
    (fun i => (mean_kernelGap_mem i).2) h

end Frobenius

end CovarianceLoss.Interior
