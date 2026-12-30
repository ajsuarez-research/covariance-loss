import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Add













namespace CovarianceLoss.PredictiveCentering

open MeasureTheory Filter Finset
open scoped ENNReal NNReal Topology

section Blocks

 
theorem exists_block {m : ℕ → ℕ} {K j : ℕ} (h0 : m 0 ≤ j) (hK : j < m K) :
    ∃ l < K, m l ≤ j ∧ j < m (l + 1) := by
  induction K with
  | zero => exact absurd hK (not_lt.2 h0)
  | succ K ih =>
    rcases lt_or_ge j (m K) with h | h
    · obtain ⟨l, hl, h1⟩ := ih h
      exact ⟨l, hl.trans (Nat.lt_succ_self K), h1⟩
    · exact ⟨K, Nat.lt_succ_self K, h, hK⟩



theorem mul_term_le {s : ℕ → ℝ} (hs : ∀ j, 0 ≤ s j) {n K : ℕ} (hK : 0 < K) {u η R : ℝ}
    (hη : 0 ≤ η) (hR : 0 ≤ R) (hu : u ≤ R) (h : ∀ l ∈ Icc 1 K,
      |((l * n / K : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (l * n / K), s i - u| ≤ η) {j : ℕ} (hj : j < n) :
    K * s j ≤ (n + K) * R + 2 * K * n * η := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℕ, m = fun l => l * n / K := ⟨_, rfl⟩
  have hm0 : m 0 = 0 := by simp [hm]
  have hmK : m K = n := by rw [hm]; exact Nat.mul_div_cancel_left n hK
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hmn (l : ℕ) (hl : l ≤ K) : m l ≤ n := by
    have h1 : m l ≤ m K := by
      rw [hm]
      exact Nat.div_le_div_right (Nat.mul_le_mul_right n hl)
    rwa [hmK] at h1
  have hsum (l : ℕ) (hl : l ≤ K) : |∑ i ∈ range (m l), s i - m l * u| ≤ n * η := by
    rcases Nat.eq_zero_or_pos (m l) with h0 | h0
    · rw [h0, range_zero, sum_empty, Nat.cast_zero, zero_mul, sub_zero, abs_zero]
      positivity
    · have hl1 : l ∈ Icc 1 K := by
        refine mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 fun h1 => ?_, hl⟩
        rw [h1, hm0] at h0
        exact lt_irrefl 0 h0
      have h1 : (0 : ℝ) < m l := Nat.cast_pos.2 h0
      have h2 : |((m l : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (m l), s i - u| ≤ η := by
        rw [hm]
        exact h l hl1
      have h3 : ∑ i ∈ range (m l), s i - m l * u =
          m l * (((m l : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (m l), s i - u) := by
        rw [mul_sub, mul_inv_cancel_left₀ h1.ne']
      rw [h3, abs_mul, abs_of_pos h1]
      exact mul_le_mul (Nat.cast_le.2 (hmn l hl)) h2 (abs_nonneg _) (Nat.cast_nonneg n)
  obtain ⟨l, hl, h1, h2⟩ := exists_block (m := m) (K := K) (j := j) (by rw [hm0]; exact j.zero_le)
    (by rwa [hmK])
  have h3 : s j ≤ ∑ i ∈ range (m (l + 1)), s i - ∑ i ∈ range (m l), s i := by
    have h4 : m l ≤ m (l + 1) := h1.trans h2.le
    rw [← sum_range_add_sum_Ico _ h4, add_sub_cancel_left]
    exact single_le_sum (fun i _ => hs i) (mem_Ico.2 ⟨h1, h2⟩)
  have h4 := abs_le.1 (hsum l hl.le)
  have h5 := abs_le.1 (hsum (l + 1) hl)
  have h6 : (K : ℝ) * (m (l + 1) - m l) ≤ n + K := by
    have h7 : K * m (l + 1) ≤ (l + 1) * n := by
      rw [hm]
      exact Nat.mul_div_le _ K
    have h8 : l * n < K * m l + K := by
      rw [hm]
      exact Nat.lt_mul_div_succ _ hK
    have h9 : (K : ℝ) * m (l + 1) ≤ (l + 1) * n := by exact_mod_cast h7
    have h10 : (l : ℝ) * n < K * m l + K := by exact_mod_cast h8
    linarith
  have h7 : (0 : ℝ) ≤ m (l + 1) - m l := sub_nonneg.2 (Nat.cast_le.2 (h1.trans h2.le))
  have h8 : ((m (l + 1) : ℝ) - m l) * u ≤ (m (l + 1) - m l) * R := mul_le_mul_of_nonneg_left hu h7
  have h9 : (K : ℝ) * (m (l + 1) - m l) * R ≤ (n + K) * R := mul_le_mul_of_nonneg_right h6 hR
  have h10 : s j ≤ (m (l + 1) - m l) * R + 2 * (n * η) := by linarith [h4.1, h4.2, h5.1, h5.2]
  calc K * s j ≤ K * ((m (l + 1) - m l) * R + 2 * (n * η)) :=
        mul_le_mul_of_nonneg_left h10 hK0.le
    _ = K * (m (l + 1) - m l) * R + 2 * K * n * η := by ring
    _ ≤ (n + K) * R + 2 * K * n * η := by linarith

end Blocks

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

 
theorem exists_measure_lt_le {U : Ω → ℝ} (hU : AEMeasurable U μ) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ R : ℝ, 0 ≤ R ∧ μ {ω | R < U ω} ≤ δ := by
  have h1 : Tendsto (fun R : ℕ => μ (U ⁻¹' Set.Ioi (R : ℝ))) atTop (𝓝 0) := by
    have h2 := tendsto_measure_iInter_atTop (μ := μ) (s := fun R : ℕ => U ⁻¹' Set.Ioi (R : ℝ))
      (fun R => hU.nullMeasurable measurableSet_Ioi)
      (fun R R' h => Set.preimage_mono (Set.Ioi_subset_Ioi (Nat.cast_le.2 h)))
      ⟨0, measure_ne_top _ _⟩
    have h3 : ⋂ R : ℕ, U ⁻¹' Set.Ioi (R : ℝ) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
      obtain ⟨R, hR⟩ := exists_nat_ge (U ω)
      exact not_lt.2 hR (Set.mem_iInter.1 hω R)
    rwa [h3, measure_empty] at h2
  obtain ⟨R, hR⟩ := (h1.eventually (ge_mem_nhds hδ)).exists
  exact ⟨R, Nat.cast_nonneg R, hR⟩




theorem tendsto_measure_exists_lt {s : ℕ → Ω → ℝ} (hs : ∀ j ω, 0 ≤ s j ω) {U : Ω → ℝ}
    (hU : AEMeasurable U μ)
    (h : TendstoInMeasure μ (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ j ∈ range n, s j ω) atTop U)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => μ {ω | ∃ j < n, ε * n < s j ω}) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨R, hR0, hR⟩ := exists_measure_lt_le hU hδ2
  obtain ⟨K, hK⟩ := exists_nat_gt (4 * R / ε)
  have hK0 : (0 : ℝ) < K := (by positivity : 0 ≤ 4 * R / ε).trans_lt hK
  have hKpos : 0 < K := Nat.cast_pos.1 hK0
  have hKR : 4 * R < K * ε := (div_lt_iff₀ hε).1 hK
  have hη : 0 < ε / 8 := by positivity
  have h1 (l : ℕ) (hl : l ∈ Icc 1 K) : Tendsto (fun n : ℕ => μ {ω | ε / 8 ≤
      ‖((l * n / K : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (l * n / K), s i ω - U ω‖}) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => l * n / K) atTop atTop :=
      (Nat.tendsto_div_const_atTop hKpos.ne').comp
        (tendsto_id.const_mul_atTop' (mem_Icc.1 hl).1)
    exact (tendstoInMeasure_iff_norm.1 h (ε / 8) hη).comp h2
  have h2 := tendsto_finsetSum (Icc 1 K) h1
  rw [sum_const_zero] at h2
  filter_upwards [h2.eventually (ge_mem_nhds hδ2), eventually_ge_atTop K] with n hn hnK
  have hsub : {ω | ∃ j < n, ε * n < s j ω} ⊆ {ω | R < U ω} ∪ ⋃ l ∈ Icc 1 K, {ω | ε / 8 ≤
      ‖((l * n / K : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (l * n / K), s i ω - U ω‖} := by
    rintro ω ⟨j, hj, hω⟩
    by_contra h3
    rw [Set.mem_union, not_or] at h3
    have h4 : U ω ≤ R := not_lt.1 h3.1
    have h5 : ∀ l ∈ Icc 1 K,
        |((l * n / K : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (l * n / K), s i ω - U ω| ≤ ε / 8 := by
      intro l hl
      by_contra h6
      exact h3.2 (Set.mem_biUnion hl (not_le.1 h6).le)
    have h6 := mul_term_le (fun j => hs j ω) hKpos hη.le hR0 h4 h5 hj
    have h7 : (K : ℝ) ≤ n := Nat.cast_le.2 hnK
    have h8 : (n + K : ℝ) * R ≤ 2 * n * R := mul_le_mul_of_nonneg_right (by linarith) hR0
    have h9 : (n : ℝ) * (4 * R) ≤ n * (K * ε) :=
      mul_le_mul_of_nonneg_left hKR.le (Nat.cast_nonneg n)
    have h10 : (K : ℝ) * (ε * n) < K * s j ω := mul_lt_mul_of_pos_left hω hK0
    have h11 : (0 : ℝ) < K * (ε * n) := by
      have : (0 : ℝ) < n := hK0.trans_le h7
      positivity
    nlinarith
  calc μ {ω | ∃ j < n, ε * n < s j ω} ≤ μ {ω | R < U ω} + ∑ l ∈ Icc 1 K, μ {ω | ε / 8 ≤
        ‖((l * n / K : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (l * n / K), s i ω - U ω‖} :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl (measure_biUnion_finset_le _ _)))
    _ ≤ δ / 2 + δ / 2 := add_le_add hR hn
    _ = δ := ENNReal.add_halves δ

 
theorem ofReal_abs_le_add {ε M : ℝ} (hM : 0 < M) (x : ℝ) : ENNReal.ofReal |x| ≤
    ENNReal.ofReal ε + (if ε < |x| then ENNReal.ofReal M else 0) + ENNReal.ofReal M⁻¹ *
      ENNReal.ofReal (x ^ 2) := by
  rcases le_or_gt |x| ε with h1 | h1
  · exact (ENNReal.ofReal_le_ofReal h1).trans (le_add_right (le_add_right le_rfl))
  · rw [ite_eq_left h1]
    rcases le_or_gt |x| M with h2 | h2
    · exact (ENNReal.ofReal_le_ofReal h2).trans (le_add_right (le_add_left le_rfl))
    · refine le_trans ?_ le_add_self
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hM.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← sq_abs, ← div_eq_inv_mul, le_div_iff₀ hM, sq]
      exact mul_le_mul_of_nonneg_left h2.le (abs_nonneg x)

omit [IsFiniteMeasure μ] in


theorem tendsto_lintegral_iSup_abs [IsProbabilityMeasure μ] {ψ : ℕ → Ω → ℝ}
    (hψ : ∀ j, Measurable (ψ j)) {U : Ω → ℝ} (hU : AEMeasurable U μ)
    (h : TendstoInMeasure μ (fun (n : ℕ) ω => (n : ℝ)⁻¹ * ∑ j ∈ range n, ψ j ω ^ 2) atTop U)
    {C : ℝ≥0} (hC : ∀ n : ℕ, ∫⁻ ω, ∑ j ∈ range n,
      ENNReal.ofReal (((√(n : ℝ))⁻¹ * ψ j ω) ^ 2) ∂μ ≤ C) :
    Tendsto (fun n : ℕ => ∫⁻ ω, ⨆ j ∈ range n, ENNReal.ofReal |(√(n : ℝ))⁻¹ * ψ j ω| ∂μ) atTop
      (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
  obtain ⟨d, hd, hdδ⟩ : ∃ d : ℝ, 0 < d ∧ ENNReal.ofReal d ≤ δ := by
    have h0 : min δ 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    refine ⟨(min δ 1).toReal, ENNReal.toReal_pos (lt_min hδ one_pos).ne' h0, ?_⟩
    rw [ENNReal.ofReal_toReal h0]
    exact min_le_left _ _
  have hC1 : (0 : ℝ) < C + 1 := by positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 3 * (C + 1) / d := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  have hMC : ENNReal.ofReal M⁻¹ * C ≤ ENNReal.ofReal (d / 3) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (inv_nonneg.2 hM0.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hM, inv_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [C.coe_nonneg]
  have hE := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M)
    (tendsto_measure_exists_lt (fun j ω => sq_nonneg (ψ j ω)) hU h (ε := (d / 3) ^ 2)
      (by positivity)) (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hE
  filter_upwards [hE.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 (by positivity : 0 < d / 3))),
    eventually_gt_atTop 0] with n hn hn0
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn0)
  obtain ⟨E, hEn⟩ : ∃ E : Set Ω, E = {ω | ∃ j < n, (d / 3) ^ 2 * n < ψ j ω ^ 2} := ⟨_, rfl⟩
  have hEm : MeasurableSet E := by
    have h1 : E = ⋃ j ∈ range n, {ω | (d / 3) ^ 2 * n < ψ j ω ^ 2} := by
      ext ω
      simp only [hEn, Set.mem_ofPred_eq, Set.mem_iUnion, mem_range, exists_prop]
    rw [h1]
    exact Finset.measurableSet_biUnion _ fun j _ =>
      measurableSet_lt measurable_const ((hψ j).pow_const 2)
  have hsm : Measurable fun ω => ∑ j ∈ range n, ENNReal.ofReal (((√(n : ℝ))⁻¹ * ψ j ω) ^ 2) :=
    Finset.measurable_fun_sum _ fun j _ => (((hψ j).const_mul _).pow_const 2).ennreal_ofReal
  have hpt (ω : Ω) : ⨆ j ∈ range n, ENNReal.ofReal |(√(n : ℝ))⁻¹ * ψ j ω| ≤
      ENNReal.ofReal (d / 3) + E.indicator (fun _ => ENNReal.ofReal M) ω + ENNReal.ofReal M⁻¹ *
        ∑ j ∈ range n, ENNReal.ofReal (((√(n : ℝ))⁻¹ * ψ j ω) ^ 2) := by
    refine iSup₂_le fun j hj => (ofReal_abs_le_add (ε := d / 3) hM0 _).trans ?_
    refine add_le_add (add_le_add le_rfl ?_) (mul_le_mul_right
      (single_le_sum (f := fun j => ENNReal.ofReal (((√(n : ℝ))⁻¹ * ψ j ω) ^ 2))
        (fun _ _ => zero_le) hj) _)
    split_ifs with h1
    · have h2 := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
      rw [sq_abs, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← div_eq_inv_mul,
        lt_div_iff₀ (Nat.cast_pos.2 hn0)] at h2
      have h3 : ω ∈ E := by
        rw [hEn]
        exact ⟨j, mem_range.1 hj, h2⟩
      rw [Set.indicator_of_mem h3]
    · exact zero_le
  calc ∫⁻ ω, ⨆ j ∈ range n, ENNReal.ofReal |(√(n : ℝ))⁻¹ * ψ j ω| ∂μ
      ≤ ∫⁻ ω, (ENNReal.ofReal (d / 3) + E.indicator (fun _ => ENNReal.ofReal M) ω +
        ENNReal.ofReal M⁻¹ * ∑ j ∈ range n, ENNReal.ofReal (((√(n : ℝ))⁻¹ * ψ j ω) ^ 2)) ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (d / 3) + ENNReal.ofReal M * μ E + ENNReal.ofReal M⁻¹ *
        ∫⁻ ω, ∑ j ∈ range n, ENNReal.ofReal (((√(n : ℝ))⁻¹ * ψ j ω) ^ 2) ∂μ := by
        rw [lintegral_add_right _ (hsm.const_mul _), lintegral_add_left measurable_const,
          lintegral_const, measure_univ, mul_one, lintegral_indicator_const hEm,
          lintegral_const_mul _ hsm]
    _ ≤ ENNReal.ofReal (d / 3) + ENNReal.ofReal (d / 3) + ENNReal.ofReal (d / 3) := by
        refine add_le_add (add_le_add le_rfl ?_) ((mul_le_mul_right (hC n) _).trans hMC)
        rw [hEn]
        exact hn
    _ = ENNReal.ofReal d := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
    _ ≤ δ := hdδ

end CovarianceLoss.PredictiveCentering
