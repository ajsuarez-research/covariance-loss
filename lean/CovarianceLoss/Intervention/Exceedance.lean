import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real











namespace CovarianceLoss.Intervention

open MeasureTheory Filter Finset
open scoped Topology ENNReal

 
theorem sum_min_one_le {s : ℝ} (hs : 0 ≤ s) (N : ℕ) :
    ∑ n ∈ range N, min 1 (s ^ 2 / ((n : ℝ) + 1) ^ 2) ≤ min (N : ℝ) (2 * s) := by
  refine le_min ?_ ?_
  · refine (sum_le_sum fun n _ => min_le_left _ _).trans_eq ?_
    simp
  have h : ((N : ℝ) ≤ s → ∑ n ∈ range N, min 1 (s ^ 2 / ((n : ℝ) + 1) ^ 2) ≤ (N : ℝ)) ∧
      (s < (N : ℝ) → ∑ n ∈ range N, min 1 (s ^ 2 / ((n : ℝ) + 1) ^ 2) ≤
        2 * s - s ^ 2 / (N : ℝ)) := by
    induction N with
    | zero =>
      refine ⟨fun _ => by simp, fun h => ?_⟩
      push_cast at h
      linarith
    | succ N ih =>
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      rw [sum_range_succ]
      push_cast
      refine ⟨fun h => ?_, fun h => ?_⟩
      · linarith [ih.1 (by linarith), min_le_left 1 (s ^ 2 / ((N : ℝ) + 1) ^ 2)]
      · have h1 := min_le_right 1 (s ^ 2 / ((N : ℝ) + 1) ^ 2)
        rcases le_or_gt (N : ℝ) s with h2 | h2
        · have h3 := ih.1 h2
          have h4 : (N : ℝ) + s ^ 2 / ((N : ℝ) + 1) ^ 2 ≤ 2 * s - s ^ 2 / (N + 1) := by
            rw [← sub_nonneg]
            have h5 : 2 * s - s ^ 2 / (N + 1) - (N + s ^ 2 / ((N : ℝ) + 1) ^ 2) =
                ((2 * s - N) * (N + 1) ^ 2 - s ^ 2 * (N + 2)) / (N + 1) ^ 2 := by
              field_simp
              ring
            rw [h5]
            refine div_nonneg ?_ (by positivity)
            nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h.le),
              mul_nonneg hN (mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h.le))]
          linarith
        · have hN' : (0 : ℝ) < N := hs.trans_lt h2
          have h3 := ih.2 h2
          have h4 : s ^ 2 / ((N : ℝ) + 1) ^ 2 ≤ s ^ 2 / N - s ^ 2 / (N + 1) := by
            rw [← sub_nonneg]
            have h5 : s ^ 2 / N - s ^ 2 / (N + 1) - s ^ 2 / ((N : ℝ) + 1) ^ 2 =
                s ^ 2 / (N * (N + 1) ^ 2) := by
              field_simp
              ring
            rw [h5]
            positivity
          linarith
  rcases le_or_gt (N : ℝ) s with h1 | h1
  · linarith [h.1 h1]
  · have h2 : 0 ≤ s ^ 2 / N := by positivity
    linarith [h.2 h1]

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

 
noncomputable def exceedances (e : ℕ → Ω → ℝ) (ε : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∑' n, {ω | ε < e n ω}.indicator 1 ω

theorem measurable_exceedances {e : ℕ → Ω → ℝ} (he : ∀ n, Measurable (e n)) (ε : ℝ) :
    Measurable (exceedances e ε) :=
  Measurable.tsum fun n =>
    measurable_one.indicator (measurableSet_lt measurable_const (he n))

 
theorem lintegral_exceedances {e : ℕ → Ω → ℝ} (he : ∀ n, Measurable (e n)) (ε : ℝ) :
    ∫⁻ ω, exceedances e ε ω ∂μ = ∑' n, μ {ω | ε < e n ω} := by
  have h (n : ℕ) : MeasurableSet {ω | ε < e n ω} := measurableSet_lt measurable_const (he n)
  simp only [exceedances]
  rw [lintegral_tsum fun n => (measurable_one.indicator (h n)).aemeasurable]
  exact tsum_congr fun n => lintegral_indicator_one (h n)

 
theorem measureReal_lt_le_min [IsProbabilityMeasure μ] {f : Ω → ℝ} (h0 : ∀ ω, 0 ≤ f ω) {K : ℝ}
    (hf : Integrable (fun ω => f ω ^ 4) μ) (h4 : ∫ ω, f ω ^ 4 ∂μ ≤ K) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε < f ω} ≤ min 1 (K / ε ^ 4) := by
  refine le_min measureReal_le_one ?_
  have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun ω => pow_nonneg (h0 ω) 4) hf
    (ε ^ 4)
  have h2 : μ.real {ω | ε < f ω} ≤ μ.real {ω | ε ^ 4 ≤ f ω ^ 4} :=
    measureReal_mono fun ω hω => pow_le_pow_left₀ hε.le (le_of_lt hω) 4
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (h1.trans h4)

section Count

variable [IsProbabilityMeasure μ] {e : ℕ → Ω → ℝ} {C ε : ℝ}



theorem sum_measureReal_exceedance_le (h0 : ∀ n ω, 0 ≤ e n ω)
    (hi : ∀ n, Integrable (fun ω => e n ω ^ 4) μ) (hC : 0 ≤ C)
    (h4 : ∀ n : ℕ, ∫ ω, e n ω ^ 4 ∂μ ≤ C / (n + 1) ^ 2) (hε : 0 < ε) (N : ℕ) :
    ∑ n ∈ range N, μ.real {ω | ε < e n ω} ≤ min (N : ℝ) (2 * √C / ε ^ 2) := by
  have h1 : (√C / ε ^ 2) ^ 2 = C / ε ^ 4 := by
    rw [div_pow, Real.sq_sqrt hC, ← pow_mul]
  refine (sum_le_sum fun n _ => ?_).trans ((sum_min_one_le (by positivity : 0 ≤ √C / ε ^ 2)
    N).trans_eq ?_)
  · refine (measureReal_lt_le_min (h0 n) (hi n) (h4 n) hε).trans_eq ?_
    rw [h1, div_right_comm]
  · rw [mul_div_assoc]



theorem lintegral_exceedances_le (he : ∀ n, Measurable (e n)) (h0 : ∀ n ω, 0 ≤ e n ω)
    (hi : ∀ n, Integrable (fun ω => e n ω ^ 4) μ) (hC : 0 ≤ C)
    (h4 : ∀ n : ℕ, ∫ ω, e n ω ^ 4 ∂μ ≤ C / (n + 1) ^ 2) (hε : 0 < ε) :
    ∫⁻ ω, exceedances e ε ω ∂μ ≤ ENNReal.ofReal (2 * √C / ε ^ 2) := by
  rw [lintegral_exceedances he, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  have h1 : ∑ n ∈ range N, μ {ω | ε < e n ω} =
      ENNReal.ofReal (∑ n ∈ range N, μ.real {ω | ε < e n ω}) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun n _ => measureReal_nonneg]
    exact sum_congr rfl fun n _ => (ofReal_measureReal).symm
  rw [h1]
  exact ENNReal.ofReal_le_ofReal
    ((sum_measureReal_exceedance_le h0 hi hC h4 hε N).trans (min_le_right _ _))

omit [IsProbabilityMeasure μ] in
 
theorem ae_tendsto_zero_of_exceedances (he : ∀ n, Measurable (e n)) (h0 : ∀ n ω, 0 ≤ e n ω)
    (h : ∀ ε : ℝ, 0 < ε → ∫⁻ ω, exceedances e ε ω ∂μ ≠ ∞) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => e n ω) atTop (𝓝 0) := by
  have h1 : ∀ᵐ ω ∂μ, ∀ k : ℕ, exceedances e ((k : ℝ) + 1)⁻¹ ω < ∞ := by
    rw [ae_all_iff]
    exact fun k => ae_lt_top (measurable_exceedances he _) (h _ (by positivity))
  filter_upwards [h1] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have h2 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top (hω k).ne
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h2.eventually_lt_const (u := 1) one_pos)
  refine ⟨n₀, fun n hn => ?_⟩
  have h3 := hn₀ n hn
  have h4 : ¬ ((k : ℝ) + 1)⁻¹ < e n ω := fun hc => by
    rw [Set.indicator_of_mem (by exact hc)] at h3
    exact lt_irrefl _ h3
  rw [dist_zero_right, Real.norm_of_nonneg (h0 n ω)]
  rw [one_div] at hk
  exact (not_lt.1 h4).trans_lt hk

end Count

end CovarianceLoss.Intervention
