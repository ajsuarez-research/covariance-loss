import CovarianceLoss.UniformPredictive.SupremumMoment
















namespace CovarianceLoss.UniformPredictive

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.UniformLoss CovarianceLoss.GaussianInterval CovarianceLoss.GeneralGains
open CovarianceLoss.StationaryPrediction CovarianceLoss.Intervention
open CovarianceLoss.GaussianInterval.HarmonicRule
open scoped ENNReal Topology

theorem abs_threshold_sub_abs {E : Type*} [MeasurableSpace E] (b : ℝ) (A p : Measure E) (f : E → ℝ)
    (s t : ℝ) : |thresholdValue b A p f s - thresholdValue b A p f t| =
      |thresholdValue |b| A p f s - thresholdValue |b| A p f t| := by
  simp only [thresholdValue, ← mul_sub, abs_mul, abs_abs]

 
theorem exists_block_numbers {C S δ ε : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧ ∀ (J : ℕ) (r : ℝ), 0 < r → r ≤ r₀ →
      1 ≤ 3 ^ J * r → 3 ^ J * r ≤ 3 →
        C * (1 / k₀ + r * (3 / 2) ^ J + r ^ 2 * k₀ ^ 2 * 6 ^ J) ≤ δ ∧ S * (3 / 4) ^ J ≤ ε := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (by positivity : 0 < δ / (2 * (C + 1)))
  have hk0 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h1 : Tendsto (fun J : ℕ => C * (3 * (1 / 2 : ℝ) ^ J +
      9 * (2 / 3 : ℝ) ^ J * ((k + 1 : ℕ) : ℝ) ^ 2)) atTop (𝓝 0) := by
    have e1 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have e2 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num)
    simpa using ((e1.const_mul 3).add ((e2.const_mul 9).mul_const
      (((k + 1 : ℕ) : ℝ) ^ 2))).const_mul C
  have h2 : Tendsto (fun J : ℕ => S * (3 / 4 : ℝ) ^ J) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num)
      (by norm_num)).const_mul S
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1
    ((h1.eventually_le_const (half_pos hδ)).and (h2.eventually_le_const hε))
  refine ⟨k + 1, k.succ_pos, 1 / 3 ^ J₀, by positivity,
    div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity), fun J r hr0 hr h3 h4 => ?_⟩
  have h5 : J₀ ≤ J := by
    by_contra h6
    have h7 : (3 : ℝ) ^ J < 3 ^ J₀ := pow_lt_pow_right₀ (by norm_num) (not_le.1 h6)
    have h8 : (3 : ℝ) ^ J * r < 1 := by
      calc (3 : ℝ) ^ J * r < 3 ^ J₀ * r := mul_lt_mul_of_pos_right h7 hr0
        _ ≤ 3 ^ J₀ * (1 / 3 ^ J₀) := mul_le_mul_of_nonneg_left hr (by positivity)
        _ = 1 := mul_one_div_cancel (by positivity)
    exact absurd h3 (not_le.2 h8)
  obtain ⟨h6, h7⟩ := hJ₀ J h5
  refine ⟨?_, h7⟩
  have h8 := mul_three_halves_pow_le h4
  have h9 := sq_mul_six_pow_le hr0.le h4
  have h10 : C * (1 / ((k + 1 : ℕ) : ℝ)) ≤ δ / 2 := by
    have h11 : 1 / ((k + 1 : ℕ) : ℝ) ≤ δ / (2 * (C + 1)) := by
      push_cast
      exact hk.le
    refine (mul_le_mul_of_nonneg_left h11 hC).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h11 : r ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * 6 ^ J ≤
      9 * (2 / 3) ^ J * ((k + 1 : ℕ) : ℝ) ^ 2 := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h9 (by positivity)
  have h12 : C * (r * (3 / 2) ^ J + r ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * 6 ^ J) ≤ δ / 2 :=
    (mul_le_mul_of_nonneg_left (add_le_add h8 h11) hC).trans h6
  calc C * (1 / ((k + 1 : ℕ) : ℝ) + r * (3 / 2) ^ J + r ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * 6 ^ J) =
        C * (1 / ((k + 1 : ℕ) : ℝ)) +
          C * (r * (3 / 2) ^ J + r ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * 6 ^ J) := by ring
    _ ≤ δ := by linarith

universe u

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {Q : ∀ n, Kernel (Fin n → E) E} {K : ∀ n, Kernel ((Fin n → E) × E) E} {M : Kernel (ℕ → E) E}
  {γ : ℕ → ℝ} [∀ n, IsMarkovKernel (Q n)] [∀ n, IsMarkovKernel (K n)] [IsMarkovKernel M]
  {f : E → ℝ}

 
theorem exists_oscillation_bound (h0 : ∀ k, 0 ≤ γ k) (h1 : ∀ k, γ k ≤ 1) (hf : Measurable f)
    {S ε : ℝ} (hS : 1 ≤ S) (hε : 0 < ε) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ (n : ℕ) (μ : Measure (ℕ → E)) (p : Measure E)
      [IsProbabilityMeasure μ] [IsProbabilityMeasure p] (b r : ℝ), GainTail μ Q K M γ n p →
        0 < r → r ≤ r₀ → (∀ k, ∑ j ∈ range k, γ (n + j) ^ 2 ≤ r) → b ^ 2 * r ≤ S →
          (∀ k, (b * γ (n + k)) ^ 2 * k₀ ≤ 1) →
            μ {ω | ∃ s t, |p.real {z | f z ≤ s} - p.real {z | f z ≤ t}| ≤ 1 / (2 * k₀) ∧
              ε < |thresholdValue b (M ω) p f s - thresholdValue b (M ω) p f t|} ≤
                ENNReal.ofReal ε := by
  have hw : 0 < ε / 10 := by positivity
  obtain ⟨k₀, hk₀, r₀, hr₀, hr₀1, H⟩ := exists_block_numbers (C := 10 ^ 9 * S ^ 4) (S := S)
    (δ := ε * (ε / 10) ^ 4) (ε := (ε / 4) ^ 2) (by positivity) (by positivity) (by positivity)
  refine ⟨k₀, hk₀, r₀, hr₀, fun n μ p _ _ b r h hr0 hrr hr hbS hbk => ?_⟩
  obtain ⟨J, hJ, hJ1, hJ2⟩ := exists_level_exponent hr0 (hrr.trans hr₀1)
  obtain ⟨h2, h3⟩ := H J r hr0 hrr hJ1 hJ2
  obtain ⟨G, hG, hG1, hG2⟩ := h.exists_level_bound h0 h1 hf hr0 (hrr.trans hr₀1) hr (abs_nonneg b)
    hS (by rwa [sq_abs]) hk₀ hJ fun k => by
      rw [mul_pow, sq_abs, ← mul_pow]
      exact hbk k
  have hbJ : |b| / 2 ^ J ≤ ε / 4 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [div_pow, sq_abs, ← pow_mul, mul_comm J 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    refine (div_four_pow_le (sq_nonneg b) hJ1).trans (le_trans ?_ h3)
    exact mul_le_mul_of_nonneg_right hbS (by positivity)
  have hbK : 2 * (|b| / (k₀ * 2 ^ J : ℕ)) ≤ ε / 2 := by
    have h4 : |b| / (k₀ * 2 ^ J : ℕ) ≤ |b| / 2 ^ J := by
      push_cast
      refine div_le_div_of_nonneg_left (abs_nonneg b) (by positivity) ?_
      exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hk₀)
    linarith
  have h4 : ∀ᵐ ω ∂μ, ω ∈ {ω | ∃ s t,
      |p.real {z | f z ≤ s} - p.real {z | f z ≤ t}| ≤ 1 / (2 * k₀) ∧
        ε < |thresholdValue b (M ω) p f s - thresholdValue b (M ω) p f t|} →
          ω ∈ {ω | ENNReal.ofReal ((ε / 10) ^ 4) ≤ G ω} := by
    filter_upwards [hG2] with ω hω h5
    obtain ⟨s, t, h6, h7⟩ := h5
    by_contra h8
    have h9 : G ω ≤ ENNReal.ofReal ((ε / 10) ^ 4) := (not_le.1 h8).le
    have h10 := (hω.levelsWithin hw.le h9).abs_threshold_sub_le hk₀ hJ (abs_nonneg b) hf h6
    rw [← abs_threshold_sub_abs] at h10
    linarith
  refine (measure_mono_ae h4).trans ((meas_ge_le_lintegral_div hG.aemeasurable
    (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).trans ?_)
  refine (ENNReal.div_le_div_right (hG1.trans (ENNReal.ofReal_le_ofReal h2)) _).trans ?_
  rw [← ENNReal.ofReal_div_of_pos (by positivity), mul_div_cancel_right₀ _ (by positivity)]

end CovarianceLoss.UniformPredictive
