import CovarianceLoss.GaussianInterval.SmallJumps










namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal ENNReal



theorem exists_seq_tendsto_zero {Q : ℕ → ℝ → Prop} (h1 : ∀ n, Q n 1)
    (h : ∀ ε, 0 < ε → ∀ᶠ n in atTop, Q n ε) :
    ∃ e : ℕ → ℝ, (∀ n, 0 < e n ∧ e n ≤ 1) ∧ Tendsto e atTop (𝓝 0) ∧ ∀ n, Q n (e n) := by
  classical
  let k : ℕ → ℕ := fun n => Nat.findGreatest (fun J => Q n (1 / ((J : ℝ) + 1))) n
  have hk : Tendsto k atTop atTop := by
    refine tendsto_atTop.2 fun J => ?_
    filter_upwards [h (1 / ((J : ℝ) + 1)) (by positivity), eventually_ge_atTop J] with n h2 h3
    exact Nat.le_findGreatest h3 h2
  refine ⟨fun n => 1 / ((k n : ℝ) + 1), fun n => ⟨by positivity, ?_⟩,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hk, fun n => ?_⟩
  · rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg (k n) : (0 : ℝ) ≤ k n)]
  · exact Nat.findGreatest_spec (P := fun J => Q n (1 / ((J : ℝ) + 1))) (Nat.zero_le n)
      (by simpa using h1 n)

section Path

variable {Ω : Type*} {D v : ℕ → Ω → ℝ} {ω : Ω}

 
noncomputable def clockPath (D a : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  limUnder atTop fun K : ℕ => ∑ k ∈ range K, if a (k + 1) ω ≤ t then D k ω else 0

 
theorem clockPath_eq (hv : ∀ k, 0 ≤ v k ω) {t : ℝ} {m : ℕ} (h1 : clock v m ω ≤ t)
    (h2 : t < clock v (m + 1) ω) : clockPath D (clock v) t ω = ∑ k ∈ range m, D k ω := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop m] with K hK
  rw [← sum_range_add_sum_Ico _ hK, sum_eq_zero (s := Ico m K) fun k hk => ?_, add_zero]
  · exact sum_congr rfl fun k hk => (ite_eq_left
      ((monotone_clock hv (mem_range.1 hk)).trans h1)).symm
  · exact ite_eq_right (not_le.2 (h2.trans_le (monotone_clock hv
      (Nat.succ_le_succ (mem_Ico.1 hk).1))))

 
theorem clockPath_eq_of_tendsto {t c : ℝ} (h1 : ∀ k, clock v (k + 1) ω ≤ t)
    (h2 : Tendsto (fun K => ∑ k ∈ range K, D k ω) atTop (𝓝 c)) :
    clockPath D (clock v) t ω = c := by
  refine Tendsto.limUnder_eq (h2.congr fun K => ?_)
  exact sum_congr rfl fun k _ => (ite_eq_left (h1 k)).symm



theorem abs_clockPath_sub_le {b : ℝ≥0 → ℝ} (hb : Continuous b) (hv : ∀ k, 0 ≤ v k ω) {e r : ℝ}
    (hG : ∀ k, clock v k ω ≤ 1 → v k ω ≤ e ∧
      |∑ i ∈ range k, D i ω - b (clock v k ω).toNNReal| ≤ r)
    (hosc : ∀ s ≤ 1, ∀ t ≤ 1, dist s t ≤ e → |b s - b t| ≤ r) (hr : 0 ≤ r)
    (hconv : (∀ k, clock v k ω ≤ 1) → ∃ c, Tendsto (fun K => ∑ k ∈ range K, D k ω) atTop (𝓝 c))
    {t : ℝ≥0} (ht : t ≤ 1) (hζ : (t : ℝ≥0∞) ≤ ⨆ k, ENNReal.ofReal (clock v k ω)) :
    |clockPath D (clock v) t ω - b t| ≤ 2 * r := by
  have ht1 : (t : ℝ) ≤ 1 := by exact_mod_cast ht
  by_cases h : ∃ k, (t : ℝ) < clock v (k + 1) ω
  · classical
    set m := Nat.find h
    have h1 : (t : ℝ) < clock v (m + 1) ω := Nat.find_spec h
    have h2 : clock v m ω ≤ t := by
      rcases Nat.eq_zero_or_pos m with h3 | h3
      · rw [h3, clock_zero]
        exact t.2
      · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt h3
        have h4 : ¬(t : ℝ) < clock v (j + 1) ω := Nat.find_min h (by omega)
        have h5 : m = j + 1 := by omega
        rw [h5]
        exact not_lt.1 h4
    obtain ⟨h3, h4⟩ := hG m (h2.trans ht1)
    rw [clockPath_eq hv h2 h1]
    have h0 := clock_nonneg hv m
    have h5 : |b (clock v m ω).toNNReal - b t| ≤ r := by
      refine hosc _ ?_ _ ht ?_
      · rw [Real.toNNReal_le_one]
        exact h2.trans ht1
      · rw [NNReal.dist_eq, Real.coe_toNNReal _ h0, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 h2)]
        rw [clock_succ] at h1
        linarith
    have h6 := abs_sub_le (∑ k ∈ range m, D k ω) (b (clock v m ω).toNNReal) (b t)
    linarith
  · have h1 (k : ℕ) : clock v (k + 1) ω ≤ t := not_lt.1 fun h2 => h ⟨k, h2⟩
    have h2 (k : ℕ) : clock v k ω ≤ t := by
      cases k with
      | zero =>
        rw [clock_zero]
        exact t.2
      | succ k => exact h1 k
    obtain ⟨c, hc⟩ := hconv fun k => (h2 k).trans ht1
    rw [clockPath_eq_of_tendsto h1 hc]
    have h3 : IsLUB (Set.range fun k => clock v k ω) (t : ℝ) := by
      refine ⟨?_, fun u hu => ?_⟩
      · rintro _ ⟨k, rfl⟩
        exact h2 k
      · have h4 (k : ℕ) : clock v k ω ≤ u := hu ⟨k, rfl⟩
        have h5 : 0 ≤ u := by
          have h6 := h4 0
          rwa [clock_zero] at h6
        have h6 : (t : ℝ≥0∞) ≤ ENNReal.ofReal u :=
          hζ.trans (iSup_le fun k => ENNReal.ofReal_le_ofReal (h4 k))
        rw [ENNReal.ofReal, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal _ h5] at h6
        exact h6
    have h4 : Tendsto (fun k => clock v k ω) atTop (𝓝 (t : ℝ)) :=
      tendsto_atTop_isLUB (monotone_clock hv) h3
    have h5 : Tendsto (fun k => b (clock v k ω).toNNReal) atTop (𝓝 (b t)) := by
      have h6 := (continuous_real_toNNReal.tendsto (t : ℝ)).comp h4
      rw [Real.toNNReal_coe] at h6
      exact (hb.tendsto t).comp h6
    have h6 : |c - b t| ≤ r :=
      le_of_tendsto (hc.sub h5).abs (Eventually.of_forall fun k => (hG k ((h2 k).trans ht1)).2)
    linarith

end Path

section Convergence

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {D v : ℕ → Ω → ℝ}

 
theorem DifferenceRow.ae_exists_tendsto (h : DifferenceRow μ ℱ 1 D v) {T : ℝ}
    (hT : ∀ k, ∀ᵐ ω ∂μ, clock v k ω ≤ T) :
    ∀ᵐ ω ∂μ, ∃ c, Tendsto (fun K => ∑ k ∈ range K, D k ω) atTop (𝓝 c) := by
  have h0 := h.boundedMartingale.martingale.submartingale
  refine h0.exists_ae_tendsto_of_bdd ?_
  refine lt_of_le_of_lt (iSup_le fun k => ?_) (ENNReal.ofReal_lt_top (r := 1 + T))
  have hi : Integrable (fun ω => ∑ j ∈ range k, D j ω) μ := h0.integrable k
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ∫ ω, ‖∑ j ∈ range k, D j ω‖ ∂μ ≤ ∫ ω, (1 + (∑ j ∈ range k, D j ω) ^ 2) ∂μ := by
    refine integral_mono hi.norm ((integrable_const _).add (h.integrable_sum_pow k 2)) fun ω => ?_
    change ‖∑ j ∈ range k, D j ω‖ ≤ 1 + (∑ j ∈ range k, D j ω) ^ 2
    rw [Real.norm_eq_abs, ← sq_abs]
    nlinarith [sq_nonneg (|∑ j ∈ range k, D j ω| - 1), abs_nonneg (∑ j ∈ range k, D j ω)]
  rw [integral_add (integrable_const _) (h.integrable_sum_pow k 2), integral_const,
    probReal_univ, one_smul, h.integral_sq_eq k] at h1
  exact h1.trans (add_le_add le_rfl (h.integral_sum_variance_le (hT k)))

 
theorem DifferenceRow.ae_exists_tendsto_of_clock_le (h : DifferenceRow μ ℱ 1 D v) :
    ∀ᵐ ω ∂μ, (∀ k, clock v k ω ≤ 1) →
      ∃ c, Tendsto (fun K => ∑ k ∈ range K, D k ω) atTop (𝓝 c) := by
  have h1 := (h.stop 1 1).ae_exists_tendsto (T := 1 + 1) fun k =>
    ae_of_all _ fun ω => clock_stopRow_le zero_le_one k ω
  filter_upwards [h1, h.ae_running (b := 1) (δ := 1), ae_all_iff.2 h.bound] with ω h2 h3 h4 h5
  obtain ⟨c, hc⟩ := h2
  have h6 (k : ℕ) : ω ∈ Running D v 1 1 k :=
    h3 (fun ⟨k, hk⟩ => absurd (h4 k) (not_le.2 hk))
      (fun ⟨k, hk, hk1⟩ => absurd (hk.1 k le_rfl).2 (not_le.2 hk1)) k (h5 k)
  exact ⟨c, hc.congr fun K => sum_stopRow_of_running (h6 K) K.le_succ⟩

end Convergence

end CovarianceLoss.GaussianInterval
