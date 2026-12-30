import CovarianceLoss.GaussianInterval.CeilingConditions









namespace CovarianceLoss.Interior

open MeasureTheory ProbabilityTheory Filter
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology

section Bounded

variable {E : Type*} [MeasurableSpace E]

 
def BoundedInProbability (P : Measure E) (X : ∀ n, (Fin n → E) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ᶠ n : ℕ in atTop,
    (Measure.infinitePi fun _ : ℕ => P).real {ω | M < |X n (samplePrefix n ω)|} ≤ ε

variable {P : Measure E} [IsProbabilityMeasure P] {X Y Z : ∀ n, (Fin n → E) → ℝ}

theorem BoundedInProbability.exists_nonneg (h : BoundedInProbability P X) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop,
      (Measure.infinitePi fun _ : ℕ => P).real {ω | M < |X n (samplePrefix n ω)|} ≤ ε := by
  obtain ⟨M, hM⟩ := h ε hε
  refine ⟨max M 0, le_max_right _ _, hM.mono fun n hn => (measureReal_mono fun ω hω => ?_).trans hn⟩
  exact (le_max_left M 0).trans_lt hω

 
theorem BoundedInProbability.of_le_add (hY : BoundedInProbability P Y)
    (hZ : BoundedInProbability P Z) {c : ℝ}
    (h : ∀ᶠ n in atTop, ∀ x, |X n x| ≤ |Y n x| + |Z n x| + c) : BoundedInProbability P X := by
  intro ε hε
  obtain ⟨M₁, h₁⟩ := hY (ε / 2) (half_pos hε)
  obtain ⟨M₂, h₂⟩ := hZ (ε / 2) (half_pos hε)
  refine ⟨M₁ + M₂ + c, ?_⟩
  filter_upwards [h, h₁, h₂] with n hn h₁ h₂
  calc _ ≤ (Measure.infinitePi fun _ : ℕ => P).real
        ({ω | M₁ < |Y n (samplePrefix n ω)|} ∪ {ω | M₂ < |Z n (samplePrefix n ω)|}) :=
        measureReal_mono fun ω hω => by
          by_contra hcon
          rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_lt, not_lt] at hcon
          rw [Set.mem_ofPred_eq] at hω
          linarith [hn (samplePrefix n ω), hcon.1, hcon.2]
    _ ≤ ε / 2 + ε / 2 := (measureReal_union_le _ _).trans (add_le_add h₁ h₂)
    _ = ε := add_halves ε

omit [IsProbabilityMeasure P] in
theorem boundedInProbability_const (c : ℝ) : BoundedInProbability P fun _ _ => c := by
  intro ε hε
  refine ⟨|c|, Eventually.of_forall fun n => ?_⟩
  simp [hε.le]

 
theorem boundedInProbability_of_converges {c : ℝ} (h : ConvergesInProbability P X c) :
    BoundedInProbability P X := by
  intro ε hε
  refine ⟨|c| + 1, ?_⟩
  rw [convergesInProbability_iff, tendstoInMeasure_iff_norm] at h
  have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h 1 one_pos)
  rw [ENNReal.toReal_zero] at h1
  filter_upwards [h1.eventually_le_const hε] with n hn
  refine (measureReal_mono fun ω hω => ?_).trans hn
  rw [Set.mem_ofPred_eq] at hω ⊢
  rw [Real.norm_eq_abs]
  linarith [abs_sub_abs_le_abs_sub (X n (samplePrefix n ω)) c]

end Bounded

section Expectation

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ} {C : ℝ}



theorem tendstoInMeasure_zero_iff_integral (hX : ∀ n, AEStronglyMeasurable (X n) μ)
    (h0 : ∀ n ω, 0 ≤ X n ω) (hC : ∀ n ω, X n ω ≤ C) :
    TendstoInMeasure μ X atTop 0 ↔ Tendsto (fun n => ∫ ω, X n ω ∂μ) atTop (𝓝 0) := by
  constructor
  · intro h
    rw [tendstoInMeasure_iff_norm] at h
    simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] at h
    have h1 := tendsto_integral_abs_of_tendsto_measure (μ := fun _ : ℕ => μ) (C := C) hX
      (fun n => ae_of_all _ fun ω => by rw [abs_of_nonneg (h0 n ω)]; exact hC n ω) h
    simpa only [abs_of_nonneg (h0 _ _)] using h1
  · intro h
    have hi (n : ℕ) : Integrable (X n) μ := Integrable.of_bound (hX n) C (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 n ω)]
      exact hC n ω)
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
    have h1 (n : ℕ) : eLpNorm (X n - 0) 1 μ = ENNReal.ofReal (∫ ω, X n ω ∂μ) := by
      rw [sub_zero, eLpNorm_one_eq_lintegral_eNorm (hX n),
        ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (h0 n))]
      refine lintegral_congr fun ω => ?_
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (h0 n ω)]
    simp only [h1]
    simpa using ENNReal.tendsto_ofReal h



theorem tendsto_zero_of_le_mul_sqrt_add {e f : ℕ → ℝ} (he : ∀ n, 0 ≤ e n)
    (h : ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, ∀ᶠ n in atTop, e n ≤ D * √(f n) + ε)
    (hf : Tendsto f atTop (𝓝 0)) : Tendsto e atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun u hu => Eventually.of_forall fun n => hu.trans_le (he n),
    fun u hu => ?_⟩
  obtain ⟨D, hD⟩ := h (u / 2) (half_pos hu)
  have h1 : Tendsto (fun n => D * √(f n)) atTop (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).comp hf).const_mul D
  filter_upwards [hD, h1.eventually_lt_const (half_pos hu)] with n h2 h3
  linarith

end Expectation

end CovarianceLoss.Interior
