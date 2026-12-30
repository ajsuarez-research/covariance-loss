import CovarianceLoss.Intervention.GridExactness

















namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.Intervention
open scoped Topology

section Widths

variable {J : ℕ → ℕ}

 
theorem mul_cellWidth_le_sum (hJ : Monotone J) (n : ℕ) :
    n * cellWidth J n ≤ ∑ i ∈ range n, cellWidth J i := by
  have h := card_nsmul_le_sum (range n) (cellWidth J) (cellWidth J n)
    fun i hi => antitone_cellWidth hJ (mem_range.1 hi).le
  rwa [card_range, nsmul_eq_mul] at h

 
theorem tendsto_sqrt_mul_cellWidth (hJ : Monotone J)
    (hs : Tendsto (fun n : ℕ => (∑ i ∈ range n, cellWidth J i) / √n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => √n * cellWidth J n) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => mul_nonneg (Real.sqrt_nonneg _) (cellWidth_pos J n).le)
    (fun n => ?_) hs
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    rw [le_div_iff₀ h1, mul_right_comm, Real.mul_self_sqrt n.cast_nonneg]
    exact mul_cellWidth_le_sum hJ n

end Widths

 
theorem tendsto_of_le_liminf_of_le_add {u e : ℕ → ℝ} {b c : ℝ} (hb : ∀ n, b ≤ u n)
    (he : Tendsto e atTop (𝓝 0)) (hu : ∀ n, u n ≤ c + e n) (h : c ≤ liminf u atTop) :
    Tendsto u atTop (𝓝 c) := by
  refine tendsto_order.2 ⟨fun d hd => eventually_lt_of_lt_liminf (hd.trans_le h)
    (isBoundedUnder_of ⟨b, hb⟩), fun d hd => ?_⟩
  filter_upwards [he.eventually_lt_const (sub_pos.2 hd)] with n hn
  linarith [hu n]

variable {q₀ ψ : ℝ → ℝ} {Q₀ P : Measure ℝ} [IsProbabilityMeasure Q₀] [IsProbabilityMeasure P]
  {J : ℕ → ℕ} {a : ℝ}





theorem le_liminf_coverage_dyadicGrid_iff (h : SmoothRatio Q₀ P q₀ ψ) (ha : 0 < a)
    (hJ : Monotone J) (hw : Tendsto (cellWidth J) atTop (𝓝 0)) {f : ℝ → ℝ} {B L : ℝ}
    (hf : ContDiff ℝ 1 f) (hB : ∀ y, |f y| ≤ B) (hL : ∀ y, |deriv f y| ≤ L)
    (hσ : 0 < Var[f; P]) (hκ : driftCoefficient P f ψ ≠ 0) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    1 - α ≤ liminf (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P).real {ω | ∫ y, f y ∂P ∈
      equalTailed (((dyadicGrid h.volume_ac hJ).rule ha).terminalLaw f n (samplePrefix n ω)) α})
        atTop ↔
    Tendsto (fun n : ℕ => (∑ i ∈ range n, cellWidth J i ^ 2) / √n) atTop (𝓝 0) := by
  have h1 := tendsto_coverage_dyadicGrid_iff h ha hJ hw hf hB hL hσ hκ hα
  refine ⟨fun h2 => h1.1 (tendsto_of_le_liminf_of_le_add (fun _ => measureReal_nonneg)
    (tendsto_coverage_dyadicGrid h ha hJ hw hf hB hL hσ hκ hα) (fun n => ?_) h2),
    fun h2 => (h1.2 h2).liminf_eq.ge⟩
  have h3 := shiftedMass_le_of_le_abs hα le_rfl
    (abs_nonneg (driftCoefficient P f ψ * (squaredWidths J n / √n) / √Var[f; P]))
  rw [Intervention.shiftedMass_zero hα] at h3
  linarith





theorem refining_grid_threshold_liminf_iff (h : SmoothRatio Q₀ P q₀ ψ) (hne : P ≠ Q₀) (ha : 0 < a)
    (hJ : Monotone J) (hw : Tendsto (cellWidth J) atTop (𝓝 0)) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ (f : ℝ → ℝ) (B L : ℝ), ContDiff ℝ 1 f → (∀ y, |f y| ≤ B) → (∀ y, |deriv f y| ≤ L) →
      0 < Var[f; P] → 1 - α ≤ liminf (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P).real
        {ω | ∫ y, f y ∂P ∈ equalTailed
          (((dyadicGrid h.volume_ac hJ).rule ha).terminalLaw f n (samplePrefix n ω)) α}) atTop) ↔
    Tendsto (fun n : ℕ => (∑ i ∈ range n, cellWidth J i ^ 2) / √n) atTop (𝓝 0) := by
  refine ⟨fun h1 => ?_, fun hs f B L hf hB hL hσ =>
    (tendsto_coverage_dyadicGrid_of_sum h ha hJ hw hs hf hB hL hσ hα).liminf_eq.ge⟩
  obtain ⟨f, B, L, hf, hB, hL, hκ⟩ := h.exists_driftCoefficient_ne_zero hne
  have hσ := h.variance_pos hf hB fun h0 => hκ (by rw [driftCoefficient, h0, neg_zero, zero_div])
  exact (le_liminf_coverage_dyadicGrid_iff h ha hJ hw hf hB hL hσ hκ hα).1 (h1 f B L hf hB hL hσ)



theorem refining_grid_threshold_liminf_powerLaw_iff (h : SmoothRatio Q₀ P q₀ ψ) (hne : P ≠ Q₀)
    (ha : 0 < a) (hJ : Monotone J) {γ c C : ℝ} (hp : PowerLaw J γ c C) (hc : 0 < c) (hγ : 0 < γ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ (f : ℝ → ℝ) (B L : ℝ), ContDiff ℝ 1 f → (∀ y, |f y| ≤ B) → (∀ y, |deriv f y| ≤ L) →
      0 < Var[f; P] → 1 - α ≤ liminf (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P).real
        {ω | ∫ y, f y ∂P ∈ equalTailed
          (((dyadicGrid h.volume_ac hJ).rule ha).terminalLaw f n (samplePrefix n ω)) α}) atTop) ↔
      1 / 4 < γ := by
  rw [refining_grid_threshold_liminf_iff h hne ha hJ (hp.tendsto_cellWidth hγ) hα,
    ← refining_grid_threshold_iff h hne ha hJ (hp.tendsto_cellWidth hγ) hα]
  exact refining_grid_threshold_powerLaw_iff h hne ha hJ hp hc hγ hα

end CovarianceLoss.GaussianInterval
