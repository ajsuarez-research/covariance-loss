import CovarianceLoss.Intervention.GridSharpness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus















namespace CovarianceLoss.Intervention

open MeasureTheory ProbabilityTheory Filter Finset
open CovarianceLoss.GaussianInterval
open scoped ENNReal Topology



theorem exists_bounded_primitive {β : ℝ → ℝ} (hβ : Continuous β) (hc : HasCompactSupport β) :
    ∃ (f : ℝ → ℝ) (B L : ℝ), ContDiff ℝ 1 f ∧ (∀ y, |f y| ≤ B) ∧ (∀ y, |deriv f y| ≤ L) ∧
      deriv f = β := by
  have hd : deriv (fun u => ∫ t in (0 : ℝ)..u, β t) = β := funext fun u => hβ.deriv_integral β 0 u
  obtain ⟨L, hL⟩ := hc.exists_bound_of_continuous hβ
  refine ⟨fun u => ∫ t in (0 : ℝ)..u, β t, ∫ t, ‖β t‖, L, ?_, fun y => ?_, ?_, hd⟩
  · refine contDiff_one_iff_deriv.2 ⟨fun u =>
      (hβ.integral_hasStrictDerivAt 0 u).hasDerivAt.differentiableAt, ?_⟩
    rwa [hd]
  · exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
      (setIntegral_le_integral (hβ.integrable_of_hasCompactSupport hc).norm
        (ae_of_all _ fun _ => norm_nonneg _))
  · rw [hd]
    exact hL

variable {q₀ ψ : ℝ → ℝ} {Q₀ P : Measure ℝ} [IsProbabilityMeasure Q₀] [IsProbabilityMeasure P]
  {J : ℕ → ℕ} {a : ℝ}

 
theorem SmoothRatio.exists_deriv_ne_zero (h : SmoothRatio Q₀ P q₀ ψ) (hne : P ≠ Q₀) :
    ∃ x, deriv ψ x ≠ 0 := by
  by_contra h0
  push Not at h0
  have h1 (x : ℝ) : ψ x = ψ 0 :=
    is_const_of_deriv_eq_zero (h.contDiff.differentiable one_ne_zero) h0 x 0
  have h2 : P = ENNReal.ofReal (Real.exp (ψ 0)) • Q₀ := by
    rw [h.law, ← withDensity_const]
    exact congrArg _ (funext fun x => by rw [h1])
  have h3 := congrArg (fun μ : Measure ℝ => μ Set.univ) h2
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one] at h3
  exact hne (by rw [h2, ← h3, one_smul])




theorem SmoothRatio.exists_driftCoefficient_ne_zero (h : SmoothRatio Q₀ P q₀ ψ) (hne : P ≠ Q₀) :
    ∃ (f : ℝ → ℝ) (B L : ℝ), ContDiff ℝ 1 f ∧ (∀ y, |f y| ≤ B) ∧ (∀ y, |deriv f y| ≤ L) ∧
      driftCoefficient P f ψ ≠ 0 := by
  obtain ⟨x₀, hx⟩ := h.exists_deriv_ne_zero hne
  have hg := h.contDiff.continuous_deriv le_rfl
  obtain ⟨δ, hδ, hb⟩ := Metric.continuous_iff.1 hg x₀ |deriv ψ x₀| (abs_pos.2 hx)
  set β : ℝ → ℝ := fun t => max 0 (δ - |t - x₀|) with hβd
  have hβ : Continuous β := by fun_prop
  have hz (t : ℝ) (ht : δ ≤ |t - x₀|) : β t = 0 := max_eq_left (by linarith)
  have hc : HasCompactSupport β :=
    HasCompactSupport.intro (isCompact_closedBall x₀ δ) fun t ht => hz t (by
      rw [Metric.mem_closedBall, Real.dist_eq, not_le] at ht
      exact ht.le)
  obtain ⟨f, B, L, hf, hB, hL, hd⟩ := exists_bounded_primitive hβ hc
  have hpos : 0 < ∫ t, β t * (deriv ψ t * deriv ψ x₀) ∂P := by
    have := h.volume_ac_law.isOpenPosMeasure
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := x₀)
      (hβ.mul (hg.mul_const _)) hc.mul_right (fun t => ?_) ?_
    · rcases le_or_gt δ |t - x₀| with ht | ht
      · simp [hz t ht]
      · refine mul_nonneg (le_max_left _ _) ?_
        have h1 : |deriv ψ t - deriv ψ x₀| < |deriv ψ x₀| := hb t ht
        have h2 : (deriv ψ t - deriv ψ x₀) * deriv ψ x₀ ≥ -(|deriv ψ x₀| * |deriv ψ x₀|) := by
          refine le_trans (neg_le_neg ?_) (neg_abs_le _)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right h1.le (abs_nonneg _)
        rw [abs_mul_abs_self] at h2
        linarith
    · have h1 : β x₀ = δ := by simp [hβd, hδ.le]
      rw [h1]
      exact mul_ne_zero hδ.ne' (mul_ne_zero hx hx)
  refine ⟨f, B, L, hf, hB, hL, fun h0 => hpos.ne' ?_⟩
  rw [driftCoefficient, hd] at h0
  have h1 : ∫ t, β t * deriv ψ t ∂P = 0 := by linarith
  simp_rw [← mul_assoc]
  rw [integral_mul_const, h1, zero_mul]




theorem tendsto_coverage_dyadicGrid_of_sum (h : SmoothRatio Q₀ P q₀ ψ) (ha : 0 < a)
    (hJ : Monotone J) (hw : Tendsto (cellWidth J) atTop (𝓝 0))
    (hs : Tendsto (fun n : ℕ => (∑ i ∈ range n, cellWidth J i ^ 2) / √n) atTop (𝓝 0))
    {f : ℝ → ℝ} {B L : ℝ} (hf : ContDiff ℝ 1 f) (hB : ∀ y, |f y| ≤ B)
    (hL : ∀ y, |deriv f y| ≤ L) (hσ : 0 < Var[f; P]) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P).real {ω | ∫ y, f y ∂P ∈
      equalTailed (((dyadicGrid h.volume_ac hJ).rule ha).terminalLaw f n (samplePrefix n ω)) α})
        atTop (𝓝 (1 - α)) := by
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have h1 := tendsto_coverage_nestedRule ha (dyadicGrid h.volume_ac hJ).nestedKernels
    hf.continuous.measurable hB hσ
    (movesAtMost_dyadicGrid ha h.volume_ac hJ (abs_sub_le_of_deriv_le hf hL))
    (fun n => mul_nonneg hL0 (cellWidth_pos J n).le) (by simpa using hw.const_mul L) hα
  have h2 := (tendsto_shiftedMass_iff hα).2 (by
    simpa using (tendsto_meanDrift_of_bounded h ha hJ hf hB hL hs).div_const √Var[f; P])
  exact (zero_add (1 - α) ▸ h1.add h2).congr fun n => sub_add_cancel _ _





theorem refining_grid_threshold_iff (h : SmoothRatio Q₀ P q₀ ψ) (hne : P ≠ Q₀) (ha : 0 < a)
    (hJ : Monotone J) (hw : Tendsto (cellWidth J) atTop (𝓝 0)) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ (f : ℝ → ℝ) (B L : ℝ), ContDiff ℝ 1 f → (∀ y, |f y| ≤ B) → (∀ y, |deriv f y| ≤ L) →
      0 < Var[f; P] → Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P).real
        {ω | ∫ y, f y ∂P ∈ equalTailed
          (((dyadicGrid h.volume_ac hJ).rule ha).terminalLaw f n (samplePrefix n ω)) α})
            atTop (𝓝 (1 - α))) ↔
    Tendsto (fun n : ℕ => (∑ i ∈ range n, cellWidth J i ^ 2) / √n) atTop (𝓝 0) := by
  refine ⟨fun h1 => ?_, fun hs f B L hf hB hL hσ =>
    tendsto_coverage_dyadicGrid_of_sum h ha hJ hw hs hf hB hL hσ hα⟩
  obtain ⟨f, B, L, hf, hB, hL, hκ⟩ := h.exists_driftCoefficient_ne_zero hne
  have hσ := h.variance_pos hf hB fun h0 => hκ (by rw [driftCoefficient, h0, neg_zero, zero_div])
  exact (tendsto_coverage_dyadicGrid_iff h ha hJ hw hf hB hL hσ hκ hα).1 (h1 f B L hf hB hL hσ)




theorem refining_grid_threshold_powerLaw_iff (h : SmoothRatio Q₀ P q₀ ψ) (hne : P ≠ Q₀)
    (ha : 0 < a) (hJ : Monotone J) {γ c C : ℝ} (hp : PowerLaw J γ c C) (hc : 0 < c) (hγ : 0 < γ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ (f : ℝ → ℝ) (B L : ℝ), ContDiff ℝ 1 f → (∀ y, |f y| ≤ B) → (∀ y, |deriv f y| ≤ L) →
      0 < Var[f; P] → Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => P).real
        {ω | ∫ y, f y ∂P ∈ equalTailed
          (((dyadicGrid h.volume_ac hJ).rule ha).terminalLaw f n (samplePrefix n ω)) α})
            atTop (𝓝 (1 - α))) ↔ 1 / 4 < γ := by
  rw [refining_grid_threshold_iff h hne ha hJ (hp.tendsto_cellWidth hγ) hα]
  refine ⟨fun h1 => ?_, hp.tendsto_sum_cellWidth_sq⟩
  by_contra hγ'
  have h2 := h1.eventually_lt_const (by positivity : (0 : ℝ) < c ^ 2)
  obtain ⟨n, hn, hn0⟩ := (h2.and (eventually_gt_atTop 0)).exists
  have h3 := hp.le_squaredWidths_div hc.le hγ.le hn0
  have h4 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 - 2 * γ) :=
    Real.one_le_rpow (by exact_mod_cast hn0) (by linarith)
  have h5 := le_mul_of_one_le_right (sq_nonneg c) h4
  linarith

end CovarianceLoss.Intervention
