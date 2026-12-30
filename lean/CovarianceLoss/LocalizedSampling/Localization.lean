import CovarianceLoss.LocalizedSampling.MartingaleArray













namespace CovarianceLoss.LocalizedSampling

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace

 
theorem norm_integral_sub_le_of_eq_off {Ω F : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : Ω → F} {M : ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) (hfM : ∀ ω, ‖f ω‖ ≤ M)
    (hgM : ∀ ω, ‖g ω‖ ≤ M) {s : Set Ω} (hs : MeasurableSet s) (h : ∀ ω, ω ∉ s → f ω = g ω) :
    ‖∫ ω, f ω ∂μ - ∫ ω, g ω ∂μ‖ ≤ 2 * M * μ.real s := by
  have hfi : Integrable f μ := .of_bound hf M (.of_forall hfM)
  have hgi : Integrable g μ := .of_bound hg M (.of_forall hgM)
  rw [← integral_sub hfi hgi]
  calc ‖∫ ω, (f ω - g ω) ∂μ‖ ≤ ∫ ω, ‖f ω - g ω‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, s.indicator (fun _ => 2 * M) ω ∂μ := by
        refine integral_mono (hfi.sub hgi).norm ((integrable_const _).indicator hs) fun ω => ?_
        by_cases hω : ω ∈ s
        · rw [Set.indicator_of_mem hω]
          refine (norm_sub_le _ _).trans ?_
          linarith [hfM ω, hgM ω]
        · rw [Set.indicator_of_notMem hω, h ω hω, sub_self, norm_zero]
    _ = 2 * M * μ.real s := by
        rw [integral_indicator_const _ hs, smul_eq_mul, mul_comm]

namespace Scheme

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m₀} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {a : ℝ}
  (S : Scheme μ ℱ H a)

 
theorem norm_integral_stopped_sub_le (A : H →L[ℝ] H) (ε : ℝ) (N n : ℕ) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : H → F} (hg : Continuous g) {M : ℝ}
    (hM : ∀ x, ‖g x‖ ≤ M) :
    ‖∫ ω, g (√n • S.state n ω) ∂μ - ∫ ω, g (√n • (S.stopped A ε N).state n ω) ∂μ‖ ≤
      2 * M * μ.real {ω | S.exitTime A ε N ω ≠ ⊤} := by
  have hm (S' : Scheme μ ℱ H a) : AEStronglyMeasurable (fun ω => g (√n • S'.state n ω)) μ :=
    (hg.comp_stronglyMeasurable
      (((S'.stronglyMeasurable_state n).mono (ℱ.le n)).const_smul _)).aestronglyMeasurable
  refine norm_integral_sub_le_of_eq_off (hm S) (hm (S.stopped A ε N)) (fun ω => hM _)
    (fun ω => hM _) (S.measurableSet_exitTime_ne_top A ε N) fun ω hω => ?_
  have h : S.exitTime A ε N ω = ⊤ := not_not.1 hω
  rw [S.stopped_state_eq_of_top A ε N h]

variable [CompleteSpace H] {A Γ : H →L[ℝ] H}

variable {S} in



theorem tendsto_law_inner (C : S.NoiseCovariance Γ) (ha : 0 ≤ a) {ρ' : ℝ} (hρ' : 1 / 2 < ρ')
    (hA : ∀ x, ρ' * ‖x‖ ^ 2 ≤ ⟪x, A x⟫)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => S.drift k ω) atTop (𝓝 A)) (u : H) :
    Tendsto (fun n : ℕ => (μ.map fun ω => √n * ⟪u, S.state n ω⟫).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 (limitVariance A Γ u).toNNReal).toProbabilityMeasure) := by
  obtain ⟨ρ, hρ, hρm⟩ := exists_between (lt_min hρ' (by norm_num : (1 / 2 : ℝ) < 1))
  have hρρ' : ρ < ρ' := hρm.trans_le (min_le_left _ _)
  have hρ1 : ρ ≤ 1 := (hρm.trans_le (min_le_right _ _)).le
  set ε := (ρ' - ρ) / 2 with hε
  have hε0 : 0 < ε := by linarith
  obtain ⟨k₀, hk₀, hcon⟩ := exists_step_contraction hA (ε := ε) (ρ := ρ) (a := a) (by linarith) ha
  have hX (S' : Scheme μ ℱ H a) (n : ℕ) : Measurable fun ω => √(n : ℝ) * ⟪u, S'.state n ω⟫ :=
    ((stronglyMeasurable_const.inner
      ((S'.stronglyMeasurable_state n).mono (ℱ.le n))).const_mul _).measurable
  have hN (N : ℕ) (hN : k₀ ≤ N) : Tendsto (fun n : ℕ =>
      (μ.map fun ω => √n * ⟪u, (S.stopped A ε N).state n ω⟫).toProbabilityMeasure) atTop
      (𝓝 (gaussianReal 0 (limitVariance A Γ u).toNNReal).toProbabilityMeasure) := by
    refine tendsto_law_inner_state (S.stopped A ε N) (C.stopped A ε N) u ha hρ hρ1 (hk₀.trans hN)
      (fun k hk => (hcon k (hN.trans hk)).2 A ?_) (fun k hk ω => (hcon k (hN.trans hk)).2 _ ?_) ?_
    · rw [sub_self, norm_zero]
      exact hε0.le
    · exact S.norm_stoppedDrift_sub_le A hε0.le hk ω
    · filter_upwards [hlim] with ω hω
      exact S.tendsto_stoppedDrift ε N hω
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
  set g : H → ℂ := fun x => Complex.exp ((t * ⟪u, x⟫ : ℝ) * Complex.I) with hg
  have hgc : Continuous g := by
    refine Complex.continuous_exp.comp (Continuous.mul ?_ continuous_const)
    exact Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_const.inner continuous_id))
  have hg1 (x : H) : ‖g x‖ ≤ 1 := (Complex.norm_exp_ofReal_mul_I _).le
  have hchar (S' : Scheme μ ℱ H a) (n : ℕ) :
      charFun ((μ.map fun ω => √n * ⟪u, S'.state n ω⟫).toProbabilityMeasure : Measure ℝ) t =
        ∫ ω, g (√n • S'.state n ω) ∂μ := by
    rw [Measure.coe_toProbabilityMeasure, charFun_apply_real,
      integral_map (hX S' n).aemeasurable (by fun_prop)]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [hg, real_inner_smul_right, Complex.ofReal_mul]
  rw [Metric.tendsto_atTop]
  intro η hη
  have h1 := (S.tendsto_measureReal_exitTime hε0 hlim).const_mul (2 * (1 : ℝ))
  rw [mul_zero] at h1
  obtain ⟨N, hN1, hN2⟩ := ((h1.eventually (eventually_lt_nhds
    (show (0 : ℝ) < η / 2 by positivity))).and (eventually_ge_atTop k₀)).exists
  have h2 := ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 (hN N hN2) t
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 h2 (η / 2) (by positivity)
  refine ⟨n₀, fun n hn => ?_⟩
  have h3 := hn₀ n hn
  have h4 := S.norm_integral_stopped_sub_le A ε N n hgc hg1
  rw [← hchar S n, ← hchar (S.stopped A ε N) n, ← dist_eq_norm] at h4
  calc dist _ _ ≤ _ := dist_triangle _ _ _
    _ < η / 2 + η / 2 := add_lt_add_of_le_of_lt (h4.trans hN1.le) h3
    _ = η := add_halves η

end Scheme

end CovarianceLoss.LocalizedSampling
