import CovarianceLoss.LocalizedSampling.ContractingNorm
import CovarianceLoss.GaussianInterval.MartingaleMoments
import Mathlib.Probability.Process.HittingTime



















namespace CovarianceLoss.LocalizedSampling

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace

variable {Ω : Type*} {m₀ : MeasurableSpace Ω}




structure Scheme (μ : Measure Ω) (ℱ : Filtration ℕ m₀) (H : Type*) [NormedAddCommGroup H]
    [NormedSpace ℝ H] (a : ℝ) where
  state : ℕ → Ω → H
  drift : ℕ → Ω → H →L[ℝ] H
  noise : ℕ → Ω → H
  startBound : ℝ
  driftBound : ℝ
  noiseBound : ℝ
  adapted_start : StronglyMeasurable[ℱ 0] (state 0)
  adapted_drift : ∀ k, StronglyMeasurable[ℱ k] (drift k)
  adapted_noise : ∀ k, StronglyMeasurable[ℱ (k + 1)] (noise k)
  norm_start_le : ∀ ω, ‖state 0 ω‖ ≤ startBound
  norm_drift_le : ∀ k ω, ‖drift k ω‖ ≤ driftBound
  norm_noise_le : ∀ k ω, ‖noise k ω‖ ≤ noiseBound
  centred : ∀ k, μ[noise k | ℱ k] =ᵐ[μ] 0
  step : ∀ k ω, state (k + 1) ω =
    (1 - (a + k + 1)⁻¹ • drift k ω) (state k ω) + (a + k + 1)⁻¹ • noise k ω

namespace Scheme

variable {μ : Measure Ω} {ℱ : Filtration ℕ m₀} {H : Type*} [NormedAddCommGroup H]
  [NormedSpace ℝ H] {a : ℝ} (S : Scheme μ ℱ H a)

theorem stronglyMeasurable_state (k : ℕ) : StronglyMeasurable[ℱ k] (S.state k) := by
  induction k with
  | zero => exact S.adapted_start
  | succ k ih =>
    have h1 : S.state (k + 1) = fun ω =>
        (1 - (a + k + 1)⁻¹ • S.drift k ω) (S.state k ω) + (a + k + 1)⁻¹ • S.noise k ω :=
      funext fun ω => S.step k ω
    rw [h1]
    have h3 : StronglyMeasurable[ℱ k] fun ω => 1 - (a + k + 1)⁻¹ • S.drift k ω :=
      stronglyMeasurable_const.sub ((S.adapted_drift k).const_smul (a + k + 1)⁻¹)
    have h4 : Continuous fun p : (H →L[ℝ] H) × H => p.1 p.2 :=
      isBoundedBilinearMap_apply.continuous
    have h2 : StronglyMeasurable[ℱ k] fun ω =>
        (1 - (a + k + 1)⁻¹ • S.drift k ω) (S.state k ω) :=
      h4.comp_stronglyMeasurable (h3.prodMk ih)
    exact (h2.mono (ℱ.mono k.le_succ)).add ((S.adapted_noise k).const_smul _)

 
noncomputable def stateBound : ℕ → ℝ
  | 0 => S.startBound
  | k + 1 => (1 + |(a + k + 1)⁻¹| * S.driftBound) * stateBound k + |(a + k + 1)⁻¹| * S.noiseBound

theorem norm_state_le (k : ℕ) (ω : Ω) : ‖S.state k ω‖ ≤ S.stateBound k := by
  induction k with
  | zero => exact S.norm_start_le ω
  | succ k ih =>
    rw [S.step, stateBound]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · have h1 : (1 - (a + k + 1)⁻¹ • S.drift k ω) (S.state k ω) =
          S.state k ω - (a + k + 1)⁻¹ • S.drift k ω (S.state k ω) := rfl
      have h2 : ‖S.drift k ω (S.state k ω)‖ ≤ S.driftBound * ‖S.state k ω‖ :=
        (S.drift k ω).le_of_opNorm_le (S.norm_drift_le k ω) _
      have hg : 0 ≤ S.driftBound := (norm_nonneg _).trans (S.norm_drift_le k ω)
      rw [h1]
      calc ‖S.state k ω - (a + k + 1)⁻¹ • S.drift k ω (S.state k ω)‖
          ≤ ‖S.state k ω‖ + ‖(a + k + 1)⁻¹ • S.drift k ω (S.state k ω)‖ := norm_sub_le _ _
        _ ≤ ‖S.state k ω‖ + |(a + k + 1)⁻¹| * (S.driftBound * ‖S.state k ω‖) := by
            rw [norm_smul, Real.norm_eq_abs]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
        _ = (1 + |(a + k + 1)⁻¹| * S.driftBound) * ‖S.state k ω‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ih
            (add_nonneg zero_le_one (mul_nonneg (abs_nonneg _) hg))
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (S.norm_noise_le k ω) (abs_nonneg _)

variable (A : H →L[ℝ] H) (ε : ℝ) (N : ℕ)

 
noncomputable def exitTime (ω : Ω) : WithTop ℕ :=
  Function.hittingAfter (fun i => ‖S.drift i ω - A‖) (Set.Ioi ε) N

theorem lt_exitTime_iff {k : ℕ} (ω : Ω) :
    (k : WithTop ℕ) < S.exitTime A ε N ω ↔ ∀ l, N ≤ l → l ≤ k → ‖S.drift l ω - A‖ ≤ ε := by
  have h := Function.hittingAfter_le_iff (f := fun i => ‖S.drift i ω - A‖) (A := Set.Ioi ε)
    (t₀ := N) (t := k)
  rw [← not_le]
  refine (not_congr h).trans ?_
  simp only [Set.mem_Icc, Set.mem_Ioi, not_exists, not_and, not_lt, and_imp]

theorem exitTime_eq_top_iff (ω : Ω) :
    S.exitTime A ε N ω = ⊤ ↔ ∀ l, N ≤ l → ‖S.drift l ω - A‖ ≤ ε := by
  constructor
  · intro h l hl
    have h1 : (l : WithTop ℕ) < S.exitTime A ε N ω := by
      rw [h]
      exact WithTop.coe_lt_top l
    exact (S.lt_exitTime_iff A ε N ω).1 h1 l hl le_rfl
  · intro h
    refine WithTop.eq_top_iff_forall_gt.2 fun k => ?_
    exact (S.lt_exitTime_iff A ε N ω).2 fun l hl _ => h l hl

 
theorem isStoppingTime_exitTime : IsStoppingTime ℱ (S.exitTime A ε N) :=
  Adapted.isStoppingTime_hittingAfter (u := fun i ω => ‖S.drift i ω - A‖)
    (fun i => ((S.adapted_drift i).sub stronglyMeasurable_const).norm.measurable) measurableSet_Ioi

theorem measurableSet_lt_exitTime (k : ℕ) :
    MeasurableSet[ℱ k] {ω | (k : WithTop ℕ) < S.exitTime A ε N ω} := by
  have h : {ω | (k : WithTop ℕ) < S.exitTime A ε N ω} = {ω | S.exitTime A ε N ω ≤ k}ᶜ :=
    Set.ext fun ω => (not_le (a := S.exitTime A ε N ω) (b := (k : WithTop ℕ))).symm
  rw [h]
  exact (S.isStoppingTime_exitTime A ε N k).compl

open Classical in
 
noncomputable def stoppedDrift (k : ℕ) (ω : Ω) : H →L[ℝ] H :=
  if (k : WithTop ℕ) < S.exitTime A ε N ω then S.drift k ω else A

 
theorem stronglyMeasurable_stoppedDrift (k : ℕ) :
    StronglyMeasurable[ℱ k] (S.stoppedDrift A ε N k) := by
  classical
  exact StronglyMeasurable.ite (S.measurableSet_lt_exitTime A ε N k) (S.adapted_drift k)
    stronglyMeasurable_const

theorem norm_stoppedDrift_sub_le_drift (k : ℕ) (ω : Ω) :
    ‖S.stoppedDrift A ε N k ω - A‖ ≤ ‖S.drift k ω - A‖ := by
  unfold stoppedDrift
  split_ifs
  · exact le_rfl
  · rw [sub_self, norm_zero]
    exact norm_nonneg _

variable {ε N} in
 
theorem norm_stoppedDrift_sub_le (hε : 0 ≤ ε) {k : ℕ} (hk : N ≤ k) (ω : Ω) :
    ‖S.stoppedDrift A ε N k ω - A‖ ≤ ε := by
  unfold stoppedDrift
  split_ifs with h
  · exact (S.lt_exitTime_iff A ε N ω).1 h k hk le_rfl
  · rwa [sub_self, norm_zero]

theorem norm_stoppedDrift_le (k : ℕ) (ω : Ω) :
    ‖S.stoppedDrift A ε N k ω‖ ≤ max S.driftBound ‖A‖ := by
  unfold stoppedDrift
  split_ifs
  · exact (S.norm_drift_le k ω).trans (le_max_left _ _)
  · exact le_max_right _ _

 
noncomputable def stoppedState : ℕ → Ω → H
  | 0 => S.state 0
  | k + 1 => fun ω => (1 - (a + k + 1)⁻¹ • S.stoppedDrift A ε N k ω) (stoppedState k ω) +
      (a + k + 1)⁻¹ • S.noise k ω

 
noncomputable def stopped : Scheme μ ℱ H a where
  state := S.stoppedState A ε N
  drift := S.stoppedDrift A ε N
  noise := S.noise
  startBound := S.startBound
  driftBound := max S.driftBound ‖A‖
  noiseBound := S.noiseBound
  adapted_start := S.adapted_start
  adapted_drift := S.stronglyMeasurable_stoppedDrift A ε N
  adapted_noise := S.adapted_noise
  norm_start_le := S.norm_start_le
  norm_drift_le := S.norm_stoppedDrift_le A ε N
  norm_noise_le := S.norm_noise_le
  centred := S.centred
  step _ _ := rfl



theorem stopped_state_eq {k : ℕ} {ω : Ω} (h : (k : WithTop ℕ) ≤ S.exitTime A ε N ω) :
    (S.stopped A ε N).state k ω = S.state k ω := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : (k : WithTop ℕ) < S.exitTime A ε N ω :=
      lt_of_lt_of_le (by exact_mod_cast k.lt_succ_self) h
    have h1 : (S.stopped A ε N).drift k ω = S.drift k ω := by
      change S.stoppedDrift A ε N k ω = _
      unfold stoppedDrift
      exact ite_eq_left hk
    rw [Scheme.step, S.step, ih hk.le, h1]
    rfl

 
theorem stopped_state_eq_of_top {ω : Ω} (h : S.exitTime A ε N ω = ⊤) (k : ℕ) :
    (S.stopped A ε N).state k ω = S.state k ω :=
  S.stopped_state_eq A ε N (by rw [h]; exact le_top)

theorem le_exitTime (ω : Ω) : (N : WithTop ℕ) ≤ S.exitTime A ε N ω := by
  by_contra hcon
  obtain ⟨l, hl⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt (not_le.1 hcon))
  rw [← hl] at hcon
  have h1 : l < N := WithTop.coe_lt_coe.1 (not_le.1 hcon)
  have h2 := (S.lt_exitTime_iff A ε N (k := l) ω).2 fun i hi hil =>
    absurd (hi.trans hil) (not_le.2 h1)
  rw [← hl] at h2
  exact lt_irrefl _ h2

theorem stopped_state_start (ω : Ω) : (S.stopped A ε N).state N ω = S.state N ω :=
  S.stopped_state_eq A ε N (S.le_exitTime A ε N ω)

variable {A} in
 
theorem tendsto_stoppedDrift {ω : Ω} (h : Tendsto (fun k => S.drift k ω) atTop (𝓝 A)) :
    Tendsto (fun k => (S.stopped A ε N).drift k ω) atTop (𝓝 A) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  exact squeeze_zero (fun k => norm_nonneg _)
    (fun k => S.norm_stoppedDrift_sub_le_drift A ε N k ω) h

theorem measurableSet_exitTime_ne_top : MeasurableSet {ω | S.exitTime A ε N ω ≠ ⊤} := by
  have h : {ω | S.exitTime A ε N ω ≠ ⊤} = ⋃ l, ⋃ (_ : N ≤ l), {ω | ε < ‖S.drift l ω - A‖} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ne_eq, S.exitTime_eq_top_iff, Set.mem_iUnion, exists_prop,
      not_forall, not_le]
  rw [h]
  refine MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ => ?_
  exact measurableSet_lt measurable_const
    ((((S.adapted_drift l).mono (ℱ.le l)).sub stronglyMeasurable_const).norm.measurable)

variable {A ε} in
 
theorem tendsto_measureReal_exitTime [IsProbabilityMeasure μ] (hε : 0 < ε)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => S.drift k ω) atTop (𝓝 A)) :
    Tendsto (fun N => μ.real {ω | S.exitTime A ε N ω ≠ ⊤}) atTop (𝓝 0) := by
  have hanti : Antitone fun N => {ω | S.exitTime A ε N ω ≠ ⊤} := by
    intro N N' hNN' ω hω h
    refine hω ((S.exitTime_eq_top_iff A ε N' ω).2 fun l hl => ?_)
    exact (S.exitTime_eq_top_iff A ε N ω).1 h l (hNN'.trans hl)
  have h1 := tendsto_measure_iInter_atTop (μ := μ)
    (fun N => (S.measurableSet_exitTime_ne_top A ε N).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  have h2 : μ (⋂ N, {ω | S.exitTime A ε N ω ≠ ⊤}) = 0 := by
    refine measure_mono_null (t := {ω | ¬Tendsto (fun k => S.drift k ω) atTop (𝓝 A)})
      (fun ω hω hcon => ?_) (ae_iff.1 hlim)
    rw [Set.mem_iInter] at hω
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hcon ε hε
    refine hω N ((S.exitTime_eq_top_iff A ε N ω).2 fun l hl => ?_)
    have h3 := hN l hl
    rw [dist_eq_norm] at h3
    exact h3.le
  rw [h2] at h1
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1

end Scheme

end CovarianceLoss.LocalizedSampling
