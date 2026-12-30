import CovarianceLoss.GaussianInterval.EventRefresh
import CovarianceLoss.GaussianInterval.ExitTerminal
import CovarianceLoss.GaussianInterval.FrozenLaw
import CovarianceLoss.GaussianInterval.StoppedFunctional












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open CovarianceLoss.JointPath
open scoped ENNReal NNReal Topology BoundedContinuousFunction

universe u

section Frozen

variable {z : ℝ} {x : ℕ → ℝ} {l : ℝ}

open Classical in
 
noncomputable def frozenSeq (z : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => x 0
  | K + 1 => if ∃ k ≤ K, z ≤ |x k| then frozenSeq z x K else x (K + 1)

theorem frozenSeq_of_forall_lt {K : ℕ} (h : ∀ k < K, |x k| < z) : frozenSeq z x K = x K := by
  cases K with
  | zero => rfl
  | succ K =>
    refine ite_eq_right ?_
    rintro ⟨k, hk, h1⟩
    exact (h k (Nat.lt_succ_of_le hk)).not_ge h1

theorem frozenSeq_of_le {j K : ℕ} (hj : z ≤ |x j|) (hK : j ≤ K) :
    frozenSeq z x K = frozenSeq z x j := by
  induction K, hK using Nat.le_induction with
  | base => rfl
  | succ K hK ih => exact (ite_eq_left ⟨j, hK, hj⟩).trans ih



theorem tendsto_frozenSeq (h : Tendsto x atTop (𝓝 l)) :
    Tendsto (frozenSeq z x) atTop (𝓝 (exitValue z x l)) := by
  classical
  by_cases hk : ∃ k, z ≤ |x k|
  · rw [exitValue, dite_eq_left hk]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.find hk)] with K hK
    rw [frozenSeq_of_le (Nat.find_spec hk) hK]
    exact (frozenSeq_of_forall_lt fun k hk' => not_le.1 (Nat.find_min hk hk')).symm
  · rw [exitValue, dite_eq_right hk]
    push Not at hk
    exact h.congr fun K => (frozenSeq_of_forall_lt fun k _ => hk k).symm

theorem measurable_frozenSeq {Ω : Type*} {m : MeasurableSpace Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (z : ℝ) :
    ∀ K, Measurable fun ω => frozenSeq z (fun k => X k ω) K
  | 0 => hX 0
  | K + 1 => by
    classical
    refine Measurable.ite ?_ (measurable_frozenSeq hX z K) (hX (K + 1))
    have h1 : {ω | ∃ k ≤ K, z ≤ |X k ω|} = ⋃ k, ⋃ _ : k ≤ K, {ω | z ≤ |X k ω|} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    rw [h1]
    exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
      measurableSet_le measurable_const (continuous_abs.measurable.comp (hX k))

theorem aemeasurable_exitValue {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {Θ : Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hΘ : ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 (Θ ω))) (z : ℝ) :
    AEMeasurable (fun ω => exitValue z (fun k => X k ω) (Θ ω)) μ :=
  aemeasurable_of_tendsto_metrizable_ae atTop (fun K => (measurable_frozenSeq hX z K).aemeasurable)
    (hΘ.mono fun _ hω => tendsto_frozenSeq hω)

end Frozen

namespace HarmonicRule

section Terminal

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a)
  {S : ∀ n, Set (Fin n → E)} (hS : ∀ n, MeasurableSet (S n)) (ha : 0 ≤ a) {g : E → ℝ} {n : ℕ}
  (x : Fin n → E) {k : ℕ} {p : ℕ → E}

theorem pathMean_zero (g : E → ℝ) (p : ℕ → E) :
    pathMean (R.future n) g x 0 p = R.predictiveMean g n x := by
  rw [pathMean, show withStart x 0 p = start x from Prod.ext rfl (funext fun i => i.elim0),
    R.future_zero, predictiveMean]

theorem pathMean_freeze (g : E → ℝ) (k : ℕ) (p : ℕ → E) :
    pathMean ((R.freeze hS ha).future n) g x k p =
      stopAt S (R.predictiveMean g) (n + k) (joinedHistory x k p) :=
  R.freeze_predictiveMean hS ha g (n + k) (joinedHistory x k p)

theorem pathMean_freeze_of_notMem (h : joinedHistory x k p ∉ stoppedBy S (n + k)) :
    pathMean ((R.freeze hS ha).future n) g x k p = pathMean (R.future n) g x k p := by
  rw [pathMean_freeze, stopAt_of_notMem h]
  rfl

theorem tendsto_pathMean_freeze_of_mem (h : joinedHistory x k p ∈ stoppedBy S (n + k)) :
    Tendsto (fun K => pathMean ((R.freeze hS ha).future n) g x K p) atTop
      (𝓝 (pathMean ((R.freeze hS ha).future n) g x k p)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop k] with K hK
  rw [pathMean_freeze, pathMean_freeze, (stopAt_joinedHistory hK h).2]



theorem tendsto_pathTerminal_freeze {l : ℝ}
    (h : Tendsto (fun k => pathMean (R.future n) g x k p) atTop (𝓝 l)) :
    Tendsto (fun k => pathMean ((R.freeze hS ha).future n) g x k p) atTop
      (𝓝 (pathTerminal ((R.freeze hS ha).future n) g x p)) := by
  by_cases hk : ∃ k, joinedHistory x k p ∈ stoppedBy S (n + k)
  · obtain ⟨k, hk⟩ := hk
    have h1 := R.tendsto_pathMean_freeze_of_mem hS ha (g := g) x hk
    rw [pathTerminal, h1.limsup_eq]
    exact h1
  · push Not at hk
    have h1 : (fun k => pathMean ((R.freeze hS ha).future n) g x k p) =
        fun k => pathMean (R.future n) g x k p :=
      funext fun k => R.pathMean_freeze_of_notMem hS ha x (hk k)
    rw [pathTerminal, h1, h.limsup_eq]
    exact h

variable [StandardBorelSpace E] [Nonempty E]



theorem map_pathTerminal_freeze (hg : Measurable g) {C : ℝ} (hC : ∀ y, |g y| ≤ C) :
    (continuation ((R.freeze hS ha).future n) x).map
        (pathTerminal ((R.freeze hS ha).future n) g x) =
      (continuation (R.future n) x).map (pathTerminal ((R.freeze hS ha).future n) g x) := by
  set Q := R.freeze hS ha with hQ
  have hΘ : Measurable (pathTerminal (Q.future n) g x) := measurable_pathTerminal_right _ hg x
  have := (Measure.isProbabilityMeasure_map_iff (μ := continuation (Q.future n) x)
    hΘ.aemeasurable).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := continuation (R.future n) x)
    hΘ.aemeasurable).2 inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
  rw [integral_map hΘ.aemeasurable (by fun_prop), integral_map hΘ.aemeasurable (by fun_prop)]
  have hm (K : ℕ) : Measurable (pathMean (Q.future n) g x K) :=
    (hg.stronglyMeasurable.integral_kernel (κ := Q.future n K)).measurable.comp
      (measurable_withStart x K)
  have hlim {μ : Measure (ℕ → E)} [IsProbabilityMeasure μ]
      (h : ∀ᵐ p ∂μ, Tendsto (fun k => pathMean (Q.future n) g x k p) atTop
        (𝓝 (pathTerminal (Q.future n) g x p))) :
      Tendsto (fun K => ∫ p, φ (pathMean (Q.future n) g x K p) ∂μ) atTop
        (𝓝 (∫ p, φ (pathTerminal (Q.future n) g x p) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖)
      (fun K => (φ.continuous.measurable.comp (hm K)).aestronglyMeasurable) (integrable_const _)
      (fun K => ae_of_all _ fun p => φ.norm_coe_le_norm _)
      (h.mono fun p hp => (φ.continuous.tendsto _).comp hp)
  have hs : (0 : ℝ) ≤ a + n := by positivity
  have h1 := hlim ((Q.harmonicSteps n).ae_tendsto_pathTerminal hs hg hC x)
  have h2 := hlim (((R.harmonicSteps n).ae_tendsto_pathTerminal hs hg hC x).mono fun p hp =>
    R.tendsto_pathTerminal_freeze hS ha x hp)
  refine tendsto_nhds_unique (h1.congr fun K => ?_) h2
  have h3 := R.integral_stopAt_freeze_eq hS ha
    (Ψ := fun m y => φ (R.predictiveMean g m y))
    (fun m => φ.continuous.measurable.comp (R.measurable_predictiveMean hg m)) (C := ‖φ‖)
    (fun m y => stopAt_induction (p := fun t => |t| ≤ ‖φ‖) (fun _ => φ.norm_coe_le_norm _)
      (fun _ _ _ => φ.norm_coe_le_norm _) m y) x K
  have h4 (p : ℕ → E) : φ (pathMean (Q.future n) g x K p) =
      stopAt S (fun m y => φ (R.predictiveMean g m y)) (n + K) (joinedHistory x K p) := by
    rw [hQ, pathMean_freeze, stopAt_comp]
  simp only [h4]
  exact h3

end Terminal

section Exit

theorem joinedHistory_zero {E : Type u} {n : ℕ} (x : Fin n → E) (p : ℕ → E) :
    joinedHistory x 0 p = x := by
  rw [joinedHistory, show (fun i : Fin 0 => p i) = Fin.elim0 from funext fun i => i.elim0]
  exact (Fin.append_elim0 x).trans rfl

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a) (ha : 0 ≤ a) {g : E → ℝ}
  (hg : Measurable g) {z : ℝ} {n : ℕ} {x : Fin n → E} {p : ℕ → E}




theorem joinedHistory_mem_stoppedBy_iff (hx : Function.Injective x) (hp : p 0 ∈ range x) (k : ℕ) :
    joinedHistory x k p ∈ stoppedBy (exitEvent (R.predictiveMean g) z) (n + k) ↔
      ∃ i ≤ k, 0 < i ∧
        z ≤ |√n * (pathMean (R.future n) g x i p - R.predictiveMean g n x)| := by
  induction k with
  | zero =>
    refine iff_of_false ?_ ?_
    · rw [joinedHistory_zero]
      exact notMem_stoppedBy_of_injective hx
    · rintro ⟨i, hi, h0, -⟩
      exact h0.ne' (Nat.le_zero.1 hi)
  | succ k ih =>
    have hlt : n < n + (k + 1) := Nat.lt_add_of_pos_right k.succ_pos
    have h1 : FirstRepeat hlt (joinedHistory x (k + 1) p) :=
      firstRepeat_append hlt (w := withStart x (k + 1) p) hp hx
    have h2 : joinedHistory x (k + 1) p ∈ exitEvent (R.predictiveMean g) z (n + (k + 1)) ↔
        z ≤ |√n * (pathMean (R.future n) g x (k + 1) p - R.predictiveMean g n x)| := by
      rw [mem_exitEvent_iff h1, joinedHistory, restrictHistory_append, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      rfl
    have h3 : initHistory (n + k) (joinedHistory x (k + 1) p) = joinedHistory x k p := by
      rw [joinedHistory_succ]
      exact initHistory_snoc _ _ _
    have h4 : joinedHistory x (k + 1) p ∈ stoppedBy (exitEvent (R.predictiveMean g) z)
        (n + (k + 1)) ↔ joinedHistory x k p ∈ stoppedBy (exitEvent (R.predictiveMean g) z)
          (n + k) ∨ joinedHistory x (k + 1) p ∈
            exitEvent (R.predictiveMean g) z (n + (k + 1)) := by
      rw [← h3]
      exact Iff.rfl
    rw [h4, ih, h2]
    constructor
    · rintro (⟨i, hi, h0, h⟩ | h)
      · exact ⟨i, hi.trans k.le_succ, h0, h⟩
      · exact ⟨k + 1, le_rfl, k.succ_pos, h⟩
    · rintro ⟨i, hi, h0, h⟩
      rcases hi.lt_or_eq with h5 | rfl
      · exact Or.inl ⟨i, Nat.lt_succ_iff.1 h5, h0, h⟩
      · exact Or.inr h



theorem scaled_pathTerminal_exitRule [MeasurableEq E] (hz : 0 < z) (hx : Function.Injective x)
    (hp : p 0 ∈ range x) {l : ℝ}
    (h : Tendsto (fun k => pathMean (R.future n) g x k p) atTop (𝓝 l)) :
    √n * (pathTerminal ((R.exitRule ha hg z).future n) g x p - R.predictiveMean g n x) =
      exitValue z (fun k => √n * (pathMean (R.future n) g x k p - R.predictiveMean g n x))
        (√n * (l - R.predictiveMean g n x)) := by
  classical
  have hS := measurableSet_exitEvent (R.measurable_predictiveMean hg) z
  have hlim : Tendsto (fun k => pathMean ((R.exitRule ha hg z).future n) g x k p) atTop
      (𝓝 (pathTerminal ((R.exitRule ha hg z).future n) g x p)) :=
    R.tendsto_pathTerminal_freeze hS ha x h
  by_cases hk : ∃ k, z ≤ |√n * (pathMean (R.future n) g x k p - R.predictiveMean g n x)|
  · rw [exitValue, dite_eq_left hk]
    have h0 : Nat.find hk ≠ 0 := fun h0 => by
      have h1 := Nat.find_spec hk
      rw [h0, pathMean_zero, sub_self, mul_zero, abs_zero] at h1
      exact hz.not_ge h1
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hmin : joinedHistory x i p ∉ stoppedBy (exitEvent (R.predictiveMean g) z) (n + i) := by
      rw [R.joinedHistory_mem_stoppedBy_iff hx hp]
      rintro ⟨r, hr, -, h1⟩
      exact Nat.find_min hk (hi ▸ Nat.lt_succ_of_le hr) h1
    have hmem : joinedHistory x (i + 1) p ∈
        stoppedBy (exitEvent (R.predictiveMean g) z) (n + (i + 1)) := by
      have h1 := Nat.find_spec hk
      rw [hi] at h1
      rw [R.joinedHistory_mem_stoppedBy_iff hx hp]
      exact ⟨i + 1, le_rfl, i.succ_pos, h1⟩
    have h1 := tendsto_nhds_unique hlim (R.tendsto_pathMean_freeze_of_mem hS ha x hmem)
    have h2 : pathMean ((R.freeze hS ha).future n) g x (i + 1) p =
        pathMean (R.future n) g x (i + 1) p := by
      rw [pathMean_freeze, joinedHistory_succ]
      refine (stopAt_snoc_of_notMem hmin (p i)).trans ?_
      rw [← joinedHistory_succ]
      rfl
    rw [h1, h2, hi]
  · rw [exitValue, dite_eq_right hk]
    push Not at hk
    have h1 (k : ℕ) : pathMean ((R.freeze hS ha).future n) g x k p =
        pathMean (R.future n) g x k p := by
      refine R.pathMean_freeze_of_notMem hS ha x ?_
      rw [R.joinedHistory_mem_stoppedBy_iff hx hp]
      rintro ⟨i, -, -, h2⟩
      exact (hk i).not_ge h2
    rw [tendsto_nhds_unique hlim (h.congr fun k => (h1 k).symm)]

end Exit

section Coupling

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a) (ha : 0 ≤ a) {g : E → ℝ}
  (hg : Measurable g) {z : ℝ} {n : ℕ} {x : Fin n → E}



noncomputable def exitDisplacement (g : E → ℝ) (z : ℝ) (x : Fin n → E) (p : ℕ → E) : ℝ :=
  exitValue z (fun k => √n * (pathMean (R.future n) g x k p - R.predictiveMean g n x))
    (√n * (pathTerminal (R.future n) g x p - R.predictiveMean g n x))

variable [StandardBorelSpace E] [Nonempty E]

include ha in
 
theorem ae_tendsto_exitDisplacement (hg : Measurable g) {C : ℝ} (hC : ∀ y, |g y| ≤ C) :
    ∀ᵐ p ∂(continuation (R.future n) x), Tendsto (frozenSeq z fun k =>
      √n * (pathMean (R.future n) g x k p - R.predictiveMean g n x)) atTop
        (𝓝 (R.exitDisplacement g z x p)) :=
  ((R.harmonicSteps n).ae_tendsto_pathTerminal (by positivity) hg hC x).mono fun _ hp =>
    tendsto_frozenSeq (tendsto_scaled hp _ _)

include ha in
theorem aemeasurable_exitDisplacement (hg : Measurable g) {C : ℝ} (hC : ∀ y, |g y| ≤ C) :
    AEMeasurable (R.exitDisplacement g z x) (continuation (R.future n) x) := by
  have hm (K : ℕ) : Measurable (pathMean (R.future n) g x K) :=
    (hg.stronglyMeasurable.integral_kernel (κ := R.future n K)).measurable.comp
      (measurable_withStart x K)
  exact aemeasurable_exitValue (fun k => ((hm k).sub_const _).const_mul _)
    (((R.harmonicSteps n).ae_tendsto_pathTerminal (by positivity) hg hC x).mono fun _ hp =>
      tendsto_scaled hp _ _) z



theorem ae_scaled_pathTerminal_eq (hz : 0 < z) (hx : Function.Injective x) {C : ℝ}
    (hC : ∀ y, |g y| ≤ C) :
    ∀ᵐ p ∂(continuation (R.future n) x), p 0 ∈ range x →
      √n * (pathTerminal ((R.exitRule ha hg z).future n) g x p - R.predictiveMean g n x) =
        R.exitDisplacement g z x p :=
  ((R.harmonicSteps n).ae_tendsto_pathTerminal (by positivity) hg hC x).mono fun _ hp h0 =>
    R.scaled_pathTerminal_exitRule ha hg hz hx h0 hp

omit [StandardBorelSpace E] [Nonempty E] in
theorem measurableSet_range_history [MeasurableSingletonClass E] (x : Fin n → E) :
    MeasurableSet (range x) :=
  (finite_range x).measurableSet




theorem abs_real_exitRule_sub_le (hz : 0 < z) (hx : Function.Injective x) {C : ℝ}
    (hC : ∀ y, |g y| ≤ C) {G : Set ℝ} (hG : MeasurableSet G) :
    |(continuation ((R.exitRule ha hg z).future n) x).real {p |
        √n * (pathTerminal ((R.exitRule ha hg z).future n) g x p - R.predictiveMean g n x) ∈ G} -
      (continuation (R.future n) x).real {p | R.exitDisplacement g z x p ∈ G}| ≤
        (R.opinion n x).real (range x)ᶜ := by
  set μ := continuation (R.future n) x with hμ
  set T := pathTerminal ((R.exitRule ha hg z).future n) g x with hT
  set G' : Set ℝ := {t | √n * (t - R.predictiveMean g n x) ∈ G} with hG'
  have hTm : Measurable T := measurable_pathTerminal_right _ hg x
  have hGm : MeasurableSet G' :=
    (show Measurable fun t : ℝ => √n * (t - R.predictiveMean g n x) by fun_prop) hG
  have h1 : (continuation ((R.exitRule ha hg z).future n) x).real (T ⁻¹' G') =
      μ.real (T ⁻¹' G') := by
    rw [← map_measureReal_apply hTm hGm, ← map_measureReal_apply hTm hGm]
    exact congrArg (fun ν : Measure ℝ => ν.real G') (R.map_pathTerminal_freeze
      (measurableSet_exitEvent (R.measurable_predictiveMean hg) z) ha x hg hC)
  have h2 := R.ae_scaled_pathTerminal_eq ha hg hz hx hC
  have h3 : μ.real {p | p 0 ∈ (range x)ᶜ} = (R.opinion n x).real (range x)ᶜ :=
    R.real_continuation_zero n x (measurableSet_range_history x).compl
  have h4 {A B : Set (ℕ → E)} (h : ∀ᵐ p ∂μ, p 0 ∈ range x → p ∈ A → p ∈ B) :
      μ.real A ≤ μ.real B + (R.opinion n x).real (range x)ᶜ := by
    rw [← h3]
    refine le_trans ?_ (measureReal_union_le B {p | p 0 ∈ (range x)ᶜ})
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [h] with p hp hA
    by_cases h0 : p 0 ∈ range x
    · exact Or.inl (hp h0 hA)
    · exact Or.inr h0
  change |(continuation ((R.exitRule ha hg z).future n) x).real (T ⁻¹' G') - _| ≤ _
  rw [h1, abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add']
    refine h4 (h2.mono fun p hp h0 hA => ?_)
    have h5 : √n * (T p - R.predictiveMean g n x) ∈ G := hA
    rw [hp h0] at h5
    exact h5
  · rw [sub_le_iff_le_add']
    refine h4 (h2.mono fun p hp h0 hA => ?_)
    have h5 : R.exitDisplacement g z x p ∈ G := hA
    rw [← hp h0] at h5
    exact h5

 
theorem abs_integral_exitRule_sub_le (hz : 0 < z) (hx : Function.Injective x) {C : ℝ}
    (hC : ∀ y, |g y| ≤ C) (φ : ℝ →ᵇ ℝ) :
    |∫ p, φ (√n * (pathTerminal ((R.exitRule ha hg z).future n) g x p -
        R.predictiveMean g n x)) ∂(continuation ((R.exitRule ha hg z).future n) x) -
      ∫ p, φ (R.exitDisplacement g z x p) ∂(continuation (R.future n) x)| ≤
        2 * ‖φ‖ * (R.opinion n x).real (range x)ᶜ := by
  set μ := continuation (R.future n) x with hμ
  set T := pathTerminal ((R.exitRule ha hg z).future n) g x with hT
  have hTm : Measurable T := measurable_pathTerminal_right _ hg x
  have hφ : Measurable fun t : ℝ => φ (√n * (t - R.predictiveMean g n x)) :=
    φ.continuous.measurable.comp (by fun_prop)
  have h1 : ∫ p, φ (√n * (T p - R.predictiveMean g n x))
      ∂(continuation ((R.exitRule ha hg z).future n) x) =
        ∫ p, φ (√n * (T p - R.predictiveMean g n x)) ∂μ := by
    have h5 := congrArg (fun ν : Measure ℝ => ∫ t, φ (√n * (t - R.predictiveMean g n x)) ∂ν)
      (R.map_pathTerminal_freeze (measurableSet_exitEvent (R.measurable_predictiveMean hg) z) ha x
        hg hC)
    exact (integral_map hTm.aemeasurable hφ.aestronglyMeasurable).symm.trans
      (h5.trans (integral_map hTm.aemeasurable hφ.aestronglyMeasurable))
  have h2 := R.ae_scaled_pathTerminal_eq ha hg hz hx hC
  have hA : MeasurableSet {p : ℕ → E | p 0 ∈ (range x)ᶜ} :=
    (measurable_pi_apply 0) (measurableSet_range_history x).compl
  have h3 : μ.real {p | p 0 ∈ (range x)ᶜ} = (R.opinion n x).real (range x)ᶜ :=
    R.real_continuation_zero n x (measurableSet_range_history x).compl
  have hi1 : Integrable (fun p => φ (√n * (T p - R.predictiveMean g n x))) μ :=
    Integrable.of_bound (hφ.comp hTm).aestronglyMeasurable ‖φ‖
      (ae_of_all _ fun p => φ.norm_coe_le_norm _)
  have hi2 : Integrable (fun p => φ (R.exitDisplacement g z x p)) μ :=
    Integrable.of_bound (φ.continuous.measurable.comp_aemeasurable
      (R.aemeasurable_exitDisplacement ha hg hC)).aestronglyMeasurable ‖φ‖
      (ae_of_all _ fun p => φ.norm_coe_le_norm _)
  rw [h1, ← integral_sub hi1 hi2]
  have h4 := norm_integral_le_of_norm_le (μ := μ)
    (f := fun p => φ (√n * (T p - R.predictiveMean g n x)) - φ (R.exitDisplacement g z x p))
    (g := {p : ℕ → E | p 0 ∈ (range x)ᶜ}.indicator fun _ => 2 * ‖φ‖)
    ((integrable_const _).indicator hA) (h2.mono fun p hp => by
      by_cases h0 : p 0 ∈ range x
      · rw [hp h0, sub_self, norm_zero]
        exact indicator_nonneg (fun _ _ => by positivity) _
      · rw [indicator_of_mem (show p ∈ {p : ℕ → E | p 0 ∈ (range x)ᶜ} from h0)]
        refine (norm_sub_le _ _).trans ?_
        linarith [φ.norm_coe_le_norm (√n * (T p - R.predictiveMean g n x)),
          φ.norm_coe_le_norm (R.exitDisplacement g z x p)])
  rw [integral_indicator hA, setIntegral_const, smul_eq_mul, h3, Real.norm_eq_abs, mul_comm] at h4
  exact h4

end Coupling

section Urn

variable {E : Type u} [MeasurableSpace E] [MeasurableSingletonClass E] {a : ℝ} (Q₀ : Measure E)
  [IsProbabilityMeasure Q₀] (ha : 0 < a)

 
theorem real_compl_range_polyaRule {n : ℕ} (x : Fin n → E) :
    ((polyaRule Q₀ ha).opinion n x).real (range x)ᶜ =
      a / (a + n) * Q₀.real (range x)ᶜ := by
  have h1 : MeasurableSet (range x)ᶜ := (finite_range x).measurableSet.compl
  have h2 (i : Fin n) : Measure.dirac (x i) (range x)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ h1, indicator_of_notMem (notMem_compl_iff.2 (mem_range_self i))]
  rw [polyaRule_opinion, measureReal_def, add_apply, smul_apply, sum_apply]
  simp only [smul_apply, h2, smul_zero, Finset.sum_const_zero, add_zero]
  rw [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), measureReal_def]

theorem real_compl_range_polyaRule_le {n : ℕ} (x : Fin n → E) :
    ((polyaRule Q₀ ha).opinion n x).real (range x)ᶜ ≤ a / (a + n) := by
  rw [real_compl_range_polyaRule]
  exact mul_le_of_le_one_right (by positivity) measureReal_le_one

 
theorem real_repeat_polyaRule [StandardBorelSpace E] [Nonempty E] [NullSingletonClass Q₀] {n : ℕ}
    (x : Fin n → E) :
    (continuation ((polyaRule Q₀ ha).future n) x).real {p | p 0 ∈ range x} = n / (a + n) := by
  have h1 : Q₀.real (range x) = 0 := by
    rw [measureReal_def, (finite_range x).measure_zero, ENNReal.toReal_zero]
  have h2 : ((polyaRule Q₀ ha).opinion n x).real (range x)ᶜ = a / (a + n) := by
    rw [real_compl_range_polyaRule, probReal_compl_eq_one_sub (finite_range x).measurableSet, h1,
      sub_zero, mul_one]
  rw [real_continuation_zero _ n x (finite_range x).measurableSet]
  have h3 := probReal_compl_eq_one_sub (μ := (polyaRule Q₀ ha).opinion n x)
    (finite_range x).measurableSet
  have h4 : (0 : ℝ) < a + n := by positivity
  rw [h2] at h3
  field_simp at h3 ⊢
  linarith

end Urn

end HarmonicRule

end CovarianceLoss.GaussianInterval
