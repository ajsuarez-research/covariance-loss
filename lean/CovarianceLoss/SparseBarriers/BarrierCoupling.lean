import CovarianceLoss.SparseBarriers.BarrierRule
import CovarianceLoss.SparseBarriers.BarrierValue











namespace CovarianceLoss.SparseBarriers

open CovarianceLoss.GaussianInterval CovarianceLoss.JointPath
open CovarianceLoss.GaussianInterval.HarmonicRule (joinedHistory)
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

universe u

theorem measurable_barrierValue {Ω : Type*} {m : MeasurableSpace Ω} {K : Set ℝ} (hK : IsClosed K)
    (c s : ℝ) {X : ℕ → Ω → ℝ} {Θ : Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hΘ : Measurable Θ) :
    Measurable fun ω => barrierValue K c s (fun k => X k ω) (Θ ω) := by
  classical
  have hM (k : ℕ) : MeasurableSet {ω | Meets K c s (fun j => X j ω) k} :=
    (MeasurableSet.const _).inter
      (((hX k).prodMk (hX (k + 1))) (isClosed_segment_meets hK).measurableSet)
  have hA : MeasurableSet {ω | ∃ k, Meets K c s (fun j => X j ω) k} := by
    rw [show {ω | ∃ k, Meets K c s (fun j => X j ω) k} =
      ⋃ k, {ω | Meets K c s (fun j => X j ω) k} from by
        ext ω
        simp only [mem_ofPred_eq, mem_iUnion]]
    exact MeasurableSet.iUnion hM
  have hq (ω : Ω) : ∃ k, Meets K c s (fun j => X j ω) k ∨
      ¬∃ k, Meets K c s (fun j => X j ω) k := by
    by_cases h : ∃ k, Meets K c s (fun j => X j ω) k
    · exact h.imp fun _ => Or.inl
    · exact ⟨0, Or.inr h⟩
  have h1 : Measurable fun ω => X (Nat.find (hq ω) + 1) ω :=
    Measurable.find (f := fun k => X (k + 1)) (fun k => hX _) (fun k => (hM k).union hA.compl) hq
  have h2 : (fun ω => barrierValue K c s (fun k => X k ω) (Θ ω)) = fun ω =>
      if ω ∈ {ω | ∃ k, Meets K c s (fun j => X j ω) k} then X (Nat.find (hq ω) + 1) ω
        else Θ ω := by
    funext ω
    by_cases h : ∃ k, Meets K c s (fun j => X j ω) k
    · rw [barrierValue, dite_eq_left h]
      refine Eq.trans ?_ (ite_eq_left (show ω ∈ {ω | ∃ k, Meets K c s (fun j => X j ω) k} from
        h)).symm
      rw [Nat.find_congr' (hq := h) fun {k} => or_iff_left (not_not.2 h)]
    · rw [barrierValue, dite_eq_right h]
      exact (ite_eq_right (show ω ∉ {ω | ∃ k, Meets K c s (fun j => X j ω) k} from h)).symm
  rw [h2]
  exact Measurable.ite hA h1 hΘ

section History

variable {E : Type u} {n : ℕ} {x : Fin n → E} {p : ℕ → E}

theorem restrictHistory_joinedHistory {i k : ℕ} (h : n + i ≤ n + k) (x : Fin n → E) (p : ℕ → E) :
    restrictHistory h (joinedHistory x k p) = joinedHistory x i p := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · exact (Fin.append_left x (fun i : Fin k => p i) j).trans
      (Fin.append_left x (fun i : Fin i => p i) j).symm
  · exact (Fin.append_right x (fun i : Fin k => p i)
      ⟨j, j.2.trans_le (Nat.le_of_add_le_add_left h)⟩).trans
        (Fin.append_right x (fun i : Fin i => p i) j).symm

theorem firstRepeat_joinedHistory (hx : Function.Injective x) (hp : p 0 ∈ range x) {k : ℕ}
    (hk : n < n + k) : FirstRepeat hk (joinedHistory x k p) := by
  cases k with
  | zero => exact absurd hk (lt_irrefl _)
  | succ k => exact firstRepeat_append hk (w := withStart x (k + 1) p) hp hx

end History

section Path

variable {E : Type u} [MeasurableSpace E] {a : ℝ} (R : HarmonicRule E a) (ha : 0 ≤ a) {g : E → ℝ}
  (hg : Measurable g) {c : ℝ} {K : Set ℝ} (hK : IsClosed K) {n : ℕ} {x : Fin n → E} {p : ℕ → E}



noncomputable def scaledPath (g : E → ℝ) (x : Fin n → E) (p : ℕ → E) (k : ℕ) : ℝ :=
  √n * (pathMean (R.future n) g x k p - R.predictiveMean g n x)

 
noncomputable def barrierDisplacement (g : E → ℝ) (c : ℝ) (K : Set ℝ) (x : Fin n → E)
    (p : ℕ → E) : ℝ :=
  barrierValue K c (a + n) (scaledPath R g x p)
    (√n * (pathTerminal (R.future n) g x p - R.predictiveMean g n x))

theorem clock_eq (h : 0 < a + n) (i : ℕ) :
    1 - (a + n) / (a + (n + i : ℕ)) = (i : ℝ) / (a + n + i) := by
  have h1 : (0 : ℝ) < a + n + i := by positivity
  rw [Nat.cast_add, ← add_assoc, one_sub_div h1.ne', add_sub_cancel_left]

include ha in



theorem joinedHistory_mem_barrierEvent_iff (hc : 0 < c) (hx : Function.Injective x)
    (hp : p 0 ∈ range x) (k : ℕ) :
    joinedHistory x k p ∈ barrierEvent (R.predictiveMean g) a c K (n + k) ↔
      ∃ i < k, Meets K c (a + n) (scaledPath R g x p) i := by
  have hn : 0 < n := by
    obtain ⟨i, -⟩ := hp
    exact i.pos
  have han : (0 : ℝ) < a + n := by positivity
  have hmean (i : ℕ) : R.predictiveMean g (n + i) (joinedHistory x i p) =
      pathMean (R.future n) g x i p := rfl
  constructor
  · rintro ⟨i', k', hk, hi, hrep, hclock, hm⟩
    have hlt : n < n + k := by
      by_contra h
      have hk0 : k = 0 := by omega
      subst hk0
      rw [joinedHistory_zero] at hrep
      exact not_firstRepeat_of_injective _ hx hrep
    obtain rfl : k' = n := hrep.unique (firstRepeat_joinedHistory hx hp hlt)
    obtain ⟨i, rfl⟩ : ∃ i, i' = k' + i := ⟨i' - k', by omega⟩
    have e1 : restrictHistory hi.le (joinedHistory x k p) = joinedHistory x i p :=
      restrictHistory_joinedHistory _ x p
    have e2 : restrictHistory hi (joinedHistory x k p) = joinedHistory x (i + 1) p :=
      restrictHistory_joinedHistory (i := i + 1) hi x p
    have e3 : restrictHistory (hk.trans hi).le (joinedHistory x k p) = x :=
      restrictHistory_append _ x _
    rw [e1, e2, e3] at hm
    rw [clock_eq han] at hclock
    exact ⟨i, by omega, hclock, hm⟩
  · rintro ⟨i, hi, hclock, hm⟩
    have hi0 : 0 < i := by
      rcases Nat.eq_zero_or_pos i with rfl | h
      · rw [Nat.cast_zero, zero_div] at hclock
        exact absurd hc (not_lt.2 hclock)
      · exact h
    have h1 : n < n + i := by omega
    have h2 : n + i < n + k := by omega
    refine ⟨n + i, n, h1, h2, firstRepeat_joinedHistory hx hp _, ?_, ?_⟩
    · rw [clock_eq han]
      exact hclock
    · have e1 : restrictHistory h2.le (joinedHistory x k p) = joinedHistory x i p :=
        restrictHistory_joinedHistory _ x p
      have e2 : restrictHistory h2 (joinedHistory x k p) = joinedHistory x (i + 1) p :=
        restrictHistory_joinedHistory (i := i + 1) h2 x p
      have e3 : restrictHistory (h1.trans h2).le (joinedHistory x k p) = x :=
        restrictHistory_append _ x _
      rw [e1, e2, e3]
      exact hm



theorem scaled_pathTerminal_barrierRule [MeasurableEq E] (hc : 0 < c) (hx : Function.Injective x)
    (hp : p 0 ∈ range x) {l : ℝ}
    (h : Tendsto (fun k => pathMean (R.future n) g x k p) atTop (𝓝 l)) :
    √n * (pathTerminal ((barrierRule R ha hg c hK).future n) g x p - R.predictiveMean g n x) =
      barrierValue K c (a + n) (scaledPath R g x p) (√n * (l - R.predictiveMean g n x)) := by
  classical
  have hS := measurableSet_barrierEvent (R.measurable_predictiveMean hg) a c hK
  have hlim : Tendsto (fun k => pathMean ((barrierRule R ha hg c hK).future n) g x k p) atTop
      (𝓝 (pathTerminal ((barrierRule R ha hg c hK).future n) g x p)) :=
    R.tendsto_pathTerminal_freeze hS ha x h
  have hiff (k : ℕ) : joinedHistory x k p ∈ stoppedBy (barrierEvent (R.predictiveMean g) a c K)
      (n + k) ↔ ∃ i < k, Meets K c (a + n) (scaledPath R g x p) i :=
    mem_stoppedBy_barrierEvent_iff.trans (joinedHistory_mem_barrierEvent_iff R ha hc hx hp k)
  by_cases hk : ∃ k, Meets K c (a + n) (scaledPath R g x p) k
  · rw [barrierValue, dite_eq_left hk]
    set i := Nat.find hk with hi
    have hmin : joinedHistory x i p ∉ stoppedBy (barrierEvent (R.predictiveMean g) a c K)
        (n + i) := by
      rw [hiff]
      rintro ⟨r, hr, h1⟩
      exact Nat.find_min hk hr h1
    have hmem : joinedHistory x (i + 1) p ∈ stoppedBy (barrierEvent (R.predictiveMean g) a c K)
        (n + (i + 1)) := (hiff _).2 ⟨i, i.lt_succ_self, Nat.find_spec hk⟩
    have h1 := tendsto_nhds_unique hlim (R.tendsto_pathMean_freeze_of_mem hS ha x hmem)
    have h2 : pathMean ((R.freeze hS ha).future n) g x (i + 1) p =
        pathMean (R.future n) g x (i + 1) p := by
      rw [HarmonicRule.pathMean_freeze, joinedHistory_succ]
      refine (stopAt_snoc_of_notMem hmin (p i)).trans ?_
      rw [← joinedHistory_succ]
      rfl
    rw [h1, h2, scaledPath]
  · rw [barrierValue, dite_eq_right hk]
    push Not at hk
    have h1 (k : ℕ) : pathMean ((R.freeze hS ha).future n) g x k p =
        pathMean (R.future n) g x k p := by
      refine R.pathMean_freeze_of_notMem hS ha x ?_
      rw [hiff]
      rintro ⟨i, -, h2⟩
      exact hk i h2
    rw [tendsto_nhds_unique hlim (h.congr fun k => (h1 k).symm)]

theorem measurable_barrierDisplacement [∀ k, IsMarkovKernel (R.future n k)] (hg : Measurable g)
    (hK : IsClosed K) : Measurable (barrierDisplacement R g c K x) := by
  have hm (k : ℕ) : Measurable (pathMean (R.future n) g x k) :=
    (hg.stronglyMeasurable.integral_kernel (κ := R.future n k)).measurable.comp
      (measurable_withStart x k)
  exact measurable_barrierValue hK c (a + n)
    (fun k => ((hm k).sub_const _).const_mul _)
    (((measurable_pathTerminal_right _ hg x).sub_const _).const_mul _)

end Path

section Coupling

variable {E : Type u} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {a : ℝ}
  (R : HarmonicRule E a) (ha : 0 ≤ a) {g : E → ℝ} {n : ℕ} {x : Fin n → E}



theorem abs_integral_freeze_sub_le (hg : Measurable g) {S : ∀ n, Set (Fin n → E)}
    (hS : ∀ n, MeasurableSet (S n))
    {D : (ℕ → E) → ℝ} (hD : Measurable D) {C : ℝ} (hC : ∀ y, |g y| ≤ C)
    (h : ∀ᵐ p ∂(continuation (R.future n) x), p 0 ∈ range x →
      √n * (pathTerminal ((R.freeze hS ha).future n) g x p - R.predictiveMean g n x) = D p)
    (φ : ℝ →ᵇ ℝ) :
    |∫ p, φ (√n * (pathTerminal ((R.freeze hS ha).future n) g x p - R.predictiveMean g n x))
        ∂(continuation ((R.freeze hS ha).future n) x) -
      ∫ p, φ (D p) ∂(continuation (R.future n) x)| ≤
        2 * ‖φ‖ * (R.opinion n x).real (range x)ᶜ := by
  set μ := continuation (R.future n) x with hμ
  set T := pathTerminal ((R.freeze hS ha).future n) g x with hT
  have hTm : Measurable T := measurable_pathTerminal_right _ hg x
  have hφ : Measurable fun t : ℝ => φ (√n * (t - R.predictiveMean g n x)) :=
    φ.continuous.measurable.comp (by fun_prop)
  have h1 : ∫ p, φ (√n * (T p - R.predictiveMean g n x))
      ∂(continuation ((R.freeze hS ha).future n) x) =
        ∫ p, φ (√n * (T p - R.predictiveMean g n x)) ∂μ := by
    have h5 := congrArg (fun ν : Measure ℝ => ∫ t, φ (√n * (t - R.predictiveMean g n x)) ∂ν)
      (R.map_pathTerminal_freeze hS ha x hg hC)
    exact (integral_map hTm.aemeasurable hφ.aestronglyMeasurable).symm.trans
      (h5.trans (integral_map hTm.aemeasurable hφ.aestronglyMeasurable))
  have hA : MeasurableSet {p : ℕ → E | p 0 ∈ (range x)ᶜ} :=
    (measurable_pi_apply 0) (HarmonicRule.measurableSet_range_history x).compl
  have h3 : μ.real {p | p 0 ∈ (range x)ᶜ} = (R.opinion n x).real (range x)ᶜ :=
    R.real_continuation_zero n x (HarmonicRule.measurableSet_range_history x).compl
  have hi1 : Integrable (fun p => φ (√n * (T p - R.predictiveMean g n x))) μ :=
    Integrable.of_bound (hφ.comp hTm).aestronglyMeasurable ‖φ‖
      (ae_of_all _ fun p => φ.norm_coe_le_norm _)
  have hi2 : Integrable (fun p => φ (D p)) μ :=
    Integrable.of_bound (φ.continuous.measurable.comp hD).aestronglyMeasurable ‖φ‖
      (ae_of_all _ fun p => φ.norm_coe_le_norm _)
  rw [h1, ← integral_sub hi1 hi2]
  have h4 := norm_integral_le_of_norm_le (μ := μ)
    (f := fun p => φ (√n * (T p - R.predictiveMean g n x)) - φ (D p))
    (g := {p : ℕ → E | p 0 ∈ (range x)ᶜ}.indicator fun _ => 2 * ‖φ‖)
    ((integrable_const _).indicator hA) (h.mono fun p hp => by
      by_cases h0 : p 0 ∈ range x
      · rw [hp h0, sub_self, norm_zero]
        exact indicator_nonneg (fun _ _ => by positivity) _
      · rw [indicator_of_mem (show p ∈ {p : ℕ → E | p 0 ∈ (range x)ᶜ} from h0)]
        refine (norm_sub_le _ _).trans ?_
        linarith [φ.norm_coe_le_norm (√n * (T p - R.predictiveMean g n x)),
          φ.norm_coe_le_norm (D p)])
  rw [integral_indicator hA, setIntegral_const, smul_eq_mul, h3, Real.norm_eq_abs, mul_comm] at h4
  exact h4




theorem abs_real_freeze_sub_le (hg : Measurable g) {S : ∀ n, Set (Fin n → E)}
    (hS : ∀ n, MeasurableSet (S n))
    {D : (ℕ → E) → ℝ} (hD : Measurable D) {C : ℝ} (hC : ∀ y, |g y| ≤ C)
    (h : ∀ᵐ p ∂(continuation (R.future n) x), p 0 ∈ range x →
      √n * (pathTerminal ((R.freeze hS ha).future n) g x p - R.predictiveMean g n x) = D p)
    {A : Set ℝ} (hA : MeasurableSet A) :
    |(continuation ((R.freeze hS ha).future n) x).real
        {p | √n * (pathTerminal ((R.freeze hS ha).future n) g x p - R.predictiveMean g n x) ∈ A} -
      (continuation (R.future n) x).real {p | D p ∈ A}| ≤ (R.opinion n x).real (range x)ᶜ := by
  have hTm : Measurable (pathTerminal ((R.freeze hS ha).future n) g x) :=
    measurable_pathTerminal_right _ hg x
  have hs : Measurable fun t : ℝ => √n * (t - R.predictiveMean g n x) := by fun_prop
  have h1 := congrArg (fun ν : Measure ℝ =>
    ν.real ((fun t : ℝ => √n * (t - R.predictiveMean g n x)) ⁻¹' A))
      (R.map_pathTerminal_freeze hS ha x hg hC)
  simp only [map_measureReal_apply hTm (hs hA)] at h1
  have h2 : (continuation ((R.freeze hS ha).future n) x).real
      {p | √n * (pathTerminal ((R.freeze hS ha).future n) g x p - R.predictiveMean g n x) ∈ A} =
        (continuation (R.future n) x).real {p | √n * (pathTerminal ((R.freeze hS ha).future n) g x
          p - R.predictiveMean g n x) ∈ A} := h1
  rw [h2]
  refine (abs_measureReal_sub_le_measureReal_symmDiff ((hs.comp hTm) hA).nullMeasurableSet
    (hD hA).nullMeasurableSet).trans ?_
  rw [← R.real_continuation_zero n x (HarmonicRule.measurableSet_range_history x).compl]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (h.mono fun p hp h3 => ?_))
  intro h0
  have h4 : p ∈ {p | √n * (pathTerminal ((R.freeze hS ha).future n) g x p -
      R.predictiveMean g n x) ∈ A} ↔ p ∈ {p | D p ∈ A} := by
    rw [mem_ofPred_eq, hp h0]
    exact Iff.rfl
  rcases h3 with h3 | h3
  · exact h3.2 (h4.1 h3.1)
  · exact h3.2 (h4.2 h3.1)





theorem abs_integral_barrierRule_sub_le (hg : Measurable g) {c : ℝ} (hc : 0 < c) {K : Set ℝ}
    (hK : IsClosed K) (hx : Function.Injective x) {C : ℝ} (hC : ∀ y, |g y| ≤ C) (φ : ℝ →ᵇ ℝ) :
    |∫ p, φ (√n * (pathTerminal ((barrierRule R ha hg c hK).future n) g x p -
        R.predictiveMean g n x)) ∂(continuation ((barrierRule R ha hg c hK).future n) x) -
      ∫ p, φ (barrierDisplacement R g c K x p) ∂(continuation (R.future n) x)| ≤
        2 * ‖φ‖ * (R.opinion n x).real (range x)ᶜ :=
  abs_integral_freeze_sub_le R ha hg
    (measurableSet_barrierEvent (R.measurable_predictiveMean hg) a c hK)
    (measurable_barrierDisplacement R hg hK) hC
    (((R.harmonicSteps n).ae_tendsto_pathTerminal (by positivity) hg hC x).mono fun _ hp h0 =>
      scaled_pathTerminal_barrierRule R ha hg hK hc hx h0 hp) φ

 
theorem abs_real_barrierRule_sub_le (hg : Measurable g) {c : ℝ} (hc : 0 < c) {K : Set ℝ}
    (hK : IsClosed K) (hx : Function.Injective x) {C : ℝ} (hC : ∀ y, |g y| ≤ C) {A : Set ℝ}
    (hA : MeasurableSet A) :
    |(continuation ((barrierRule R ha hg c hK).future n) x).real
        {p | √n * (pathTerminal ((barrierRule R ha hg c hK).future n) g x p -
          R.predictiveMean g n x) ∈ A} -
      (continuation (R.future n) x).real {p | barrierDisplacement R g c K x p ∈ A}| ≤
        (R.opinion n x).real (range x)ᶜ :=
  abs_real_freeze_sub_le R ha hg
    (measurableSet_barrierEvent (R.measurable_predictiveMean hg) a c hK)
    (measurable_barrierDisplacement R hg hK) hC
    (((R.harmonicSteps n).ae_tendsto_pathTerminal (by positivity) hg hC x).mono fun _ hp h0 =>
      scaled_pathTerminal_barrierRule R ha hg hK hc hx h0 hp) hA

end Coupling

end CovarianceLoss.SparseBarriers
