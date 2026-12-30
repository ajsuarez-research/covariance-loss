import CovarianceLoss.GaussianInterval.BrownianReflection









namespace CovarianceLoss.SparseBarriers

open CovarianceLoss.GaussianInterval
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

section Path

variable {K : Set ℝ} {b : ℝ≥0 → ℝ} {c u : ℝ≥0}

 
noncomputable def hitFrom (c : ℝ≥0) (K : Set ℝ) (b : ℝ≥0 → ℝ) : ℝ≥0 :=
  Function.hittingBtwn b K c 1

theorem hitFrom_le_one (c : ℝ≥0) (K : Set ℝ) (b : ℝ≥0 → ℝ) : hitFrom c K b ≤ 1 :=
  Function.hittingBtwn_le b _ c 1

theorem le_hitFrom (hc : c ≤ 1) : c ≤ hitFrom c K b :=
  Function.start_le_hittingBtwn hc

theorem hitFrom_le_of_mem (hu : c ≤ u) (h : b u ∈ K) : hitFrom c K b ≤ u :=
  Function.hittingBtwn_le_of_mem hu h

theorem notMem_of_lt_hitFrom (hu : c ≤ u) (h : u < hitFrom c K b) : b u ∉ K :=
  Function.notMem_of_lt_hittingBtwn hu h

theorem hitFrom_mem (hK : IsClosed K) (hb : Continuous b) (h : ∃ u ∈ Icc c 1, b u ∈ K) :
    b (hitFrom c K b) ∈ K := by
  have h2 : IsClosed (Icc c 1 ∩ b ⁻¹' K) := isClosed_Icc.inter (hK.preimage hb)
  have h3 := h2.csInf_mem h (OrderBot.bddBelow _)
  rw [← Function.hittingBtwn_eq_sInf_of_exists h] at h3
  exact h3.2

theorem hitFrom_eq_one (h : ∀ u ∈ Icc c 1, b u ∉ K) : hitFrom c K b = 1 := by
  refine Function.hittingBtwn_eq_end_iff.2 fun h1 => ?_
  obtain ⟨t, ht, h2⟩ := h1
  exact absurd h2 (h t ht)

 
theorem hitFrom_mem_of_lt (hK : IsClosed K) (hb : Continuous b) (h : hitFrom c K b < 1) :
    b (hitFrom c K b) ∈ K := by
  refine hitFrom_mem hK hb ?_
  by_contra h1
  push Not at h1
  exact h.ne (hitFrom_eq_one h1)

theorem hitFrom_le_iff (hK : IsClosed K) (hb : Continuous b) (hc : c ≤ 1) {s : ℝ≥0} (hs : s < 1) :
    hitFrom c K b ≤ s ↔ ∃ u ∈ Icc c s, b u ∈ K :=
  ⟨fun h => ⟨_, ⟨le_hitFrom hc, h⟩, hitFrom_mem_of_lt hK hb (h.trans_lt hs)⟩,
    fun ⟨_, hu, h⟩ => (hitFrom_le_of_mem hu.1 h).trans hu.2⟩



theorem hitFrom_le_of_mem_uIcc (hb : Continuous b) {s t : ℝ≥0} (hs : c ≤ s) (hst : s ≤ t) {y : ℝ}
    (hy : y ∈ K) (h : y ∈ uIcc (b s) (b t)) : ∃ u ∈ Icc s t, b u = y ∧ hitFrom c K b ≤ u := by
  obtain ⟨u, hu, h1⟩ := intermediate_value_uIcc (a := s) (b := t) hb.continuousOn h
  rw [uIcc_of_le hst] at hu
  exact ⟨u, hu, h1, hitFrom_le_of_mem (hs.trans hu.1) (h1 ▸ hy)⟩

end Path

section Brownian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {K : Set ℝ}
  {c : ℝ≥0}

theorem measurableSet_visit_from (hB : IsNormalizedBrownian B P) (hK : IsClosed K) (c s : ℝ≥0) :
    MeasurableSet[hB.past s] {ω | ∃ u ∈ Icc c s, B u ω ∈ K} := by
  by_cases hcs : c ≤ s
  · have h1 : {ω | ∃ u ∈ Icc c s, B u ω ∈ K} =
        (fun ω (v : Iic s) => B (max c v) ω) ⁻¹' visitedBy K s := by
      ext ω
      refine Iff.trans ?_ (mem_visitedBy_iff (b := fun u => B (max c u) ω) hK
        ((hB.continuous ω).comp (continuous_const.max continuous_id))).symm
      constructor
      · rintro ⟨u, hu, h⟩
        refine ⟨u, hu.2, ?_⟩
        rwa [max_eq_right hu.1]
      · rintro ⟨u, hu, h⟩
        exact ⟨max c u, ⟨le_max_left _ _, max_le hcs hu⟩, h⟩
    rw [h1]
    have h2 : Measurable[hB.past s] fun ω (v : Iic s) => B (max c v) ω :=
      @Measurable.of_eval _ _ _ (hB.past s) _ _ fun v =>
        (hB.measurable_past (max c v)).mono (hB.past.mono (max_le hcs v.2)) le_rfl
    exact h2 (measurableSet_visitedBy K s)
  · have h1 : {ω | ∃ u ∈ Icc c s, B u ω ∈ K} = ∅ :=
      eq_empty_of_forall_notMem fun ω ⟨u, hu, _⟩ => hcs (hu.1.trans hu.2)
    rw [h1]
    exact @MeasurableSet.empty _ (hB.past s)

 
theorem isStoppingTime_hitFrom (hB : IsNormalizedBrownian B P) (hK : IsClosed K) (hc : c ≤ 1) :
    IsStoppingTime hB.past fun ω => (hitFrom c K fun t => B t ω : WithTop ℝ≥0) := by
  intro s
  by_cases hs : s < 1
  · have h1 : {ω | (hitFrom c K fun t => B t ω : WithTop ℝ≥0) ≤ s} =
        {ω | ∃ u ∈ Icc c s, B u ω ∈ K} := by
      ext ω
      rw [mem_ofPred_eq, WithTop.coe_le_coe]
      exact hitFrom_le_iff hK (hB.continuous ω) hc hs
    rw [h1]
    exact measurableSet_visit_from hB hK c s
  · have h1 : {ω | (hitFrom c K fun t => B t ω : WithTop ℝ≥0) ≤ s} = univ :=
      eq_univ_of_forall fun ω => WithTop.coe_le_coe.2 ((hitFrom_le_one c K _).trans (not_lt.1 hs))
    rw [h1]
    exact MeasurableSet.univ

theorem measurable_hitFrom (hB : IsNormalizedBrownian B P) (hK : IsClosed K) (hc : c ≤ 1) :
    Measurable fun ω => hitFrom c K fun t => B t ω :=
  measurable_of_isStoppingTime (isStoppingTime_hitFrom hB hK hc)

 
noncomputable def hitValue (c : ℝ≥0) (K : Set ℝ) (b : ℝ≥0 → ℝ) : ℝ := b (hitFrom c K b)

theorem measurable_hitValue (hB : IsNormalizedBrownian B P) (hK : IsClosed K) (hc : c ≤ 1) :
    Measurable fun ω => hitValue c K fun t => B t ω := by
  have h := hB.measurable_time (measurable_hitFrom hB hK hc) 0
  simpa only [add_zero, hitValue] using h



theorem ae_crosses_after (hB : IsNormalizedBrownian B P) {T : Ω → ℝ≥0}
    (hT : IsStoppingTime hB.past fun ω => (T ω : WithTop ℝ≥0)) :
    ∀ᵐ ω ∂P, ∀ v, T ω < v →
      (∃ u ∈ Ioo (T ω) v, B (T ω) ω < B u ω) ∧ ∃ u ∈ Ioo (T ω) v, B u ω < B (T ω) ω := by
  filter_upwards [(hB.stop_shift hT).ae_forall_exists_sign] with ω hω v hv
  have h1 : (v - T ω) / 2 ≠ 0 := (half_pos (tsub_pos_of_lt hv)).ne'
  have h2 {u : ℝ≥0} (hu : u ≤ (v - T ω) / 2) : T ω + u < v := by
    refine (add_le_add_right hu _).trans_lt ?_
    calc T ω + (v - T ω) / 2 < T ω + (v - T ω) :=
          add_lt_add_right (half_lt_self (tsub_pos_of_lt hv)) _
      _ = v := add_tsub_cancel_of_le hv.le
  have h3 {u : ℝ≥0} (hu : B (T ω + u) ω ≠ B (T ω) ω) : T ω < T ω + u := by
    refine lt_add_of_pos_right _ (pos_iff_ne_zero.2 ?_)
    rintro rfl
    exact hu (by rw [add_zero])
  obtain ⟨⟨u, hu, h4⟩, w, hw, h5⟩ := hω _ h1
  exact ⟨⟨T ω + u, ⟨h3 (sub_pos.1 h4).ne', h2 hu⟩, sub_pos.1 h4⟩,
    T ω + w, ⟨h3 (sub_neg.1 h5).ne, h2 hw⟩, sub_neg.1 h5⟩

end Brownian

end CovarianceLoss.SparseBarriers
