import CovarianceLoss.GaussianInterval.ExitCoupling











namespace CovarianceLoss.SparseBarriers

open CovarianceLoss.GaussianInterval
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u

 
theorem isClosed_segment_meets {K : Set ℝ} (hK : IsClosed K) :
    IsClosed {q : ℝ × ℝ | (uIcc q.1 q.2 ∩ K).Nonempty} := by
  have h1 : {q : ℝ × ℝ | (uIcc q.1 q.2 ∩ K).Nonempty} =
      Prod.fst '' {r : (ℝ × ℝ) × unitInterval | (1 - (r.2 : ℝ)) * r.1.1 + r.2 * r.1.2 ∈ K} := by
    ext q
    constructor
    · rintro ⟨w, hw, hwK⟩
      rw [← segment_eq_uIcc, segment_eq_image] at hw
      obtain ⟨θ, hθ, rfl⟩ := hw
      exact ⟨(q, ⟨θ, hθ⟩), hwK, rfl⟩
    · rintro ⟨⟨q', θ⟩, hr, rfl⟩
      refine ⟨_, ?_, hr⟩
      rw [← segment_eq_uIcc, segment_eq_image]
      exact ⟨θ, θ.2, rfl⟩
  rw [h1]
  exact isClosedMap_fst_of_compactSpace _ (hK.preimage (by fun_prop))

section Event

variable {E : Type u} {m : ∀ n, (Fin n → E) → ℝ} {a c : ℝ} {K : Set ℝ} {n : ℕ} {x : Fin n → E}




def barrierEvent (m : ∀ n, (Fin n → E) → ℝ) (a c : ℝ) (K : Set ℝ) (n : ℕ) : Set (Fin n → E) :=
  {x | ∃ (i k : ℕ) (hk : k < i) (hi : i < n), FirstRepeat (hk.trans hi) x ∧
    c ≤ 1 - (a + k) / (a + i) ∧
    (uIcc (√k * (m i (restrictHistory hi.le x) - m k (restrictHistory (hk.trans hi).le x)))
      (√k * (m (i + 1) (restrictHistory hi x) - m k (restrictHistory (hk.trans hi).le x))) ∩
        K).Nonempty}

 
theorem notMem_barrierEvent_of_injective (hx : Function.Injective x) :
    x ∉ barrierEvent m a c K n := by
  rintro ⟨i, k, hk, hi, h, -⟩
  exact not_firstRepeat_of_injective _ hx h

 
theorem mem_barrierEvent_of_restrict {j : ℕ} (hj : j ≤ n)
    (h : restrictHistory hj x ∈ barrierEvent m a c K j) : x ∈ barrierEvent m a c K n := by
  obtain ⟨i, k, hk, hi, hrep, hc, hm⟩ := h
  exact ⟨i, k, hk, hi.trans_le hj, hrep, hc, hm⟩

theorem mem_stoppedBy_barrierEvent_iff :
    x ∈ stoppedBy (barrierEvent m a c K) n ↔ x ∈ barrierEvent m a c K n := by
  rw [mem_stoppedBy_iff]
  exact ⟨fun ⟨_, hj, h⟩ => mem_barrierEvent_of_restrict hj h, fun h => ⟨n, le_rfl, h⟩⟩

theorem measurableSet_barrierEvent [MeasurableSpace E] [MeasurableEq E]
    (hm : ∀ n, Measurable (m n)) (a c : ℝ) (hK : IsClosed K) (n : ℕ) :
    MeasurableSet (barrierEvent m a c K n) := by
  have h1 : barrierEvent m a c K n = ⋃ (i : ℕ) (k : ℕ) (hk : k < i) (hi : i < n),
      {x : Fin n → E | FirstRepeat (hk.trans hi) x} ∩ ({_x | c ≤ 1 - (a + k) / (a + i)} ∩
        (fun x : Fin n → E =>
          (√k * (m i (restrictHistory hi.le x) - m k (restrictHistory (hk.trans hi).le x)),
            √k * (m (i + 1) (restrictHistory hi x) - m k (restrictHistory (hk.trans hi).le x)))) ⁻¹'
              {q : ℝ × ℝ | (uIcc q.1 q.2 ∩ K).Nonempty}) := by
    ext x
    simp only [barrierEvent, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage]
  rw [h1]
  have h2 := (isClosed_segment_meets hK).measurableSet
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk =>
    MeasurableSet.iUnion fun hi => (measurableSet_firstRepeat _).inter
      ((MeasurableSet.const _).inter (Measurable.prodMk ?_ ?_ h2))
  · exact (((hm i).comp (measurable_restrictHistory _)).sub
      ((hm k).comp (measurable_restrictHistory _))).const_mul _
  · exact (((hm (i + 1)).comp (measurable_restrictHistory _)).sub
      ((hm k).comp (measurable_restrictHistory _))).const_mul _

end Event

section Rule

variable {E : Type u} [MeasurableSpace E] [MeasurableEq E] {a : ℝ} (R : HarmonicRule E a)
  (ha : 0 ≤ a) {g : E → ℝ} (hg : Measurable g) (c : ℝ) {K : Set ℝ} (hK : IsClosed K) {n : ℕ}
  {x : Fin n → E}



noncomputable def barrierRule : HarmonicRule E a :=
  R.freeze (measurableSet_barrierEvent (R.measurable_predictiveMean hg) a c hK) ha

theorem barrierRule_opinion_of_notMem (hx : x ∉ barrierEvent (R.predictiveMean g) a c K n) :
    (barrierRule R ha hg c hK).opinion n x = R.opinion n x :=
  R.frozenOpinion_of_notMem _ fun h => hx (mem_stoppedBy_barrierEvent_iff.1 h)

theorem barrierRule_opinion_of_injective (hx : Function.Injective x) :
    (barrierRule R ha hg c hK).opinion n x = R.opinion n x :=
  barrierRule_opinion_of_notMem R ha hg c hK (notMem_barrierEvent_of_injective hx)

theorem barrierRule_opinion_succ_of_notMem {x : Fin (n + 1) → E}
    (hx : initHistory n x ∉ barrierEvent (R.predictiveMean g) a c K n) :
    (barrierRule R ha hg c hK).opinion (n + 1) x = R.opinion (n + 1) x :=
  R.frozenOpinion_succ_of_notMem _ fun h => hx (mem_stoppedBy_barrierEvent_iff.1 h)

 
theorem barrierRule_opinion_succ_of_mem {x : Fin (n + 1) → E}
    (hx : initHistory n x ∈ barrierEvent (R.predictiveMean g) a c K n) :
    (barrierRule R ha hg c hK).opinion (n + 1) x =
      (barrierRule R ha hg c hK).opinion n (initHistory n x) :=
  R.frozenOpinion_succ_of_mem _ (mem_stoppedBy_barrierEvent_iff.2 hx)

 
theorem barrierRule_smoothing_of_mem (hx : x ∈ barrierEvent (R.predictiveMean g) a c K n) (y : E) :
    (barrierRule R ha hg c hK).smoothing n (x, y) = (barrierRule R ha hg c hK).opinion n x :=
  R.frozenSmoothing_of_mem _ (mem_stoppedBy_barrierEvent_iff.2 hx) y

 
theorem barrierRule_smoothing_of_notMem (hx : x ∉ barrierEvent (R.predictiveMean g) a c K n)
    (y : E) : (barrierRule R ha hg c hK).smoothing n (x, y) = R.smoothing n (x, y) :=
  R.frozenSmoothing_of_notMem _ (fun h => hx (mem_stoppedBy_barrierEvent_iff.1 h)) y



theorem mem_barrierEvent_barrierRule_iff :
    x ∈ barrierEvent ((barrierRule R ha hg c hK).predictiveMean g) a c K n ↔
      x ∈ barrierEvent (R.predictiveMean g) a c K n := by
  classical
  have hmean {j : ℕ} {y : Fin j → E} (hy : y ∉ barrierEvent (R.predictiveMean g) a c K j) :
      (barrierRule R ha hg c hK).predictiveMean g j y = R.predictiveMean g j y := by
    rw [HarmonicRule.predictiveMean, HarmonicRule.predictiveMean,
      barrierRule_opinion_of_notMem R ha hg c hK hy]
  constructor
  · rintro ⟨i, k, hk, hi, hrep, hc, hm⟩
    by_contra hx
    have hnot {j : ℕ} (hj : j ≤ n) :
        restrictHistory hj x ∉ barrierEvent (R.predictiveMean g) a c K j :=
      fun h => hx (mem_barrierEvent_of_restrict hj h)
    refine hx ⟨i, k, hk, hi, hrep, hc, ?_⟩
    rwa [hmean (hnot _), hmean (hnot _), hmean (hnot _)] at hm
  · intro hx
    have hex : ∃ (i k : ℕ) (hk : k < i) (hi : i < n), FirstRepeat (hk.trans hi) x ∧
        c ≤ 1 - (a + k) / (a + i) ∧
        (uIcc (√k * (R.predictiveMean g i (restrictHistory hi.le x) -
            R.predictiveMean g k (restrictHistory (hk.trans hi).le x)))
          (√k * (R.predictiveMean g (i + 1) (restrictHistory hi x) -
            R.predictiveMean g k (restrictHistory (hk.trans hi).le x))) ∩ K).Nonempty := hx
    obtain ⟨k, hk, hi, hrep, hc, hm⟩ := Nat.find_spec hex
    have hmin := fun j => Nat.find_min (m := j) hex
    generalize Nat.find hex = i at hk hi hrep hc hm hmin
    have h1 : restrictHistory hi.le x ∉ barrierEvent (R.predictiveMean g) a c K i := by
      rintro ⟨j, l, hl, hj, h2, h3, h4⟩
      exact hmin j hj ⟨l, hl, hj.trans hi, h2, h3, h4⟩
    have h2 : restrictHistory (hk.trans hi).le x ∉ barrierEvent (R.predictiveMean g) a c K k :=
      notMem_barrierEvent_of_injective hrep.1
    have h3 : (barrierRule R ha hg c hK).predictiveMean g (i + 1) (restrictHistory hi x) =
        R.predictiveMean g (i + 1) (restrictHistory hi x) := by
      rw [HarmonicRule.predictiveMean, HarmonicRule.predictiveMean,
        barrierRule_opinion_succ_of_notMem R ha hg c hK h1]
    refine ⟨i, k, hk, hi, hrep, hc, ?_⟩
    rwa [hmean h1, hmean h2, h3]

end Rule

end CovarianceLoss.SparseBarriers
