import CovarianceLoss.GaussianInterval.BrownianMarkov












namespace CovarianceLoss.GaussianInterval

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

section Path

variable {K : Set ℝ} {b : ℝ≥0 → ℝ}

 
noncomputable def hitTime (K : Set ℝ) (b : ℝ≥0 → ℝ) : ℝ≥0 :=
  Function.hittingBtwn b K 0 1

theorem stopTime_eq_hitTime (z : ℝ) (b : ℝ≥0 → ℝ) : stopTime z b = hitTime {x | |x| = z} b :=
  rfl

theorem hitTime_le_one (K : Set ℝ) (b : ℝ≥0 → ℝ) : hitTime K b ≤ 1 :=
  Function.hittingBtwn_le b _ 0 1

theorem hitTime_le_of_mem {u : ℝ≥0} (hu : u ≤ 1) (h : b u ∈ K) : hitTime K b ≤ u :=
  Function.hittingBtwn_le_of_mem' zero_le hu h

theorem hitTime_mem (hK : IsClosed K) (hb : Continuous b) (h : ∃ u ≤ 1, b u ∈ K) :
    b (hitTime K b) ∈ K := by
  obtain ⟨v, hv, hvK⟩ := h
  have h1 : ∃ t ∈ Icc (0 : ℝ≥0) 1, b t ∈ K := ⟨v, ⟨zero_le, hv⟩, hvK⟩
  have h2 : IsClosed (Icc (0 : ℝ≥0) 1 ∩ b ⁻¹' K) := isClosed_Icc.inter (hK.preimage hb)
  have h3 := h2.csInf_mem ⟨v, ⟨zero_le, hv⟩, hvK⟩ (OrderBot.bddBelow _)
  rw [← Function.hittingBtwn_eq_sInf_of_exists h1] at h3
  exact h3.2

theorem hitTime_eq_one (h : ∀ u ≤ 1, b u ∉ K) : hitTime K b = 1 := by
  refine Function.hittingBtwn_eq_end_iff.2 fun h1 => ?_
  obtain ⟨t, ht, h2⟩ := h1
  exact absurd h2 (h t ht.2)

theorem hitTime_mem_iff (hK : IsClosed K) (hb : Continuous b) :
    b (hitTime K b) ∈ K ↔ ∃ u ≤ 1, b u ∈ K :=
  ⟨fun h => ⟨_, hitTime_le_one K b, h⟩, hitTime_mem hK hb⟩

theorem hitTime_le_iff (hK : IsClosed K) (hb : Continuous b) {s : ℝ≥0} (hs : s < 1) :
    hitTime K b ≤ s ↔ ∃ u ≤ s, b u ∈ K := by
  constructor
  · intro h
    by_cases h1 : ∃ u ≤ 1, b u ∈ K
    · exact ⟨_, h, hitTime_mem hK hb h1⟩
    · push Not at h1
      rw [hitTime_eq_one h1] at h
      exact absurd h (not_le.2 hs)
  · rintro ⟨u, hu, h1⟩
    exact (hitTime_le_of_mem (hu.trans hs.le) h1).trans hu

 
def visitedBy (K : Set ℝ) (s : ℝ≥0) : Set (Iic s → ℝ) :=
  {f | ∀ n : ℕ, ∃ k : ℕ, Metric.infEDist (f (TopologicalSpace.denseSeq (Iic s) k)) K <
    ((n + 1 : ℕ) : ℝ≥0∞)⁻¹}

theorem measurableSet_visitedBy (K : Set ℝ) (s : ℝ≥0) : MeasurableSet (visitedBy K s) := by
  have h : visitedBy K s = ⋂ n : ℕ, ⋃ k : ℕ, {f : Iic s → ℝ |
      Metric.infEDist (f (TopologicalSpace.denseSeq (Iic s) k)) K < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹} := by
    ext f
    simp only [visitedBy, mem_ofPred_eq, mem_iInter, mem_iUnion]
  rw [h]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k =>
    measurableSet_lt (measurable_infEDist.comp (measurable_pi_apply _)) measurable_const

theorem mem_visitedBy_iff (hK : IsClosed K) (hb : Continuous b) {s : ℝ≥0} :
    (fun u : Iic s => b u) ∈ visitedBy K s ↔ ∃ u ≤ s, b u ∈ K := by
  have hc : Continuous fun u : ℝ≥0 => Metric.infEDist (b u) K :=
    Metric.continuous_infEDist.comp hb
  constructor
  · intro h
    obtain ⟨u, hu, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := s)).exists_isMinOn
      ⟨0, le_rfl, zero_le⟩ hc.continuousOn
    refine ⟨u, hu.2, (Metric.mem_iff_infEDist_zero_of_closed hK).2 ?_⟩
    by_contra h0
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt h0
    obtain ⟨k, hk⟩ := h n
    have h1 := hmin ⟨zero_le, (TopologicalSpace.denseSeq (Iic s) k).2⟩
    simp only [mem_ofPred_eq] at h1
    have h2 : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (n : ℝ≥0∞)⁻¹ :=
      ENNReal.inv_le_inv.2 (by exact_mod_cast Nat.le_succ n)
    exact absurd ((h1.trans_lt hk).trans_le h2) (not_lt.2 hn.le)
  · rintro ⟨u, hu, h⟩ n
    have h1 : IsOpen {v : Iic s | Metric.infEDist (b v) K < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹} :=
      isOpen_lt (hc.comp continuous_subtypeVal) continuous_const
    obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq (Iic s)).exists_mem_open h1
      ⟨⟨u, hu⟩, by
        simp only [mem_ofPred_eq]
        rw [(Metric.mem_iff_infEDist_zero_of_closed hK).1 h]
        exact ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)⟩
    exact ⟨k, hk⟩

end Path

section Reflection

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {K : Set ℝ}

theorem IsNormalizedBrownian.measurableSet_visit (hB : IsNormalizedBrownian B P) (hK : IsClosed K)
    (s : ℝ≥0) : MeasurableSet[hB.past s] {ω | ∃ u ≤ s, B u ω ∈ K} := by
  rw [hB.past_apply]
  refine ⟨visitedBy K s, measurableSet_visitedBy K s, ?_⟩
  ext ω
  exact mem_visitedBy_iff hK (hB.continuous ω)

 
theorem IsNormalizedBrownian.isStoppingTime_hitTime (hB : IsNormalizedBrownian B P)
    (hK : IsClosed K) :
    IsStoppingTime hB.past fun ω => (hitTime K fun t => B t ω : WithTop ℝ≥0) := by
  intro s
  by_cases hs : s < 1
  · have h1 : {ω | (hitTime K fun t => B t ω : WithTop ℝ≥0) ≤ s} = {ω | ∃ u ≤ s, B u ω ∈ K} := by
      ext ω
      rw [mem_ofPred_eq, WithTop.coe_le_coe]
      exact hitTime_le_iff hK (hB.continuous ω) hs
    rw [h1]
    exact hB.measurableSet_visit hK s
  · have h1 : {ω | (hitTime K fun t => B t ω : WithTop ℝ≥0) ≤ s} = univ :=
      eq_univ_of_forall fun ω => WithTop.coe_le_coe.2 ((hitTime_le_one K _).trans (not_lt.1 hs))
    rw [h1]
    exact MeasurableSet.univ

 
theorem IsNormalizedBrownian.measurableSet_visited_stop (hB : IsNormalizedBrownian B P)
    (hK : IsClosed K) : MeasurableSet[(hB.isStoppingTime_hitTime hK).measurableSpace]
      {ω | ∃ u ≤ 1, B u ω ∈ K} := by
  refine ((hB.isStoppingTime_hitTime hK).measurableSet _).2 ⟨?_, fun s => ?_⟩
  · exact le_iSup hB.past 1 _ (hB.measurableSet_visit hK 1)
  · by_cases hs : s < 1
    · have h1 : {ω | ∃ u ≤ 1, B u ω ∈ K} ∩ {ω | (hitTime K fun t => B t ω : WithTop ℝ≥0) ≤ s} =
          {ω | ∃ u ≤ s, B u ω ∈ K} := by
        ext ω
        rw [mem_inter_iff, mem_ofPred_eq, mem_ofPred_eq, mem_ofPred_eq, WithTop.coe_le_coe,
          hitTime_le_iff hK (hB.continuous ω) hs]
        exact ⟨fun h => h.2, fun h => ⟨h.imp fun u hu => ⟨hu.1.trans hs.le, hu.2⟩, h⟩⟩
      rw [h1]
      exact hB.measurableSet_visit hK s
    · exact (hB.past.mono (not_lt.1 hs) _ (hB.measurableSet_visit hK 1)).inter
        ((hB.isStoppingTime_hitTime hK).measurableSet_le s)




theorem IsNormalizedBrownian.setIntegral_eq_zero_of_odd (hB : IsNormalizedBrownian B P)
    (hK : IsClosed K) {F : ℝ →ᵇ ℝ} (hF : ∀ a ∈ K, ∀ y, F (a + y) = -F (a - y)) {A : Set Ω}
    (hA : MeasurableSet[(hB.isStoppingTime_hitTime hK).measurableSpace] A)
    (hAK : A ⊆ {ω | ∃ u ≤ 1, B u ω ∈ K}) : ∫ ω in A, F (B 1 ω) ∂P = 0 := by
  rw [hB.setIntegral_heat (hB.isStoppingTime_hitTime hK) (fun ω => hitTime_le_one K _) hA F]
  exact setIntegral_eq_zero_of_forall_eq_zero fun ω hω =>
    heat_eq_zero_of_odd _ (hF _ (hitTime_mem hK (hB.continuous ω) (hAK hω)))

 
noncomputable def ramp (a : ℝ) (k : ℕ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => max (-1) (min 1 (k * (x - a))))
    (by fun_prop) 1 fun x => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem ramp_apply (a : ℝ) (k : ℕ) (x : ℝ) : ramp a k x = max (-1) (min 1 (k * (x - a))) :=
  rfl

theorem ramp_odd (a : ℝ) (k : ℕ) (y : ℝ) : ramp a k (a + y) = -ramp a k (a - y) := by
  rw [ramp_apply, ramp_apply, add_sub_cancel_left, sub_sub_cancel_left, mul_neg]
  rcases le_total (k * y) 1 with h1 | h1 <;> rcases le_total (-1) (k * y) with h2 | h2
  · rw [min_eq_right h1, max_eq_right h2, min_eq_right (by linarith), max_eq_right (by linarith),
      neg_neg]
  · rw [min_eq_right h1, max_eq_left h2, min_eq_left (by linarith), max_eq_right (by norm_num)]
  · rw [min_eq_left h1, max_eq_right (by norm_num), min_eq_right (by linarith),
      max_eq_left (by linarith), neg_neg]
  · linarith

theorem tendsto_ramp (a x : ℝ) :
    Tendsto (fun k => ramp a k x) atTop (𝓝 (SignType.sign (x - a) : ℝ)) := by
  rcases lt_trichotomy x a with h | h | h
  · rw [sign_neg (sub_neg.2 h)]
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨k₀, hk₀⟩ := exists_nat_ge (1 / (a - x))
    filter_upwards [eventually_ge_atTop k₀] with k hk
    have h1 : 1 ≤ (k : ℝ) * (a - x) := by
      rw [← div_le_iff₀ (sub_pos.2 h)]
      exact hk₀.trans (by exact_mod_cast hk)
    rw [ramp_apply, min_eq_right (by nlinarith), max_eq_left (by nlinarith)]
    simp
  · subst h
    simp only [ramp_apply, sub_self, mul_zero, sign_zero]
    norm_num
  · rw [sign_pos (sub_pos.2 h)]
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨k₀, hk₀⟩ := exists_nat_ge (1 / (x - a))
    filter_upwards [eventually_ge_atTop k₀] with k hk
    have h1 : 1 ≤ (k : ℝ) * (x - a) := by
      rw [← div_le_iff₀ (sub_pos.2 h)]
      exact hk₀.trans (by exact_mod_cast hk)
    rw [ramp_apply, min_eq_left h1, max_eq_right (by norm_num)]
    simp

theorem IsNormalizedBrownian.real_eval_eq_zero (hB : IsNormalizedBrownian B P) {t : ℝ≥0}
    (ht : t ≠ 0) (a : ℝ) : P.real {ω | B t ω = a} = 0 := by
  have h1 := (hB.isPreBrownian.hasLaw_eval t).map_eq
  have h2 : NullSingletonClass (gaussianReal 0 t) := nullSingletonClass_gaussianReal ht
  have h3 : P {ω | B t ω = a} = gaussianReal 0 t {a} := by
    rw [← h1, Measure.map_apply (hB.measurable t) (measurableSet_singleton a)]
    rfl
  rw [measureReal_def, h3, measure_singleton, ENNReal.toReal_zero]

 
theorem IsNormalizedBrownian.real_visit_above_eq_below (hB : IsNormalizedBrownian B P) (a : ℝ) :
    P.real ({ω | ∃ u ≤ 1, B u ω ∈ ({a} : Set ℝ)} ∩ {ω | a < B 1 ω}) =
      P.real ({ω | ∃ u ≤ 1, B u ω ∈ ({a} : Set ℝ)} ∩ {ω | B 1 ω < a}) := by
  have := hB.isProbabilityMeasure
  have hK : IsClosed ({a} : Set ℝ) := isClosed_singleton
  set H : Set Ω := {ω | ∃ u ≤ 1, B u ω ∈ ({a} : Set ℝ)} with hH
  have hHm : MeasurableSet H := hB.past.le 1 _ (hB.measurableSet_visit hK 1)
  have h1 (k : ℕ) : ∫ ω in H, ramp a k (B 1 ω) ∂P = 0 :=
    hB.setIntegral_eq_zero_of_odd hK (by rintro _ rfl y; exact ramp_odd _ k y)
      (hB.measurableSet_visited_stop hK) subset_rfl
  have hU : MeasurableSet {ω | a < B 1 ω} := measurableSet_lt measurable_const (hB.measurable 1)
  have hL : MeasurableSet {ω | B 1 ω < a} := measurableSet_lt (hB.measurable 1) measurable_const
  have hs (ω : Ω) : (SignType.sign (B 1 ω - a) : ℝ) =
      {ω | a < B 1 ω}.indicator (fun _ => (1 : ℝ)) ω -
        {ω | B 1 ω < a}.indicator (fun _ => (1 : ℝ)) ω := by
    rcases lt_trichotomy (B 1 ω) a with h | h | h
    · rw [sign_neg (sub_neg.2 h), indicator_of_notMem (by simpa using h.le),
        indicator_of_mem (by exact h)]
      simp
    · rw [h, sub_self, sign_zero, indicator_of_notMem (by simp [h]),
        indicator_of_notMem (by simp [h])]
      simp
    · rw [sign_pos (sub_pos.2 h), indicator_of_mem (by exact h),
        indicator_of_notMem (by simpa using h.le)]
      simp
  have h2 : Tendsto (fun k => ∫ ω in H, ramp a k (B 1 ω) ∂P) atTop
      (𝓝 (∫ ω in H, ({ω | a < B 1 ω}.indicator (fun _ => (1 : ℝ)) ω -
        {ω | B 1 ω < a}.indicator (fun _ => (1 : ℝ)) ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun k =>
      (hB.integrable_bcf (ramp a k) 1).aestronglyMeasurable.restrict) (integrable_const _)
      (fun k => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · rw [ramp_apply, Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    · rw [← hs]
      exact tendsto_ramp a (B 1 ω)
  simp only [h1] at h2
  have h3 := tendsto_nhds_unique h2 tendsto_const_nhds
  rw [integral_sub ((integrable_const _).indicator hU) ((integrable_const _).indicator hL),
    integral_indicator_const _ hU, integral_indicator_const _ hL, measureReal_restrict_apply hU,
    measureReal_restrict_apply hL, smul_eq_mul, smul_eq_mul, mul_one, mul_one, sub_eq_zero,
    inter_comm, inter_comm {ω | B 1 ω < a}] at h3
  exact h3

 
theorem IsNormalizedBrownian.real_exists_ge_one (hB : IsNormalizedBrownian B P) {a : ℝ}
    (ha : 0 < a) : P.real {ω | ∃ u ≤ 1, a ≤ B u ω} = 2 * P.real {ω | a < B 1 ω} := by
  have := hB.isProbabilityMeasure
  have hK : IsClosed ({a} : Set ℝ) := isClosed_singleton
  have hvisit (ω : Ω) {u : ℝ≥0} (h : a ≤ B u ω) : ∃ v ≤ u, B v ω ∈ ({a} : Set ℝ) := by
    obtain ⟨v, hv, h1⟩ := intermediate_value_Icc (zero_le (a := u)) (hB.continuous ω).continuousOn
      (show a ∈ Icc (B 0 ω) (B u ω) from ⟨by rw [hB.zero]; exact ha.le, h⟩)
    exact ⟨v, hv.2, h1⟩
  have h1 : {ω | ∃ u ≤ 1, a ≤ B u ω} = {ω | ∃ u ≤ 1, B u ω ∈ ({a} : Set ℝ)} := by
    ext ω
    constructor
    · rintro ⟨u, hu, h⟩
      obtain ⟨v, hv, h2⟩ := hvisit ω h
      exact ⟨v, hv.trans hu, h2⟩
    · rintro ⟨u, hu, h⟩
      exact ⟨u, hu, h.ge⟩
  rw [h1]
  set H : Set Ω := {ω | ∃ u ≤ 1, B u ω ∈ ({a} : Set ℝ)} with hH
  have hU : MeasurableSet {ω | a < B 1 ω} := measurableSet_lt measurable_const (hB.measurable 1)
  have h2 : H ∩ {ω | a < B 1 ω} = {ω | a < B 1 ω} :=
    inter_eq_right.2 fun ω hω => hvisit ω (le_of_lt hω)
  have h3 : P.real (H \ {ω | a < B 1 ω}) = P.real (H ∩ {ω | B 1 ω < a}) := by
    refine measureReal_congr ?_
    have h4 : ∀ᵐ ω ∂P, B 1 ω ≠ a := by
      have h5 := hB.real_eval_eq_zero one_ne_zero a
      rw [measureReal_eq_zero_iff] at h5
      exact measure_eq_zero_iff_ae_notMem.1 h5
    filter_upwards [h4] with ω hω
    refine ⟨fun h => ⟨h.1, lt_of_le_of_ne (not_lt.1 h.2) hω⟩, fun h => ⟨h.1, fun h5 => ?_⟩⟩
    have h6 : a < B 1 ω := h5
    have h7 : B 1 ω < a := h.2
    exact lt_asymm h6 h7
  have h4 := measureReal_inter_add_sdiff (μ := P) (s := H) hU
  rw [h3, ← hB.real_visit_above_eq_below a, h2] at h4
  rw [← h4, two_mul]

theorem IsNormalizedBrownian.neg (hB : IsNormalizedBrownian B P) :
    IsNormalizedBrownian (-B) P :=
  ⟨hB.isPreBrownian.neg, fun t => (hB.measurable t).neg, fun ω => (hB.continuous ω).neg,
    fun ω => by rw [Pi.neg_apply, Pi.neg_apply, hB.zero, neg_zero]⟩

theorem IsNormalizedBrownian.scale (hB : IsNormalizedBrownian B P) {c : ℝ≥0} (hc : c ≠ 0) :
    IsNormalizedBrownian (fun t ω => (√c)⁻¹ * B (c * t) ω) P :=
  ⟨hB.isPreBrownian.smul hc, fun t => (hB.measurable _).const_mul _,
    fun ω => continuous_const.mul ((hB.continuous ω).comp (continuous_const.mul continuous_id)),
    fun ω => by rw [mul_zero, hB.zero, mul_zero]⟩

 
theorem IsNormalizedBrownian.real_exists_ge (hB : IsNormalizedBrownian B P) {c : ℝ≥0} (hc : c ≠ 0)
    {a : ℝ} (ha : 0 < a) : P.real {ω | ∃ u ≤ c, a ≤ B u ω} = 2 * P.real {ω | a < B c ω} := by
  have hc0 : (0 : ℝ) < √c := Real.sqrt_pos.2 (by exact_mod_cast pos_of_ne_zero hc)
  have h1 := (hB.scale hc).real_exists_ge_one (mul_pos (inv_pos.2 hc0) ha)
  have h2 : {ω | ∃ u ≤ 1, (√(c : ℝ))⁻¹ * a ≤ (√(c : ℝ))⁻¹ * B (c * u) ω} =
      {ω | ∃ u ≤ c, a ≤ B u ω} := by
    ext ω
    constructor
    · rintro ⟨u, hu, h⟩
      exact ⟨c * u, mul_le_of_le_one_right zero_le hu, le_of_mul_le_mul_left h (inv_pos.2 hc0)⟩
    · rintro ⟨u, hu, h⟩
      refine ⟨u / c, div_le_one_of_le₀ hu zero_le, ?_⟩
      rw [mul_div_cancel₀ _ hc]
      exact mul_le_mul_of_nonneg_left h (inv_pos.2 hc0).le
  have h3 : {ω | (√(c : ℝ))⁻¹ * a < (√(c : ℝ))⁻¹ * B (c * 1) ω} = {ω | a < B c ω} := by
    ext ω
    rw [mem_ofPred_eq, mem_ofPred_eq, mul_one]
    exact mul_lt_mul_iff_right₀ (inv_pos.2 hc0)
  rw [h2, h3] at h1
  exact h1

 
theorem IsNormalizedBrownian.two_mul_real_pos (hB : IsNormalizedBrownian B P) {t : ℝ≥0}
    (ht : t ≠ 0) : 2 * P.real {ω | 0 < B t ω} = 1 := by
  have := hB.isProbabilityMeasure
  have hU : MeasurableSet {ω | 0 < B t ω} := measurableSet_lt measurable_const (hB.measurable t)
  have h1 : P.real {ω | B t ω < 0} = P.real {ω | 0 < B t ω} := by
    have h2 := (hB.neg.isPreBrownian.hasLaw_eval t).map_eq
    rw [← (hB.isPreBrownian.hasLaw_eval t).map_eq] at h2
    have h3 := congrArg (fun μ : Measure ℝ => μ.real (Ioi 0)) h2
    beta_reduce at h3
    rw [map_measureReal_apply (hB.neg.measurable t) measurableSet_Ioi,
      map_measureReal_apply (hB.measurable t) measurableSet_Ioi] at h3
    rw [← show (-B) t ⁻¹' Ioi 0 = {ω | B t ω < 0} from by ext ω; simp]
    exact h3
  have h2 : P.real {ω | 0 < B t ω}ᶜ = P.real {ω | B t ω < 0} := by
    refine measureReal_congr ?_
    have h5 := hB.real_eval_eq_zero ht 0
    rw [measureReal_eq_zero_iff] at h5
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h5] with ω hω
    exact ⟨fun h => lt_of_le_of_ne (not_lt.1 h) hω, fun h h6 => lt_asymm h h6⟩
  rw [probReal_compl_eq_one_sub hU, h1] at h2
  linarith

 
theorem IsNormalizedBrownian.ae_exists_pos_of (hB : IsNormalizedBrownian B P) {c : ℝ≥0}
    (hc : c ≠ 0) : ∀ᵐ ω ∂P, ∃ u ≤ c, 0 < B u ω := by
  have := hB.isProbabilityMeasure
  have hanti : Antitone fun n : ℕ => (1 : ℝ) / (n + 1) := fun m n h => by
    change (1 : ℝ) / (n + 1) ≤ 1 / (m + 1)
    gcongr
  have h0 : {ω | ∃ u ≤ c, 0 < B u ω} = ⋃ n : ℕ, {ω | ∃ u ≤ c, (1 : ℝ) / (n + 1) ≤ B u ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨u, hu, h⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt h
      exact ⟨n, u, hu, hn.le⟩
    · rintro ⟨n, u, hu, h⟩
      exact ⟨u, hu, Nat.one_div_pos_of_nat.trans_le h⟩
  have h1 : Tendsto (fun n : ℕ => P.real {ω | ∃ u ≤ c, (1 : ℝ) / (n + 1) ≤ B u ω}) atTop
      (𝓝 (P.real {ω | ∃ u ≤ c, 0 < B u ω})) := by
    rw [h0]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iUnion_atTop fun m n h ω ⟨u, hu, h3⟩ => ⟨u, hu, (hanti h).trans h3⟩)
  have h2 : Tendsto (fun n : ℕ => P.real {ω | (1 : ℝ) / (n + 1) < B c ω}) atTop
      (𝓝 (P.real {ω | 0 < B c ω})) := by
    have h3 : {ω | 0 < B c ω} = ⋃ n : ℕ, {ω | (1 : ℝ) / (n + 1) < B c ω} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion]
      exact ⟨fun h => exists_nat_one_div_lt h, fun ⟨n, h⟩ => Nat.one_div_pos_of_nat.trans h⟩
    rw [h3]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iUnion_atTop fun m n h ω h4 => (hanti h).trans_lt h4)
  have h3 : P.real {ω | ∃ u ≤ c, 0 < B u ω} = 1 := by
    refine (tendsto_nhds_unique h1 ?_).trans (hB.two_mul_real_pos hc)
    refine (h2.const_mul 2).congr fun n => (hB.real_exists_ge hc Nat.one_div_pos_of_nat).symm
  have h4 : P {ω | ∃ u ≤ c, 0 < B u ω} = 1 := by
    rw [← ENNReal.toReal_eq_one_iff]
    exact h3
  have h5 : MeasurableSet {ω | ∃ u ≤ c, 0 < B u ω} := by
    rw [h0]
    exact MeasurableSet.iUnion fun n =>
      hB.past.le c _ (hB.measurableSet_visit (K := Ici ((1 : ℝ) / (n + 1))) isClosed_Ici c)
  exact (prob_compl_eq_zero_iff h5).2 h4



theorem IsNormalizedBrownian.ae_forall_exists_sign (hB : IsNormalizedBrownian B P) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, ε ≠ 0 → (∃ u ≤ ε, 0 < B u ω) ∧ ∃ u ≤ ε, B u ω < 0 := by
  have h1 (n : ℕ) : (1 : ℝ≥0) / (n + 1) ≠ 0 := (by positivity : (0 : ℝ≥0) < 1 / (n + 1)).ne'
  have h2 : ∀ᵐ ω ∂P, ∀ n : ℕ, (∃ u ≤ (1 : ℝ≥0) / (n + 1), 0 < B u ω) ∧
      ∃ u ≤ (1 : ℝ≥0) / (n + 1), B u ω < 0 := by
    refine ae_all_iff.2 fun n => ?_
    filter_upwards [hB.ae_exists_pos_of (h1 n), hB.neg.ae_exists_pos_of (h1 n)] with ω h3 h4
    exact ⟨h3, h4.imp fun u hu => ⟨hu.1, neg_pos.1 hu.2⟩⟩
  filter_upwards [h2] with ω hω ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (pos_of_ne_zero hε)
  obtain ⟨⟨u, hu, h3⟩, v, hv, h4⟩ := hω n
  exact ⟨⟨u, hu.trans hn.le, h3⟩, v, hv.trans hn.le, h4⟩

end Reflection

end CovarianceLoss.GaussianInterval
